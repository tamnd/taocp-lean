/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 4.6.4: evaluation of polynomials

Polynomials are given by coefficient lists, lowest power first.  The file has four parts.

* Horner's rule `horner` and its exact cost.  A small expression type `Ex` has `var`, `const`,
  `add` and `mul`; `hornerE` builds the expression of Horner's rule, and the theorems say that
  it evaluates to `Polynomial.eval` and that a polynomial of degree `n` costs `n` multiplications
  and `n` additions.  The second-order rule of the text, for `u(x)` and `u(-x)` together, the
  evaluation of an odd polynomial, and the two-variable rule are treated the same way.
* The repeated synthetic division of steps H1 and H2 (`divStep`, `taylor`), proved to produce the
  coefficients of `u(x + x0)`, that is the Hasse derivatives of `u` at `x0`, with its cost
  `n (n + 1) / 2`; and the scaling steps S1 to S4 of Shaw and Traub.
* Straight-line schemes (`Step`, `chainResult`): the schemes for degrees 4, 5 and 6 of the text
  (Motzkin, the quintic of formula (11), the sextic of formula (12) and Pan's sextic), each proved
  to compute the polynomial from the adapted coefficients, with the counts of multiplications and
  of additions.  The scheme of formula (3) for a real polynomial at a complex point is proved for
  any ring in which `z * z = r * z - s`.
* The repeated addition (5) of the tabulation method and the choice of the initial values.

Left out: the lower bounds by Ostrowski and Pan, polynomial chains and degrees of freedom, Theorem
E (it needs the theorem of Eve on the roots), the fast Fourier transform and the permanent.
-/

open Polynomial

namespace TAOCP.S4_6_4

section Horner

variable {R : Type*} [CommSemiring R]

/-- Horner's rule on a coefficient list, lowest power first: `a₀ + x (a₁ + x (a₂ + ...))`. -/
def horner : List R → R → R
  | [], _ => 0
  | a :: l, x => a + x * horner l x

/-- The polynomial with the given coefficient list, lowest power first. -/
noncomputable def ofList (l : List R) : R[X] := l.foldr (fun a p => C a + X * p) 0

@[simp] theorem ofList_nil : ofList ([] : List R) = 0 := rfl

@[simp] theorem ofList_cons (a : R) (l : List R) : ofList (a :: l) = C a + X * ofList l := rfl

/-- The coefficients of `ofList l` are the entries of `l`, padded with zeros. -/
theorem coeff_ofList (l : List R) (i : ℕ) : (ofList l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simp [coeff_X_mul, ih]

/-- Horner's rule is the evaluation of the polynomial of the list. -/
theorem eval_ofList (l : List R) (x : R) : (ofList l).eval x = horner l x := by
  induction l with
  | nil => simp [horner]
  | cons a l ih => simp [horner, ih]

/-- Horner's rule agrees with `Polynomial.eval` for every polynomial whose coefficients are the
entries of the list. -/
theorem horner_eq_eval (l : List R) (p : R[X]) (h : ∀ i, p.coeff i = l.getD i 0) (x : R) :
    horner l x = p.eval x := by
  have : p = ofList l := Polynomial.ext fun i => by rw [h, coeff_ofList]
  rw [this, eval_ofList]

/-- Horner's rule is the sum of the terms `u_i x ^ i`. -/
theorem horner_eq_sum (l : List R) (x : R) :
    horner l x = ∑ i ∈ Finset.range l.length, l.getD i 0 * x ^ i := by
  induction l with
  | nil => simp [horner]
  | cons a l ih =>
    rw [horner, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- Horner's rule in the ring of polynomials: with a polynomial `p` in place of the number `x`
and constant polynomials for the coefficients, the value is the composition `u(p)`. -/
theorem horner_map_C (l : List R) (p : R[X]) : horner (l.map C) p = (ofList l).comp p := by
  induction l with
  | nil => simp [horner]
  | cons a l ih => simp [horner, ih, add_comp, mul_comp]

/-- Expressions with variables `var i`, constants, additions and multiplications. -/
inductive Ex (R : Type*) where
  | var (i : ℕ)
  | const (a : R)
  | add (e f : Ex R)
  | mul (e f : Ex R)

namespace Ex

/-- The value of an expression, for a value `env i` of each variable. -/
def eval (env : ℕ → R) : Ex R → R
  | var i => env i
  | const a => a
  | add e f => e.eval env + f.eval env
  | mul e f => e.eval env * f.eval env

/-- The number of multiplications of an expression. -/
def muls : Ex R → ℕ
  | var _ => 0
  | const _ => 0
  | add e f => e.muls + f.muls
  | mul e f => e.muls + f.muls + 1

/-- The number of additions of an expression. -/
def adds : Ex R → ℕ
  | var _ => 0
  | const _ => 0
  | add e f => e.adds + f.adds + 1
  | mul e f => e.adds + f.adds

end Ex

/-- Horner's rule with the variable `v` on a list of coefficient expressions. -/
def hornerX (v : Ex R) : List (Ex R) → Ex R
  | [] => .const 0
  | [e] => e
  | e :: f :: l => .add e (.mul v (hornerX v (f :: l)))

theorem eval_hornerX (v : Ex R) (env : ℕ → R) (es : List (Ex R)) :
    (hornerX v es).eval env = horner (es.map (·.eval env)) (v.eval env) := by
  induction es with
  | nil => simp [hornerX, horner, Ex.eval]
  | cons e t ih =>
    cases t with
    | nil => simp [hornerX, horner]
    | cons f l => simp [hornerX, Ex.eval, ih, horner]

theorem muls_hornerX (v : Ex R) (e : Ex R) (l : List (Ex R)) :
    (hornerX v (e :: l)).muls = ((e :: l).map Ex.muls).sum + l.length * (v.muls + 1) := by
  induction l generalizing e with
  | nil => simp [hornerX]
  | cons f l ih =>
    simp only [hornerX, Ex.muls, ih f, List.map_cons, List.sum_cons, List.length_cons]
    ring

theorem adds_hornerX (v : Ex R) (e : Ex R) (l : List (Ex R)) :
    (hornerX v (e :: l)).adds = ((e :: l).map Ex.adds).sum + l.length * (v.adds + 1) := by
  induction l generalizing e with
  | nil => simp [hornerX]
  | cons f l ih =>
    simp only [hornerX, Ex.adds, ih f, List.map_cons, List.sum_cons, List.length_cons]
    ring

theorem muls_hornerX_ne (v : Ex R) (es : List (Ex R)) (h : es ≠ []) :
    (hornerX v es).muls + (v.muls + 1) = (es.map Ex.muls).sum + es.length * (v.muls + 1) := by
  cases es with
  | nil => exact absurd rfl h
  | cons e l => rw [muls_hornerX]; simp only [List.length_cons]; ring

theorem adds_hornerX_ne (v : Ex R) (es : List (Ex R)) (h : es ≠ []) :
    (hornerX v es).adds + (v.adds + 1) = (es.map Ex.adds).sum + es.length * (v.adds + 1) := by
  cases es with
  | nil => exact absurd rfl h
  | cons e l => rw [adds_hornerX]; simp only [List.length_cons]; ring

/-- The expression of Horner's rule for the list `l`, in the variable `var i`. -/
def hornerE (i : ℕ) (l : List R) : Ex R := hornerX (.var i) (l.map .const)

/-- The expression of Horner's rule evaluates to `horner`. -/
theorem eval_hornerE (i : ℕ) (l : List R) (env : ℕ → R) :
    (hornerE i l).eval env = horner l (env i) := by
  simp [hornerE, eval_hornerX, List.map_map, Function.comp_def, Ex.eval]

/-- Horner's rule on a list of `n + 1` coefficients uses `n` multiplications. -/
theorem muls_hornerE (i : ℕ) (a : R) (l : List R) : (hornerE i (a :: l)).muls = l.length := by
  simp [hornerE, muls_hornerX, Ex.muls, List.map_map, Function.comp_def]

/-- Horner's rule on a list of `n + 1` coefficients uses `n` additions. -/
theorem adds_hornerE (i : ℕ) (a : R) (l : List R) : (hornerE i (a :: l)).adds = l.length := by
  simp [hornerE, adds_hornerX, Ex.adds, List.map_map, Function.comp_def]

/-- For a nonempty list, the multiplications of Horner's rule are one fewer than the length. -/
theorem muls_hornerE_succ (i : ℕ) (l : List R) (h : l ≠ []) :
    (hornerE i l).muls + 1 = l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => simp [muls_hornerE]

/-- For a nonempty list, the additions of Horner's rule are one fewer than the length. -/
theorem adds_hornerE_succ (i : ℕ) (l : List R) (h : l ≠ []) :
    (hornerE i l).adds + 1 = l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => simp [adds_hornerE]

/-- Horner's rule for a polynomial of degree at most `n`, with the coefficient list
`p.coeff 0, ..., p.coeff n`: the expression evaluates to `Polynomial.eval`, and it has exactly
`n` multiplications and `n` additions. -/
theorem horner_correct (p : R[X]) (n : ℕ) (hp : p.natDegree ≤ n) (env : ℕ → R) (i : ℕ) :
    (hornerE i ((List.range (n + 1)).map p.coeff)).eval env = p.eval (env i) ∧
    (hornerE i ((List.range (n + 1)).map p.coeff)).muls = n ∧
    (hornerE i ((List.range (n + 1)).map p.coeff)).adds = n := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_hornerE]
    refine horner_eq_eval _ p (fun j => ?_) _
    by_cases hj : j < n + 1
    · simp [List.getD_eq_getElem?_getD, hj]
    · have h1 : p.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [List.getD_eq_getElem?_getD, hj, h1]
  · have := muls_hornerE_succ i ((List.range (n + 1)).map p.coeff) (by simp)
    simpa using this
  · have := adds_hornerE_succ i ((List.range (n + 1)).map p.coeff) (by simp)
    simpa using this

end Horner

section Special

/-- The values of the two variables of a scheme with a stored square: `var 0` is `x` and `var 1`
is `x * x`.  Forming the square costs one multiplication, which is counted separately. -/
def env2 {R : Type*} [Mul R] (x : R) : ℕ → R := fun i => if i = 0 then x else x * x

/-- The coefficient list of the odd polynomial with the odd coefficients `w`: the entries
`0, w₀, 0, w₁, ...`. -/
def oddCoeffs {R : Type*} [Zero R] : List R → List R
  | [] => []
  | a :: l => 0 :: a :: oddCoeffs l

variable {R : Type*} [CommSemiring R]

theorem horner_oddCoeffs (w : List R) (x : R) :
    horner (oddCoeffs w) x = x * horner w (x * x) := by
  induction w with
  | nil => simp [oddCoeffs, horner]
  | cons a w ih =>
    simp only [oddCoeffs, horner, ih]
    ring

/-- The scheme `x * w(x * x)` for an odd polynomial. -/
def oddE (w : List R) : Ex R := .mul (.var 0) (hornerE 1 w)

/-- An odd polynomial `u_{2n+1} x ^ (2n+1) + ... + u_1 x`, with the odd coefficients
`w₀, ..., w_n` (the list `a :: w` has `n + 1` entries): the scheme evaluates it, and it costs
`n + 1` multiplications, plus one for `x * x`, and `n` additions. -/
theorem oddE_correct (a : R) (w : List R) (x : R) :
    (oddE (a :: w)).eval (env2 x) = horner (oddCoeffs (a :: w)) x ∧
    (oddE (a :: w)).muls + 1 = w.length + 2 ∧ (oddE (a :: w)).adds = w.length := by
  refine ⟨?_, ?_, ?_⟩
  · simp [oddE, Ex.eval, eval_hornerE, env2, horner_oddCoeffs]
  · simp [oddE, Ex.muls, muls_hornerE]
  · simp [oddE, Ex.adds, adds_hornerE]

/-- Splitting a list into the entries of even position and the entries of odd position. -/
def split {α : Type*} : List α → List α × List α
  | [] => ([], [])
  | a :: l => (a :: (split l).2, (split l).1)

theorem horner_split (l : List R) (x : R) :
    horner l x = horner (split l).1 (x * x) + x * horner (split l).2 (x * x) := by
  induction l with
  | nil => simp [split, horner]
  | cons a l ih =>
    simp only [split, horner]
    rw [ih]
    ring

/-- The second-order rule at `-x`: `u(-x)` has the same two parts as `u(x)`, subtracted. -/
theorem horner_split_neg {S : Type*} [CommRing S] (l : List S) (x : S) :
    horner l (-x) = horner (split l).1 (x * x) - x * horner (split l).2 (x * x) := by
  rw [horner_split l (-x)]
  simp only [neg_mul_neg, neg_mul]
  ring

theorem split_length {α : Type*} (l : List α) :
    (split l).1.length = (l.length + 1) / 2 ∧ (split l).2.length = l.length / 2 := by
  induction l with
  | nil => simp [split]
  | cons a l ih =>
    simp only [split, List.length_cons]
    omega

/-- The second-order rule (4): two Horner evaluations in `x * x`, one for the even and one for
the odd coefficients, and `x` times the odd part. -/
def secondE (l : List R) : Ex R :=
  .add (hornerE 1 (split l).1) (.mul (.var 0) (hornerE 1 (split l).2))

/-- The second-order rule evaluates a polynomial of degree `n` (the list has `n + 1` entries,
and `n ≥ 1`) correctly.  The expression has `n` multiplications, one more for `x * x`, and `n`
additions. -/
theorem secondE_correct (a b : R) (l : List R) (n : ℕ) (hn : (a :: b :: l).length = n + 1)
    (x : R) :
    (secondE (a :: b :: l)).eval (env2 x) = horner (a :: b :: l) x ∧
    (secondE (a :: b :: l)).muls = n ∧ (secondE (a :: b :: l)).adds = n := by
  have hl := split_length (a :: b :: l)
  have h1 : (split (a :: b :: l)).1 ≠ [] := by
    intro h
    have := hl.1
    rw [h, List.length_nil] at this
    simp only [List.length_cons] at this
    omega
  have h2 : (split (a :: b :: l)).2 ≠ [] := by
    intro h
    have := hl.2
    rw [h, List.length_nil] at this
    simp only [List.length_cons] at this
    omega
  have m1 := muls_hornerE_succ 1 _ h1
  have m2 := muls_hornerE_succ 1 _ h2
  have a1 := adds_hornerE_succ 1 _ h1
  have a2 := adds_hornerE_succ 1 _ h2
  refine ⟨?_, ?_, ?_⟩
  · simp only [secondE, Ex.eval, eval_hornerE, env2]
    simp only [if_true, one_ne_zero, if_false]
    exact (horner_split _ x).symm
  · simp only [secondE, Ex.muls]
    omega
  · simp only [secondE, Ex.adds]
    omega

end Special

section TwoVar

variable {R : Type*} [CommSemiring R]

theorem sum_map_range (m : ℕ) (g : ℕ → ℕ) :
    ((List.range m).map g).sum = ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem getD_map_range (f : ℕ → R) (m j : ℕ) (h : j < m) :
    ((List.range m).map f).getD j 0 = f j := by
  simp [List.getD_eq_getElem?_getD, h]

/-- The values of two variables `x` and `y`. -/
def env12 (x y : R) : ℕ → R := fun i => if i = 0 then x else y

/-- Horner's rule for the polynomial `∑ u k j x ^ k y ^ j` over `k + j ≤ n`: for each `k`, the
coefficient of `x ^ k` is evaluated by Horner's rule in `y` (the list has `n + 1 - k` entries; the
subtraction does not truncate because `k ≤ n` for the entries of the outer list), and the results
are combined by Horner's rule in `x`. -/
def hornerTwo (n : ℕ) (u : ℕ → ℕ → R) : Ex R :=
  hornerX (.var 0)
    ((List.range (n + 1)).map fun k => hornerE 1 ((List.range (n + 1 - k)).map (u k)))

theorem eval_hornerTwo (n : ℕ) (u : ℕ → ℕ → R) (x y : R) :
    (hornerTwo n u).eval (env12 x y) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - k), u k j * x ^ k * y ^ j := by
  have h1 : ∀ k, (hornerE 1 ((List.range (n + 1 - k)).map (u k))).eval (env12 x y) =
      ∑ j ∈ Finset.range (n + 1 - k), u k j * y ^ j := by
    intro k
    rw [eval_hornerE, horner_eq_sum]
    simp only [env12, one_ne_zero, if_false, List.length_map, List.length_range]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [getD_map_range _ _ _ (Finset.mem_range.mp hj)]
  unfold hornerTwo
  rw [eval_hornerX, horner_eq_sum]
  simp only [List.map_map, List.length_map, List.length_range, Function.comp_def, Ex.eval, env12,
    if_true]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  rw [List.getD_eq_getElem?_getD]
  simp only [List.getElem?_map, List.getElem?_range hk', Option.map_some, Option.getD_some]
  rw [h1 k, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem sum_range_sub (n : ℕ) : 2 * ∑ k ∈ Finset.range (n + 1), (n - k) = n * (n + 1) := by
  have h := Finset.sum_range_reflect (fun k => k) (n + 1)
  simp only [Nat.add_sub_cancel] at h
  have h2 := Finset.sum_range_id_mul_two (n + 1)
  simp only [Nat.add_sub_cancel] at h2
  rw [h, mul_comm, h2]
  ring

/-- The two-variable Horner rule uses `n (n + 3) / 2` multiplications (stated as twice the
count). -/
theorem muls_hornerTwo (n : ℕ) (u : ℕ → ℕ → R) : 2 * (hornerTwo n u).muls = n * (n + 3) := by
  have hne : ((List.range (n + 1)).map fun k =>
      hornerE 1 ((List.range (n + 1 - k)).map (u k))) ≠ [] := by simp
  have key := muls_hornerX_ne (R := R) (.var 0) _ hne
  simp only [Ex.muls, zero_add, List.length_map, List.length_range, one_mul, List.map_map,
    Function.comp_def, mul_one] at key
  rw [sum_map_range] at key
  have h2 : ∀ k ∈ Finset.range (n + 1),
      (hornerE 1 ((List.range (n + 1 - k)).map (u k))).muls = n - k := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have := muls_hornerE_succ 1 ((List.range (n + 1 - k)).map (u k)) (by
      simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]; omega)
    simp only [List.length_map, List.length_range] at this
    omega
  rw [Finset.sum_congr rfl h2] at key
  have := sum_range_sub n
  unfold hornerTwo
  nlinarith

/-- The two-variable Horner rule uses `n (n + 3) / 2` additions (stated as twice the count). -/
theorem adds_hornerTwo (n : ℕ) (u : ℕ → ℕ → R) : 2 * (hornerTwo n u).adds = n * (n + 3) := by
  have hne : ((List.range (n + 1)).map fun k =>
      hornerE 1 ((List.range (n + 1 - k)).map (u k))) ≠ [] := by simp
  have key := adds_hornerX_ne (R := R) (.var 0) _ hne
  simp only [Ex.adds, zero_add, List.length_map, List.length_range, one_mul, List.map_map,
    Function.comp_def, mul_one] at key
  rw [sum_map_range] at key
  have h2 : ∀ k ∈ Finset.range (n + 1),
      (hornerE 1 ((List.range (n + 1 - k)).map (u k))).adds = n - k := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have := adds_hornerE_succ 1 ((List.range (n + 1 - k)).map (u k)) (by
      simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]; omega)
    simp only [List.length_map, List.length_range] at this
    omega
  rw [Finset.sum_congr rfl h2] at key
  have := sum_range_sub n
  unfold hornerTwo
  nlinarith

end TwoVar

section Taylor

variable {R : Type*} [CommRing R]

/-- One pass of the synthetic division by `x - x0` of a polynomial given by its list: the pair of
the remainder, which is `u(x0)`, and the list of the quotient.  Each step is one multiplication
and one addition. -/
def divStep (x0 : R) : List R → R × List R
  | [] => (0, [])
  | [a] => (a, [])
  | a :: b :: l =>
    ((a + x0 * (divStep x0 (b :: l)).1), (divStep x0 (b :: l)).1 :: (divStep x0 (b :: l)).2)

/-- `u(x) = (x - x0) q(x) + r`. -/
theorem divStep_spec (x0 : R) (l : List R) :
    ofList l = (X - C x0) * ofList (divStep x0 l).2 + C (divStep x0 l).1 := by
  induction l with
  | nil => simp [divStep]
  | cons a t ih =>
    cases t with
    | nil => simp [divStep]
    | cons b l =>
      rcases hp : divStep x0 (b :: l) with ⟨r, q⟩
      rw [hp] at ih
      simp only [divStep, hp]
      rw [ofList_cons a (b :: l), ih, ofList_cons r q, map_add, map_mul]
      ring

/-- The remainder of the division is the value of Horner's rule at `x0`. -/
theorem divStep_fst (x0 : R) (l : List R) : (divStep x0 l).1 = horner l x0 := by
  induction l with
  | nil => simp [divStep, horner]
  | cons a t ih =>
    cases t with
    | nil => simp [divStep, horner]
    | cons b l =>
      simp only [divStep, ih]
      rfl

theorem divStep_length (x0 : R) (a : R) (l : List R) :
    (divStep x0 (a :: l)).2.length = l.length := by
  induction l generalizing a with
  | nil => simp [divStep]
  | cons b l ih => simp only [divStep, List.length_cons, ih b]

/-- Steps H1 and H2 of the text with fuel: `n` passes of synthetic division, each pass producing
the next coefficient of `u(x + x0)` as its remainder and passing the quotient on. -/
def taylorN (x0 : R) : ℕ → List R → List R
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: l =>
    (divStep x0 (a :: l)).1 :: taylorN x0 n (divStep x0 (a :: l)).2

/-- The coefficients of `u(x + x0)`, lowest power first, from the coefficients of `u`. -/
def taylor (x0 : R) (l : List R) : List R := taylorN x0 l.length l

theorem ofList_taylorN (x0 : R) (n : ℕ) :
    ∀ l : List R, l.length ≤ n → ofList (taylorN x0 n l) = (ofList l).comp (X + C x0) := by
  induction n with
  | zero =>
    intro l hl
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    simp [taylorN]
  | succ n ih =>
    intro l hl
    cases l with
    | nil => simp [taylorN]
    | cons a l =>
      have hq := divStep_length x0 a l
      have hs := divStep_spec x0 (a :: l)
      simp only [taylorN]
      rw [ofList_cons, ih _ (by simp only [List.length_cons] at hl; omega)]
      conv_rhs => rw [hs]
      simp only [add_comp, mul_comp, sub_comp, X_comp, C_comp]
      ring

/-- The passes of steps H1 and H2 produce the polynomial `u(x + x0)`. -/
theorem ofList_taylor (x0 : R) (l : List R) :
    ofList (taylor x0 l) = (ofList l).comp (X + C x0) :=
  ofList_taylorN x0 _ _ le_rfl

/-- The `j`-th output of the passes is the `j`-th Hasse derivative of `u` at `x0`, that is
`u^{(j)}(x0) / j!` (Taylor's theorem (7) of the text). -/
theorem taylor_getD (x0 : R) (l : List R) (j : ℕ) :
    (taylor x0 l).getD j 0 = (hasseDeriv j (ofList l)).eval x0 := by
  rw [← coeff_ofList, ofList_taylor, ← taylor_apply, taylor_coeff]

/-- The `j`-th output times `j!` is the `j`-th derivative of `u` at `x0`. -/
theorem factorial_mul_taylor_getD (x0 : R) (l : List R) (j : ℕ) :
    (j.factorial : R) * (taylor x0 l).getD j 0 =
      ((derivative (R := R))^[j] (ofList l)).eval x0 := by
  rw [taylor_getD, ← factorial_smul_hasseDeriv]
  simp [nsmul_eq_mul]

/-- The first output is `u(x0)`. -/
theorem taylor_getD_zero (x0 a : R) (l : List R) :
    (taylor x0 (a :: l)).getD 0 0 = horner (a :: l) x0 := by
  simp [taylor, taylorN, divStep_fst]

/-- The counts (multiplications, additions) of one pass: one of each per step. -/
def divOps : List R → ℕ × ℕ
  | [] => (0, 0)
  | [_] => (0, 0)
  | _ :: b :: l => ((divOps (b :: l)).1 + 1, (divOps (b :: l)).2 + 1)

theorem divOps_eq (a : R) (l : List R) : divOps (a :: l) = (l.length, l.length) := by
  induction l generalizing a with
  | nil => simp [divOps]
  | cons b l ih => simp only [divOps, ih b, List.length_cons]

/-- The counts (multiplications, additions) of the passes of `taylorN`. -/
def taylorOps (x0 : R) : ℕ → List R → ℕ × ℕ
  | 0, _ => (0, 0)
  | _ + 1, [] => (0, 0)
  | n + 1, a :: l =>
    ((divOps (a :: l)).1 + (taylorOps x0 n (divStep x0 (a :: l)).2).1,
     (divOps (a :: l)).2 + (taylorOps x0 n (divStep x0 (a :: l)).2).2)

/-- Horner's method for the coefficients of `u(x + x0)` with `n + 1` coefficients uses
`n (n + 1) / 2` multiplications and `n (n + 1) / 2` additions (stated as twice the count). -/
theorem taylorOps_eq (x0 : R) (m : ℕ) :
    ∀ l : List R, l.length = m + 1 →
      2 * (taylorOps x0 (m + 1) l).1 = m * (m + 1) ∧
      2 * (taylorOps x0 (m + 1) l).2 = m * (m + 1) := by
  induction m with
  | zero =>
    intro l hl
    match l, hl with
    | [a], _ => simp [taylorOps, divOps, taylorOps]
  | succ m ih =>
    intro l hl
    match l, hl with
    | a :: l, hl =>
      have hl' : l.length = m + 1 := by simpa using hl
      have hq := divStep_length x0 a l
      have := ih (divStep x0 (a :: l)).2 (by omega)
      simp only [taylorOps, divOps_eq, hl']
      constructor <;> nlinarith [this.1, this.2]

/-- Scaling: the entries `u_j x0 ^ j`, that is the list of `u(x0 x)`. -/
def scale (c : R) : List R → List R
  | [] => []
  | a :: l => a :: (scale c l).map (· * c)

theorem ofList_map_mul (c : R) (l : List R) : ofList (l.map (· * c)) = C c * ofList l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, ofList_cons, ih, map_mul]
    ring

theorem ofList_scale (c : R) (l : List R) : ofList (scale c l) = (ofList l).comp (C c * X) := by
  induction l with
  | nil => simp [scale]
  | cons a l ih =>
    simp only [scale, ofList_cons, ofList_map_mul, ih, add_comp, mul_comp, C_comp, X_comp]
    ring

theorem coeff_comp_C_mul_X (p : R[X]) (c : R) (n : ℕ) :
    (p.comp (C c * X)).coeff n = p.coeff n * c ^ n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, add_mul]
  | monomial k a =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : n = k
    · subst h; simp
    · simp [h, Ne.symm h]

/-- Steps S1 to S4 of Shaw and Traub: shifting by `1` the list scaled by `x0 ^ j` gives the
coefficients of `u(x + x0)` times `x0 ^ j`.  The shift by `1` uses additions only. -/
theorem shaw_traub (x0 : R) (l : List R) (j : ℕ) :
    (taylor 1 (scale x0 l)).getD j 0 = (taylor x0 l).getD j 0 * x0 ^ j := by
  rw [← coeff_ofList, ← coeff_ofList, ofList_taylor, ofList_taylor, ofList_scale,
    ← coeff_comp_C_mul_X, comp_assoc, comp_assoc]
  congr 1
  simp only [mul_comp, add_comp, X_comp, C_comp, map_one]
  simp [mul_add]

end Taylor

section Chains

variable {R : Type*}

/-- One step of a straight-line scheme.  The steps refer to earlier values `λ_i` by index, with
`λ_0 = x`: a parameter plus `λ_i`, a parameter times `λ_i`, and the sum, difference and product
of two earlier values. -/
inductive Step (R : Type*) where
  | addP (a : R) (i : ℕ)
  | mulP (a : R) (i : ℕ)
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | mul (i j : ℕ)

namespace Step

/-- The value of a step, given the list of the earlier values. -/
def eval [Ring R] (vs : List R) : Step R → R
  | addP a i => a + vs.getD i 0
  | mulP a i => a * vs.getD i 0
  | add i j => vs.getD i 0 + vs.getD j 0
  | sub i j => vs.getD i 0 - vs.getD j 0
  | mul i j => vs.getD i 0 * vs.getD j 0

/-- A multiplication step. -/
def isMul : Step R → Bool
  | mulP _ _ => true
  | mul _ _ => true
  | _ => false

/-- An addition or subtraction step (the text counts the two together). -/
def isAdd : Step R → Bool
  | addP _ _ => true
  | add _ _ => true
  | sub _ _ => true
  | _ => false

end Step

variable [CommRing R]

/-- All the values of a scheme: `x` first, then one value for each step. -/
def chainVals (x : R) (c : List (Step R)) : List R :=
  c.foldl (fun vs s => vs ++ [s.eval vs]) [x]

/-- The result of a scheme: its last value. -/
def chainResult (x : R) (c : List (Step R)) : R := (chainVals x c).getLastD 0

/-- The number of multiplication steps of a scheme. -/
def mulCount (c : List (Step R)) : ℕ := (c.filter Step.isMul).length

/-- The number of addition and subtraction steps of a scheme. -/
def addCount (c : List (Step R)) : ℕ := (c.filter Step.isAdd).length

/-- Motzkin's scheme (9) for a fourth degree polynomial:
`y = (x + a0) x + a1`, `u = ((y + x + a2) y + a3) a4`. -/
def motzkin4 (a0 a1 a2 a3 a4 : R) : List (Step R) :=
  [.addP a0 0, .mul 1 0, .addP a1 2, .add 3 0, .addP a2 4, .mul 5 3, .addP a3 6, .mulP a4 7]

theorem motzkin4_value (a0 a1 a2 a3 a4 x : R) :
    chainResult x (motzkin4 a0 a1 a2 a3 a4) =
      ((((x + a0) * x + a1) + x + a2) * ((x + a0) * x + a1) + a3) * a4 := by
  simp [chainResult, chainVals, motzkin4, Step.eval, List.getD_eq_getElem?_getD]
  ring

/-- Scheme (9) has three multiplications and five additions. -/
theorem motzkin4_count (a0 a1 a2 a3 a4 : R) :
    mulCount (motzkin4 a0 a1 a2 a3 a4) = 3 ∧ addCount (motzkin4 a0 a1 a2 a3 a4) = 5 := by
  exact ⟨rfl, rfl⟩

/-- Scheme (9) with the adapted coefficients (10) computes the fourth degree polynomial. -/
theorem motzkin4_correct {K : Type*} [Field K] [CharZero K] (u0 u1 u2 u3 u4 : K) (h4 : u4 ≠ 0)
    (a0 a1 a2 a3 a4 β : K) (ha0 : a0 = (u3 / u4 - 1) / 2) (hβ : β = u2 / u4 - a0 * (a0 + 1))
    (ha1 : a1 = u1 / u4 - a0 * β) (ha2 : a2 = β - 2 * a1)
    (ha3 : a3 = u0 / u4 - a1 * (a1 + a2)) (ha4 : a4 = u4) (x : K) :
    chainResult x (motzkin4 a0 a1 a2 a3 a4) = u4 * x ^ 4 + u3 * x ^ 3 + u2 * x ^ 2 + u1 * x + u0 := by
  rw [motzkin4_value]
  subst ha4 ha3 ha2 ha1 hβ ha0
  field_simp
  ring

/-- The scheme of exercise 18: `y = (x + a0) x + a1`, `u = ((y - x + a2) y + a3) a4`. -/
def motzkin4' (a0 a1 a2 a3 a4 : R) : List (Step R) :=
  [.addP a0 0, .mul 1 0, .addP a1 2, .sub 3 0, .addP a2 4, .mul 5 3, .addP a3 6, .mulP a4 7]

theorem motzkin4'_value (a0 a1 a2 a3 a4 x : R) :
    chainResult x (motzkin4' a0 a1 a2 a3 a4) =
      ((((x + a0) * x + a1) - x + a2) * ((x + a0) * x + a1) + a3) * a4 := by
  simp [chainResult, chainVals, motzkin4', Step.eval, List.getD_eq_getElem?_getD]
  ring

theorem motzkin4'_count (a0 a1 a2 a3 a4 : R) :
    mulCount (motzkin4' a0 a1 a2 a3 a4) = 3 ∧ addCount (motzkin4' a0 a1 a2 a3 a4) = 5 := by
  exact ⟨rfl, rfl⟩

/-- The formulas of exercise 18 for the adapted coefficients. -/
theorem motzkin4'_correct {K : Type*} [Field K] [CharZero K] (u0 u1 u2 u3 u4 : K) (h4 : u4 ≠ 0)
    (a0 a1 a2 a3 a4 β : K) (ha0 : a0 = (u3 / u4 + 1) / 2) (hβ : β = u2 / u4 - a0 * (a0 - 1))
    (ha1 : a1 = a0 * β - u1 / u4) (ha2 : a2 = β - 2 * a1)
    (ha3 : a3 = u0 / u4 - a1 * (a1 + a2)) (ha4 : a4 = u4) (x : K) :
    chainResult x (motzkin4' a0 a1 a2 a3 a4) =
      u4 * x ^ 4 + u3 * x ^ 3 + u2 * x ^ 2 + u1 * x + u0 := by
  rw [motzkin4'_value]
  subst ha4 ha3 ha2 ha1 hβ ha0
  field_simp
  ring

/-- The scheme (11) for a fifth degree polynomial:
`y = (x + a0) ^ 2`, `u = (((y + a1) y + a2) (x + a3) + a4) a5`. -/
def quintic11 (a0 a1 a2 a3 a4 a5 : R) : List (Step R) :=
  [.addP a0 0, .mul 1 1, .addP a1 2, .mul 3 2, .addP a2 4, .addP a3 0, .mul 5 6, .addP a4 7,
    .mulP a5 8]

theorem quintic11_value (a0 a1 a2 a3 a4 a5 x : R) :
    chainResult x (quintic11 a0 a1 a2 a3 a4 a5) =
      ((((x + a0) * (x + a0) + a1) * ((x + a0) * (x + a0)) + a2) * (x + a3) + a4) * a5 := by
  simp [chainResult, chainVals, quintic11, Step.eval, List.getD_eq_getElem?_getD]
  ring

/-- Scheme (11) has four multiplications and five additions. -/
theorem quintic11_count (a0 a1 a2 a3 a4 a5 : R) :
    mulCount (quintic11 a0 a1 a2 a3 a4 a5) = 4 ∧ addCount (quintic11 a0 a1 a2 a3 a4 a5) = 5 := by
  exact ⟨rfl, rfl⟩

/-- The adapted coefficients of (11) for the polynomial `u5 (x^5 + v4 x^4 + ... + v0)`: `a0` is a
root of the cubic, and the others follow in the order `a3, a1, a2, a4`. -/
theorem quintic11_correct {S : Type*} [CommRing S] (v0 v1 v2 v3 v4 a0 a1 a2 a3 a4 a5 : S)
    (hc : 40 * a0 ^ 3 - 24 * v4 * a0 ^ 2 + (4 * v4 ^ 2 + 2 * v3) * a0 + (v2 - v3 * v4) = 0)
    (ha3 : a3 = v4 - 4 * a0) (ha1 : a1 = v3 - 4 * v4 * a0 + 10 * a0 ^ 2)
    (ha2 : a2 = v1 - a0 ^ 4 - a0 ^ 2 * a1 - (4 * a0 ^ 3 + 2 * a0 * a1) * a3)
    (ha4 : a4 = v0 - a3 * (a0 ^ 4 + a0 ^ 2 * a1 + a2)) (x : S) :
    chainResult x (quintic11 a0 a1 a2 a3 a4 a5) =
      a5 * (x ^ 5 + v4 * x ^ 4 + v3 * x ^ 3 + v2 * x ^ 2 + v1 * x + v0) := by
  rw [quintic11_value]
  subst ha4 ha2 ha1 ha3
  linear_combination (-(a5 * x ^ 2)) * hc

/-- The scheme (12) for a sixth degree polynomial:
`z = (x + a0) x + a1`, `w = (x + a2) z + a3`, `u = ((w + z + a4) w + a5) a6`. -/
def sextic12 (a0 a1 a2 a3 a4 a5 a6 : R) : List (Step R) :=
  [.addP a0 0, .mul 1 0, .addP a1 2, .addP a2 0, .mul 4 3, .addP a3 5, .add 6 3, .addP a4 7,
    .mul 8 6, .addP a5 9, .mulP a6 10]

theorem sextic12_value (a0 a1 a2 a3 a4 a5 a6 x : R) :
    chainResult x (sextic12 a0 a1 a2 a3 a4 a5 a6) =
      ((((x + a2) * ((x + a0) * x + a1) + a3) + ((x + a0) * x + a1) + a4) *
        ((x + a2) * ((x + a0) * x + a1) + a3) + a5) * a6 := by
  simp [chainResult, chainVals, sextic12, Step.eval, List.getD_eq_getElem?_getD]
  ring

/-- Scheme (12) has four multiplications and seven additions. -/
theorem sextic12_count (a0 a1 a2 a3 a4 a5 a6 : R) :
    mulCount (sextic12 a0 a1 a2 a3 a4 a5 a6) = 4 ∧ addCount (sextic12 a0 a1 a2 a3 a4 a5 a6) = 7 := by
  exact ⟨rfl, rfl⟩

/-- Pan's scheme (16) for a sixth degree polynomial:
`z = (x + a0) x + a1`, `w = z + x + a2`, `u = (((z - x + a3) w + a4) z + a5) a6`. -/
def pan6 (a0 a1 a2 a3 a4 a5 a6 : R) : List (Step R) :=
  [.addP a0 0, .mul 1 0, .addP a1 2, .add 3 0, .addP a2 4, .sub 3 0, .addP a3 6, .mul 7 5,
    .addP a4 8, .mul 9 3, .addP a5 10, .mulP a6 11]

theorem pan6_value (a0 a1 a2 a3 a4 a5 a6 x : R) :
    chainResult x (pan6 a0 a1 a2 a3 a4 a5 a6) =
      (((((x + a0) * x + a1) - x + a3) * ((((x + a0) * x + a1) + x) + a2) + a4) *
        ((x + a0) * x + a1) + a5) * a6 := by
  simp [chainResult, chainVals, pan6, Step.eval, List.getD_eq_getElem?_getD]
  ring

/-- Pan's scheme has four multiplications and eight additions. -/
theorem pan6_count (a0 a1 a2 a3 a4 a5 a6 : R) :
    mulCount (pan6 a0 a1 a2 a3 a4 a5 a6) = 4 ∧ addCount (pan6 a0 a1 a2 a3 a4 a5 a6) = 8 := by
  exact ⟨rfl, rfl⟩

/-- A monic-leading cubic with real coefficients has a real root: the intermediate value theorem
on `[-M, M]` with `M = |p| + |q| + |r| + 1`. -/
theorem exists_root_cubic (p q r : ℝ) : ∃ a : ℝ, a ^ 3 + p * a ^ 2 + q * a + r = 0 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |p| + |q| + |r| + 1 := ⟨_, rfl⟩
  have hp1 := neg_abs_le p
  have hp2 := le_abs_self p
  have hq1 := neg_abs_le q
  have hq2 := le_abs_self q
  have hr1 := neg_abs_le r
  have hr2 := le_abs_self r
  have ha := abs_nonneg p
  have hb := abs_nonneg q
  have hc := abs_nonneg r
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hMM : M ≤ M ^ 2 := by nlinarith
  have hsq : 0 ≤ M ^ 2 := sq_nonneg M
  have key : M ^ 3 - (|p| + |q| + |r|) * M ^ 2 = M ^ 2 := by rw [hM]; ring
  let f : ℝ → ℝ := fun a => a ^ 3 + p * a ^ 2 + q * a + r
  have hcont : Continuous f := by fun_prop
  have h1 : 0 ≤ f M := by
    have e1 : 0 ≤ (p + |p|) * M ^ 2 := mul_nonneg (by linarith) hsq
    have e2 : 0 ≤ (q + |q|) * M := mul_nonneg (by linarith) hM0
    have e3 : 0 ≤ |q| * (M ^ 2 - M) := mul_nonneg hb (by linarith)
    have e4 : 0 ≤ |r| * (M ^ 2 - 1) := mul_nonneg hc (by nlinarith)
    show 0 ≤ M ^ 3 + p * M ^ 2 + q * M + r
    nlinarith
  have h2 : f (-M) ≤ 0 := by
    have e1 : 0 ≤ (|p| - p) * M ^ 2 := mul_nonneg (by linarith) hsq
    have e2 : 0 ≤ (|q| + q) * M := mul_nonneg (by linarith) hM0
    have e3 : 0 ≤ |q| * (M ^ 2 - M) := mul_nonneg hb (by linarith)
    have e4 : 0 ≤ |r| * (M ^ 2 - 1) := mul_nonneg hc (by nlinarith)
    show (-M) ^ 3 + p * (-M) ^ 2 + q * (-M) + r ≤ 0
    nlinarith
  have hmem : (0 : ℝ) ∈ Set.Icc (f (-M)) (f M) := ⟨h2, h1⟩
  obtain ⟨a, _, ha0⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn hmem
  exact ⟨a, ha0⟩

/-- The adapted coefficients of scheme (12) for a monic polynomial of degree six, with the
formulas (14); `β6` is a root of the cubic (13).  The last coefficient `a6` is the leading
coefficient of the polynomial. -/
theorem sextic12_correct {K : Type*} [Field K] [CharZero K] (u0 u1 u2 u3 u4 u5 : K)
    (β1 β2 β3 β4 β5 β6 β7 β8 a0 a1 a2 a3 a4 a5 a6 : K)
    (hb1 : β1 = (u5 - 1) / 2) (hb2 : β2 = u4 - β1 * (β1 + 1)) (hb3 : β3 = u3 - β1 * β2)
    (hb4 : β4 = β1 - β2) (hb5 : β5 = u2 - β1 * β3)
    (hc : 2 * β6 ^ 3 + (2 * β4 - β2 + 1) * β6 ^ 2 + (2 * β5 - β2 * β4 - β3) * β6 +
      (u1 - β2 * β5) = 0)
    (hb7 : β7 = β6 ^ 2 + β4 * β6 + β5) (hb8 : β8 = β3 - β6 - β7)
    (ha0 : a0 = β2 - 2 * β6) (ha2 : a2 = β1 - a0) (ha1 : a1 = β6 - a0 * a2)
    (ha3 : a3 = β7 - a1 * a2) (ha4 : a4 = β8 - β7 - a1) (ha5 : a5 = u0 - β7 * β8) (x : K) :
    chainResult x (sextic12 a0 a1 a2 a3 a4 a5 a6) =
      a6 * (x ^ 6 + u5 * x ^ 5 + u4 * x ^ 4 + u3 * x ^ 3 + u2 * x ^ 2 + u1 * x + u0) := by
  rw [sextic12_value]
  subst ha5 ha4 ha3 ha1 ha2 ha0 hb8 hb7 hb5 hb4 hb3 hb2 hb1
  linear_combination (-(x * a6)) * hc

/-- Every monic polynomial of degree six over the reals can be evaluated by scheme (12). -/
theorem sextic12_exists (u0 u1 u2 u3 u4 u5 : ℝ) :
    ∃ a0 a1 a2 a3 a4 a5 a6 : ℝ, ∀ x : ℝ, chainResult x (sextic12 a0 a1 a2 a3 a4 a5 a6) =
      x ^ 6 + u5 * x ^ 5 + u4 * x ^ 4 + u3 * x ^ 3 + u2 * x ^ 2 + u1 * x + u0 := by
  obtain ⟨β1, hb1⟩ : ∃ b : ℝ, b = (u5 - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨β2, hb2⟩ : ∃ b : ℝ, b = u4 - β1 * (β1 + 1) := ⟨_, rfl⟩
  obtain ⟨β3, hb3⟩ : ∃ b : ℝ, b = u3 - β1 * β2 := ⟨_, rfl⟩
  obtain ⟨β4, hb4⟩ : ∃ b : ℝ, b = β1 - β2 := ⟨_, rfl⟩
  obtain ⟨β5, hb5⟩ : ∃ b : ℝ, b = u2 - β1 * β3 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := exists_root_cubic ((2 * β4 - β2 + 1) / 2) ((2 * β5 - β2 * β4 - β3) / 2)
    ((u1 - β2 * β5) / 2)
  have hc : 2 * t ^ 3 + (2 * β4 - β2 + 1) * t ^ 2 + (2 * β5 - β2 * β4 - β3) * t +
      (u1 - β2 * β5) = 0 := by linear_combination 2 * ht
  obtain ⟨β7, hb7⟩ : ∃ b : ℝ, b = t ^ 2 + β4 * t + β5 := ⟨_, rfl⟩
  obtain ⟨β8, hb8⟩ : ∃ b : ℝ, b = β3 - t - β7 := ⟨_, rfl⟩
  obtain ⟨a0, ha0⟩ : ∃ b : ℝ, b = β2 - 2 * t := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ b : ℝ, b = β1 - a0 := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ b : ℝ, b = t - a0 * a2 := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ b : ℝ, b = β7 - a1 * a2 := ⟨_, rfl⟩
  obtain ⟨a4, ha4⟩ : ∃ b : ℝ, b = β8 - β7 - a1 := ⟨_, rfl⟩
  obtain ⟨a5, ha5⟩ : ∃ b : ℝ, b = u0 - β7 * β8 := ⟨_, rfl⟩
  refine ⟨a0, a1, a2, a3, a4, a5, 1, fun x => ?_⟩
  rw [sextic12_correct u0 u1 u2 u3 u4 u5 β1 β2 β3 β4 β5 t β7 β8 a0 a1 a2 a3 a4 a5 1 hb1 hb2 hb3
    hb4 hb5 hc hb7 hb8 ha0 ha2 ha1 ha3 ha4 ha5 x]
  ring

/-- Every polynomial of degree four over the reals can be evaluated by scheme (9). -/
theorem motzkin4_exists (u0 u1 u2 u3 u4 : ℝ) (h4 : u4 ≠ 0) :
    ∃ a0 a1 a2 a3 a4 : ℝ, ∀ x : ℝ, chainResult x (motzkin4 a0 a1 a2 a3 a4) =
      u4 * x ^ 4 + u3 * x ^ 3 + u2 * x ^ 2 + u1 * x + u0 := by
  obtain ⟨a0, ha0⟩ : ∃ b : ℝ, b = (u3 / u4 - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ b : ℝ, b = u2 / u4 - a0 * (a0 + 1) := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ b : ℝ, b = u1 / u4 - a0 * β := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ b : ℝ, b = β - 2 * a1 := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ b : ℝ, b = u0 / u4 - a1 * (a1 + a2) := ⟨_, rfl⟩
  exact ⟨a0, a1, a2, a3, u4, fun x => motzkin4_correct u0 u1 u2 u3 u4 h4 a0 a1 a2 a3 u4 β ha0 hβ
    ha1 ha2 ha3 rfl x⟩

/-- Every polynomial of degree five over the reals can be evaluated by scheme (11). -/
theorem quintic11_exists (u0 u1 u2 u3 u4 u5 : ℝ) (h5 : u5 ≠ 0) :
    ∃ a0 a1 a2 a3 a4 a5 : ℝ, ∀ x : ℝ, chainResult x (quintic11 a0 a1 a2 a3 a4 a5) =
      u5 * x ^ 5 + u4 * x ^ 4 + u3 * x ^ 3 + u2 * x ^ 2 + u1 * x + u0 := by
  obtain ⟨v4, hv4⟩ : ∃ b : ℝ, b = u4 / u5 := ⟨_, rfl⟩
  obtain ⟨v3, hv3⟩ : ∃ b : ℝ, b = u3 / u5 := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ b : ℝ, b = u2 / u5 := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ b : ℝ, b = u1 / u5 := ⟨_, rfl⟩
  obtain ⟨v0, hv0⟩ : ∃ b : ℝ, b = u0 / u5 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := exists_root_cubic (-(24 * v4) / 40) ((4 * v4 ^ 2 + 2 * v3) / 40)
    ((v2 - v3 * v4) / 40)
  have hc : 40 * t ^ 3 - 24 * v4 * t ^ 2 + (4 * v4 ^ 2 + 2 * v3) * t + (v2 - v3 * v4) = 0 := by
    linear_combination 40 * ht
  obtain ⟨a3, ha3⟩ : ∃ b : ℝ, b = v4 - 4 * t := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ b : ℝ, b = v3 - 4 * v4 * t + 10 * t ^ 2 := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ b : ℝ, b = v1 - t ^ 4 - t ^ 2 * a1 - (4 * t ^ 3 + 2 * t * a1) * a3 :=
    ⟨_, rfl⟩
  obtain ⟨a4, ha4⟩ : ∃ b : ℝ, b = v0 - a3 * (t ^ 4 + t ^ 2 * a1 + a2) := ⟨_, rfl⟩
  refine ⟨t, a1, a2, a3, a4, u5, fun x => ?_⟩
  rw [quintic11_correct v0 v1 v2 v3 v4 t a1 a2 a3 a4 u5 hc ha3 ha1 ha2 ha4 x]
  subst hv0 hv1 hv2 hv3 hv4
  field_simp

end Chains

section Goertzel

variable {R : Type*} [CommRing R]

/-- Horner's rule on a list with the highest coefficient first. -/
def hornerHigh (z : R) (l : List R) : R := l.foldl (fun acc c => acc * z + c) 0

theorem horner_reverse (z : R) (l : List R) : horner l.reverse z = hornerHigh z l := by
  induction l using List.reverseRecOn with
  | nil => simp [horner, hornerHigh]
  | append_singleton l c ih =>
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, horner, ih,
      hornerHigh, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
    ring

/-- One step of scheme (3): from `(a, b)` and the next coefficient `c` to
`(b + r a, c - s a)`. -/
def goertzelStep (r s : R) (st : R × R) (c : R) : R × R := (st.2 + r * st.1, c - s * st.1)

/-- Scheme (3) on the coefficients `p, q, ...`, highest first: the final pair `(a, b)`. -/
def goertzel (r s p q : R) (rest : List R) : R × R := rest.foldl (goertzelStep r s) (p, q)

theorem goertzel_aux (r s z : R) (hz : z * z = r * z - s) (rest : List R) :
    ∀ a b acc : R, z * a + b = acc →
      z * (rest.foldl (goertzelStep r s) (a, b)).1 + (rest.foldl (goertzelStep r s) (a, b)).2 =
        rest.foldl (fun acc c => acc * z + c) acc := by
  induction rest with
  | nil => intro a b acc h; simpa using h
  | cons c rest ih =>
    intro a b acc h
    simp only [List.foldl_cons]
    apply ih
    show z * (b + r * a) + (c - s * a) = acc * z + c
    linear_combination (-a) * hz + z * h

/-- Scheme (3) of the text.  For any ring and any `z` with `z * z = r * z - s`, the pair `(a, b)`
produced from the coefficients (highest first) satisfies `z a + b = u(z)`.  In the text `z` is
a complex number, `r = z + conj z` and `s = z * conj z`. -/
theorem goertzel_correct (r s z : R) (hz : z * z = r * z - s) (p q : R) (rest : List R) :
    z * (goertzel r s p q rest).1 + (goertzel r s p q rest).2 =
      (ofList (p :: q :: rest).reverse).eval z := by
  rw [eval_ofList, horner_reverse]
  have := goertzel_aux r s z hz rest p q (z * p + q) rfl
  rw [goertzel, this]
  simp [hornerHigh]
  ring_nf

end Goertzel

section Tabulate

variable {R : Type*} [CommRing R]

/-- The transformation (5): each entry is replaced by the sum of itself and the entry after it,
all from the old values. -/
def addStep : List R → List R
  | [] => []
  | [a] => [a]
  | a :: b :: l => (a + b) :: addStep (b :: l)

theorem addStep_getD (l : List R) (j : ℕ) :
    (addStep l).getD j 0 = l.getD j 0 + l.getD (j + 1) 0 := by
  induction l generalizing j with
  | nil => simp [addStep]
  | cons a t ih =>
    cases t with
    | nil => cases j <;> simp [addStep]
    | cons b l =>
      cases j with
      | zero => simp [addStep]
      | succ j => simpa [addStep] using ih j

/-- Applying (5) `k` times gives the binomial sums of (6): entry `i` becomes
`∑ j, C(k, j) β_{i+j}`. -/
theorem addStep_iterate (k : ℕ) :
    ∀ (l : List R) (i : ℕ), (addStep^[k] l).getD i 0 =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : R) * l.getD (i + j) 0 := by
  induction k with
  | zero => intro l i; simp
  | succ k ih =>
    intro l i
    rw [Function.iterate_succ_apply', addStep_getD, ih, ih]
    have h1 : ∑ j ∈ Finset.range (k + 1), (k.choose j : R) * l.getD (i + j) 0 =
        ∑ j ∈ Finset.range k, (k.choose (j + 1) : R) * l.getD (i + (j + 1)) 0 + l.getD i 0 := by
      rw [Finset.sum_range_succ']
      simp
    have h2 : ∑ j ∈ Finset.range (k + 1), (k.choose (j + 1) : R) * l.getD (i + (j + 1)) 0 =
        ∑ j ∈ Finset.range k, (k.choose (j + 1) : R) * l.getD (i + (j + 1)) 0 := by
      rw [Finset.sum_range_succ]
      simp
    have h3 : ∀ j, i + 1 + j = i + (j + 1) := fun j => by ring
    rw [Finset.sum_range_succ' _ (k + 1)]
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib,
      Nat.choose_zero_right, Nat.cast_one, add_zero, h3, h2, h1]
    ring

end Tabulate

end TAOCP.S4_6_4
