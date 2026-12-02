/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_5_2

/-!
# Section 4.5.3: analysis of Euclid's algorithm

This file has the worst case analysis of Euclid's algorithm and the algebra of continuants.

* `divSteps u v` is the number of division steps of Algorithm 4.5.2A on the dividend `u` and the divisor `v`. It is `euclidSteps` of Section 4.5.2 with the arguments in the order of the book.
* Lamé's theorem (`lame`): if `u > v > 0` and the algorithm takes `n` steps, then `fib (n + 1) ≤ v` and `fib (n + 2) ≤ u`. The consecutive Fibonacci numbers reach the bound (`divSteps_fib`), so `fib (n + 2)` is the least `u` and `fib (n + 1)` the least `v` that need `n` steps (`isLeast_fib_dividend`, `isLeast_fib_divisor`), which is Theorem F.
* Corollary L (`divSteps_lt_logb`, `divSteps_le_floor_logb`): if `v < N`, the number of steps is below `log_φ ((3 - φ) N)`, so at most its integer part.
* `cont` is the continuant polynomial `K_n`, on a list of the variables, over a commutative ring. `cmProd` is the product of the matrices `[[x, 1], [1, 0]]`, and `cmProd_eq` gives its four entries as continuants (Exercise 2). From it follow the symmetry `cont_reverse` (Eq. 6), the determinant identity `cont_det` (Eq. 8, Exercise 4) and Euler's splitting `cont_append` (Exercise 32b).
* `morse n` is the finite set of Morse code words of width `n` and `morseWeight` the weight of a word. `cont_eq_sum_morse` shows that the continuant is the sum of the weights (Exercise 32a), and `card_morse` that there are `fib (n + 1)` words.

Not here: the regular continued fraction of a real number, the distribution of the partial quotients (Theorems E, K and W of the book), the Gauss–Kuzmin law and the mean number of steps.
-/

namespace TAOCP.S4_5_3

open Matrix

open TAOCP.S4_5_2

/-! ### The number of division steps -/

/-- The number of division steps of Algorithm 4.5.2A on the dividend `u` and the divisor `v`. -/
def divSteps (u v : ℕ) : ℕ := euclidSteps v u

theorem divSteps_zero_right (u : ℕ) : divSteps u 0 = 0 := euclidSteps_zero u

theorem divSteps_succ (u v : ℕ) (hv : v ≠ 0) : divSteps u v = divSteps v (u % v) + 1 :=
  euclidSteps_pos v u hv

/-- Lamé's theorem: if Euclid's algorithm takes `n` division steps on `u > v > 0`, then
`u ≥ F (n + 2)` and `v ≥ F (n + 1)`. -/
theorem lame (u v n : ℕ) (hv : 0 < v) (huv : v < u) (h : divSteps u v = n) :
    Nat.fib (n + 1) ≤ v ∧ Nat.fib (n + 2) ≤ u := by
  subst h
  exact fib_le_of_euclidSteps v u hv huv

/-- The pair `F (n + 3)`, `F (n + 2)` takes exactly `n + 1` steps. -/
theorem divSteps_fib (n : ℕ) : divSteps (Nat.fib (n + 3)) (Nat.fib (n + 2)) = n + 1 :=
  euclidSteps_fib n

/-- Theorem F, the dividend: for `n ≥ 1`, the least `u` such that some `v` with `0 < v < u` needs
exactly `n` steps is `F (n + 2)`. -/
theorem isLeast_fib_dividend (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {u : ℕ | ∃ v, 0 < v ∧ v < u ∧ divSteps u v = n} (Nat.fib (n + 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨⟨Nat.fib (m + 2), Nat.fib_pos.2 (by omega), ?_, divSteps_fib m⟩, ?_⟩
  · exact Nat.fib_lt_fib_succ (by omega)
  · rintro u ⟨v, hv, huv, h⟩
    exact (lame u v _ hv huv h).2

/-- Theorem F, the divisor: for `n ≥ 1`, the least `v` that needs exactly `n` steps with some
dividend `u > v` is `F (n + 1)`. -/
theorem isLeast_fib_divisor (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {v : ℕ | 0 < v ∧ ∃ u, v < u ∧ divSteps u v = n} (Nat.fib (n + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨⟨Nat.fib_pos.2 (by omega), Nat.fib (m + 3), ?_, divSteps_fib m⟩, ?_⟩
  · exact Nat.fib_lt_fib_succ (by omega)
  · rintro v ⟨hv, u, huv, h⟩
    exact (lame u v _ hv huv h).1

/-- For every dividend, `F (k + 1) ≤ v` when the divisor `v` is positive and the algorithm takes `k`
steps. -/
theorem fib_le_divisor (u v : ℕ) (hv : 0 < v) : Nat.fib (divSteps u v + 1) ≤ v := by
  rw [divSteps_succ u v hv.ne']
  by_cases hr : u % v = 0
  · rw [hr]
    have : divSteps v 0 = 0 := divSteps_zero_right v
    rw [this]
    show Nat.fib 2 ≤ v
    have h2 : Nat.fib 2 = 1 := rfl
    omega
  · have hrpos : 0 < u % v := Nat.pos_of_ne_zero hr
    have hlt : u % v < v := Nat.mod_lt _ hv
    have := (fib_le_of_euclidSteps (u % v) v hrpos hlt).2
    exact this

/-- Corollary L, strict form: if `v < N` and the algorithm takes at least one step, the number of
steps is below `log_φ ((3 - φ) N)`. -/
theorem divSteps_lt_logb (u v N : ℕ) (hvN : v < N) (hpos : 0 < divSteps u v) :
    (divSteps u v : ℝ) < Real.logb Real.goldenRatio ((3 - Real.goldenRatio) * N) := by
  have hv : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · subst h; rw [divSteps_zero_right] at hpos; omega
    · exact h
  set n := divSteps u v with hn
  have hF : Nat.fib (n + 1) ≤ v := fib_le_divisor u v hv
  have hFN : (Nat.fib (n + 1) : ℝ) + 1 ≤ N := by
    have : Nat.fib (n + 1) + 1 ≤ N := by omega
    exact_mod_cast this
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ2 : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  have h5 : (1 : ℝ) < √5 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hψ : |Real.goldenConj ^ (n + 1)| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (by
      rw [abs_le]; constructor
      · exact Real.neg_one_lt_goldenConj.le
      · linarith [Real.goldenConj_neg])
  have hfib := Real.coe_fib_eq (n + 1)
  have h5pos : (0 : ℝ) < √5 := by linarith
  have hpow : Real.goldenRatio ^ (n + 1) = √5 * Nat.fib (n + 1) + Real.goldenConj ^ (n + 1) := by
    rw [hfib]; field_simp; ring
  have hlt : Real.goldenRatio ^ (n + 1) < √5 * N := by
    have := (abs_le.1 hψ).2
    nlinarith
  have hkey : √5 = Real.goldenRatio * (3 - Real.goldenRatio) := by
    have h2 : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    have h3 : 2 * Real.goldenRatio - 1 = √5 := by
      unfold Real.goldenRatio; ring
    nlinarith
  have hNpos : (0 : ℝ) < N := by
    have : (0 : ℝ) < (Nat.fib (n + 1) : ℝ) + 1 := by positivity
    linarith
  have h3φ : 0 < 3 - Real.goldenRatio := by linarith
  have hlt2 : Real.goldenRatio ^ n < (3 - Real.goldenRatio) * N := by
    rw [hkey, pow_succ] at hlt
    have hφpos : 0 < Real.goldenRatio := by linarith
    nlinarith
  rw [Real.lt_logb_iff_rpow_lt hφ1 (by positivity)]
  rw [Real.rpow_natCast]
  exact hlt2

/-- Corollary L: if `0 ≤ v < N`, Algorithm 4.5.2A takes at most `⌊log_φ ((3 - φ) N)⌋` steps. -/
theorem divSteps_le_floor_logb (u v N : ℕ) (hvN : v < N) :
    divSteps u v ≤ ⌊Real.logb Real.goldenRatio ((3 - Real.goldenRatio) * N)⌋₊ := by
  rcases Nat.eq_zero_or_pos (divSteps u v) with h | h
  · rw [h]; exact Nat.zero_le _
  · exact Nat.le_floor (divSteps_lt_logb u v N hvN h).le

/-! ### Continuants -/

section Continuants

variable {R : Type*} [CommRing R]

/-- The continuant polynomial `K_n (x_1, ..., x_n)` of the list `[x_1, ..., x_n]`. -/
def cont : List R → R
  | [] => 1
  | [x] => x
  | x :: y :: zs => x * cont (y :: zs) + cont zs

theorem cont_nil : cont ([] : List R) = 1 := rfl

theorem cont_single (x : R) : cont [x] = x := rfl

theorem cont_cons_cons (x y : R) (zs : List R) :
    cont (x :: y :: zs) = x * cont (y :: zs) + cont zs := rfl

/-- The matrix `[[x, 1], [1, 0]]`. -/
def stepMat (x : R) : Matrix (Fin 2) (Fin 2) R := !![x, 1; 1, 0]

/-- The product of the matrices `[[x_j, 1], [1, 0]]`, in the order of the list. -/
def cmProd (xs : List R) : Matrix (Fin 2) (Fin 2) R := (xs.map stepMat).prod

/-- The continuant with the first variable removed is `K_{-1} = 0` for the empty list, and the
continuant of the list with its last variable removed otherwise. -/
def corner (xs : List R) : R := if xs = [] then 0 else cont xs.dropLast

theorem cmProd_cons (x : R) (xs : List R) : cmProd (x :: xs) = stepMat x * cmProd xs := by
  simp [cmProd]

theorem cmProd_append (xs ys : List R) : cmProd (xs ++ ys) = cmProd xs * cmProd ys := by
  simp [cmProd]

theorem corner_nil : corner ([] : List R) = 0 := by simp [corner]

theorem corner_of_ne_nil (xs : List R) (h : xs ≠ []) : corner xs = cont xs.dropLast := by
  simp [corner, h]

theorem cont_cons_dropLast (x y : R) (zs : List R) :
    cont (x :: (y :: zs).dropLast) = x * cont (y :: zs).dropLast + corner zs := by
  rcases zs with _ | ⟨z, ws⟩
  · simp [corner, cont]
  · simp [corner, cont_cons_cons, List.dropLast_cons_cons]

/-- Exercise 2: the product of the matrices has the continuants as entries. The lower right entry
is `K_{n-2}`, which is `0` for `n = 1`. -/
theorem cmProd_eq (x : R) (xs : List R) :
    cmProd (x :: xs) =
      !![cont (x :: xs), cont (x :: xs).dropLast; cont xs, corner xs] := by
  induction xs generalizing x with
  | nil => ext i j; fin_cases i <;> fin_cases j <;> simp [cmProd, stepMat, corner, cont]
  | cons y zs ih =>
    rw [cmProd_cons, ih y]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stepMat, Matrix.mul_apply, Fin.sum_univ_two, cont_cons_cons, cont_cons_dropLast,
        corner_of_ne_nil (y :: zs) (by simp)]

theorem stepMat_transpose (x : R) : (stepMat x)ᵀ = stepMat x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [stepMat]

theorem cmProd_reverse (xs : List R) : cmProd xs.reverse = (cmProd xs)ᵀ := by
  induction xs with
  | nil => simp [cmProd]
  | cons x xs ih =>
    have hx : cmProd [x] = stepMat x := by simp [cmProd]
    rw [List.reverse_cons, cmProd_append, ih, hx, cmProd_cons, Matrix.transpose_mul,
      stepMat_transpose]

/-- Equation (6): a continuant is unchanged when its variables are reversed. -/
theorem cont_reverse (xs : List R) : cont xs.reverse = cont xs := by
  rcases xs with _ | ⟨x, xs⟩
  · rfl
  · obtain ⟨y, ys, hy⟩ :=
      List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.2 (List.cons_ne_nil x xs))
    have h := cmProd_reverse (x :: xs)
    rw [hy, cmProd_eq, cmProd_eq] at h
    have h00 := congrFun (congrFun h 0) 0
    rw [hy]
    simpa using h00

theorem cmProd_det (xs : List R) : (cmProd xs).det = (-1) ^ xs.length := by
  induction xs with
  | nil => simp [cmProd]
  | cons x xs ih =>
    rw [cmProd_cons, Matrix.det_mul, ih, List.length_cons, pow_succ]
    have : (stepMat x).det = -1 := by simp [stepMat, Matrix.det_fin_two]
    rw [this]; ring

/-- Equation (8), in the form of the determinant of the product: for the nonempty list `x :: xs`
of length `n + 1`, `K_{n+1} K_{n-1} - K_n K_n' = (-1)^(n+1)`. -/
theorem cont_det (x : R) (xs : List R) :
    cont (x :: xs) * corner xs - cont (x :: xs).dropLast * cont xs = (-1) ^ (xs.length + 1) := by
  have h := cmProd_det (x :: xs)
  rw [cmProd_eq, Matrix.det_fin_two_of] at h
  simpa using h

/-- Equation (8) in the book's form. The list `x :: ys` is `x_1, ..., x_{n+1}` with `n = |ys| ≥ 1`. -/
theorem cont_identity (x : R) (ys : List R) (hys : ys ≠ []) :
    cont (x :: ys).dropLast * cont ys - cont (x :: ys) * cont ys.dropLast =
      (-1) ^ ys.length := by
  have h := cont_det x ys
  rw [corner_of_ne_nil ys hys] at h
  have : (-1 : R) ^ (ys.length + 1) = -(-1) ^ ys.length := by rw [pow_succ]; ring
  rw [this] at h
  linear_combination -h

/-- Euler's splitting of a continuant (Exercise 32b), for two nonempty lists. -/
theorem cont_append (xs ys : List R) (hxs : xs ≠ []) (hys : ys ≠ []) :
    cont (xs ++ ys) = cont xs * cont ys + cont xs.dropLast * cont ys.tail := by
  obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hxs
  obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil hys
  have h := cmProd_append (a :: as) (b :: bs)
  rw [List.cons_append, cmProd_eq, cmProd_eq, cmProd_eq] at h
  have h00 := congrFun (congrFun h 0) 0
  simpa [Matrix.mul_apply, Fin.sum_univ_two] using h00

end Continuants

/-! ### Morse code words -/

/-- The Morse code words of width `n`: `true` is a dot of width `1` and `false` a dash of width
`2`. -/
def morse : ℕ → Finset (List Bool)
  | 0 => {[]}
  | 1 => {[true]}
  | n + 2 => (morse (n + 1)).image (List.cons true) ∪ (morse n).image (List.cons false)

/-- The weight of a Morse code word on the list of variables: each dot takes the next variable
and each dash skips two variables. -/
def morseWeight {R : Type*} [CommRing R] : List R → List Bool → R
  | _, [] => 1
  | [], true :: _ => 0
  | x :: xs, true :: w => x * morseWeight xs w
  | xs, false :: w => morseWeight (xs.drop 2) w

theorem card_morse (n : ℕ) : (morse n).card = Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [morse]
    | 1, _ => simp [morse]
    | n + 2, ih =>
      rw [morse, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (List.cons_injective),
        Finset.card_image_of_injective _ (List.cons_injective), ih (n + 1) (by omega),
        ih n (by omega)]
      · rw [Nat.fib_add_two (n := n + 1), add_comm]
      · rw [Finset.disjoint_left]
        intro w hw hw'
        simp only [Finset.mem_image] at hw hw'
        obtain ⟨a, _, rfl⟩ := hw
        obtain ⟨b, _, hb⟩ := hw'
        simp at hb

theorem cont_eq_sum_morse_aux {R : Type*} [CommRing R] (n : ℕ) :
    ∀ xs : List R, xs.length = n → cont xs = ∑ w ∈ morse n, morseWeight xs w := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro xs hxs
    match n, xs, ih, hxs with
    | 0, [], _, _ => simp [morse, morseWeight, cont]
    | 1, [x], _, _ => simp [morse, morseWeight, cont]
    | n + 2, x :: y :: zs, ih, hxs =>
      have hl : zs.length = n := by simpa using hxs
      rw [morse, Finset.sum_union, Finset.sum_image (fun a _ b _ h => List.cons_injective h),
        Finset.sum_image (fun a _ b _ h => List.cons_injective h)]
      · simp only [morseWeight, List.drop_succ_cons, List.drop_zero, ← Finset.mul_sum]
        rw [← ih (n + 1) (by omega) (y :: zs) (by simp [hl]), ← ih n (by omega) zs hl]
        rfl
      · rw [Finset.disjoint_left]
        intro w hw hw'
        simp only [Finset.mem_image] at hw hw'
        obtain ⟨a, _, rfl⟩ := hw
        obtain ⟨b, _, hb⟩ := hw'
        simp at hb

/-- Exercise 32a: the continuant is the sum of the weights of the Morse code words of width `n`. -/
theorem cont_eq_sum_morse {R : Type*} [CommRing R] (xs : List R) :
    cont xs = ∑ w ∈ morse xs.length, morseWeight xs w :=
  cont_eq_sum_morse_aux _ xs rfl

end TAOCP.S4_5_3

