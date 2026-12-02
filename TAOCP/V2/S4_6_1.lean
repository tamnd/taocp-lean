/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 4.6.1: division of polynomials

A polynomial is stored as the list of its coefficients, lowest power first, and `ofList` turns
such a list into a polynomial of Mathlib. This file gives

* Algorithm D (division with remainder over a field) as a loop on lists, with the proof that the
  quotient `q` and remainder `r` satisfy `u = q v + r` and `deg r < deg v`, and the exact cost:
  step D2 runs `m - n + 1` times, and each run does one division and `n` multiplications, so the
  algorithm does `(m - n + 1) n` multiplications and `m - n + 1` divisions, in all
  `(m - n + 1) (n + 1)` multiplicative operations. The quotient and remainder are unique and are
  the `/` and `%` of Mathlib;
* Algorithm R (pseudo-division over a commutative ring), with the identity
  `l(v) ^ (m - n + 1) u = q v + r`, `deg r < n`, and its cost, and the fact that it agrees with
  Algorithm D when `l(v) = 1`;
* Euclid's algorithm for polynomials over a field, on lists, proved to return a polynomial that
  divides both inputs and is a combination `a u + b v` of them, hence a greatest common divisor
  (associated to the gcd of Mathlib).

Left out: the unique factorization domain material (content, Gauss's lemma, Algorithms E and C),
since Mathlib has it. Costs count multiplications and divisions of coefficients only. In Algorithm
R the quotient coefficient `u_{n+k} v_n ^ k` is not counted (a running power makes it one product
per step).
-/

namespace TAOCP.S4_6_1

open Polynomial

/-! ### Coefficient lists -/

section Lists

variable {R : Type*} [CommRing R]

/-- The polynomial with coefficient list `l`, lowest power first. -/
noncomputable def ofList : List R → R[X]
  | [] => 0
  | a :: l => C a + X * ofList l

/-- The coefficient of `X ^ j` in `ofList l` is the `j`-th entry of `l`, and `0` past the end. -/
theorem coeff_ofList (l : List R) (j : ℕ) : (ofList l).coeff j = l.getD j 0 := by
  induction l generalizing j with
  | nil => simp [ofList]
  | cons a l ih => cases j <;> simp [ofList, coeff_C, coeff_X_mul, ih]

/-- Appending a list multiplies the second part by a power of `X`. -/
theorem ofList_append (l₁ l₂ : List R) :
    ofList (l₁ ++ l₂) = ofList l₁ + X ^ l₁.length * ofList l₂ := by
  induction l₁ with
  | nil => simp [ofList]
  | cons a l ih => simp only [List.cons_append, ofList, ih, List.length_cons]; ring

/-- A coefficient list of length `n` gives a polynomial of degree below `n`. -/
theorem degree_ofList_lt (l : List R) : (ofList l).degree < l.length := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_ofList]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]

/-- Number of positions that take part in the update of step D2 or R2 (those `j` with `k ≤ j`). -/
theorem count_update (n k : ℕ) :
    ((List.range (n + k)).filter (fun j => decide (k ≤ j))).length = n := by
  induction n with
  | zero =>
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro j hj
    simp at hj
    simp [hj]
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by ring, List.range_succ, List.filter_append,
      List.length_append, ih]
    simp

/-- Entries of a list past its length are `0`. -/
theorem getD_zero_of_le (l : List R) (i : ℕ) (h : l.length ≤ i) : l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

end Lists

/-! ### Algorithm D -/

section AlgorithmD

variable {K : Type*} [Field K]

/-- The result of a division loop: quotient and remainder coefficient lists, the number of
multiplications of coefficients, and the number of divisions of coefficients. -/
structure DivOut (K : Type*) where
  /-- The quotient, lowest power first. -/
  q : List K
  /-- The remainder, lowest power first. -/
  r : List K
  /-- Multiplications of two coefficients. -/
  muls : ℕ
  /-- Divisions of two coefficients. -/
  divs : ℕ

/-- Step D2 for a given `k`: the new quotient coefficient `q_k = u_{n+k} / v_n`, the list `u` with
`q_k x^k v` subtracted and its top entry dropped (positions `j < n + k`, updated when `k ≤ j`),
and the number of multiplications done (one for each updated position). -/
def stepD (v : List K) (n k : ℕ) (u : List K) : K × List K × ℕ :=
  let qk := u.getD (n + k) 0 / v.getD n 0
  (qk,
   (List.range (n + k)).map (fun j =>
     if k ≤ j then u.getD j 0 - qk * v.getD (j - k) 0 else u.getD j 0),
   ((List.range (n + k)).filter (fun j => decide (k ≤ j))).length)

/-- Steps D1 and D2: do step D2 for `k = s - 1, ..., 0`. The quotient list is built lowest power
first, and `u` ends as the remainder. -/
def divLoop (v : List K) (n : ℕ) : ℕ → List K → DivOut K
  | 0, u => ⟨[], u, 0, 0⟩
  | k + 1, u =>
    let s := stepD v n k u
    let t := divLoop v n k s.2.1
    ⟨t.q ++ [s.1], t.r, t.muls + s.2.2, t.divs + 1⟩

/-- Algorithm D on coefficient lists. With `m + 1 = u.length` and `n + 1 = v.length` the loop runs
`m - n + 1 = u.length - n` times. The subtraction `v.length - 1` cannot truncate when `v ≠ []`,
and `u.length - n` cannot truncate when `v.length ≤ u.length`, which is the case `m ≥ n` of the
book. -/
def algD (u v : List K) : DivOut K :=
  divLoop v (v.length - 1) (u.length - (v.length - 1)) u

/-- One run of step D2 replaces `u` by `u - q_k x^k v` of smaller length. -/
theorem stepD_spec (v u : List K) (n k : ℕ) (hv : v.length = n + 1) (hl : v.getD n 0 ≠ 0)
    (hu : u.length = n + k + 1) :
    (stepD v n k u).2.1.length = n + k ∧
    ofList u = C (stepD v n k u).1 * X ^ k * ofList v + ofList (stepD v n k u).2.1 ∧
    (stepD v n k u).2.2 = n := by
  refine ⟨by simp [stepD], ?_, by simpa [stepD] using count_update n k⟩
  ext j
  rw [coeff_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_ofList, coeff_ofList,
    coeff_ofList]
  have hq : u.getD (n + k) 0 / v.getD n 0 * v.getD n 0 = u.getD (n + k) 0 :=
    div_mul_cancel₀ _ hl
  have hget : ∀ i, (stepD v n k u).2.1.getD i 0 =
      if i < n + k then (if k ≤ i then u.getD i 0 - (u.getD (n + k) 0 / v.getD n 0) *
        v.getD (i - k) 0 else u.getD i 0) else 0 := by
    intro i
    by_cases h : i < n + k
    · simp [stepD, List.getD_eq_getElem?_getD, h]
    · simp [stepD, List.getD_eq_getElem?_getD, h]
  have hs : (stepD v n k u).1 = u.getD (n + k) 0 / v.getD n 0 := rfl
  rw [hget, hs]
  by_cases h1 : j < n + k
  · by_cases h2 : k ≤ j
    · simp [h1, h2]
    · simp [h1, h2]
  · have h2 : k ≤ j := by omega
    simp only [h1, h2, ite_false, ite_true, add_zero]
    rcases Nat.eq_or_lt_of_le (not_lt.1 h1) with h3 | h3
    · subst h3
      rw [show n + k - k = n by omega, hq]
    · rw [getD_zero_of_le u j (by omega), getD_zero_of_le v (j - k) (by omega)]
      simp

/-- The loop of Algorithm D with `s` runs of step D2, started on a list of length `n + s`, returns
`s` quotient coefficients and `n` remainder coefficients with `u = q v + r`, and does `s * n`
multiplications and `s` divisions. -/
theorem divLoop_spec (v : List K) (n : ℕ) (hv : v.length = n + 1) (hl : v.getD n 0 ≠ 0) :
    ∀ (s : ℕ) (u : List K), u.length = n + s →
      (divLoop v n s u).q.length = s ∧ (divLoop v n s u).r.length = n ∧
      ofList u = ofList (divLoop v n s u).q * ofList v + ofList (divLoop v n s u).r ∧
      (divLoop v n s u).muls = s * n ∧ (divLoop v n s u).divs = s := by
  intro s
  induction s with
  | zero =>
    intro u hu
    simp [divLoop, ofList, hu]
  | succ k ih =>
    intro u hu
    obtain ⟨h1, h2, h3⟩ := stepD_spec v u n k hv hl (by omega)
    obtain ⟨a, b, c, d, e⟩ := ih (stepD v n k u).2.1 (by omega)
    simp only [divLoop]
    refine ⟨by simp [a], b, ?_, ?_, by simp [e]⟩
    · rw [ofList_append, a]
      calc ofList u = C (stepD v n k u).1 * X ^ k * ofList v + ofList (stepD v n k u).2.1 := h2
        _ = _ := by rw [c]; simp [ofList]; ring
    · rw [d, h3]; ring

/-- The degree of a coefficient list with nonzero top entry (at index `n`, the last one). -/
theorem degree_ofList_eq (v : List K) (n : ℕ) (hv : v.length = n + 1) (hl : v.getD n 0 ≠ 0) :
    (ofList v).degree = n := by
  apply degree_eq_of_le_of_coeff_ne_zero
  · rw [degree_le_iff_coeff_zero]
    intro j hj
    rw [coeff_ofList]
    have hj' : n < j := by exact_mod_cast hj
    exact getD_zero_of_le v j (by omega)
  · rwa [coeff_ofList]

/-- Algorithm D is correct and costs exactly `(m - n + 1) (n + 1)` multiplicative operations.
Here `u` has degree `m`, `v` has degree `n` with leading coefficient `v_n ≠ 0`, and `n ≤ m`, so
`m - n` does not truncate. The quotient `q` has `m - n + 1` coefficients, `u = q v + r`,
`deg r < deg v`, there are `(m - n + 1) n` multiplications and `m - n + 1` divisions. -/
theorem algD_spec (u v : List K) (m n : ℕ) (hv : v.length = n + 1) (hl : v.getD n 0 ≠ 0)
    (hu : u.length = m + 1) (hmn : n ≤ m) :
    (algD u v).q.length = m - n + 1 ∧ (algD u v).r.length = n ∧
    ofList u = ofList (algD u v).q * ofList v + ofList (algD u v).r ∧
    (ofList (algD u v).r).degree < (ofList v).degree ∧
    (algD u v).muls = (m - n + 1) * n ∧ (algD u v).divs = m - n + 1 ∧
    (algD u v).muls + (algD u v).divs = (m - n + 1) * (n + 1) := by
  have e1 : v.length - 1 = n := by omega
  have e2 : u.length - n = m - n + 1 := by omega
  have key := divLoop_spec v n hv hl (m - n + 1) u (by omega)
  have halg : algD u v = divLoop v n (m - n + 1) u := by simp only [algD, e1, e2]
  rw [halg]
  obtain ⟨a, b, c, d, e⟩ := key
  refine ⟨a, b, c, ?_, d, e, by rw [d, e]; ring⟩
  rw [degree_ofList_eq v n hv hl]
  have := degree_ofList_lt (divLoop v n (m - n + 1) u).r
  rwa [b] at this

/-- The quotient and remainder of a division are unique (there is at most one pair). -/
theorem division_unique {R : Type*} [CommRing R] [IsDomain R] (v q₁ r₁ q₂ r₂ : R[X])
    (hv : v ≠ 0) (h : q₁ * v + r₁ = q₂ * v + r₂) (h₁ : r₁.degree < v.degree)
    (h₂ : r₂.degree < v.degree) : q₁ = q₂ ∧ r₁ = r₂ := by
  have key : (q₁ - q₂) * v = r₂ - r₁ := by linear_combination h
  have hq : q₁ = q₂ := by
    by_contra hne
    have hne' : q₁ - q₂ ≠ 0 := sub_ne_zero.2 hne
    have h3 : v.degree ≤ ((q₁ - q₂) * v).degree := by
      rw [degree_mul]
      exact le_add_of_nonneg_left (zero_le_degree_iff.2 hne')
    rw [key] at h3
    have h4 : (r₂ - r₁).degree < v.degree := (degree_sub_le _ _).trans_lt (max_lt h₂ h₁)
    exact absurd h3 (not_le.2 h4)
  subst hq
  exact ⟨rfl, add_left_cancel h⟩

/-- The output of Algorithm D is the quotient and remainder of Mathlib. -/
theorem algD_eq_div_mod (u v : List K) (m n : ℕ) (hv : v.length = n + 1)
    (hl : v.getD n 0 ≠ 0) (hu : u.length = m + 1) (hmn : n ≤ m) :
    ofList (algD u v).q = ofList u / ofList v ∧ ofList (algD u v).r = ofList u % ofList v := by
  obtain ⟨-, -, hc, hd, -⟩ := algD_spec u v m n hv hl hu hmn
  have hv0 : ofList v ≠ 0 := by
    intro h0
    have := degree_ofList_eq v n hv hl
    rw [h0, degree_zero] at this
    exact absurd this (by simp)
  have h2 := EuclideanDomain.div_add_mod (ofList u) (ofList v)
  have h3 := degree_mod_lt (ofList u) hv0
  have := division_unique (ofList v) (ofList (algD u v).q) (ofList (algD u v).r)
    (ofList u / ofList v) (ofList u % ofList v) hv0
    (by linear_combination (-1 : K[X]) * hc - h2) hd h3
  exact ⟨this.1, this.2⟩

end AlgorithmD

/-! ### Algorithm R -/

section AlgorithmR

variable {R : Type*} [CommRing R]

/-- Step R2 for a given `k`: the quotient coefficient `q_k = u_{n+k} v_n ^ k`, the list
`v_n u - u_{n+k} x^k v` with its top entry dropped (the product `u_{n+k} v_{j-k}` is `0` for
`j < k`), and the number of multiplications of coefficients: `n + k` products `v_n u_j` and `n`
products `u_{n+k} v_{j-k}`. -/
def stepR (v : List R) (n k : ℕ) (u : List R) : R × List R × ℕ :=
  (u.getD (n + k) 0 * v.getD n 0 ^ k,
   (List.range (n + k)).map (fun j =>
     v.getD n 0 * u.getD j 0 - (if k ≤ j then u.getD (n + k) 0 * v.getD (j - k) 0 else 0)),
   (n + k) + ((List.range (n + k)).filter (fun j => decide (k ≤ j))).length)

/-- Steps R1 and R2: do step R2 for `k = s - 1, ..., 0`. No division is used, so `divs = 0`. -/
def divLoopR (v : List R) (n : ℕ) : ℕ → List R → DivOut R
  | 0, u => ⟨[], u, 0, 0⟩
  | k + 1, u =>
    let s := stepR v n k u
    let t := divLoopR v n k s.2.1
    ⟨t.q ++ [s.1], t.r, t.muls + s.2.2, t.divs⟩

/-- Algorithm R on coefficient lists (the loop runs `u.length - (v.length - 1) = m - n + 1`
times; see `algD` for why the subtractions do not truncate). -/
def algR (u v : List R) : DivOut R :=
  divLoopR v (v.length - 1) (u.length - (v.length - 1)) u

/-- One run of step R2 replaces `v_n u` by `u_{n+k} x^k v` plus a list of smaller length. -/
theorem stepR_spec (v u : List R) (n k : ℕ) (hv : v.length = n + 1)
    (hu : u.length = n + k + 1) :
    (stepR v n k u).2.1.length = n + k ∧
    C (v.getD n 0) * ofList u =
      C (u.getD (n + k) 0) * X ^ k * ofList v + ofList (stepR v n k u).2.1 ∧
    (stepR v n k u).2.2 = 2 * n + k := by
  refine ⟨by simp [stepR], ?_, by simp only [stepR, count_update n k]; ring⟩
  ext j
  rw [coeff_add, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_ofList,
    coeff_ofList, coeff_ofList]
  have hget : ∀ i, (stepR v n k u).2.1.getD i 0 =
      if i < n + k then v.getD n 0 * u.getD i 0 -
        (if k ≤ i then u.getD (n + k) 0 * v.getD (i - k) 0 else 0) else 0 := by
    intro i
    by_cases h : i < n + k
    · simp [stepR, List.getD_eq_getElem?_getD, h]
    · simp [stepR, List.getD_eq_getElem?_getD, h]
  rw [hget]
  by_cases h1 : j < n + k
  · by_cases h2 : k ≤ j
    · simp [h1, h2]
    · simp [h1, h2]
  · have h2 : k ≤ j := by omega
    simp only [h1, h2, ite_false, ite_true, add_zero]
    rcases Nat.eq_or_lt_of_le (not_lt.1 h1) with h3 | h3
    · subst h3
      rw [show n + k - k = n by omega]
      ring
    · rw [getD_zero_of_le u j (by omega), getD_zero_of_le v (j - k) (by omega)]
      simp

/-- The loop of Algorithm R: with `s` runs started on a list of length `n + s`,
`v_n ^ s u = q v + r` with `s` quotient coefficients and `n` remainder coefficients. The number of
multiplications is the sum of `2 n + k` over `k < s`, that is `2 * muls + s = s * (4 n + s)`. -/
theorem divLoopR_spec (v : List R) (n : ℕ) (hv : v.length = n + 1) :
    ∀ (s : ℕ) (u : List R), u.length = n + s →
      (divLoopR v n s u).q.length = s ∧ (divLoopR v n s u).r.length = n ∧
      C (v.getD n 0) ^ s * ofList u =
        ofList (divLoopR v n s u).q * ofList v + ofList (divLoopR v n s u).r ∧
      (divLoopR v n s u).muls = ∑ k ∈ Finset.range s, (2 * n + k) ∧
      (divLoopR v n s u).divs = 0 := by
  intro s
  induction s with
  | zero =>
    intro u hu
    simp [divLoopR, ofList, hu]
  | succ k ih =>
    intro u hu
    obtain ⟨h1, h2, h3⟩ := stepR_spec v u n k hv (by omega)
    obtain ⟨a, b, c, d, e⟩ := ih (stepR v n k u).2.1 (by omega)
    simp only [divLoopR]
    refine ⟨by simp [a], b, ?_, ?_, e⟩
    · rw [ofList_append, a]
      set u' := (stepR v n k u).2.1 with hu'
      set qk := (stepR v n k u).1 with hqk
      have hqk' : qk = u.getD (n + k) 0 * v.getD n 0 ^ k := rfl
      calc C (v.getD n 0) ^ (k + 1) * ofList u
          = C (v.getD n 0) ^ k * (C (v.getD n 0) * ofList u) := by ring
        _ = C (v.getD n 0) ^ k * (C (u.getD (n + k) 0) * X ^ k * ofList v + ofList u') := by
          rw [h2]
        _ = C qk * X ^ k * ofList v + C (v.getD n 0) ^ k * ofList u' := by
          rw [hqk']; simp only [map_mul, map_pow]; ring
        _ = _ := by rw [c]; simp [ofList]; ring
    · rw [Finset.sum_range_succ, d, h3]

/-- Pseudo-division (Algorithm R): `l(v) ^ (m - n + 1) u = q v + r`, with `r` of fewer than `n`
coefficients, hence `deg r < n`. Here `m - n` does not truncate because `n ≤ m`. -/
theorem algR_spec (u v : List R) (m n : ℕ) (hv : v.length = n + 1) (hu : u.length = m + 1)
    (hmn : n ≤ m) :
    (algR u v).q.length = m - n + 1 ∧ (algR u v).r.length = n ∧
    C (v.getD n 0) ^ (m - n + 1) * ofList u =
      ofList (algR u v).q * ofList v + ofList (algR u v).r ∧
    (ofList (algR u v).r).degree < n ∧
    2 * (algR u v).muls = (m - n + 1) * (4 * n + (m - n)) ∧ (algR u v).divs = 0 := by
  have e1 : v.length - 1 = n := by omega
  have e2 : u.length - n = m - n + 1 := by omega
  have key := divLoopR_spec v n hv (m - n + 1) u (by omega)
  have halg : algR u v = divLoopR v n (m - n + 1) u := by simp only [algR, e1, e2]
  rw [halg]
  obtain ⟨a, b, c, d, e⟩ := key
  refine ⟨a, b, c, ?_, ?_, e⟩
  · have := degree_ofList_lt (divLoopR v n (m - n + 1) u).r
    rwa [b] at this
  · rw [d]
    have key2 : ∀ s : ℕ, 2 * ∑ k ∈ Finset.range s, (2 * n + k) + s = s * (4 * n + s) := by
      intro s
      induction s with
      | zero => simp
      | succ s ih => rw [Finset.sum_range_succ]; nlinarith [ih]
    have := key2 (m - n + 1)
    generalize m - n = d at *
    nlinarith [this]

/-- When `v_n = 1` Algorithm R and Algorithm D compute the same quotient and remainder. -/
theorem divLoopR_eq_divLoop {K : Type*} [Field K] (v : List K) (n : ℕ) (h1 : v.getD n 0 = 1) :
    ∀ (s : ℕ) (u : List K),
      (divLoopR v n s u).q = (divLoop v n s u).q ∧ (divLoopR v n s u).r = (divLoop v n s u).r := by
  intro s
  induction s with
  | zero => intro u; simp [divLoopR, divLoop]
  | succ k ih =>
    intro u
    have e1 : (stepR v n k u).1 = (stepD v n k u).1 := by
      simp only [stepR, stepD, h1, one_pow, mul_one, div_one]
    have e2 : (stepR v n k u).2.1 = (stepD v n k u).2.1 := by
      simp only [stepR, stepD, h1, one_mul, div_one]
      apply List.map_congr_left
      intro j _
      split_ifs <;> simp
    obtain ⟨a, b⟩ := ih (stepD v n k u).2.1
    simp [divLoopR, divLoop, e1, e2, a, b]

end AlgorithmR

/-! ### Euclid's algorithm -/

section Euclid

variable {K : Type*} [Field K] [DecidableEq K]

/-- Remove the zero entries at the high end of a coefficient list. -/
def trim : List K → List K
  | [] => []
  | a :: l => if trim l = [] ∧ a = 0 then [] else a :: trim l

/-- Trimming does not change the polynomial. -/
theorem ofList_trim (l : List K) : ofList (trim l) = ofList l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [trim]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      rw [h1] at ih
      simp [ofList, ← ih, h2]
    · simp [ofList, ih]

/-- Trimming does not make a list longer. -/
theorem length_trim_le (l : List K) : (trim l).length ≤ l.length := by
  induction l with
  | nil => simp [trim]
  | cons a l ih =>
    simp only [trim]
    split_ifs
    · simp
    · simpa using ih

/-- A nonempty trimmed list has a nonzero last entry. -/
theorem trim_last (l : List K) (h : trim l ≠ []) :
    (trim l).getD ((trim l).length - 1) 0 ≠ 0 := by
  induction l with
  | nil => simp [trim] at h
  | cons a l ih =>
    simp only [trim] at h ⊢
    split_ifs at h ⊢ with h1
    · exact absurd rfl h
    · by_cases ht : trim l = []
      · have ha : a ≠ 0 := fun ha => h1 ⟨ht, ha⟩
        simp [ht, ha]
      · obtain ⟨s, hs⟩ : ∃ s, (trim l).length = s + 1 := by
          cases h' : (trim l).length with
          | zero => exact absurd (List.length_eq_zero_iff.1 h') ht
          | succ s => exact ⟨s, rfl⟩
        have := ih ht
        rw [hs] at this
        simpa [hs] using this

/-- The remainder of `u` on division by `v`, for `v` with a nonzero last entry (when `u` is
shorter than `v`, the remainder is `u`). -/
def modL (u v : List K) : List K :=
  if u.length < v.length then u else (algD u v).r

/-- `modL` is a remainder: `u = q v + r` and `r` has fewer coefficients than `v`. -/
theorem modL_spec (u v : List K) (hv : v ≠ []) (hl : v.getD (v.length - 1) 0 ≠ 0) :
    ∃ q : List K, ofList u = ofList q * ofList v + ofList (modL u v) ∧
      (modL u v).length < v.length := by
  obtain ⟨n, hn⟩ : ∃ n, v.length = n + 1 := by
    cases h' : v.length with
    | zero => exact absurd (List.length_eq_zero_iff.1 h') hv
    | succ n => exact ⟨n, rfl⟩
  have hl' : v.getD n 0 ≠ 0 := by simpa [hn] using hl
  by_cases h : u.length < v.length
  · exact ⟨[], by simp [modL, h, ofList], by simp [modL, h]⟩
  · obtain ⟨m, hm⟩ : ∃ m, u.length = m + 1 := ⟨u.length - 1, by omega⟩
    obtain ⟨a, b, c, -⟩ := algD_spec u v m n hn hl' hm (by omega)
    exact ⟨(algD u v).q, by simpa [modL, h] using c, by rw [modL, if_neg h, b]; omega⟩

/-- Euclid's algorithm for polynomials over a field, on coefficient lists, with a fuel counter
that is large enough when it exceeds the length of `v` (each round shortens the second list):
if `v` is zero the answer is `u`, otherwise repeat with `(v, u mod v)`. -/
def euclidAux : ℕ → List K → List K → List K
  | 0, u, _ => trim u
  | f + 1, u, v =>
    if trim v = [] then trim u
    else euclidAux f (trim v) (trim (modL (trim u) (trim v)))

/-- Euclid's algorithm on `u` and `v`. -/
def euclid (u v : List K) : List K := euclidAux (v.length + 1) u v

/-- The result of Euclid's algorithm divides both inputs and is a combination of them. -/
theorem euclidAux_spec : ∀ (f : ℕ) (u v : List K), v.length < f →
    ofList (euclidAux f u v) ∣ ofList u ∧ ofList (euclidAux f u v) ∣ ofList v ∧
    ∃ a b : K[X], ofList (euclidAux f u v) = a * ofList u + b * ofList v := by
  intro f
  induction f with
  | zero => intro u v h; omega
  | succ f ih =>
    intro u v hf
    simp only [euclidAux]
    split_ifs with h
    · have hv0 : ofList v = 0 := by rw [← ofList_trim, h]; rfl
      rw [ofList_trim]
      exact ⟨dvd_rfl, by rw [hv0]; exact dvd_zero _, 1, 0, by simp⟩
    · obtain ⟨q, hq, hlen⟩ := modL_spec (trim u) (trim v) h (trim_last v h)
      have hl1 := length_trim_le (modL (trim u) (trim v))
      have hl2 := length_trim_le v
      obtain ⟨d1, d2, a, b, hab⟩ := ih (trim v) (trim (modL (trim u) (trim v))) (by omega)
      simp only [ofList_trim] at d1 d2 hab hq
      refine ⟨?_, d1, b, a - b * ofList q, ?_⟩
      · rw [hq]; exact dvd_add (dvd_mul_of_dvd_right d1 _) d2
      · linear_combination hab - b * hq

/-- Euclid's algorithm returns a divisor of both inputs, a combination of them. -/
theorem euclid_spec (u v : List K) :
    ofList (euclid u v) ∣ ofList u ∧ ofList (euclid u v) ∣ ofList v ∧
    ∃ a b : K[X], ofList (euclid u v) = a * ofList u + b * ofList v :=
  euclidAux_spec _ u v (Nat.lt_succ_self _)

/-- Every common divisor of `u` and `v` divides the result of Euclid's algorithm. -/
theorem dvd_euclid (u v : List K) (d : K[X]) (hu : d ∣ ofList u) (hv : d ∣ ofList v) :
    d ∣ ofList (euclid u v) := by
  obtain ⟨-, -, a, b, h⟩ := euclid_spec u v
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)

/-- The result of Euclid's algorithm is a greatest common divisor: it is associated to the gcd of
Mathlib. -/
theorem euclid_associated_gcd (u v : List K) :
    Associated (ofList (euclid u v)) (EuclideanDomain.gcd (ofList u) (ofList v)) := by
  obtain ⟨h1, h2, -⟩ := euclid_spec u v
  exact associated_of_dvd_dvd (EuclideanDomain.dvd_gcd h1 h2)
    (dvd_euclid u v _ (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))

end Euclid

end TAOCP.S4_6_1
