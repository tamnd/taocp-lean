/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_1_2

/-!
# Section 3.3.3: Theoretical tests

This file studies a linear congruential sequence over its full period through finite sums.

* The indicator `δ` of the integers and the sawtooth function `((x))` (`delta`, `saw`) over any
  ordered field with a floor, with Eqs. (7) to (9), the bound `|((x))| < 1/2`, the duplication
  rule `((y)) + ((y + 1/2)) = ((2y))`, Exercise 1 (`mod_eq_saw`) and Fine's bound of Exercise 3
  (`abs_sum_saw_two_pow_lt`).
* The generalized Dedekind sum `σ(h, k, c)` of Eq. (16) (`sigma`, and `sigmaReal` for a real
  shift) and the Dedekind sum `s(h, k)` (`dedekindS`): `σ(h, k, 0) = 12 s(h, k)`, the
  periodicity (31), `σ(h, k, -c) = σ(h, k, c)` and `σ(k - h, k, c) = -σ(h, k, c)`
  (Exercise 10), the value `σ(1, k, 0) = (k - 1)(k - 2)/k` and the bound of Exercise 12.
* The formula `s(h, k) = ∑ j (hj mod k) / k² - (k - 1)/4` for `h ⊥ k` and the reciprocity law
  `s(h, k) + s(k, h) = (h/k + k/h + 1/(hk))/12 - 1/4` (`dedekind_reciprocity`), proved by
  counting lattice points; the case `c = 0` of Eq. (19) follows. Small values of `σ` and the
  reciprocity law for `h, k < 13` are checked by `decide +kernel` on integer forms.
* Theorem P: for a multiplier prime to `m`, or for any full-period sequence `X_n`, the number
  `D` of descents in a period satisfies `2D + d = m + 2 (c mod d)` with `d = gcd(m, a - 1)`
  (`theoremP`, `theoremP_lcg`), and the number `U` of rises satisfies `2U + 2 (c mod d) = m + d`
  (`theoremP_lcg_up`). Theorem P is checked by `decide +kernel` for `m < 13`.
* The serial correlation coefficient (14) over a full period (`serialC`) and Eq. (17) for
  `0 < c < m` (`serialC_eq`, Exercise 5). Eq. (17) fails for `c = 0`.

Left out: the general reciprocity law of Lemma B with `c ≠ 0`, the Euclidean evaluation of
Theorem D, the bounds of Theorem K, the gap and run tests for the higher orders, and the
numerical Examples 1 to 4.
-/

open Finset

namespace TAOCP.S3_3_3

/-! ## The functions `δ` and `((x))` -/

section Sawtooth

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- The indicator `δ(x) = ⌊x⌋ + 1 - ⌈x⌉` of Eq. (6): it is `1` at an integer and `0` elsewhere. -/
def delta (x : K) : K := (⌊x⌋ : K) + 1 - (⌈x⌉ : K)

/-- The sawtooth function `((x)) = x - (⌊x⌋ + ⌈x⌉) / 2` of Eq. (7). It is `0` at an integer and
`x - ⌊x⌋ - 1/2` elsewhere. -/
def saw (x : K) : K := x - ((⌊x⌋ : K) + (⌈x⌉ : K)) / 2

omit [IsStrictOrderedRing K] in
theorem eq_floor_of_fract_eq_zero {x : K} (h : Int.fract x = 0) : x = (⌊x⌋ : K) := by
  have := Int.floor_add_fract x
  rw [h, add_zero] at this
  exact this.symm

omit [IsStrictOrderedRing K] in
theorem ceil_of_fract_eq_zero {x : K} (h : Int.fract x = 0) : ⌈x⌉ = ⌊x⌋ := by
  rw [eq_floor_of_fract_eq_zero h, Int.ceil_intCast, Int.floor_intCast]

omit [IsStrictOrderedRing K] in
/-- `δ(x) = 1` at an integer. -/
theorem delta_of_fract_eq_zero {x : K} (h : Int.fract x = 0) : delta x = 1 := by
  simp [delta, ceil_of_fract_eq_zero h]

omit [IsStrictOrderedRing K] in
/-- `δ(x) = 0` away from the integers. -/
theorem delta_of_fract_ne_zero {x : K} (h : Int.fract x ≠ 0) : delta x = 0 := by
  rw [delta, Int.ceil_eq_add_one_sub_fract h]
  simp only [Int.fract]
  ring

/-- `((x)) = 0` at an integer. -/
theorem saw_of_fract_eq_zero {x : K} (h : Int.fract x = 0) : saw x = 0 := by
  rw [saw, ceil_of_fract_eq_zero h]
  linear_combination eq_floor_of_fract_eq_zero h

omit [IsStrictOrderedRing K] in
/-- `((x)) = {x} - 1/2` away from the integers. -/
theorem saw_of_fract_ne_zero {x : K} (h : Int.fract x ≠ 0) : saw x = Int.fract x - 1 / 2 := by
  rw [saw, Int.ceil_eq_add_one_sub_fract h]
  simp only [Int.fract]
  ring

omit [IsStrictOrderedRing K] in
/-- The first form of Eq. (7). -/
theorem saw_eq_floor (x : K) : saw x = x - ⌊x⌋ - 1 / 2 + delta x / 2 := by
  simp only [saw, delta]
  ring

omit [IsStrictOrderedRing K] in
/-- The second form of Eq. (7). -/
theorem saw_eq_ceil (x : K) : saw x = x - ⌈x⌉ + 1 / 2 - delta x / 2 := by
  simp only [saw, delta]
  ring

/-- Eq. (8): the sawtooth function is odd. -/
theorem saw_neg (x : K) : saw (-x) = -saw x := by
  simp only [saw, Int.floor_neg, Int.ceil_neg]
  push_cast
  ring

/-- Eq. (9): the sawtooth function has period `1`. -/
theorem saw_add_intCast (x : K) (n : ℤ) : saw (x + n) = saw x := by
  simp only [saw, Int.floor_add_intCast, Int.ceil_add_intCast]
  push_cast
  ring

omit [IsStrictOrderedRing K] in
theorem saw_intCast (n : ℤ) : saw (n : K) = 0 := by
  simp [saw]

omit [IsStrictOrderedRing K] in
theorem saw_zero : saw (0 : K) = 0 := by
  simpa using saw_intCast (K := K) 0

/-- The value of `((n / k))` for an integer `n` and a positive integer `k`. -/
theorem saw_intCast_div (n : ℤ) {k : ℕ} (hk : 0 < k) :
    saw ((n : K) / k) = if n % k = 0 then 0 else ((n % k : ℤ) : K) / k - 1 / 2 := by
  have hf : Int.fract ((n : K) / k) = ((n % k : ℤ) : K) / k :=
    Int.fract_div_intCast_eq_div_intCast_mod
  have hkK : (k : K) ≠ 0 := by positivity
  split_ifs with h
  · apply saw_of_fract_eq_zero
    rw [hf, h]
    simp
  · rw [saw_of_fract_ne_zero, hf]
    rw [hf]
    intro h0
    rcases div_eq_zero_iff.1 h0 with h0 | h0
    · exact h (by exact_mod_cast h0)
    · exact hkK h0

/-- `((n / k))` depends only on `n mod k`. -/
theorem saw_emod_div (n : ℤ) (k : ℕ) : saw (((n % k : ℤ) : K) / k) = saw ((n : K) / k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hkK : (k : K) ≠ 0 := by positivity
  have e : (n : K) / k = ((n % k : ℤ) : K) / k + ((n / k : ℤ) : K) := by
    have := Int.emod_add_ediv_mul n k
    have h2 : (n : K) = ((n % k : ℤ) : K) + ((n / k : ℤ) : K) * k := by exact_mod_cast this.symm
    rw [h2, add_div, mul_div_cancel_right₀ _ hkK]
  rw [e, saw_add_intCast]

omit [IsStrictOrderedRing K] in
/-- Exercise 1: for `y ≠ 0`, `x mod y = x - y ⌊x/y⌋ = y ((x/y)) + y/2 - y δ(x/y)/2`. -/
theorem mod_eq_saw (x y : K) (hy : y ≠ 0) :
    x - y * ⌊x / y⌋ = y * saw (x / y) + y / 2 - y * delta (x / y) / 2 := by
  have e : y * (x / y) = x := mul_div_cancel₀ x hy
  simp only [saw, delta]
  linear_combination (-1 : K) * e

/-- The sawtooth function takes values in the open interval `(-1/2, 1/2)`. -/
theorem saw_lt (x : K) : saw x < 1 / 2 := by
  by_cases h : Int.fract x = 0
  · rw [saw_of_fract_eq_zero h]
    norm_num
  · rw [saw_of_fract_ne_zero h]
    linarith [Int.fract_lt_one x]

theorem neg_half_lt_saw (x : K) : -(1 / 2) < saw x := by
  by_cases h : Int.fract x = 0
  · rw [saw_of_fract_eq_zero h]
    norm_num
  · rw [saw_of_fract_ne_zero h]
    have := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm h)
    linarith

omit [IsStrictOrderedRing K] in
/-- `((t)) = t - 1/2` for `0 < t < 1`. -/
theorem saw_of_pos_of_lt_one {t : K} (h0 : 0 < t) (h1 : t < 1) : saw t = t - 1 / 2 := by
  have hf : Int.fract t = t := Int.fract_eq_self.2 ⟨h0.le, h1⟩
  rw [saw_of_fract_ne_zero (by rw [hf]; exact h0.ne'), hf]

/-- The case `d = 2` of the replicative law: `((y)) + ((y + 1/2)) = ((2y))`. -/
theorem saw_add_saw_add_half (y : K) : saw y + saw (y + 1 / 2) = saw (2 * y) := by
  have hy : y = Int.fract y + (⌊y⌋ : K) := (Int.fract_add_floor y).symm
  have h0 := Int.fract_nonneg y
  have h1 := Int.fract_lt_one y
  generalize Int.fract y = f at hy h0 h1
  generalize ⌊y⌋ = n at hy
  subst hy
  rw [show f + (n : K) + 1 / 2 = (f + 1 / 2) + n by ring,
    show 2 * (f + (n : K)) = 2 * f + ((2 * n : ℤ) : K) by push_cast; ring]
  simp only [saw_add_intCast]
  rcases h0.eq_or_lt with rfl | hpos
  · simp only [saw_zero, zero_add, mul_zero]
    rw [saw_of_pos_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rcases lt_trichotomy f (1 / 2) with hlt | rfl | hgt
  · rw [saw_of_pos_of_lt_one hpos h1, saw_of_pos_of_lt_one (by linarith) (by linarith),
      saw_of_pos_of_lt_one (by linarith) (by linarith)]
    ring
  · have e : (1 / 2 : K) + 1 / 2 = ((1 : ℤ) : K) := by norm_num
    have e' : (2 : K) * (1 / 2) = ((1 : ℤ) : K) := by norm_num
    rw [e, e', saw_intCast, saw_of_pos_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  · have e1 : saw (f + 1 / 2) = saw ((f - 1 / 2) + ((1 : ℤ) : K)) := by
      congr 1
      push_cast
      ring
    have e2 : saw (2 * f) = saw ((2 * f - 1) + ((1 : ℤ) : K)) := by
      congr 1
      push_cast
      ring
    rw [e1, e2, saw_add_intCast, saw_add_intCast, saw_of_pos_of_lt_one hpos h1,
      saw_of_pos_of_lt_one (by linarith) (by linarith),
      saw_of_pos_of_lt_one (by linarith) (by linarith)]
    ring

/-- The sum in Exercise 3 telescopes: `∑_{0 ≤ k < n} ((2^k x + 1/2)) = ((2^n x)) - ((x))`. -/
theorem sum_saw_two_pow (x : K) (n : ℕ) :
    ∑ k ∈ range n, saw (2 ^ k * x + 1 / 2) = saw (2 ^ n * x) - saw x := by
  have h : ∀ k, saw (2 ^ k * x + 1 / 2) = saw (2 ^ (k + 1) * x) - saw (2 ^ k * x) := by
    intro k
    have e := saw_add_saw_add_half (2 ^ k * x)
    rw [show 2 * (2 ^ k * x) = 2 ^ (k + 1) * x by ring] at e
    linear_combination e
  rw [sum_congr rfl fun k _ => h k]
  exact (sum_range_sub (fun k => saw (2 ^ k * x)) n).trans (by simp only [pow_zero, one_mul])

/-- Exercise 3 (N. J. Fine): `|∑_{0 ≤ k < n} ((2^k x + 1/2))| < 1`. -/
theorem abs_sum_saw_two_pow_lt (x : K) (n : ℕ) :
    |∑ k ∈ range n, saw (2 ^ k * x + 1 / 2)| < 1 := by
  rw [sum_saw_two_pow, abs_sub_lt_iff]
  constructor <;> linarith [saw_lt (2 ^ n * x), saw_lt x, neg_half_lt_saw (2 ^ n * x),
    neg_half_lt_saw x]

end Sawtooth

/-! ## Permutations of the residues -/

/-- If `u` is prime to `k`, then `j ↦ u j + v` permutes the residues modulo `k`, so a sum over
`0 ≤ j < k` of a function of `j mod k` does not change. -/
theorem sum_perm {M : Type*} [AddCommMonoid M] (k : ℕ) (u v : ℤ) (hu : Int.gcd u k = 1)
    (G : ℤ → M) (hG : ∀ n, G (n % k) = G n) :
    ∑ j ∈ range k, G (u * j + v) = ∑ j ∈ range k, G j := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  let φ : ℕ → ℕ := fun j => ((u * j + v) % k).toNat
  have hφ : ∀ j, (φ j : ℤ) = (u * j + v) % k := fun j =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hk'.ne')
  have hmem : ∀ j ∈ range k, φ j ∈ range k := by
    intro j _
    rw [mem_range]
    have h1 := Int.emod_lt_of_pos (u * j + v) hk'
    have h2 := hφ j
    omega
  have hinj : Set.InjOn φ (range k) := by
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    have h1 : (u * i + v) % k = (u * j + v) % k := by rw [← hφ, ← hφ, hij]
    have h2 : (k : ℤ) ∣ u * ((i : ℤ) - j) := by
      have := Int.ModEq.dvd (h1.symm : Int.ModEq k _ _)
      have e : u * ((i : ℤ) - j) = (u * i + v) - (u * j + v) := by ring
      rw [e]
      exact this
    have h3 : (k : ℤ) ∣ ((i : ℤ) - j) :=
      Int.dvd_of_dvd_mul_right_of_gcd_one h2 (by rw [Int.gcd_comm]; exact hu)
    obtain ⟨t, ht⟩ := h3
    have hi' : (i : ℤ) < k := by exact_mod_cast hi
    have hj' : (j : ℤ) < k := by exact_mod_cast hj
    have ht0 : t = 0 := by
      rcases lt_trichotomy t 0 with h | h | h
      · have : (k : ℤ) * t ≤ -k := by nlinarith
        omega
      · exact h
      · have : (k : ℤ) * t ≥ k := by nlinarith
        omega
    subst ht0
    omega
  have himg : (range k).image φ = range k := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hr
      exact hmem j hj
    · rw [card_image_of_injOn hinj]
  calc ∑ j ∈ range k, G (u * j + v) = ∑ j ∈ range k, G (φ j) := by
        refine sum_congr rfl fun j _ => ?_
        rw [hφ, hG]
    _ = ∑ r ∈ (range k).image φ, G r := (sum_image (f := fun r : ℕ => G r) hinj).symm
    _ = ∑ j ∈ range k, G j := by rw [himg]

/-- The same permutation, for natural numbers. -/
theorem sum_perm_nat {M : Type*} [AddCommMonoid M] (k h c : ℕ) (hc : Nat.Coprime h k)
    (F : ℕ → M) : ∑ x ∈ range k, F ((h * x + c) % k) = ∑ x ∈ range k, F x := by
  have := sum_perm k h c (by rw [Int.gcd_natCast_natCast]; exact hc)
    (fun n => F (n % k).toNat) (fun n => by simp)
  have e : ∀ n : ℕ, ((n : ℤ) % (k : ℤ)).toNat = n % k := fun n => by
    rw [← Int.natCast_mod, Int.toNat_natCast]
  have e2 : ∀ j : ℕ, (h : ℤ) * (j : ℤ) + (c : ℤ) = ((h * j + c : ℕ) : ℤ) := fun j => by
    push_cast; rfl
  simp only [e2, e] at this
  rw [this]
  exact sum_congr rfl fun x hx => by rw [Nat.mod_eq_of_lt (mem_range.1 hx)]

/-- The case `j ↦ -j` of `sum_perm`. -/
theorem sum_perm_neg {M : Type*} [AddCommMonoid M] (k : ℕ) (G : ℤ → M)
    (hG : ∀ n, G (n % k) = G n) : ∑ j ∈ range k, G (-(j : ℤ)) = ∑ j ∈ range k, G j := by
  have := sum_perm k (-1) 0 (by simp) G hG
  simpa only [neg_one_mul, add_zero] using this

/-- The sawtooth function sums to `0` over a complete set of residues. -/
theorem sum_saw (k : ℕ) (u v : ℤ) (hu : Int.gcd u k = 1) :
    ∑ j ∈ range k, saw (((u * j + v : ℤ) : ℚ) / k) = 0 := by
  have hG : ∀ n : ℤ, (fun n : ℤ => saw ((n : ℚ) / k)) (n % k) = (fun n : ℤ => saw ((n : ℚ) / k)) n :=
    fun n => saw_emod_div n k
  have h1 := sum_perm k u v hu (fun n : ℤ => saw ((n : ℚ) / k)) hG
  have h2 := sum_perm_neg k (fun n : ℤ => saw ((n : ℚ) / k)) hG
  have h3 : ∀ j : ℕ, saw ((((-(j : ℤ)) : ℤ) : ℚ) / k) = -saw (((j : ℤ) : ℚ) / k) := by
    intro j
    rw [← saw_neg]
    congr 1
    rw [Int.cast_neg, neg_div]
  beta_reduce at h1 h2
  rw [sum_congr rfl fun j _ => h3 j, sum_neg_distrib] at h2
  rw [h1]
  linarith

/-! ## Generalized Dedekind sums -/

/-- The generalized Dedekind sum `σ(h, k, c) = 12 ∑_{0 ≤ j < k} ((j/k)) (((hj + c)/k))` of
Eq. (16). -/
def sigma (h : ℤ) (k : ℕ) (c : ℤ) : ℚ :=
  12 * ∑ j ∈ range k, saw ((j : ℚ) / k) * saw (((h * j + c : ℤ) : ℚ) / k)

/-- The classical Dedekind sum `s(h, k) = ∑_{0 ≤ j < k} ((j/k)) ((hj/k))`; the term `j = 0` is
zero. -/
def dedekindS (h : ℤ) (k : ℕ) : ℚ :=
  ∑ j ∈ range k, saw ((j : ℚ) / k) * saw (((h * j : ℤ) : ℚ) / k)

/-- The same sum with a real shift `c`, as in Exercises 11 and 15:
`σ(h, k, c) = 12 ∑_{0 ≤ j < k} ((j/k)) (((hj + c)/k))`. -/
noncomputable def sigmaReal (h : ℤ) (k : ℕ) (c : ℝ) : ℝ :=
  12 * ∑ j ∈ range k, saw ((j : ℝ) / k) * saw ((((h * j : ℤ) : ℝ) + c) / k)

/-- Dedekind's function: `σ(h, k, 0) = 12 s(h, k)`. -/
theorem sigma_zero (h : ℤ) (k : ℕ) : sigma h k 0 = 12 * dedekindS h k := by
  simp [sigma, dedekindS]

theorem sigma_add (h : ℤ) (k : ℕ) (c t u : ℤ) :
    sigma (h + k * t) k (c + k * u) = sigma h k c := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [sigma]
  have hkK : (k : ℚ) ≠ 0 := by positivity
  unfold sigma
  congr 1
  refine sum_congr rfl fun j _ => ?_
  congr 1
  have e : ((((h + k * t) * j + (c + k * u) : ℤ)) : ℚ) / k =
      (((h * j + c : ℤ)) : ℚ) / k + ((t * j + u : ℤ) : ℚ) := by
    push_cast
    field_simp
    ring
  rw [e, saw_add_intCast]

/-- Eq. (31): `σ(h, k, c)` depends only on `h mod k` and `c mod k`. -/
theorem sigma_emod (h : ℤ) (k : ℕ) (c : ℤ) : sigma (h % k) k (c % k) = sigma h k c := by
  conv_rhs => rw [← Int.emod_add_mul_ediv h k, ← Int.emod_add_mul_ediv c k]
  rw [sigma_add]

/-- Exercise 10, first part: `σ(h, k, -c) = σ(h, k, c)`. -/
theorem sigma_neg_c (h : ℤ) (k : ℕ) (c : ℤ) : sigma h k (-c) = sigma h k c := by
  let G : ℤ → ℚ := fun n => saw ((n : ℚ) / k) * saw (((h * n + c : ℤ) : ℚ) / k)
  have hG : ∀ n, G (n % k) = G n := by
    intro n
    have hm : (h * (n % k) + c) % k = (h * n + c) % k :=
      Int.ModEq.add_right c (Int.ModEq.mul_left h (Int.mod_modEq n k))
    simp only [G]
    rw [saw_emod_div, ← saw_emod_div (h * (n % k) + c), ← saw_emod_div (h * n + c), hm]
  have := sum_perm_neg k G hG
  simp only [G, Int.cast_natCast] at this
  unfold sigma
  rw [← this]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have e1 : (((-(j : ℤ)) : ℤ) : ℚ) / k = -((j : ℚ) / k) := by push_cast; ring
  have e2 : (((h * -(j : ℤ) + c : ℤ)) : ℚ) / k = -((((h * j + -c : ℤ)) : ℚ) / k) := by
    push_cast; ring
  rw [e1, e2, saw_neg, saw_neg]
  ring

/-- Exercise 10, second part: `σ(k - h, k, c) = -σ(h, k, c)`. -/
theorem sigma_sub (h : ℤ) (k : ℕ) (c : ℤ) : sigma (k - h) k c = -sigma h k c := by
  rw [← sigma_neg_c h k c]
  have := sigma_add (-h) k c 1 0
  rw [mul_zero, add_zero] at this
  rw [show (k : ℤ) - h = -h + k * 1 by ring, this]
  unfold sigma
  rw [← mul_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have e : ((((-h) * j + c : ℤ)) : ℚ) / k = -((((h * j + -c : ℤ)) : ℚ) / k) := by
    push_cast; ring
  rw [e, saw_neg]
  ring

/-! ## The reciprocity law -/

/-- For `0 < j < k` the sawtooth `((j / k))` is `j / k - 1 / 2`. -/
theorem saw_natCast_div_of_lt {j k : ℕ} (hj : 0 < j) (hjk : j < k) :
    saw ((j : ℚ) / k) = (j : ℚ) / k - 1 / 2 := by
  have := saw_intCast_div (K := ℚ) (j : ℤ) (k := k) (by omega)
  have hm : (j : ℤ) % k = j := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hjk)
  rw [hm, ite_eq_right (by exact_mod_cast hj.ne')] at this
  simpa using this

/-- The terms of `s(h, k)` for `h` prime to `k`, with `r = hj mod k`. -/
theorem dedekind_term (h k j : ℕ) (hc : Nat.Coprime h k) (hjk : j < k) :
    saw ((j : ℚ) / k) * saw (((h * j : ℤ) : ℚ) / k) =
      ((j : ℚ) / k - 1 / 2) * (((h * j % k : ℕ) : ℚ) / k - 1 / 2) - if j = 0 then 1 / 4 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [saw_zero]
    norm_num
  rw [ite_eq_right hj.ne', sub_zero, saw_natCast_div_of_lt hj hjk]
  congr 1
  have hk : 0 < k := by omega
  have hnd : ¬ k ∣ h * j := by
    intro hd
    have := (Nat.Coprime.dvd_mul_left hc.symm).1 hd
    exact absurd (Nat.le_of_dvd hj this) (by omega)
  rw [saw_intCast_div _ hk]
  have hmod : ((h : ℤ) * j) % k ≠ 0 := by
    intro h0
    apply hnd
    exact_mod_cast Int.dvd_of_emod_eq_zero h0
  rw [ite_eq_right hmod]
  rfl

theorem sum_range_cast_id (n : ℕ) : ∑ i ∈ range n, (i : ℚ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_range_cast_sq (n : ℕ) : ∑ i ∈ range n, (i : ℚ) ^ 2 = n * (n - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- The classical Dedekind sum in terms of `∑ j (hj mod k)`. -/
theorem dedekindS_eq (h k : ℕ) (hk : 0 < k) (hc : Nat.Coprime h k) :
    dedekindS h k = ((∑ j ∈ range k, j * (h * j % k) : ℕ) : ℚ) / (k : ℚ) ^ 2 - ((k : ℚ) - 1) / 4 := by
  have hkK : (k : ℚ) ≠ 0 := by positivity
  have hr : ∑ j ∈ range k, ((h * j % k : ℕ) : ℚ) = ∑ j ∈ range k, (j : ℚ) := by
    simpa using sum_perm_nat k h 0 hc (fun n => (n : ℚ))
  unfold dedekindS
  rw [sum_congr rfl fun j hj => dedekind_term h k j hc (mem_range.1 hj)]
  have e : ∀ j : ℕ, ((j : ℚ) / k - 1 / 2) * (((h * j % k : ℕ) : ℚ) / k - 1 / 2) -
      (if j = 0 then (1 : ℚ) / 4 else 0) =
      ((j * (h * j % k) : ℕ) : ℚ) / k ^ 2 - (j : ℚ) / (2 * k) - ((h * j % k : ℕ) : ℚ) / (2 * k) +
        1 / 4 - (if j = 0 then (1 : ℚ) / 4 else 0) := by
    intro j
    push_cast
    field_simp
    ring
  simp only [e, sum_sub_distrib, sum_add_distrib, ← sum_div, hr, sum_ite_eq', mem_range, hk,
    ite_true, sum_const, card_range, nsmul_eq_mul, sum_range_cast_id]
  push_cast
  field_simp
  ring

/-- `σ(1, k, 0) = (k - 1)(k - 2)/k`. -/
theorem sigma_one_zero (k : ℕ) (hk : 0 < k) :
    sigma 1 k 0 = ((k : ℚ) - 1) * ((k : ℚ) - 2) / k := by
  have hkK : (k : ℚ) ≠ 0 := by positivity
  have h := dedekindS_eq 1 k hk (Nat.coprime_one_left k)
  rw [Nat.cast_one] at h
  have hP : ∑ j ∈ range k, j * (1 * j % k) = ∑ j ∈ range k, j ^ 2 :=
    sum_congr rfl fun j hj => by rw [one_mul, Nat.mod_eq_of_lt (mem_range.1 hj), sq]
  rw [hP] at h
  push_cast at h
  rw [sum_range_cast_sq] at h
  rw [sigma_zero, h]
  field_simp
  ring

/-- `σ(1, k, 0) = 12 ∑ ((j/k))²`. -/
theorem sigma_one_zero_eq_sum (k : ℕ) :
    sigma 1 k 0 = 12 * ∑ j ∈ range k, saw ((j : ℚ) / k) ^ 2 := by
  unfold sigma
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [sq]
  congr 3
  simp

/-- The squares `(((uj + v)/k))²` sum to the same value as the `((j/k))²` when `u ⊥ k`. -/
theorem sum_saw_sq (k : ℕ) (u v : ℤ) (hu : Int.gcd u k = 1) :
    ∑ j ∈ range k, saw (((u * j + v : ℤ) : ℚ) / k) ^ 2 = ∑ j ∈ range k, saw ((j : ℚ) / k) ^ 2 := by
  have hG : ∀ n : ℤ, (fun n : ℤ => saw ((n : ℚ) / k) ^ 2) (n % k) =
      (fun n : ℤ => saw ((n : ℚ) / k) ^ 2) n := fun n =>
    congrArg (fun t : ℚ => t ^ 2) (saw_emod_div n k)
  have := sum_perm k u v hu (fun n : ℤ => saw ((n : ℚ) / k) ^ 2) hG
  simpa only [Int.cast_natCast] using this

/-- Exercise 12: `|σ(h, k, c)| ≤ (k - 1)(k - 2)/k` when `h ⊥ k`. -/
theorem abs_sigma_le (h : ℤ) (k : ℕ) (c : ℤ) (hc : Int.gcd h k = 1) :
    |sigma h k c| ≤ ((k : ℚ) - 1) * ((k : ℚ) - 2) / k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [sigma]
  rw [← sigma_one_zero k hk, sigma_one_zero_eq_sum]
  have hCS := sum_mul_sq_le_sq_mul_sq (range k) (fun j : ℕ => saw ((j : ℚ) / k))
    (fun j : ℕ => saw (((h * j + c : ℤ) : ℚ) / k))
  beta_reduce at hCS
  rw [sum_saw_sq k h c hc, ← sq] at hCS
  have hnn : 0 ≤ ∑ j ∈ range k, saw ((j : ℚ) / k) ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  unfold sigma
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 12)]
  gcongr
  exact abs_le_of_sq_le_sq hCS hnn

/-- The set of `y < H` with `a y < n`, when `a` does not divide `n` and `n / a < H`. -/
theorem filter_mul_lt (a n H : ℕ) (ha : 0 < a) (hn : ¬ a ∣ n) (hH : n / a < H) :
    (range H).filter (fun y => a * y < n) = range (n / a + 1) := by
  ext y
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨_, h2⟩
    have : y ≤ n / a := (Nat.le_div_iff_mul_le ha).2 (by rw [mul_comm]; exact h2.le)
    omega
  · intro h
    have h1 : y ≤ n / a := by omega
    have h2 : y * a ≤ n := (Nat.le_div_iff_mul_le ha).1 h1
    refine ⟨by omega, ?_⟩
    rcases h2.lt_or_eq with h3 | h3
    · rw [mul_comm]; exact h3
    · exact absurd ⟨y, by rw [← h3, mul_comm]⟩ hn

/-- The lattice points of the rectangle `0 ≤ x < k`, `0 ≤ y < h`, weighted by `y`, split along
the diagonal `k y = h x`. -/
theorem lattice (h k : ℕ) (hh : 0 < h) (hk : 0 < k) (hc : Nat.Coprime h k) :
    2 * (k * ∑ y ∈ range h, y) =
      ∑ x ∈ range k, (h * x / k) * (h * x / k + 1) + 2 * ∑ y ∈ range h, y * (k * y / h + 1) := by
  have split : ∀ x ∈ range k, ∀ y ∈ range h,
      y = (if k * y < h * x then y else 0) + (if h * x < k * y then y else 0) := by
    intro x hx y hy
    rw [mem_range] at hx hy
    rcases lt_trichotomy (k * y) (h * x) with h1 | h1 | h1
    · rw [ite_eq_left h1, ite_eq_right (by omega)]; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have hd : h ∣ k * y := ⟨x, h1⟩
      have := (Nat.Coprime.dvd_mul_left hc).1 hd
      exact Nat.eq_zero_of_dvd_of_lt this hy
    · rw [ite_eq_right (by omega), ite_eq_left h1]; omega
  have row : ∀ x ∈ range k,
      2 * ∑ y ∈ range h, (if k * y < h * x then y else 0) = (h * x / k) * (h * x / k + 1) := by
    intro x hx
    rw [mem_range] at hx
    rw [← sum_filter]
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp
    have hnd : ¬ k ∣ h * x := by
      intro hd
      have := (Nat.Coprime.dvd_mul_left hc.symm).1 hd
      exact absurd (Nat.le_of_dvd hx0 this) (by omega)
    have hlt : h * x / k < h := by
      rw [Nat.div_lt_iff_lt_mul hk]
      exact Nat.mul_lt_mul_of_pos_left hx hh
    rw [filter_mul_lt k (h * x) h hk hnd hlt, mul_comm, sum_range_id_mul_two]
    simp [mul_comm]
  have col : ∀ y ∈ range h,
      ∑ x ∈ range k, (if h * x < k * y then y else 0) = y * (k * y / h + 1) := by
    intro y hy
    rw [mem_range] at hy
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    rcases Nat.eq_zero_or_pos y with rfl | hy0
    · simp
    have hnd : ¬ h ∣ k * y := by
      intro hd
      have := (Nat.Coprime.dvd_mul_left hc).1 hd
      exact absurd (Nat.le_of_dvd hy0 this) (by omega)
    have hlt : k * y / h < k := by
      rw [Nat.div_lt_iff_lt_mul hh]
      exact Nat.mul_lt_mul_of_pos_left hy hk
    rw [filter_mul_lt h (k * y) k hh hnd hlt, card_range]
  calc 2 * (k * ∑ y ∈ range h, y) = 2 * ∑ x ∈ range k, ∑ y ∈ range h, y := by
        rw [sum_const, card_range, smul_eq_mul]
    _ = 2 * ∑ x ∈ range k, ∑ y ∈ range h,
          ((if k * y < h * x then y else 0) + (if h * x < k * y then y else 0)) := by
        congr 1
        exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => split x hx y hy
    _ = ∑ x ∈ range k, 2 * ∑ y ∈ range h, (if k * y < h * x then y else 0) +
          2 * ∑ y ∈ range h, ∑ x ∈ range k, (if h * x < k * y then y else 0) := by
        rw [← mul_sum, ← mul_add, sum_comm (s := range h) (t := range k), ← sum_add_distrib]
        congr 1
        exact sum_congr rfl fun x _ => sum_add_distrib
    _ = _ := by
        rw [sum_congr rfl row, sum_congr rfl col]

/-- The reciprocity law for Dedekind sums, Eq. (19) with `c = 0`:
`s(h, k) + s(k, h) = (h/k + k/h + 1/(hk)) / 12 - 1/4` when `h ⊥ k`. -/
theorem dedekind_reciprocity (h k : ℕ) (hh : 0 < h) (hk : 0 < k) (hc : Nat.Coprime h k) :
    dedekindS h k + dedekindS k h = ((h : ℚ) / k + k / h + 1 / (h * k)) / 12 - 1 / 4 := by
  rw [dedekindS_eq h k hk hc, dedekindS_eq k h hh hc.symm]
  have hhK : (h : ℚ) ≠ 0 := by positivity
  have hkK : (k : ℚ) ≠ 0 := by positivity
  -- the sums with modulus `h`
  have I1 : h * ∑ y ∈ range h, y * (k * y / h) + ∑ y ∈ range h, y * (k * y % h) =
      k * ∑ y ∈ range h, y ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    calc h * (y * (k * y / h)) + y * (k * y % h) = y * (h * (k * y / h) + k * y % h) := by ring
      _ = y * (k * y) := by rw [Nat.div_add_mod]
      _ = k * y ^ 2 := by ring
  -- the sums with modulus `k`
  have I2 : k * ∑ x ∈ range k, h * x / k + ∑ x ∈ range k, h * x % k = h * ∑ x ∈ range k, x := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => Nat.div_add_mod (h * x) k
  have I3 : k ^ 2 * ∑ x ∈ range k, (h * x / k) ^ 2 + 2 * h * ∑ x ∈ range k, x * (h * x % k) =
      h ^ 2 * ∑ x ∈ range k, x ^ 2 + ∑ x ∈ range k, (h * x % k) ^ 2 := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have e := (Nat.div_add_mod (h * x) k).symm
    calc k ^ 2 * (h * x / k) ^ 2 + 2 * h * (x * (h * x % k)) =
          (k * (h * x / k)) ^ 2 + 2 * (h * x) * (h * x % k) := by ring
      _ = (k * (h * x / k)) ^ 2 + 2 * (k * (h * x / k) + h * x % k) * (h * x % k) := by
          rw [← e]
      _ = (k * (h * x / k) + h * x % k) ^ 2 + (h * x % k) ^ 2 := by ring
      _ = h ^ 2 * x ^ 2 + (h * x % k) ^ 2 := by rw [← e]; ring
  have L := lattice h k hh hk hc
  have P1 : ∑ x ∈ range k, h * x % k = ∑ x ∈ range k, x := by
    simpa using sum_perm_nat k h 0 hc (fun n => n)
  have P2 : ∑ x ∈ range k, (h * x % k) ^ 2 = ∑ x ∈ range k, x ^ 2 := by
    simpa using sum_perm_nat k h 0 hc (fun n => n ^ 2)
  rw [P1] at I2
  rw [P2] at I3
  -- move everything to `ℚ`
  have L' : ∑ x ∈ range k, (h * x / k) * (h * x / k + 1) =
      ∑ x ∈ range k, (h * x / k) ^ 2 + ∑ x ∈ range k, h * x / k := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have L'' : ∑ y ∈ range h, y * (k * y / h + 1) =
      ∑ y ∈ range h, y * (k * y / h) + ∑ y ∈ range h, y := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [L', L''] at L
  have Sk : ((∑ x ∈ range k, x : ℕ) : ℚ) = k * (k - 1) / 2 := by
    push_cast; exact sum_range_cast_id k
  have Sh : ((∑ x ∈ range h, x : ℕ) : ℚ) = h * (h - 1) / 2 := by
    push_cast; exact sum_range_cast_id h
  have Qk : ((∑ x ∈ range k, x ^ 2 : ℕ) : ℚ) = k * (k - 1) * (2 * k - 1) / 6 := by
    push_cast; exact sum_range_cast_sq k
  have Qh : ((∑ x ∈ range h, x ^ 2 : ℕ) : ℚ) = h * (h - 1) * (2 * h - 1) / 6 := by
    push_cast; exact sum_range_cast_sq h
  clear L' L'' P1 P2
  generalize ∑ x ∈ range k, x * (h * x % k) = a1 at *
  generalize ∑ y ∈ range h, y * (k * y % h) = a2 at *
  generalize ∑ y ∈ range h, y * (k * y / h) = T at *
  generalize ∑ x ∈ range k, (h * x / k) ^ 2 = U at *
  generalize ∑ x ∈ range k, h * x / k = N at *
  generalize ∑ x ∈ range k, x ^ 2 = qk at *
  generalize ∑ x ∈ range h, x ^ 2 = qh at *
  generalize ∑ x ∈ range k, x = sk at *
  generalize ∑ x ∈ range h, x = sh at *
  have e1 : (h : ℚ) * T + a2 = k * qh := by exact_mod_cast I1
  have e2 : (k : ℚ) * N + sk = h * sk := by exact_mod_cast I2
  have e3 : (k : ℚ) ^ 2 * U + 2 * h * a1 = h ^ 2 * qk + qk := by exact_mod_cast I3
  have e4 : 2 * ((k : ℚ) * sh) = U + N + 2 * (T + sh) := by exact_mod_cast L
  have ha1 : (a1 : ℚ) = ((h : ℚ) ^ 2 * qk + qk - k ^ 2 * U) / (2 * h) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hhK)]
    linear_combination e3
  have ha2 : (a2 : ℚ) = k * qh - h * T := by linear_combination e1
  have hT : (T : ℚ) = k * sh - sh - (U + N) / 2 := by linear_combination (-1 / 2 : ℚ) * e4
  have hN : (N : ℚ) = (h - 1) * sk / k := by
    rw [eq_div_iff hkK]
    linear_combination e2
  rw [ha1, ha2, hT, hN, Sk, Sh, Qk, Qh]
  field_simp
  ring

/-- Lemma B for `c = 0`: `σ(h, k, 0) + σ(k, h, 0) = h/k + k/h + 1/(hk) - 3`. -/
theorem sigma_reciprocity_zero (h k : ℕ) (hh : 0 < h) (hk : 0 < k) (hc : Nat.Coprime h k) :
    sigma h k 0 + sigma k h 0 = (h : ℚ) / k + k / h + 1 / (h * k) - 3 := by
  rw [sigma_zero, sigma_zero, ← mul_add, dedekind_reciprocity h k hh hk hc]
  ring

/-! ## Small cases checked by computation -/

/-- The integer `2k ((n / k))`: it is `0` when `k ∣ n` and `2 (n mod k) - k` otherwise. -/
def sawNum (n : ℤ) (k : ℕ) : ℤ := if n % k = 0 then 0 else 2 * (n % k) - k

theorem saw_eq_sawNum (n : ℤ) {k : ℕ} (hk : 0 < k) :
    saw ((n : ℚ) / k) = (sawNum n k : ℚ) / (2 * k) := by
  have hkK : (k : ℚ) ≠ 0 := by positivity
  rw [saw_intCast_div n hk, sawNum]
  split_ifs
  · simp
  · push_cast
    field_simp

/-- `σ(h, k, c)` as an integer sum divided by `k²`, the form used for the checks below. -/
theorem sigma_eq_sawNum (h : ℤ) {k : ℕ} (hk : 0 < k) (c : ℤ) :
    sigma h k c =
      3 * ((∑ j ∈ range k, sawNum j k * sawNum (h * j + c) k : ℤ) : ℚ) / (k : ℚ) ^ 2 := by
  have hkK : (k : ℚ) ≠ 0 := by positivity
  unfold sigma
  simp only [Int.cast_sum, Int.cast_mul]
  rw [mul_div_assoc, sum_div, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h1 : saw ((j : ℚ) / k) = (sawNum j k : ℚ) / (2 * k) := by
    simpa using saw_eq_sawNum (j : ℤ) hk
  rw [h1, saw_eq_sawNum _ hk]
  field_simp
  ring

/-- Small values: `σ(1, 3, 0) = 2/3`, `σ(2, 5, 1) = 3/5` and `σ(3, 7, 2) = 9/7`. -/
theorem sigma_examples : sigma 1 3 0 = 2 / 3 ∧ sigma 2 5 1 = 3 / 5 ∧ sigma 3 7 2 = 9 / 7 := by
  rw [sigma_eq_sawNum _ (by norm_num), sigma_eq_sawNum _ (by norm_num),
    sigma_eq_sawNum _ (by norm_num)]
  have e1 : (∑ j ∈ range 3, sawNum j 3 * sawNum (1 * j + 0) 3 : ℤ) = 2 := by decide +kernel
  have e2 : (∑ j ∈ range 5, sawNum j 5 * sawNum (2 * j + 1) 5 : ℤ) = 5 := by decide +kernel
  have e3 : (∑ j ∈ range 7, sawNum j 7 * sawNum (3 * j + 2) 7 : ℤ) = 21 := by decide +kernel
  rw [e1, e2, e3]
  norm_num

/-- The numerator `∑_{0 ≤ j < k} j (hj mod k)` of the classical Dedekind sum. -/
def dedekindNum (h k : ℕ) : ℕ := ∑ j ∈ range k, j * (h * j % k)

/-- The reciprocity law, multiplied by `12 h² k²` and written over `ℕ`, checked for all
`h, k < 13` straight from the numerators `dedekindNum`. -/
theorem dedekind_reciprocity_check :
    ∀ h < 13, ∀ k < 13, 0 < h → 0 < k → Nat.Coprime h k →
      12 * h ^ 2 * dedekindNum h k + 12 * k ^ 2 * dedekindNum k h + 9 * h ^ 2 * k ^ 2 =
        h * k * (h ^ 2 + k ^ 2 + 1) + 3 * h ^ 2 * k ^ 2 * (h + k) := by
  decide +kernel

/-! ## The serial test: Theorem P -/

/-- For `x < m`, the quotient `(n + x) / m` exceeds `n / m` by one exactly when the remainder
`(n + x) mod m` is less than `x`. -/
theorem add_div_eq (n x m : ℕ) (hx : x < m) :
    (n + x) / m = n / m + if (n + x) % m < x then 1 else 0 := by
  have hm : 0 < m := by omega
  have h2 := Nat.mod_lt n hm
  rw [Nat.add_div hm, Nat.div_eq_of_lt hx, add_zero, Nat.mod_eq_of_lt hx]
  have hmod : (n + x) % m = (n % m + x) % m := by rw [Nat.add_mod, Nat.mod_eq_of_lt hx]
  by_cases h : m ≤ n % m + x
  · have h3 : (n % m + x) % m = n % m + x - m := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_left h, ite_eq_left (by rw [hmod, h3]; omega)]
  · have h3 : (n % m + x) % m = n % m + x := Nat.mod_eq_of_lt (by omega)
    rw [ite_eq_right h, ite_eq_right (by rw [hmod, h3]; omega)]

/-- `m` times the number of `x < m` with `s(x) < x`, where `s(x) = ((b + 1) x + c) mod m`, is
`∑_{x<m} (b x + c) mod m`, provided `s` permutes `0, 1, ..., m - 1` (given as an equality of
sums). -/
theorem count_down_mul (m b c : ℕ)
    (hperm : ∑ x ∈ range m, ((b + 1) * x + c) % m = ∑ x ∈ range m, x) :
    m * ((range m).filter (fun x => ((b + 1) * x + c) % m < x)).card =
      ∑ x ∈ range m, (b * x + c) % m := by
  have key : ∀ x ∈ range m, ((b + 1) * x + c) / m =
      (b * x + c) / m + if ((b + 1) * x + c) % m < x then 1 else 0 := by
    intro x hx
    have e : (b + 1) * x + c = (b * x + c) + x := by ring
    rw [e]
    exact add_div_eq _ _ _ (mem_range.1 hx)
  have hA : ∑ x ∈ range m, ((b + 1) * x + c) / m =
      ∑ x ∈ range m, (b * x + c) / m + ((range m).filter (fun x => ((b + 1) * x + c) % m < x)).card := by
    rw [sum_congr rfl key, sum_add_distrib, card_filter]
  have hdm : ∀ f : ℕ → ℕ, m * ∑ x ∈ range m, f x / m + ∑ x ∈ range m, f x % m =
      ∑ x ∈ range m, f x := by
    intro f
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => Nat.div_add_mod _ _
  have ha := hdm (fun x => (b + 1) * x + c)
  have hb := hdm (fun x => b * x + c)
  have hab : ∑ x ∈ range m, ((b + 1) * x + c) = ∑ x ∈ range m, (b * x + c) + ∑ x ∈ range m, x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  beta_reduce at ha hb
  rw [hperm, hA, mul_add] at ha
  omega

theorem mul_add_mod_mul (d N ρ m0 : ℕ) (hρ : ρ < d) (hm0 : 0 < m0) :
    (d * N + ρ) % (d * m0) = d * (N % m0) + ρ := by
  have h1 := Nat.div_add_mod N m0
  have h2 := Nat.mod_lt N hm0
  have e : d * N + ρ = (d * (N % m0) + ρ) + (d * m0) * (N / m0) := by
    conv_lhs => rw [← h1]
    ring
  have hlt : d * (N % m0) + ρ < d * m0 := by
    calc d * (N % m0) + ρ < d * (N % m0) + d := by omega
      _ = d * (N % m0 + 1) := by ring
      _ ≤ d * m0 := Nat.mul_le_mul_left _ h2
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- A sum of a function of `x mod p` over `d` full periods. -/
theorem sum_range_mul_mod {M : Type*} [AddCommMonoid M] (p d : ℕ) (F : ℕ → M) :
    ∑ x ∈ range (p * d), F (x % p) = d • ∑ x ∈ range p, F x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [mul_add, mul_one, sum_range_add, ih, succ_nsmul]
    congr 1
    refine sum_congr rfl fun x hx => ?_
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.1 hx)]

theorem two_mul_sum_range_add (n : ℕ) : 2 * ∑ x ∈ range n, x + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    ring_nf
    ring_nf at ih
    omega

/-- If `d = gcd(m, b)`, then `2 ∑_{x<m} (b x + c) mod m = m (m - d) + 2 m (c mod d)`, written
without subtraction. -/
theorem two_mul_sum_mod (m b c : ℕ) (hm : 0 < m) :
    2 * ∑ x ∈ range m, (b * x + c) % m + m * Nat.gcd m b = m * m + 2 * m * (c % Nat.gcd m b) := by
  have hd : 0 < Nat.gcd m b := Nat.gcd_pos_of_pos_left _ hm
  have hcop : Nat.Coprime (b / Nat.gcd m b) (m / Nat.gcd m b) :=
    (Nat.coprime_div_gcd_div_gcd hd).symm
  have em : m = Nat.gcd m b * (m / Nat.gcd m b) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m b)).symm
  have eb : b = Nat.gcd m b * (b / Nat.gcd m b) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right m b)).symm
  have ec : c = Nat.gcd m b * (c / Nat.gcd m b) + c % Nat.gcd m b := (Nat.div_add_mod c _).symm
  have hρ : c % Nat.gcd m b < Nat.gcd m b := Nat.mod_lt _ hd
  generalize Nat.gcd m b = d at *
  generalize m / d = m0 at *
  generalize b / d = b0 at *
  generalize c / d = c0 at *
  generalize c % d = ρ at *
  subst em eb ec
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hterm : ∀ x, (d * b0 * x + (d * c0 + ρ)) % (d * m0) = d * ((b0 * x + c0) % m0) + ρ := by
    intro x
    rw [show d * b0 * x + (d * c0 + ρ) = d * (b0 * x + c0) + ρ by ring]
    exact mul_add_mod_mul d _ ρ m0 hρ hm0
  have hper : ∑ x ∈ range (d * m0), (b0 * x + c0) % m0 = d * ∑ x ∈ range m0, x := by
    have h1 : ∀ x, (b0 * x + c0) % m0 = (b0 * (x % m0) + c0) % m0 := fun x =>
      (Nat.ModEq.add_right c0 (Nat.ModEq.mul_left b0 (Nat.mod_modEq x m0))).symm
    rw [sum_congr rfl fun x _ => h1 x, mul_comm d m0,
      sum_range_mul_mod m0 d (fun y => (b0 * y + c0) % m0), smul_eq_mul,
      sum_perm_nat m0 b0 c0 hcop (fun n => n)]
  have hS := two_mul_sum_range_add m0
  rw [sum_congr rfl fun x _ => hterm x, sum_add_distrib, ← mul_sum, hper, sum_const, card_range,
    smul_eq_mul]
  calc 2 * (d * (d * ∑ x ∈ range m0, x) + d * m0 * ρ) + d * m0 * d =
        d * d * (2 * ∑ x ∈ range m0, x + m0) + 2 * (d * m0) * ρ := by ring
    _ = d * m0 * (d * m0) + 2 * (d * m0) * ρ := by rw [hS]; ring

/-- **Theorem P**, counting form. Let `s(x) = (a x + c) mod m` permute `0, 1, ..., m - 1` (given
as an equality of sums), and let `d = gcd(m, a - 1)`. The number `D` of `x < m` with `s(x) < x`
satisfies `2 D = m + 2 (c mod d) - d`, so the chance of a descent is `1/2 + (2 (c mod d) - d)/(2m)`.
Here `a - 1` does not truncate since `0 < a`. -/
theorem theoremP_perm (m a c : ℕ) (hm : 0 < m) (ha : 0 < a)
    (hperm : ∑ x ∈ range m, (a * x + c) % m = ∑ x ∈ range m, x) :
    2 * ((range m).filter (fun x => (a * x + c) % m < x)).card + Nat.gcd m (a - 1) =
      m + 2 * (c % Nat.gcd m (a - 1)) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 := count_down_mul m b c hperm
  have h2 := two_mul_sum_mod m b c hm
  apply Nat.eq_of_mul_eq_mul_left hm
  calc m * (2 * ((range m).filter (fun x => ((b + 1) * x + c) % m < x)).card + Nat.gcd m b) =
        2 * (m * ((range m).filter (fun x => ((b + 1) * x + c) % m < x)).card) +
          m * Nat.gcd m b := by ring
    _ = m * (m + 2 * (c % Nat.gcd m b)) := by rw [h1, h2]; ring

/-- **Theorem P** for a multiplier prime to `m`. Here `a - 1` does not truncate since `0 < a`. -/
theorem theoremP (m a c : ℕ) (hm : 0 < m) (ha : 0 < a) (hc : Nat.Coprime a m) :
    2 * ((range m).filter (fun x => (a * x + c) % m < x)).card + Nat.gcd m (a - 1) =
      m + 2 * (c % Nat.gcd m (a - 1)) :=
  theoremP_perm m a c hm ha (sum_perm_nat m a c hc (fun n => n))

/-- Theorem P checked by computation for every `m < 13`, every multiplier `0 < a < m` prime to
`m` and every `c < m`. Here `a - 1` does not truncate since `0 < a`. -/
theorem theoremP_check :
    ∀ m < 13, ∀ a < m, ∀ c < m, 0 < a → Nat.Coprime a m →
      2 * ((range m).filter (fun x => (a * x + c) % m < x)).card + Nat.gcd m (a - 1) =
        m + 2 * (c % Nat.gcd m (a - 1)) := by
  decide +kernel

open TAOCP.S3_2_1_2 (lcg lcgPeriod lcg_lt)

/-- In a linear congruential sequence of period `m`, two terms less than `m` steps apart differ. -/
theorem lcg_ne_of_lt {m a c x₀ : ℕ} (hper : lcgPeriod m a c x₀ = m) {i j : ℕ} (hij : i < j)
    (hji : j < i + m) : lcg m a c x₀ i ≠ lcg m a c x₀ j := by
  intro heq
  have hshift : ∀ n, i ≤ n → lcg m a c x₀ (n + (j - i)) = lcg m a c x₀ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [show i + (j - i) = j by omega]; exact heq.symm
    | succ n _ ih =>
      rw [show n + 1 + (j - i) = (n + (j - i)) + 1 by omega]
      simp only [lcg, ih]
  have : lcgPeriod m a c x₀ ≤ j - i := Nat.sInf_le ⟨by omega, i, hshift⟩
  omega

theorem lcg_injOn {m a c x₀ : ℕ} (hper : lcgPeriod m a c x₀ = m) (s : ℕ) :
    Set.InjOn (fun n => lcg m a c x₀ (n + s)) (range m) := by
  intro i hi j hj hij
  simp only [coe_range, Set.mem_Iio] at hi hj hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact lcg_ne_of_lt hper (by omega : i + s < j + s) (by omega) hij
  · exact lcg_ne_of_lt hper (by omega : j + s < i + s) (by omega) hij.symm

/-- In a linear congruential sequence of period `m` with `0 ≤ X₀ < m`, any `m` consecutive terms
are `0, 1, ..., m - 1` in some order. -/
theorem lcg_image {m a c x₀ : ℕ} (hm : 0 < m) (hx : x₀ < m) (hper : lcgPeriod m a c x₀ = m)
    (s : ℕ) : (range m).image (fun n => lcg m a c x₀ (n + s)) = range m := by
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨n, _, rfl⟩ := mem_image.1 hy
    exact mem_range.2 (lcg_lt m a c x₀ hm hx _)
  · rw [card_image_of_injOn (lcg_injOn hper s)]

/-- **Theorem P** for a linear congruential sequence of full period `m` with `0 ≤ X₀ < m`: if
`D` is the number of `0 ≤ n < m` with `X_{n+1} < X_n`, then `2 D = m + 2 (c mod d) - d` with
`d = gcd(m, a - 1)`. Here `a - 1` does not truncate since `0 < a`. -/
theorem theoremP_lcg (m a c x₀ : ℕ) (hm : 0 < m) (ha : 0 < a) (hx : x₀ < m)
    (hper : lcgPeriod m a c x₀ = m) :
    2 * ((range m).filter (fun n => lcg m a c x₀ (n + 1) < lcg m a c x₀ n)).card +
        Nat.gcd m (a - 1) = m + 2 * (c % Nat.gcd m (a - 1)) := by
  have hX0 : (range m).image (fun n => lcg m a c x₀ n) = range m := by
    have := lcg_image hm hx hper 0
    simp only [add_zero] at this
    exact this
  have hX1 := lcg_image hm hx hper 1
  have inj0 : Set.InjOn (fun n => lcg m a c x₀ n) (range m) := by
    have := lcg_injOn hper 0
    simp only [add_zero] at this
    exact this
  have hperm : ∑ x ∈ range m, (a * x + c) % m = ∑ x ∈ range m, x := by
    conv_lhs => rw [← hX0]
    conv_rhs => rw [← hX1]
    rw [sum_image inj0, sum_image (lcg_injOn hper 1)]
    rfl
  have hcount : ((range m).filter (fun n => lcg m a c x₀ (n + 1) < lcg m a c x₀ n)).card =
      ((range m).filter (fun x => (a * x + c) % m < x)).card := by
    conv_rhs => rw [← hX0]
    rw [filter_image, card_image_of_injOn (inj0.mono (coe_subset.2 (filter_subset _ _)))]
    rfl
  rw [hcount]
  exact theoremP_perm m a c hm ha hperm

/-- The run-up count of Theorem P: for a full-period sequence with `m ≥ 2`, the number `U` of
`0 ≤ n < m` with `X_n < X_{n+1}` satisfies `2 U + 2 (c mod d) = m + d`, where
`d = gcd(m, a - 1)`. Here `a - 1` does not truncate since `0 < a`. -/
theorem theoremP_lcg_up (m a c x₀ : ℕ) (hm : 2 ≤ m) (ha : 0 < a) (hx : x₀ < m)
    (hper : lcgPeriod m a c x₀ = m) :
    2 * ((range m).filter (fun n => lcg m a c x₀ n < lcg m a c x₀ (n + 1))).card +
        2 * (c % Nat.gcd m (a - 1)) = m + Nat.gcd m (a - 1) := by
  have hD := theoremP_lcg m a c x₀ (by omega) ha hx hper
  have hsplit := card_filter_add_card_filter_not (s := range m)
    (fun n => lcg m a c x₀ (n + 1) < lcg m a c x₀ n)
  have hnot : (range m).filter (fun n => ¬ lcg m a c x₀ (n + 1) < lcg m a c x₀ n) =
      (range m).filter (fun n => lcg m a c x₀ n < lcg m a c x₀ (n + 1)) := by
    apply filter_congr
    intro n _
    have := lcg_ne_of_lt hper (by omega : n < n + 1) (by omega)
    constructor <;> intro h <;> omega
  rw [hnot, card_range] at hsplit
  omega

/-! ## The serial correlation coefficient -/

/-- The serial correlation coefficient (14) of `s(x) = (a x + c) mod m` taken over all
`0 ≤ x < m`, that is over one full period:
`C = (m ∑ x s(x) - (∑ x)²) / (m ∑ x² - (∑ x)²)`. -/
def serialC (m a c : ℕ) : ℚ :=
  ((m : ℚ) * ∑ x ∈ range m, (x : ℚ) * ((a * x + c) % m : ℕ) - (∑ x ∈ range m, (x : ℚ)) ^ 2) /
    ((m : ℚ) * ∑ x ∈ range m, (x : ℚ) ^ 2 - (∑ x ∈ range m, (x : ℚ)) ^ 2)

/-- `((n / k))` for natural numbers, with the correction at multiples of `k`. -/
theorem saw_natCast_div (n k : ℕ) (hk : 0 < k) :
    saw ((n : ℚ) / k) = ((n % k : ℕ) : ℚ) / k - 1 / 2 + if n % k = 0 then 1 / 2 else 0 := by
  have := saw_intCast_div (K := ℚ) (n : ℤ) hk
  rw [← Int.natCast_mod] at this
  simp only [Int.cast_natCast, Nat.cast_eq_zero] at this
  rw [this]
  split_ifs with h1
  · simp [h1]
  · ring

/-- The sum behind Eq. (17) (Exercise 5): if `a ⊥ m`, `0 < c < m` and `x'` is the `x < m` with
`s(x) = 0`, then `∑ x s(x) / m² = σ(a, m, c)/12 + m/4 - (c + x')/(2m)`. -/
theorem sum_mul_s (m a c x' : ℕ) (hm : 0 < m) (hc : Nat.Coprime a m) (hc0 : 0 < c) (hcm : c < m)
    (hx' : x' < m) (hs : (a * x' + c) % m = 0) :
    ∑ x ∈ range m, (x : ℚ) * ((a * x + c) % m : ℕ) =
      (m : ℚ) ^ 2 * (sigma a m c / 12 + m / 4 - (c + x') / (2 * m)) := by
  have hmK : (m : ℚ) ≠ 0 := by positivity
  have hx0 : x' ≠ 0 := by
    rintro rfl
    simp only [mul_zero, zero_add, Nat.mod_eq_of_lt hcm] at hs
    omega
  have huniq : ∀ x, x < m → (a * x + c) % m = 0 → x = x' := by
    intro x hx h0
    have h1 : a * x + c ≡ a * x' + c [MOD m] := by unfold Nat.ModEq; rw [h0, hs]
    exact (Nat.ModEq.cancel_left_of_coprime hc.symm (Nat.ModEq.add_right_cancel' c h1)).eq_of_lt_of_lt
      hx hx'
  have hS : ∑ x ∈ range m, (((a * x + c) % m : ℕ) : ℚ) = ∑ x ∈ range m, (x : ℚ) :=
    sum_perm_nat m a c hc (fun n => (n : ℚ))
  have hterm : ∀ x ∈ range m, saw ((x : ℚ) / m) * saw ((((a : ℤ) * x + c : ℤ) : ℚ) / m) =
      ((x : ℚ) / m - 1 / 2) * ((((a * x + c) % m : ℕ) : ℚ) / m - 1 / 2) +
        (if x = 0 then ((c : ℚ) / m - 1 / 2) / 2 else 0) +
        (if x = x' then ((x' : ℚ) / m - 1 / 2) / 2 else 0) := by
    intro x hx
    have hx := mem_range.1 hx
    have e : ((((a : ℤ) * x + c : ℤ)) : ℚ) = ((a * x + c : ℕ) : ℚ) := by norm_cast
    rw [e, saw_natCast_div _ _ hm, saw_natCast_div _ _ hm, Nat.mod_eq_of_lt hx]
    by_cases h0 : x = 0
    · subst h0
      have hne : (0 : ℕ) ≠ x' := Ne.symm hx0
      have hc' : c ≠ 0 := by omega
      simp only [mul_zero, zero_add, Nat.mod_eq_of_lt hcm, hne, hc', ↓reduceIte]
      push_cast
      ring
    · by_cases h1 : x = x'
      · subst h1
        simp only [hs, h0, ↓reduceIte]
        push_cast
        ring
      · have h2 : (a * x + c) % m ≠ 0 := fun h => h1 (huniq x hx h)
        simp only [h0, h1, h2, ↓reduceIte]
        ring
  have hexp : ∀ x ∈ range m, ((x : ℚ) / m - 1 / 2) * ((((a * x + c) % m : ℕ) : ℚ) / m - 1 / 2) =
      (x : ℚ) * ((a * x + c) % m : ℕ) / m ^ 2 -
        ((x : ℚ) + ((a * x + c) % m : ℕ)) / (2 * m) + 1 / 4 := by
    intro x _
    ring
  unfold sigma
  rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq',
    sum_congr rfl hexp, sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_div, sum_add_distrib,
    hS, sum_const, card_range, nsmul_eq_mul, sum_range_cast_id]
  simp only [mem_range, hm, hx', ↓reduceIte]
  field_simp
  ring

/-- Eq. (17): for `a ⊥ m`, `0 < c < m` and `x'` the `x < m` with `s(x) = 0`, the serial
correlation over the full period is
`C = (m σ(a, m, c) - 3 + 6 (m - x' - c)) / (m² - 1)`. -/
theorem serialC_eq (m a c x' : ℕ) (hm : 2 ≤ m) (hc : Nat.Coprime a m) (hc0 : 0 < c)
    (hcm : c < m) (hx' : x' < m) (hs : (a * x' + c) % m = 0) :
    serialC m a c = ((m : ℚ) * sigma a m c - 3 + 6 * (m - x' - c)) / ((m : ℚ) ^ 2 - 1) := by
  have hmK : (m : ℚ) ≠ 0 := by positivity
  have hm2 : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have key := sum_mul_s m a c x' (by omega) hc hc0 hcm hx' hs
  unfold serialC
  rw [key, sum_range_cast_id, sum_range_cast_sq]
  have hd1 : (m : ℚ) ^ 2 - 1 ≠ 0 := ne_of_gt (by nlinarith)
  have hd2 : (m : ℚ) * (m * (m - 1) * (2 * m - 1) / 6) - (m * (m - 1) / 2) ^ 2 ≠ 0 := by
    have e : (m : ℚ) * (m * (m - 1) * (2 * m - 1) / 6) - (m * (m - 1) / 2) ^ 2 =
        m ^ 2 * (m ^ 2 - 1) / 12 := by ring
    rw [e]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hmK) hd1) (by norm_num)
  rw [div_eq_div_iff hd2 hd1]
  field_simp
  ring

end TAOCP.S3_3_3
