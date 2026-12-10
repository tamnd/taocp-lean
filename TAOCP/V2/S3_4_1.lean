/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 3.4.1: Numerical distributions

The section turns uniform deviates into deviates with other laws. This file proves the exact
facts behind the methods that have a short mathematical core.

* Random integers. When `X` is uniform on `0, ..., m - 1`, the number of values with
  `⌊k X / m⌋ = r` is `⌈m (r + 1) / k⌉ - ⌈m r / k⌉`, so the probability differs from `1 / k` by
  less than `1 / m` (`card_floor_eq`, `abs_floor_prob_sub_lt`, exercise 2). With the remainder
  instead of the product the count is `⌊m / k⌋ + [r < m mod k]` (`card_mod_eq`), which is exact
  after rejecting the values at least `k ⌊m / k⌋` (`card_mod_mul`). For a linear congruential
  sequence with an even modulus the low bit has period at most 2 (`lcg_mod_two_period`) and it
  alternates when the multiplier and the increment are odd (`lcg_mod_two_ne`, exercise 3).
* Walker's alias method (3). The probability of each value is a finite sum (`aliasProb`). Every
  distribution has alias tables: the cubes of exercise 7 can be packed into boxes with at most two
  colours each, one of them the colour of the box (`alias_exists`, `alias_exists_nat`,
  `alias_table_exists`). The table for the total of two dice reproduces the probabilities of the
  totals, checked by `decide +kernel` (`aliasProb_dice`), and the test on `V` is a test on `U`
  with shifted thresholds (`alias_test_iff`, exercise 8).
* The inverse transform. Method (2) gives each value its probability under the Lebesgue measure
  of `[0, 1)` (`volume_pick`). For any probability measure on `ℝ` with distribution function `F`,
  the generalized inverse `F⁻¹(y) = inf {x | y ≤ F x}` sends the uniform law on `(0, 1)` to the
  measure (`finv_le_iff`, `map_finv_cdf`), so the method works without continuity. The maximum and
  the minimum of two independent variables have the distributions (8) (`measureReal_max_le`,
  `measureReal_min_le`, exercise 4), an affine image of a uniform deviate is uniform
  (`volume_affine_le`, exercise 1), and a multiple of a deviate with a continuous distribution has
  the distribution of exercise 14 (`cdf_map_const_mul`).
* The polar method. Step P4 keeps the angle and sends the squared radius `S` to `-2 ln S`
  (`polar_output`, `polar_polar`), the radius `√(-2 ln S)` has the distribution `1 - e^{-r²/2}`
  when `S` is uniform (`volume_polar_radius`), and steps P1 to P3 accept with probability `π / 4`,
  the ratio of the areas of the disc and the square (`volume_real_disc`, `polar_accept`). The
  rejection method with a finite proposal law gives the law `f` and accepts with probability
  `1 / c` (`rejection_law`).
* The exponential law. `-μ ln U` has Mathlib's exponential law with rate `1 / μ`
  (`map_neg_mul_log`), whose tail is `e^{-r x}` (`expMeasure_real_Ioi`); the law is memoryless
  (`expMeasure_memoryless`, `expMeasure_memoryless_div`) and its density has mean `1 / r`
  (`integral_mul_exponentialPDFReal`).
* Integer laws. `⌈ln U / ln(1 - p)⌉` is geometric (`volume_geom_ceil`, (39)); the geometric law
  sums to 1, has the distribution function `1 - q^⌊x⌋`, the generating function `p z / (1 - q z)`,
  the mean `1 / p` and the variance `q / p²` (`hasSum_geom_prob`, `geom_cdf_Icc`,
  `hasSum_geom_pgf`, `hasSum_geom_mean`, `hasSum_geom_var`, exercise 17), and the sum of two
  geometric deviates has the law of exercise 18 (`geom_convolution`). A bit built from fair bits
  by a chain of `or` and `and` operations is 1 with the probability of exercise 25
  (`orAndCount_eq`, `orAndProb_eq`).

Left out: the rectangle-wedge-tail method (Algorithm M with its tables), Algorithm L, the
odd-even method, the ratio-of-uniforms method and its areas, the gamma, beta, chi-square, F- and
t-distributions, the points on a sphere, Algorithm S for exponential deviates, and the reductions
for binomial and Poisson deviates with large parameters. The uniform deviates are modelled by the
Lebesgue measure on `(0, 1)` or `[0, 1)`, which agree up to a null set.
-/

namespace TAOCP.S3_4_1

open Finset MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal

/-! ### Random integers -/

/-- `⌊k x / m⌋ = r` exactly when `x` lies between the ceilings of `m r / k` and `m (r + 1) / k`. -/
theorem floor_eq_iff_ceil_le {m k r x : ℕ} (hm : 0 < m) (hk : 0 < k) :
    ⌊((k * x : ℕ) : ℚ) / m⌋₊ = r ↔ ⌈(m * r : ℚ) / k⌉₊ ≤ x ∧ x < ⌈(m * (r + 1) : ℚ) / k⌉₊ := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  rw [Nat.cast_mul, Nat.floor_eq_iff (by positivity), Nat.ceil_le, Nat.lt_ceil, le_div_iff₀ hm',
    div_lt_iff₀ hm', div_le_iff₀ hk', lt_div_iff₀ hk']
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The number of `x < m` with `⌊k x / m⌋ = r` is a difference of two ceilings. -/
theorem card_floor_eq {m k r : ℕ} (hm : 0 < m) (hk : 0 < k) (hr : r < k) :
    #{x ∈ range m | ⌊((k * x : ℕ) : ℚ) / m⌋₊ = r} =
      -- the ceiling is monotone and `m r ≤ m (r + 1)`, so the subtraction does not truncate
      ⌈(m * (r + 1) : ℚ) / k⌉₊ - ⌈(m * r : ℚ) / k⌉₊ := by
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  rw [← Nat.card_Ico]
  congr 1
  ext x
  simp only [mem_filter, mem_range, mem_Ico, floor_eq_iff_ceil_le hm hk]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have h3 : (m * (r + 1) : ℚ) / k ≤ m := by
      rw [div_le_iff₀ hk']
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt hr) (Nat.cast_nonneg _)
    have := Nat.lt_ceil.1 h.2
    exact_mod_cast this.trans_le h3

/-- Exercise 2: the value `⌊k X / m⌋` takes each of its `k` values with a probability within
`1 / m` of `1 / k`. -/
theorem abs_floor_prob_sub_lt {m k r : ℕ} (hm : 0 < m) (hk : 0 < k) (hr : r < k) :
    |(#{x ∈ range m | ⌊((k * x : ℕ) : ℚ) / m⌋₊ = r} : ℚ) / m - 1 / k| < 1 / m := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  have hle : ⌈(m * r : ℚ) / k⌉₊ ≤ ⌈(m * (r + 1) : ℚ) / k⌉₊ :=
    Nat.ceil_mono ((div_le_div_iff_of_pos_right hk').2
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)))
  rw [card_floor_eq hm hk hr, Nat.cast_sub hle]
  have e : (1 : ℚ) / k = (m / k) / m := by
    rw [eq_div_iff hm'.ne', div_mul_eq_mul_div, one_mul]
  rw [e, ← sub_div, abs_div, abs_of_pos hm', div_lt_div_iff_of_pos_right hm', abs_lt]
  have h1 := Nat.le_ceil ((m * r : ℚ) / k)
  have h2 := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ (m * r : ℚ) / k by positivity)
  have h3 := Nat.le_ceil ((m * (r + 1) : ℚ) / k)
  have h4 := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ (m * (r + 1) : ℚ) / k by positivity)
  have hba : (m * (r + 1) : ℚ) / k - (m * r : ℚ) / k = m / k := by ring
  constructor <;> linarith

/-- The number of `x < m` with `x mod k = r` is `⌊m / k⌋`, plus one for the small remainders. -/
theorem card_mod_eq {m k r : ℕ} (hk : 0 < k) (hr : r < k) :
    -- `m / k` is meant as the floor of the quotient
    #{x ∈ range m | x % k = r} = m / k + if r < m % k then 1 else 0 := by
  have h := Nat.count_modEq_card m hk r
  rw [Nat.mod_eq_of_lt hr, Nat.count_eq_card_filter_range] at h
  rw [← h]
  congr 1
  ext x
  simp [Nat.ModEq, Nat.mod_eq_of_lt hr]

/-- After rejecting the values at least `k q`, every remainder modulo `k` has `q` values. -/
theorem card_mod_mul {k q r : ℕ} (hk : 0 < k) (hr : r < k) :
    #{x ∈ range (k * q) | x % k = r} = q := by
  rw [card_mod_eq hk hr, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hk]
  simp

/-- One step of a linear congruential sequence. -/
def lcg (m a c x : ℕ) : ℕ := (a * x + c) % m

theorem lcg_cast {m a c x : ℕ} (hm : 2 ∣ m) : (lcg m a c x : ZMod 2) = a * x + c := by
  rw [← ZMod.natCast_mod (lcg m a c x) 2, lcg, Nat.mod_mod_of_dvd _ hm, ZMod.natCast_mod,
    Nat.cast_add, Nat.cast_mul]

/-- With an even modulus the low bit of a linear congruential sequence repeats with period at
most 2. -/
theorem lcg_mod_two_period {m a c x : ℕ} (hm : 2 ∣ m) :
    lcg m a c (lcg m a c (lcg m a c x)) % 2 = lcg m a c x % 2 := by
  rw [← ZMod.natCast_eq_natCast_iff']
  simp only [lcg_cast hm]
  have key : ∀ a c x : ZMod 2, a * (a * (a * x + c) + c) + c = a * x + c := by decide
  exact key _ _ _

/-- With an even modulus, an odd multiplier and an odd increment, the low bit alternates. -/
theorem lcg_mod_two_ne {m a c x : ℕ} (hm : 2 ∣ m) (ha : a % 2 = 1) (hc : c % 2 = 1) :
    lcg m a c x % 2 ≠ x % 2 := by
  rw [Ne, ← ZMod.natCast_eq_natCast_iff', lcg_cast hm]
  have ha' : (a : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, ha, Nat.cast_one]
  have hc' : (c : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, hc, Nat.cast_one]
  rw [ha', hc']
  have key : ∀ x : ZMod 2, 1 * x + 1 ≠ x := by decide
  exact key _

/-! ### Walker's alias method -/

/-- The probability that the alias method with tables `P` and `Y` outputs `j`: the value `j` is
chosen directly with probability `P j / k`, and as the alias of each `i` with `Y i = j` with
probability `(1 - P i) / k`. -/
def aliasProb {R : Type*} [Field R] {k : ℕ} (P : Fin k → R) (Y : Fin k → Fin k) (j : Fin k) :
    R :=
  (P j + ∑ i ∈ univ.filter (fun i => Y i = j), (1 - P i)) / k

/-- An alias table for the total of two dice, with `k = 16`. -/
def diceP : Fin 16 → ℚ := ![0, 0, 4/9, 8/9, 1, 7/9, 1, 1, 1, 7/9, 7/9, 8/9, 4/9, 0, 0, 0]

/-- The aliases of the table for two dice. -/
def diceY : Fin 16 → Fin 16 := ![5, 9, 7, 4, 4, 6, 6, 7, 8, 8, 4, 7, 10, 6, 7, 8]

/-- The probability that two dice total `j`. -/
def diceProb (j : Fin 16) : ℚ := (#{d : Fin 6 × Fin 6 | (d.1 : ℕ) + d.2 + 2 = j} : ℚ) / 36

/-- The alias table for two dice reproduces the probabilities of the totals. -/
theorem aliasProb_dice : ∀ j, aliasProb diceP diceY j = diceProb j := by
  decide +kernel

/-- Exercise 7: cubes of several colours, `n` per box in total, can be packed into the boxes so
that each box holds cubes of its own colour and of at most one other colour. Box `i` keeps `a i`
cubes of its colour and takes `n - a i` cubes of colour `y i`. -/
theorem alias_exists {R ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [DecidableEq ι] (n : R) (S : Finset ι) (w : ι → R) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hsum : ∑ i ∈ S, w i = S.card * n) :
    ∃ (a : ι → R) (y : ι → ι), (∀ i ∈ S, 0 ≤ a i ∧ a i ≤ n ∧ y i ∈ S) ∧
      ∀ j ∈ S, a j + ∑ i ∈ S.filter (fun i => y i = j), (n - a i) = w j := by
  induction S using Finset.strongInduction generalizing w
  rename_i S ih
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨w, id, by simp, by simp⟩
  obtain ⟨i, hi, himin⟩ := S.exists_min_image w hne
  obtain ⟨j, hj, hjmax⟩ := S.exists_max_image w hne
  have hcard : (0 : R) < S.card := by exact_mod_cast hne.card_pos
  have hwi : w i ≤ n := by
    have := S.card_nsmul_le_sum w (w i) himin
    rw [hsum, nsmul_eq_mul] at this
    exact le_of_mul_le_mul_left this hcard
  have hwj : n ≤ w j := by
    have := S.sum_le_card_nsmul w (w j) hjmax
    rw [hsum, nsmul_eq_mul] at this
    exact le_of_mul_le_mul_left this hcard
  by_cases hall : ∀ l ∈ S, w l = n
  · refine ⟨w, fun l => l, fun l hl => ⟨hw l hl, (hall l hl).le, hl⟩, fun l hl => ?_⟩
    simp [filter_eq', hl, hall l hl]
  have hji : j ≠ i := by
    rintro rfl
    apply hall
    intro l hl
    exact le_antisymm (by linarith [hjmax l hl]) (by linarith [himin l hl])
  obtain ⟨w', hw'j, hw'o⟩ : ∃ w' : ι → R, w' j = w j - (n - w i) ∧ ∀ l, l ≠ j → w' l = w l :=
    ⟨Function.update w j (w j - (n - w i)), by simp, fun l hl => by simp [hl]⟩
  have hw' : ∀ l ∈ S.erase i, 0 ≤ w' l := by
    intro l hl
    by_cases hlj : l = j
    · rw [hlj, hw'j]
      linarith [hw i hi]
    · rw [hw'o l hlj]
      exact hw l (mem_of_mem_erase hl)
  have hjS' : j ∈ S.erase i := mem_erase.2 ⟨hji, hj⟩
  have hsum' : ∑ l ∈ S.erase i, w' l = (S.erase i).card * n := by
    have h1 := add_sum_erase S w hi
    have h2 := add_sum_erase (S.erase i) w' hjS'
    have h3 := add_sum_erase (S.erase i) w hjS'
    have h5 : ∑ l ∈ (S.erase i).erase j, w' l = ∑ l ∈ (S.erase i).erase j, w l :=
      sum_congr rfl fun l hl => hw'o l (ne_of_mem_erase hl)
    have hc : ((S.erase i).card : R) + 1 = S.card := by exact_mod_cast card_erase_add_one hi
    have hc' : (S.card : R) * n = (S.erase i).card * n + n := by rw [← hc]; ring
    linarith
  obtain ⟨a', y', hb', hm'⟩ := ih (S.erase i) (erase_ssubset hi) w' hw' hsum'
  obtain ⟨a, hai, hao⟩ : ∃ a : ι → R, a i = w i ∧ ∀ l, l ≠ i → a l = a' l :=
    ⟨Function.update a' i (w i), by simp, fun l hl => by simp [hl]⟩
  obtain ⟨y, hyi, hyo⟩ : ∃ y : ι → ι, y i = j ∧ ∀ l, l ≠ i → y l = y' l :=
    ⟨Function.update y' i j, by simp, fun l hl => by simp [hl]⟩
  refine ⟨a, y, fun l hl => ?_, fun l hl => ?_⟩
  · by_cases hli : l = i
    · rw [hli, hai, hyi]
      exact ⟨hw i hi, hwi, hj⟩
    · rw [hao l hli, hyo l hli]
      obtain ⟨h1, h2, h3⟩ := hb' l (mem_erase.2 ⟨hli, hl⟩)
      exact ⟨h1, h2, mem_of_mem_erase h3⟩
  · have e := add_sum_erase S (fun x => if y x = l then n - a x else 0) hi
    simp only [hyi, hai] at e
    have hsplit : ∑ x ∈ S.filter (fun x => y x = l), (n - a x) =
        (if j = l then n - w i else 0) +
          ∑ x ∈ (S.erase i).filter (fun x => y' x = l), (n - a' x) := by
      rw [sum_filter, ← e, sum_filter]
      congr 1
      exact sum_congr rfl fun x hx => by
        rw [hyo x (ne_of_mem_erase hx), hao x (ne_of_mem_erase hx)]
    rw [hsplit]
    by_cases hli : l = i
    · subst hli
      rw [hai, ite_eq_right hji, zero_add, sum_eq_zero, add_zero]
      intro x hx
      rw [mem_filter] at hx
      exact absurd hx.2 (ne_of_mem_erase (hb' x hx.1).2.2)
    · have hm := hm' l (mem_erase.2 ⟨hli, hl⟩)
      rw [hao l hli]
      by_cases hjl : j = l
      · subst hjl
        rw [ite_eq_left rfl]
        rw [hw'j] at hm
        linarith
      · rw [ite_eq_right hjl]
        rw [hw'o l (Ne.symm hjl)] at hm
        linarith

/-- Exercise 7 with whole cubes: counts that add up to `n` per box can be packed with whole
cubes. -/
theorem alias_exists_nat {ι : Type*} [DecidableEq ι] (n : ℕ) (S : Finset ι) (w : ι → ℕ)
    (hsum : ∑ i ∈ S, w i = S.card * n) :
    ∃ (a : ι → ℕ) (y : ι → ι), (∀ i ∈ S, a i ≤ n ∧ y i ∈ S) ∧
      -- `a i ≤ n` for `i ∈ S`, so `n - a i` does not truncate
      ∀ j ∈ S, a j + ∑ i ∈ S.filter (fun i => y i = j), (n - a i) = w j := by
  obtain ⟨a, y, hb, hm⟩ := alias_exists (n : ℤ) S (fun i => (w i : ℤ))
    (fun i _ => Nat.cast_nonneg _) (by exact_mod_cast hsum)
  refine ⟨fun i => (a i).toNat, y, fun i hi => ⟨?_, (hb i hi).2.2⟩, fun j hj => ?_⟩
  · simp only [Int.toNat_le]
    exact (hb i hi).2.1
  · show (a j).toNat + ∑ i ∈ S.filter (fun i => y i = j), (n - (a i).toNat) = w j
    have key : ∀ i ∈ S, ((n - (a i).toNat : ℕ) : ℤ) = n - a i := fun i hi => by
      rw [Nat.cast_sub (by simp only [Int.toNat_le]; exact (hb i hi).2.1),
        Int.toNat_of_nonneg (hb i hi).1]
    have hs : ((∑ i ∈ S.filter (fun i => y i = j), (n - (a i).toNat) : ℕ) : ℤ) =
        ∑ i ∈ S.filter (fun i => y i = j), ((n : ℤ) - a i) := by
      rw [Nat.cast_sum]
      exact sum_congr rfl fun i hi => key i (mem_filter.1 hi).1
    rw [← Nat.cast_inj (R := ℤ), Nat.cast_add, hs, Int.toNat_of_nonneg (hb j hj).1]
    exact hm j hj

/-- Every probability distribution on `k` values has an alias table. -/
theorem alias_table_exists {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    ∃ (P : Fin k → ℝ) (Y : Fin k → Fin k), (∀ i, 0 ≤ P i ∧ P i ≤ 1) ∧
      ∀ j, aliasProb P Y j = p j := by
  obtain ⟨a, y, hb, hm⟩ := alias_exists (1 : ℝ) univ (fun i => (k : ℝ) * p i)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hp i))
    (by simp only [← mul_sum, hsum, card_univ, Fintype.card_fin, mul_one])
  refine ⟨a, y, fun i => ⟨(hb i (mem_univ _)).1, (hb i (mem_univ _)).2.1⟩, fun j => ?_⟩
  rw [aliasProb, hm j (mem_univ _)]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hk.ne')

/-- Exercise 8: with `V = k U - ⌊k U⌋`, the test `V < P_K` is the test `U < (K + P_K) / k` on
the original deviate. -/
theorem alias_test_iff {k : ℕ} (hk : 0 < k) (P : ℕ → ℝ) (u : ℝ) :
    (k : ℝ) * u - ⌊(k : ℝ) * u⌋₊ < P ⌊(k : ℝ) * u⌋₊ ↔
      u < (⌊(k : ℝ) * u⌋₊ + P ⌊(k : ℝ) * u⌋₊) / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [lt_div_iff₀ hk']
  constructor <;> intro h <;> linarith

/-! ### The inverse transform -/

/-- The cumulative sums `p 0 + ... + p (j - 1)`. -/
noncomputable def cum (p : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ range j, p i

/-- Method (2): the number of cumulative sums `cum p (j + 1)`, `j < k`, that are at most `u`. -/
noncomputable def pick (p : ℕ → ℝ) (k : ℕ) (u : ℝ) : ℕ := #{j ∈ range k | cum p (j + 1) ≤ u}

theorem cum_mono {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) {a b : ℕ} (h : a ≤ b) : cum p a ≤ cum p b :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => hp i

theorem pick_eq {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) {k j : ℕ} {u : ℝ} (hj : j < k)
    (h1 : cum p j ≤ u) (h2 : u < cum p (j + 1)) : pick p k u = j := by
  have : (range k).filter (fun i => cum p (i + 1) ≤ u) = range j := by
    ext i
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨_, h⟩
      by_contra hij
      have := cum_mono hp (show j + 1 ≤ i + 1 by omega)
      linarith
    · intro hi
      exact ⟨by omega, (cum_mono hp (show i + 1 ≤ j by omega)).trans h1⟩
  rw [pick, this, card_range]

theorem exists_cum_bounds {p : ℕ → ℝ} {k : ℕ} (hsum : cum p k = 1) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u < 1) : ∃ j < k, cum p j ≤ u ∧ u < cum p (j + 1) := by
  classical
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      simp [cum] at hsum
    · exact h
  have hk1 : u < cum p (k - 1 + 1) := by rw [Nat.sub_add_cancel hk, hsum]; exact hu1
  have hex : ∃ j, u < cum p (j + 1) := ⟨k - 1, hk1⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · have : Nat.find hex ≤ k - 1 := Nat.find_le hk1
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]
      simpa [cum] using hu0
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push Not at this
      rwa [Nat.sub_add_cancel h] at this

/-- Method (2) outputs `j` on a set of measure `p j`. -/
theorem volume_pick {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) {k : ℕ} (hsum : cum p k = 1) {j : ℕ}
    (hj : j < k) :
    volume (Set.Ico (0 : ℝ) 1 ∩ {u | pick p k u = j}) = ENNReal.ofReal (p j) := by
  have hset : Set.Ico (0 : ℝ) 1 ∩ {u | pick p k u = j} = Set.Ico (cum p j) (cum p (j + 1)) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hu0, hu1⟩, rfl⟩
      obtain ⟨i, hi, h1, h2⟩ := exists_cum_bounds hsum hu0 hu1
      rw [pick_eq hp hi h1 h2]
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have h0 : 0 ≤ cum p j := sum_nonneg fun i _ => hp i
      have hle : cum p (j + 1) ≤ 1 := by
        have := cum_mono hp (show j + 1 ≤ k from hj)
        rwa [hsum] at this
      exact ⟨⟨h0.trans h1, h2.trans_le hle⟩, pick_eq hp hj h1 h2⟩
  rw [hset, Real.volume_Ico]
  congr 1
  simp only [cum, sum_range_succ]
  ring

/-- The generalized inverse of a distribution function. -/
noncomputable def finv (F : ℝ → ℝ) (y : ℝ) : ℝ := sInf {x | y ≤ F x}

/-- The generalized inverse is a Galois connection with the distribution function. -/
theorem finv_le_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (x : ℝ) : finv (cdf μ) y ≤ x ↔ y ≤ cdf μ x := by
  have hne : {x | y ≤ cdf μ x}.Nonempty := by
    obtain ⟨z, hz⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hy1)).exists
    exact ⟨z, hz.le⟩
  have hbdd : BddBelow {x | y ≤ cdf μ x} := by
    obtain ⟨a, ha⟩ := eventually_atBot.1 ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hy0))
    refine ⟨a, fun z hz => ?_⟩
    by_contra h
    push Not at h
    have h1 := ha z h.le
    have h2 : y ≤ cdf μ z := hz
    linarith
  constructor
  · intro h
    have hlim : Tendsto (cdf μ) (𝓝[>] x) (𝓝 (cdf μ x)) :=
      ((cdf μ).right_continuous x).mono Set.Ioi_subset_Ici_self
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨a, ha, haz⟩ :=
      exists_lt_of_csInf_lt hne (show sInf {x | y ≤ cdf μ x} < z from lt_of_le_of_lt h hz)
    have ha' : y ≤ cdf μ a := ha
    exact ha'.trans ((cdf μ).mono haz.le)
  · intro h
    exact csInf_le hbdd h

theorem volume_Ioo_inter_Iic (c : ℝ) :
    volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic c) = ENNReal.ofReal (min c 1) := by
  rcases le_or_gt c 0 with hc | hc
  · have : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic c = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h0, _⟩, h⟩
      linarith
    rw [this, measure_empty, ENNReal.ofReal_of_nonpos (min_le_of_left_le hc)]
  rcases lt_or_ge c 1 with hc1 | hc1
  · have : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic c = Set.Ioc 0 c := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨h0, _⟩, h⟩
        exact ⟨h0, h⟩
      · rintro ⟨h0, h⟩
        exact ⟨⟨h0, by linarith⟩, h⟩
    rw [this, Real.volume_Ioc, sub_zero, min_eq_left hc1.le]
  · rw [Set.inter_eq_left.2 (fun u hu => Set.mem_Iic.2 (by linarith [hu.2])), Real.volume_Ioo,
      sub_zero, min_eq_right hc1]

/-- The inverse transform: the generalized inverse of any distribution function sends the
uniform law on `(0, 1)` to the measure. -/
theorem map_finv_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (finv (cdf μ)) = μ := by
  have hmono : MonotoneOn (finv (cdf μ)) (Set.Ioo 0 1) := by
    intro a ha b hb hab
    rw [finv_le_iff μ ha.1 ha.2]
    exact hab.trans ((finv_le_iff μ hb.1 hb.2 _).1 le_rfl)
  have hae : AEMeasurable (finv (cdf μ)) (volume.restrict (Set.Ioo 0 1)) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hmono
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply_of_aemeasurable hae measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Ioo, ← ofReal_cdf μ x]
  have hset : finv (cdf μ) ⁻¹' Set.Iic x ∩ Set.Ioo 0 1 = Set.Ioo 0 1 ∩ Set.Iic (cdf μ x) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo]
    constructor
    · rintro ⟨h, h0, h1⟩
      exact ⟨⟨h0, h1⟩, (finv_le_iff μ h0 h1 x).1 h⟩
    · rintro ⟨⟨h0, h1⟩, h⟩
      exact ⟨(finv_le_iff μ h0 h1 x).2 h, h0, h1⟩
  rw [hset, volume_Ioo_inter_Iic, min_eq_left (cdf_le_one μ x)]

/-- Exercise 1: `α + (β - α) U` is uniform on `(α, β)`. -/
theorem volume_affine_le {α β : ℝ} (hab : α < β) (x : ℝ) :
    volume (Set.Ioo (0 : ℝ) 1 ∩ {u | α + (β - α) * u ≤ x}) =
      ENNReal.ofReal (min ((x - α) / (β - α)) 1) := by
  have hd : 0 < β - α := sub_pos.2 hab
  have hset : {u : ℝ | α + (β - α) * u ≤ x} = Set.Iic ((x - α) / (β - α)) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, le_div_iff₀ hd]
    constructor <;> intro h <;> linarith
  rw [hset, volume_Ioo_inter_Iic]

/-- Exercise 4: the maximum of two independent variables has the product of their distribution
functions. -/
theorem measureReal_max_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
    (h : IndepFun X Y P) (x : ℝ) :
    P.real {ω | max (X ω) (Y ω) ≤ x} = P.real {ω | X ω ≤ x} * P.real {ω | Y ω ≤ x} := by
  have hset : {ω | max (X ω) (Y ω) ≤ x} = X ⁻¹' Set.Iic x ∩ Y ⁻¹' Set.Iic x := by
    ext ω
    simp [max_le_iff]
  rw [hset, measureReal_def,
    h.measure_inter_preimage_eq_mul _ _ measurableSet_Iic measurableSet_Iic, ENNReal.toReal_mul]
  rfl

/-- Exercise 4: the minimum of two independent variables. -/
theorem measureReal_min_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y P) (x : ℝ) :
    P.real {ω | min (X ω) (Y ω) ≤ x} =
      1 - (1 - P.real {ω | X ω ≤ x}) * (1 - P.real {ω | Y ω ≤ x}) := by
  have hset : {ω | min (X ω) (Y ω) ≤ x} = (X ⁻¹' Set.Ioi x ∩ Y ⁻¹' Set.Ioi x)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Ioi, min_le_iff, not_and_or, not_lt]
  have hprod : P.real (X ⁻¹' Set.Ioi x ∩ Y ⁻¹' Set.Ioi x) =
      P.real (X ⁻¹' Set.Ioi x) * P.real (Y ⁻¹' Set.Ioi x) := by
    rw [measureReal_def,
      h.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi, ENNReal.toReal_mul]
    rfl
  have hX' : P.real (X ⁻¹' Set.Ioi x) = 1 - P.real {ω | X ω ≤ x} := by
    have e : X ⁻¹' Set.Ioi x = {ω | X ω ≤ x}ᶜ := by
      ext ω
      simp
    rw [e, probReal_compl_eq_one_sub (measurableSet_le hX measurable_const)]
  have hY' : P.real (Y ⁻¹' Set.Ioi x) = 1 - P.real {ω | Y ω ≤ x} := by
    have e : Y ⁻¹' Set.Ioi x = {ω | Y ω ≤ x}ᶜ := by
      ext ω
      simp
    rw [e, probReal_compl_eq_one_sub (measurableSet_le hY measurable_const)]
  rw [hset, probReal_compl_eq_one_sub ((hX measurableSet_Ioi).inter (hY measurableSet_Ioi)),
    hprod, hX', hY']

/-- A continuous distribution function gives no mass to points. -/
theorem measure_singleton_of_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hF : Continuous (cdf μ)) (a : ℝ) : μ {a} = 0 := by
  rw [← measure_cdf μ, StieltjesFunction.measure_singleton,
    leftLim_eq_of_tendsto ((hF.tendsto a).mono_left nhdsWithin_le_nhds), sub_self,
    ENNReal.ofReal_zero]

/-- Exercise 14: the distribution function of `c X` when `X` has a continuous distribution
function `F`. -/
theorem cdf_map_const_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] (hF : Continuous (cdf μ))
    (c x : ℝ) :
    cdf (μ.map (c * ·)) x =
      if 0 < c then cdf μ (x / c)
      else if c = 0 then (if 0 ≤ x then 1 else 0) else 1 - cdf μ (x / c) := by
  have hm : Measurable (c * · : ℝ → ℝ) := measurable_const_mul c
  rw [cdf_eq_real, map_measureReal_apply hm measurableSet_Iic]
  split_ifs with hc hc0 hx
  · rw [cdf_eq_real]
    congr 1
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic, le_div_iff₀ hc]
    rw [mul_comm]
  · subst hc0
    have : (fun y => (0 : ℝ) * y) ⁻¹' Set.Iic x = Set.univ := by
      ext y
      simp [hx]
    rw [this, probReal_univ]
  · subst hc0
    have : (fun y => (0 : ℝ) * y) ⁻¹' Set.Iic x = ∅ := by
      ext y
      simp [hx]
    rw [this, measureReal_empty]
  · have hc' : c < 0 := lt_of_le_of_ne (not_lt.1 hc) hc0
    have hpre : (c * ·) ⁻¹' Set.Iic x = (Set.Iio (x / c))ᶜ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_compl_iff, Set.mem_Iio, not_lt,
        div_le_iff_of_neg hc']
      rw [mul_comm]
    rw [hpre, probReal_compl_eq_one_sub measurableSet_Iio, cdf_eq_real,
      measureReal_congr (Iio_ae_eq_Iic' (measure_singleton_of_continuous μ hF _))]

/-! ### The polar method and the rejection method -/

/-- The factor `S' = √(-2 ln S / S)` of step P4. -/
noncomputable def polarFactor (S : ℝ) : ℝ := √(-2 * log S / S)

/-- Step P4 sends a point with squared radius `S` to a point with squared radius `-2 ln S`. -/
theorem polar_output {V₁ V₂ S : ℝ} (hS : V₁ ^ 2 + V₂ ^ 2 = S) (hS0 : 0 < S) (hS1 : S < 1) :
    (V₁ * polarFactor S) ^ 2 + (V₂ * polarFactor S) ^ 2 = -2 * log S := by
  have hnn : 0 ≤ -2 * log S / S := div_nonneg (by nlinarith [log_neg hS0 hS1]) hS0.le
  rw [mul_pow, mul_pow, polarFactor, Real.sq_sqrt hnn, ← add_mul, hS, mul_div_assoc',
    mul_div_cancel_left₀ _ hS0.ne']

/-- In polar coordinates, step P4 keeps the angle and replaces the radius `√S` by
`√(-2 ln S)`: a coordinate `√S c` becomes `√(-2 ln S) c`. -/
theorem polar_polar {S c : ℝ} (hS0 : 0 < S) :
    √S * c * polarFactor S = √(-2 * log S) * c := by
  have hs : 0 < √S := Real.sqrt_pos.2 hS0
  rw [polarFactor, Real.sqrt_div' _ hS0.le, mul_comm (√S) c, mul_assoc, mul_div_assoc',
    mul_div_cancel_left₀ _ hs.ne', mul_comm]

/-- When `S` is uniform on `(0, 1)`, the radius `√(-2 ln S)` has the distribution function
`1 - e^{-r²/2}`, that of the radius of two independent normal deviates. -/
theorem volume_polar_radius {r : ℝ} (hr : 0 ≤ r) :
    volume (Set.Ioo (0 : ℝ) 1 ∩ {S | √(-2 * log S) ≤ r}) =
      ENNReal.ofReal (1 - exp (-(r ^ 2 / 2))) := by
  have hset : Set.Ioo (0 : ℝ) 1 ∩ {S | √(-2 * log S) ≤ r} = Set.Ico (exp (-(r ^ 2 / 2))) 1 := by
    ext S
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq, Set.mem_Ico, Real.sqrt_le_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, -, h2⟩
      refine ⟨?_, h1⟩
      rw [← Real.le_log_iff_exp_le h0]
      linarith
    · rintro ⟨h0, h1⟩
      have hS : 0 < S := (exp_pos _).trans_le h0
      have := (Real.le_log_iff_exp_le hS).2 h0
      exact ⟨⟨hS, h1⟩, hr, by linarith⟩
  rw [hset, Real.volume_Ico]

/-- The open unit disc in the plane. -/
def disc : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < 1}

/-- The open square `(-1, 1)²` in which steps P1 and P2 choose a point. -/
def square : Set (ℝ × ℝ) := Set.Ioo (-1) 1 ×ˢ Set.Ioo (-1) 1

theorem volume_real_disc : volume.real disc = π := by
  have h : Complex.measurableEquivRealProd ⁻¹' disc = Metric.ball (0 : ℂ) 1 := by
    ext z
    simp only [disc, Set.mem_preimage, Complex.measurableEquivRealProd_apply, Set.mem_ofPred_eq,
      Metric.mem_ball, dist_zero_right, Complex.norm_def, Real.sqrt_lt' one_pos,
      Complex.normSq_apply, sq, mul_one]
  have e := Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv disc
  rw [measureReal_def, ← e, h, Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.coe_toReal, NNReal.coe_real_pi]

theorem volume_real_square : volume.real square = 4 := by
  rw [measureReal_def, square, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

theorem disc_subset_square : disc ⊆ square := by
  rintro ⟨x, y⟩ h
  simp only [disc, Set.mem_ofPred_eq] at h
  simp only [square, Set.mem_prod, Set.mem_Ioo]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y]

/-- Steps P1 to P3 accept a uniform point of the square with probability `π / 4`, the ratio of
the areas of the disc and the square. -/
theorem polar_accept : volume.real (disc ∩ square) / volume.real square = π / 4 := by
  rw [Set.inter_eq_left.2 disc_subset_square, volume_real_disc, volume_real_square]

/-- The rejection method with a finite proposal law `g` and acceptance probability
`f i / (c g i)`: the total acceptance probability is `1 / c`, and the accepted value has the law
`f`. -/
theorem rejection_law {ι : Type*} [Fintype ι] (f g : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (hg : ∀ i, 0 < g i) (hf : ∑ i, f i = 1) (i : ι) :
    ∑ j, g j * (f j / (c * g j)) = 1 / c ∧
      g i * (f i / (c * g i)) / ∑ j, g j * (f j / (c * g j)) = f i := by
  have hterm : ∀ i, g i * (f i / (c * g i)) = f i / c := fun i => by
    rw [mul_div_assoc', mul_comm (g i) (f i), mul_div_mul_right _ _ (hg i).ne']
  have hsum : ∑ j, g j * (f j / (c * g j)) = 1 / c := by
    simp only [hterm, ← sum_div, hf]
  refine ⟨hsum, ?_⟩
  rw [hsum, hterm, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ hc.ne']

/-! ### The exponential law -/

/-- `-μ ln U` has the exponential law with mean `μ`, that is, with rate `1 / μ`. -/
theorem map_neg_mul_log {μ : ℝ} (hμ : 0 < μ) :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun u => -μ * log u) = expMeasure (1 / μ) := by
  have hr : (0 : ℝ) < 1 / μ := by positivity
  have := isProbabilityMeasure_expMeasure hr
  have key : ∀ L x : ℝ, -μ * L ≤ x ↔ -(1 / μ * x) ≤ L := by
    intro L x
    rw [one_div_mul_eq_div, neg_le, le_div_iff₀ hμ]
    constructor <;> intro h <;> linarith
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic, Measure.restrict_apply' measurableSet_Ioo,
    ← ofReal_cdf (expMeasure (1 / μ)) x, cdf_expMeasure_eq hr]
  split_ifs with hx
  · have hset : (fun u => -μ * log u) ⁻¹' Set.Iic x ∩ Set.Ioo 0 1 =
        Set.Ico (exp (-(1 / μ * x))) 1 := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ico, key]
      constructor
      · rintro ⟨h, h0, h1⟩
        exact ⟨(Real.le_log_iff_exp_le h0).1 h, h1⟩
      · rintro ⟨h, h1⟩
        have h0 : 0 < u := (exp_pos _).trans_le h
        exact ⟨(Real.le_log_iff_exp_le h0).2 h, h0, h1⟩
    rw [hset, Real.volume_Ico]
  · push Not at hx
    have hset : (fun u => -μ * log u) ⁻¹' Set.Iic x ∩ Set.Ioo 0 1 = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨h, h0, h1⟩
      have := log_neg h0 h1
      nlinarith
    rw [hset, measure_empty, ENNReal.ofReal_zero]

/-- The tail of the exponential law with rate `r`. -/
theorem expMeasure_real_Ioi {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    (expMeasure r).real (Set.Ioi x) = exp (-(r * x)) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    cdf_expMeasure_eq hr, ite_eq_left hx]
  ring

/-- The exponential law is memoryless: `Pr(X > s + t) = Pr(X > s) Pr(X > t)`. -/
theorem expMeasure_memoryless {r s t : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (expMeasure r).real (Set.Ioi (s + t)) =
      (expMeasure r).real (Set.Ioi s) * (expMeasure r).real (Set.Ioi t) := by
  rw [expMeasure_real_Ioi hr (add_nonneg hs ht), expMeasure_real_Ioi hr hs,
    expMeasure_real_Ioi hr ht, ← exp_add]
  congr 1
  ring

/-- The exponential law is memoryless: `Pr(X > s + t | X > s) = Pr(X > t)`. -/
theorem expMeasure_memoryless_div {r s t : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (expMeasure r).real (Set.Ioi (s + t) ∩ Set.Ioi s) / (expMeasure r).real (Set.Ioi s) =
      (expMeasure r).real (Set.Ioi t) := by
  have hne : (expMeasure r).real (Set.Ioi s) ≠ 0 := by
    rw [expMeasure_real_Ioi hr hs]
    exact (exp_pos _).ne'
  rw [Set.inter_eq_left.2 (Set.Ioi_subset_Ioi (by linarith)), expMeasure_memoryless hr hs ht,
    mul_div_cancel_left₀ _ hne]

/-- The exponential density with rate `r` has mean `1 / r`. -/
theorem integral_mul_exponentialPDFReal {r : ℝ} (hr : 0 < r) :
    ∫ x in Set.Ioi 0, x * exponentialPDFReal r x = 1 / r := by
  have hpdf : Set.EqOn (fun x => x * exponentialPDFReal r x)
      (fun x => r * (x ^ ((2 : ℝ) - 1) * exp (-(r * x)))) (Set.Ioi 0) := by
    intro x hx
    simp only
    rw [exponentialPDFReal, gammaPDFReal, ite_eq_left (le_of_lt hx)]
    simp only [rpow_one, Gamma_one, div_one, sub_self, rpow_zero, mul_one]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpdf, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2) hr, Real.Gamma_two,
    Real.rpow_two, mul_one, one_div, sq, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

/-! ### Integer laws -/

/-- `⌈ln U / ln(1 - p)⌉` is geometric: it equals `n + 1` with probability `(1 - p)^n p`. -/
theorem volume_geom_ceil {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    volume (Set.Ioo (0 : ℝ) 1 ∩ {u | ⌈log u / log (1 - p)⌉ = (n : ℤ) + 1}) =
      ENNReal.ofReal ((1 - p) ^ n * p) := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hl : log (1 - p) < 0 := log_neg hq0 hq1
  have hset : Set.Ioo (0 : ℝ) 1 ∩ {u | ⌈log u / log (1 - p)⌉ = (n : ℤ) + 1} =
      Set.Ico ((1 - p) ^ (n + 1)) ((1 - p) ^ n) := by
    ext u
    have hc : (((n : ℤ) + 1 : ℤ) : ℝ) - 1 = n := by simp
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq, Set.mem_Ico, Int.ceil_eq_iff, hc,
      lt_div_iff_of_neg hl, div_le_iff_of_neg hl]
    have e0 : (n : ℝ) * log (1 - p) = log ((1 - p) ^ n) := (Real.log_pow _ _).symm
    have e1 : (((n : ℤ) + 1 : ℤ) : ℝ) * log (1 - p) = log ((1 - p) ^ (n + 1)) := by
      rw [Real.log_pow]
      norm_cast
    rw [e0, e1]
    have hpow : (1 - p) ^ n ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hpos : 0 < (1 - p) ^ (n + 1) := pow_pos hq0 _
    constructor
    · rintro ⟨⟨h0, _⟩, h2, h3⟩
      exact ⟨(log_le_log_iff hpos h0).1 h3, (log_lt_log_iff h0 (pow_pos hq0 _)).1 h2⟩
    · rintro ⟨h2, h3⟩
      have h0 : 0 < u := hpos.trans_le h2
      exact ⟨⟨h0, h3.trans_le hpow⟩, (log_lt_log_iff h0 (pow_pos hq0 _)).2 h3,
        (log_le_log_iff hpos h0).2 h2⟩
  rw [hset, Real.volume_Ico]
  congr 1
  ring

/-- The geometric probabilities add up to 1. -/
theorem hasSum_geom_prob {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun n : ℕ => (1 - p) ^ n * p) 1 := by
  have h := (hasSum_geometric_of_lt_one (r := 1 - p) (by linarith) (by linarith)).mul_right p
  convert h using 1
  rw [sub_sub_cancel, inv_mul_cancel₀ hp0.ne']

/-- The distribution function of the geometric law at an integer `N`: the values `1, ..., N` have
total probability `1 - (1 - p)^N`. -/
theorem geom_cdf_Icc (p : ℝ) (N : ℕ) :
    -- `n ≥ 1` on `Icc 1 N`, so `n - 1` does not truncate
    ∑ n ∈ Icc 1 N, (1 - p) ^ (n - 1) * p = 1 - (1 - p) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
    ring

/-- The generating function of the geometric law. -/
theorem hasSum_geom_pgf {p z : ℝ} (hz : |(1 - p) * z| < 1) :
    HasSum (fun n : ℕ => (1 - p) ^ n * p * z ^ (n + 1)) (p * z / (1 - (1 - p) * z)) := by
  have h := (hasSum_geometric_of_abs_lt_one hz).mul_left (p * z)
  convert h using 1
  · funext n
    rw [mul_pow]
    ring
  · rw [div_eq_mul_inv]

/-- The geometric law has mean `1 / p`. -/
theorem hasSum_geom_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * ((1 - p) ^ n * p)) (1 / p) := by
  have hr : ‖1 - p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hr).mul_right p
  convert h using 1
  · funext n
    rw [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
    ring
  · rw [sub_sub_cancel]
    field_simp

/-- The second moment of the geometric law is `(2 - p) / p²`. -/
theorem hasSum_geom_second {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * ((1 - p) ^ n * p)) ((2 - p) / p ^ 2) := by
  have hr : ‖1 - p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have h2 := ((hasSum_choose_mul_geometric_of_norm_lt_one 2 hr).mul_right p).mul_left 2
  have h := h2.sub (hasSum_geom_mean hp0 hp1)
  convert h using 1
  · funext n
    rw [Nat.cast_choose_two]
    push_cast
    ring
  · rw [sub_sub_cancel]
    field_simp
    ring

/-- The geometric law has variance `(1 - p) / p²`. -/
theorem hasSum_geom_var {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1 - 1 / p) ^ 2 * ((1 - p) ^ n * p)) ((1 - p) / p ^ 2) := by
  have h := ((hasSum_geom_second hp0 hp1).sub ((hasSum_geom_mean hp0 hp1).mul_left (2 / p))).add
    ((hasSum_geom_prob hp0 hp1).mul_left (1 / p ^ 2))
  convert h using 1
  · funext n
    ring
  · field_simp
    ring

/-- Two independent geometric deviates `N₁ = i + 1` and `N₂ = j + 1` with `i + j = n` give
`N₁ + N₂ - 1 = n + 1` with probability `(n + 1) p² (1 - p)^n`. -/
theorem geom_convolution (p : ℝ) (n : ℕ) :
    ∑ x ∈ antidiagonal n, ((1 - p) ^ x.1 * p) * ((1 - p) ^ x.2 * p) =
      (n + 1) * p ^ 2 * (1 - p) ^ n := by
  have h : ∀ x ∈ antidiagonal n, ((1 - p) ^ x.1 * p) * ((1 - p) ^ x.2 * p) =
      p ^ 2 * (1 - p) ^ n := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [← hx, pow_add]
    ring
  rw [sum_congr rfl h, sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  push_cast
  ring

/-! ### Bits from a chain of `or` and `and` -/

/-- The bit `x 0 ∘₀ (x 1 ∘₁ (... ∘ x n))`, where `∘ᵢ` is `or` when `o i` holds and `and`
otherwise. -/
def orAnd : (n : ℕ) → (Fin n → Bool) → (Fin (n + 1) → Bool) → Bool
  | 0, _, x => x 0
  | n + 1, o, x =>
    if o 0 then (x 0 || orAnd n (Fin.tail o) (Fin.tail x))
    else (x 0 && orAnd n (Fin.tail o) (Fin.tail x))

/-- The number of the `2^(n + 1)` inputs on which the chain gives 1. -/
def orAndCount (n : ℕ) (o : Fin n → Bool) : ℕ :=
  ∑ x : Fin (n + 1) → Bool, if orAnd n o x then 1 else 0

theorem orAndCount_succ (n : ℕ) (o : Fin (n + 1) → Bool) :
    orAndCount (n + 1) o = (if o 0 then 2 ^ (n + 1) else 0) + orAndCount n (Fin.tail o) := by
  rw [orAndCount, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [Fin.consEquiv_apply, orAnd, Fin.cons_zero, Fin.tail_cons]
  cases o 0 <;> simp [orAndCount]

theorem orAndCount_eq (n : ℕ) (o : Fin n → Bool) :
    -- `i < n`, so `n - i` does not truncate
    orAndCount n o = ∑ i : Fin n, (if o i then 2 ^ (n - i) else 0) + 1 := by
  induction n with
  | zero =>
    rw [orAndCount, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp [orAnd]
  | succ n ih =>
    rw [orAndCount_succ, ih, Fin.sum_univ_succ]
    simp only [Fin.tail, Fin.val_zero, Fin.val_succ, Nat.sub_zero, Nat.add_sub_add_right]
    ring_nf
    rfl

/-- The probability that the chain gives 1 when the bits are independent and fair. -/
def orAndProb (n : ℕ) (o : Fin n → Bool) : ℚ := orAndCount n o / 2 ^ (n + 1)

/-- Exercise 25: the probability has the binary digits `o 0, o 1, ..., o (n - 1), 1`. -/
theorem orAndProb_eq (n : ℕ) (o : Fin n → Bool) :
    orAndProb n o = ∑ i : Fin n, (if o i then 1 / 2 ^ ((i : ℕ) + 1) else 0) + 1 / 2 ^ (n + 1) := by
  rw [orAndProb, orAndCount_eq]
  push_cast
  rw [add_div, sum_div]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
    congr 1
    have := i.isLt
    omega
  · simp

/-- `X₁ | (X₂ & (X₃ | (X₄ & X₅)))` gives 1 on 16 + 4 + 1 = 21 of its 32 input patterns. -/
theorem orAndCount_example : orAndCount 4 ![true, false, true, false] = 21 := by
  rw [orAndCount_eq]
  decide +kernel

/-- Exercise 25: a bit of `X₁ | (X₂ & (X₃ | (X₄ & X₅)))` is 1 with probability `21 / 32`. -/
theorem orAndProb_example : orAndProb 4 ![true, false, true, false] = 21 / 32 := by
  rw [orAndProb, orAndCount_example]
  norm_num

end TAOCP.S3_4_1
