/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_1_2

/-!
# Section 3.2.1.1: choice of modulus

This file proves the identities behind the choice of the modulus of a linear congruential sequence.

* Low-order digits: if `d ∣ m`, the sequence taken modulo `d` is again a linear congruential sequence with the same multiplier and increment (`lcg_mod_dvd`). The least significant bit is eventually alternating or constant when `m` is even (`lcg_mod_two_add_two`).
* The words `w ± 1`: with `x = q * w + r` one has `x ≡ r - q` modulo `w + 1` and `x ≡ r + q` modulo `w - 1` (`modEq_succ_of_divmod`, `modEq_pred_of_divmod`). The conditional correction of program (2) is proved to return `a * x mod (w + 1)` for `a, x ≤ w` (`mulModSucc_eq`), and the analogue for `w - 1` (exercise 8) is `mulModPred_eq`.
* Multiplication without overflow (exercise 9): with `m = a * q + r` and `r < q` the number `a * (x mod q) - r * ⌊x / q⌋` is congruent to `a * x`, both terms lie below `m` when `a ^ 2 ≤ m`, and one correction by `m` gives `a * x mod m` (`schrage_eq`).
* Decimal word rotation (exercise 12 a and b): multiplication by `10` and by `999999900` modulo `9999998999` (`mul_ten_mod`, `mul_inv_ten_mod`).
* Two entries of Table 1 as checked factorizations.

Left out: the MIX programs and their timings, exercises 1 to 8 and 10 to 14 (programs and discussions), and the analysis of Table 1 as a whole.
-/

namespace TAOCP.S3_2_1_1

open TAOCP.S3_2_1_2 (lcg)

/-- The sequence modulo a divisor `d` of `m` is the linear congruential sequence modulo `d` that starts at `x₀ mod d`, with the same multiplier and increment (equation (4) of the text). -/
theorem lcg_mod_dvd (m a c x₀ d : ℕ) (hd : d ∣ m) (n : ℕ) :
    lcg m a c x₀ n % d = lcg d a c (x₀ % d) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lcg]
    rw [Nat.mod_mod_of_dvd _ hd, ← ih]
    exact ((Nat.mod_modEq _ _).symm.mul_left a).add_right c

/-- The map `y ↦ (a * y + c) mod 2` applied three times equals its single application. -/
theorem step_two_thrice (a c z : ℕ) :
    (a * ((a * ((a * z + c) % 2) + c) % 2) + c) % 2 = (a * z + c) % 2 := by
  have key : ∀ a c z : ℕ, (a * z + c) % 2 = ((a % 2) * (z % 2) + c % 2) % 2 := by
    intro a c z
    simp [Nat.add_mod, Nat.mul_mod]
  rw [key a c ((a * ((a * z + c) % 2) + c) % 2), key a c ((a * z + c) % 2), key a c z]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
  rcases Nat.mod_two_eq_zero_or_one z with hz | hz <;>
  simp [ha, hc, hz]

/-- When `m` is even, the least significant bit of the sequence satisfies `X (n + 2) ≡ X n` modulo `2` for all `n ≥ 1`: it is constant or strictly alternating from the second term on. -/
theorem lcg_mod_two_add_two (m a c x₀ : ℕ) (hm : 2 ∣ m) (n : ℕ) (hn : 1 ≤ n) :
    lcg m a c x₀ (n + 2) % 2 = lcg m a c x₀ n % 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [lcg_mod_dvd m a c x₀ 2 hm, lcg_mod_dvd m a c x₀ 2 hm]
  show (a * ((a * ((a * lcg 2 a c (x₀ % 2) k + c) % 2) + c) % 2) + c) % 2 =
    (a * lcg 2 a c (x₀ % 2) k + c) % 2
  exact step_two_thrice a c _

/-- The residues of a product split in the radix `w`: if `x = q * w + r` then `x ≡ r - q` modulo `w + 1`. -/
theorem modEq_succ_of_divmod (w x : ℕ) :
    (x : ℤ) ≡ ((x % w : ℕ) : ℤ) - ((x / w : ℕ) : ℤ) [ZMOD (w : ℤ) + 1] := by
  have h := Nat.div_add_mod x w
  rw [Int.modEq_iff_dvd]
  refine ⟨-((x / w : ℕ) : ℤ), ?_⟩
  have h' : (w : ℤ) * ((x / w : ℕ) : ℤ) + ((x % w : ℕ) : ℤ) = x := by exact_mod_cast h
  linear_combination h'

/-- If `x = q * w + r` then `x ≡ r + q` modulo `w - 1`. The modulus is read in `ℤ`, so nothing truncates. -/
theorem modEq_pred_of_divmod (w x : ℕ) :
    (x : ℤ) ≡ ((x % w : ℕ) : ℤ) + ((x / w : ℕ) : ℤ) [ZMOD (w : ℤ) - 1] := by
  have h := Nat.div_add_mod x w
  rw [Int.modEq_iff_dvd]
  refine ⟨-((x / w : ℕ) : ℤ), ?_⟩
  have h' : (w : ℤ) * ((x / w : ℕ) : ℤ) + ((x % w : ℕ) : ℤ) = x := by exact_mod_cast h
  linear_combination h'

/-- Two integers in `[0, k)` that are congruent modulo `k` are equal. -/
theorem eq_of_modEq_of_lt {u v k : ℤ} (hu0 : 0 ≤ u) (huk : u < k) (hv0 : 0 ≤ v) (hvk : v < k)
    (h : u ≡ v [ZMOD k]) : u = v := by
  have := h
  unfold Int.ModEq at this
  rwa [Int.emod_eq_of_lt hu0 huk, Int.emod_eq_of_lt hv0 hvk] at this

/-- Program (2) of the text on integers: with `a * x = q * w + r`, compute `t = r - q` and add `w + 1` when `t < 0`. -/
def mulModSucc (w a x : ℕ) : ℤ :=
  let t : ℤ := ((a * x % w : ℕ) : ℤ) - ((a * x / w : ℕ) : ℤ)
  if 0 ≤ t then t else t + ((w : ℤ) + 1)

/-- Program (2) computes `a * x mod (w + 1)` when `a ≤ w` and `x ≤ w`. -/
theorem mulModSucc_eq (w a x : ℕ) (hw : 0 < w) (ha : a ≤ w) (hx : x ≤ w) :
    mulModSucc w a x = ((a * x % (w + 1) : ℕ) : ℤ) := by
  have hq : a * x / w ≤ w := by
    apply Nat.div_le_of_le_mul
    nlinarith
  have hr : a * x % w < w := Nat.mod_lt _ hw
  have hqZ : ((a * x / w : ℕ) : ℤ) ≤ w := by exact_mod_cast hq
  have hrZ : ((a * x % w : ℕ) : ℤ) < w := by exact_mod_cast hr
  have hq0 : (0 : ℤ) ≤ ((a * x / w : ℕ) : ℤ) := by positivity
  have hr0 : (0 : ℤ) ≤ ((a * x % w : ℕ) : ℤ) := by positivity
  have hltZ : ((a * x % (w + 1) : ℕ) : ℤ) < (w : ℤ) + 1 := by exact_mod_cast Nat.mod_lt (a * x) (by omega : 0 < w + 1)
  have hmod := modEq_succ_of_divmod w (a * x)
  have hlt : a * x % (w + 1) < w + 1 := Nat.mod_lt _ (by omega)
  have hc : ((a * x : ℕ) : ℤ) ≡ ((a * x % (w + 1) : ℕ) : ℤ) [ZMOD (w : ℤ) + 1] := by
    have := (Nat.mod_modEq (a * x) (w + 1)).symm
    have := (Int.natCast_modEq_iff (a := a * x) (b := a * x % (w + 1)) (n := w + 1)).2 this
    exact_mod_cast this
  unfold mulModSucc
  simp only []
  split_ifs with h0
  · refine eq_of_modEq_of_lt h0 (by omega) (by positivity) hltZ (hmod.symm.trans hc)
  · refine eq_of_modEq_of_lt (by omega) (by omega) (by positivity) hltZ ?_
    refine Int.ModEq.trans ?_ (hmod.symm.trans hc)
    exact (Int.modEq_iff_dvd.2 ⟨1, by ring⟩).symm

/-- The analogue of program (2) for the modulus `w - 1` (exercise 8): with `a * x = q * w + r`, form `t = q + r` and subtract `w - 1` once when `t ≥ w - 1`. The subtraction `t - (w - 1)` is made only when `w - 1 ≤ t`, so it does not truncate. -/
def mulModPred (w a x : ℕ) : ℕ :=
  let t := a * x % w + a * x / w
  if w - 1 ≤ t then t - (w - 1) else t

/-- The reduction modulo `w - 1` gives `a * x mod (w - 1)` when `w ≥ 2` and `a, x ≤ w - 1`. Here `w - 1` is natural subtraction with `w ≥ 2`, so it does not truncate. -/
theorem mulModPred_eq (w a x : ℕ) (hw : 2 ≤ w) (ha : a + 1 ≤ w) (hx : x + 1 ≤ w) :
    mulModPred w a x = a * x % (w - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  have hk : 0 < k := by omega
  simp only [Nat.add_sub_cancel]
  have h := Nat.div_add_mod (a * x) (k + 1)
  have hr : a * x % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
  have h2 : a * x ≤ k * k := by nlinarith
  generalize hq' : a * x / (k + 1) = q at *
  generalize hr' : a * x % (k + 1) = r at *
  have hq : q < k := by
    by_contra hcon
    have hcon' : k ≤ q := by omega
    have := Nat.mul_le_mul_left (k + 1) hcon'
    nlinarith
  have hax : a * x = (r + q) + k * q := by nlinarith
  have hmod : a * x % k = (r + q) % k := by
    rw [hax]; exact Nat.add_mul_mod_self_left _ _ _
  unfold mulModPred
  simp only [hq', hr', Nat.add_sub_cancel]
  rw [hmod]
  split_ifs with hc
  · rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- The first term of the method of exercise 9: `a * (x mod q) - r * ⌊x / q⌋` with `q = ⌊m / a⌋` and `r = m mod a`, as an integer. -/
def schrageT (m a x : ℕ) : ℤ :=
  (a : ℤ) * ((x % (m / a) : ℕ) : ℤ) - ((m % a : ℕ) : ℤ) * ((x / (m / a) : ℕ) : ℤ)

/-- The method of exercise 9 (b): `schrageT`, with `m` added when it is negative. -/
def schrage (m a x : ℕ) : ℤ :=
  if schrageT m a x < 0 then schrageT m a x + m else schrageT m a x

/-- Exercise 9 (a). For `q = ⌊m / a⌋`, `a * (x - x mod q) = ⌊x / q⌋ * (m - m mod a)`. Both differences are of a number and its remainder, so neither truncates. -/
theorem schrage_identity (m a x : ℕ) :
    a * (x - x % (m / a)) = x / (m / a) * (m - m % a) := by
  have h1 := Nat.div_add_mod x (m / a)
  have h2 := Nat.div_add_mod m a
  have e1 : x - x % (m / a) = (m / a) * (x / (m / a)) := by omega
  have e2 : m - m % a = a * (m / a) := by omega
  rw [e1, e2]
  ring

/-- The number `a * x` is congruent modulo `m` to `a * (x mod q) - r * ⌊x / q⌋`. -/
theorem schrageT_modEq (m a x : ℕ) :
    ((a * x : ℕ) : ℤ) ≡ schrageT m a x [ZMOD m] := by
  have h1 := Nat.div_add_mod x (m / a)
  have h2 := Nat.div_add_mod m a
  have h1' : ((m / a : ℕ) : ℤ) * ((x / (m / a) : ℕ) : ℤ) + ((x % (m / a) : ℕ) : ℤ) = x := by
    exact_mod_cast h1
  have h2' : (a : ℤ) * ((m / a : ℕ) : ℤ) + ((m % a : ℕ) : ℤ) = m := by exact_mod_cast h2
  rw [Int.modEq_iff_dvd]
  refine ⟨-((x / (m / a) : ℕ) : ℤ), ?_⟩
  unfold schrageT
  rw [Nat.cast_mul]
  linear_combination (a : ℤ) * h1' - ((x / (m / a) : ℕ) : ℤ) * h2'

/-- Exercise 9 (b). Let `0 < a`, `a ^ 2 ≤ m` and `x < m`. Then both terms `a * (x mod q)` and `r * ⌊x / q⌋` of the method are below `m`, so no number above `m` in absolute value occurs, and the corrected result is `a * x mod m`. -/
theorem schrage_eq (m a x : ℕ) (ha : 0 < a) (ham : a * a ≤ m) (hx : x < m) :
    a * (x % (m / a)) < m ∧ (m % a) * (x / (m / a)) < m ∧
      schrage m a x = ((a * x % m : ℕ) : ℤ) := by
  have hm : 0 < m := by nlinarith
  have hqa : a ≤ m / a := (Nat.le_div_iff_mul_le ha).2 ham
  have hr : m % a < a := Nat.mod_lt _ ha
  have hq0 : 0 < m / a := by omega
  have h2 := Nat.div_add_mod m a
  have hxq : x % (m / a) < m / a := Nat.mod_lt _ hq0
  have hA : a * (x % (m / a)) < m := by
    have : a * (x % (m / a)) < a * (m / a) := Nat.mul_lt_mul_of_pos_left hxq ha
    omega
  have hxd : x / (m / a) ≤ a := by
    have : x / (m / a) < a + 1 := by
      rw [Nat.div_lt_iff_lt_mul hq0]
      nlinarith
    omega
  have hB : (m % a) * (x / (m / a)) < m := by
    have : (m % a) * (x / (m / a)) ≤ (m % a) * a := Nat.mul_le_mul_left _ hxd
    have : (m % a) * a < a * a := Nat.mul_lt_mul_of_pos_right hr ha
    omega
  refine ⟨hA, hB, ?_⟩
  have hmod := schrageT_modEq m a x
  have hlt : a * x % m < m := Nat.mod_lt _ hm
  have hc : ((a * x : ℕ) : ℤ) ≡ ((a * x % m : ℕ) : ℤ) [ZMOD m] := by
    have := (Nat.mod_modEq (a * x) m).symm
    exact (Int.natCast_modEq_iff).2 this
  have hA' : ((a * (x % (m / a)) : ℕ) : ℤ) < m := by exact_mod_cast hA
  have hB' : (((m % a) * (x / (m / a)) : ℕ) : ℤ) < m := by exact_mod_cast hB
  have hT : schrageT m a x = ((a * (x % (m / a)) : ℕ) : ℤ) - (((m % a) * (x / (m / a)) : ℕ) : ℤ) := by
    unfold schrageT; push_cast; ring
  have hA0 : (0 : ℤ) ≤ ((a * (x % (m / a)) : ℕ) : ℤ) := by positivity
  have hB0 : (0 : ℤ) ≤ (((m % a) * (x / (m / a)) : ℕ) : ℤ) := by positivity
  have hlt' : ((a * x % m : ℕ) : ℤ) < m := by exact_mod_cast hlt
  unfold schrage
  split_ifs with h0
  · refine eq_of_modEq_of_lt (by omega) (by omega) (by positivity) hlt' ?_
    refine Int.ModEq.trans ?_ (hmod.symm.trans hc)
    exact (Int.modEq_iff_dvd.2 ⟨1, by ring⟩).symm
  · exact eq_of_modEq_of_lt (by omega) (by omega) (by positivity) hlt' (hmod.symm.trans hc)

/-- Exercise 12 (a) in the digit form: multiplying a number by `10` modulo `9999998999 = 10 ^ 10 - 10 ^ 3 - 1` moves the leading digit `x / 10 ^ 9` to the units place with weight `1001`, since `10 ^ 10 ≡ 1001`. -/
theorem mul_ten_mod (x : ℕ) :
    10 * x % 9999998999 = (10 * (x % 10 ^ 9) + 1001 * (x / 10 ^ 9)) % 9999998999 := by
  omega

/-- Exercise 12 (b): multiplying by `999999900 = 10 ^ 9 - 100` divides by `10`: the units digit `x % 10` goes to the front with weight `999999900`, and the rest `x / 10` is shifted right. -/
theorem mul_inv_ten_mod (x : ℕ) :
    x * 999999900 % 9999998999 = (x / 10 + (x % 10) * 999999900) % 9999998999 := by
  omega

/-- The number `999999900` is the inverse of `10` modulo `9999998999`. -/
theorem ten_mul_inv_ten : 10 * 999999900 % 9999998999 = 1 := by norm_num

/-- Table 1: `2 ^ 35 - 1 = 31 * 71 * 127 * 122921`, all four factors prime. -/
theorem table_two_pow_35_sub_one :
    2 ^ 35 - 1 = 31 * 71 * 127 * 122921 ∧
      Nat.Prime 31 ∧ Nat.Prime 71 ∧ Nat.Prime 127 ∧ Nat.Prime 122921 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Table 1: `2 ^ 32 + 1 = 641 * 6700417`, both factors prime. -/
theorem table_two_pow_32_add_one :
    2 ^ 32 + 1 = 641 * 6700417 ∧ Nat.Prime 641 ∧ Nat.Prime 6700417 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end TAOCP.S3_2_1_1
