/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_7.Ex3

/-! # Exercise 1.2.7-3: a solution

Put `q = 2^(1-r)`, so `0 < q < 1`. The terms `1/(2k)^r` and `1/(2k+1)^r` are both at most `1/(2k)^r = (q/2)/k^r`, so `H_(2m+1)^(r) ≤ 1 + q H_m^(r)`. A strong induction on `n` then gives `H_n^(r) ≤ 1/(1-q)`.
-/

namespace TAOCP.S1_2_7.Ex3

theorem hpow_succ (r : ℝ) (n : ℕ) : hpow r (n + 1) = hpow r n + 1 / ((n + 1 : ℕ) : ℝ) ^ r := by
  rw [hpow, hpow, Finset.sum_Icc_succ_top (by omega)]

theorem hpow_mono (r : ℝ) (n : ℕ) : hpow r n ≤ hpow r (n + 1) := by
  rw [hpow_succ]
  have : 0 ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ r := by positivity
  linarith

/-- Two consecutive terms after `1` are bounded by one term of the half sum. -/
theorem pair_le (r : ℝ) (hr : 1 < r) (k : ℕ) (hk : 1 ≤ k) :
    1 / ((2 * k : ℕ) : ℝ) ^ r + 1 / ((2 * k + 1 : ℕ) : ℝ) ^ r ≤ (2 : ℝ) ^ (1 - r) * (1 / (k : ℝ) ^ r) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : ((2 * k : ℕ) : ℝ) = 2 * k := by push_cast; ring
  have h2 : 1 / ((2 * k + 1 : ℕ) : ℝ) ^ r ≤ 1 / ((2 * k : ℕ) : ℝ) ^ r := by
    apply one_div_le_one_div_of_le
    · rw [h1]; positivity
    · apply Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by linarith)
  have h3 : 1 / ((2 * k : ℕ) : ℝ) ^ r = (2 : ℝ) ^ (-r) * (1 / (k : ℝ) ^ r) := by
    rw [h1, Real.mul_rpow (by norm_num) hk'.le, Real.rpow_neg (by norm_num)]
    field_simp
  have h4 : (2 : ℝ) ^ (1 - r) = 2 * (2 : ℝ) ^ (-r) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]
  rw [h4]
  linarith

/-- `H_(2m+1)^(r) ≤ 1 + q H_m^(r)`. -/
theorem odd_le (r : ℝ) (hr : 1 < r) (m : ℕ) :
    hpow r (2 * m + 1) ≤ 1 + (2 : ℝ) ^ (1 - r) * hpow r m := by
  induction m with
  | zero => simp [hpow]
  | succ m ih =>
    have e : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by ring
    rw [e, hpow_succ r (2 * m + 1 + 1), hpow_succ r (2 * m + 1), hpow_succ r m]
    have hp := pair_le r hr (m + 1) (by omega)
    have e1 : ((2 * m + 1 + 1 : ℕ) : ℝ) = ((2 * (m + 1) : ℕ) : ℝ) := by push_cast; ring
    have e2 : ((2 * m + 1 + 1 + 1 : ℕ) : ℝ) = ((2 * (m + 1) + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e1, e2]
    nlinarith

/-- The solution of exercise 1.2.7-3. -/
theorem solved : statement := by
  intro r hr n
  have hq0 : 0 < (2 : ℝ) ^ (1 - r) := by positivity
  have hq1 : (2 : ℝ) ^ (1 - r) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hpos : 0 < 1 - (2 : ℝ) ^ (1 - r) := by linarith
  have hB : 1 + (2 : ℝ) ^ (1 - r) * answer r = answer r := by
    rw [answer]
    field_simp
    ring
  have hA1 : 1 ≤ answer r := by
    rw [answer, le_div_iff₀ hpos]
    linarith
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
    · rcases Nat.eq_zero_or_pos m with h0 | hm0
      · subst h0
        subst hm
        have : hpow r (2 * 0) = 0 := by simp [hpow]
        rw [this]
        linarith
      · have h1 := hpow_mono r (2 * m)
        have h2 := odd_le r hr m
        have h3 := ih m (by omega)
        subst hm
        nlinarith
    · have h2 := odd_le r hr m
      have h3 := ih m (by omega)
      subst hm
      nlinarith

end TAOCP.S1_2_7.Ex3
