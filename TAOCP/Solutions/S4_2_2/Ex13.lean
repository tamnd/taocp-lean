/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_2.Ex13

namespace TAOCP.S4_2_2.Ex13

open TAOCP.S4_2_1

/-- An integer `k` with `|k| ≤ b ^ p` is a `p`-digit floating point number. -/
theorem isFP_intCast {b p : ℕ} (hb : 1 < b) (hp : 1 ≤ p) {k : ℤ} (hk : |k| ≤ (b : ℤ) ^ p) :
    IsFP b p (k : ℝ) := by
  rcases hk.lt_or_eq with h | h
  · exact ⟨k, 0, h, by simp⟩
  have h1 : |(1 : ℤ)| < (b : ℤ) ^ p := by
    rw [abs_one]
    exact one_lt_pow₀ (by exact_mod_cast hb) (by omega)
  have h1' : |(-1 : ℤ)| < (b : ℤ) ^ p := by rwa [abs_neg]
  rcases (abs_eq (by positivity)).1 h with h2 | h2
  · exact ⟨1, p, h1, by rw [h2]; push_cast; simp⟩
  · exact ⟨-1, p, h1', by rw [h2]; push_cast; simp⟩

theorem solved : statement := by
  intro b p hb hp m n hn0 hn hm
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hbp : (0 : ℝ) < (b : ℝ) ^ p := pow_pos hb0 p
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn0
  constructor
  · rintro ⟨k, rfl⟩
    have hk1 : |k| ≤ |n * k| := by
      rw [abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg k) (Int.one_le_abs hn0)
    have hk : |k| ≤ (b : ℤ) ^ p := by
      have hb1 : (0 : ℤ) < b := by exact_mod_cast (by omega : 0 < b)
      have h2 : (2 : ℤ) ≤ b := by exact_mod_cast hb
      have : (b : ℤ) * |k| ≤ b * (b : ℤ) ^ p :=
        calc (b : ℤ) * |k| ≤ b * |n * k| := mul_le_mul_of_nonneg_left hk1 hb1.le
          _ ≤ 2 * (b : ℤ) ^ p := hm
          _ ≤ b * (b : ℤ) ^ p := mul_le_mul_of_nonneg_right h2 (pow_pos hb1 p).le
      exact le_of_mul_le_mul_left this hb1
    have hx : ((n * k : ℤ) : ℝ) / n = k := by
      rw [Int.cast_mul, mul_div_cancel_left₀ _ hnR]
    rw [fdiv, hx, roundTo_of_isFP hb (isFP_intCast hb hp hk)]
    exact Int.fract_intCast k
  · intro hf
    by_contra hnd
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hnd (dvd_zero n)
    have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm0
    have hx0 : (m : ℝ) / n ≠ 0 := div_ne_zero hmR hnR
    set k := ⌊fdiv b p (m : ℝ) n⌋ with hkdef
    have hk : fdiv b p (m : ℝ) n = k := by
      rw [Int.fract, sub_eq_zero] at hf
      exact hf
    have hlt : |fdiv b p (m : ℝ) n - m / n| < 1 / 2 * (b : ℝ) ^ (1 - (p : ℤ)) * |(m : ℝ) / n| :=
      abs_roundTo_sub_lt hb hp hx0
    rw [hk] at hlt
    have hn' : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 hnR
    have key : |(k : ℝ) * n - m| < 1 / 2 * (b : ℝ) ^ (1 - (p : ℤ)) * |(m : ℝ)| := by
      have e1 : (k : ℝ) * n - m = ((k : ℝ) - m / n) * n := by
        rw [sub_mul, div_mul_cancel₀ _ hnR]
      have e2 : 1 / 2 * (b : ℝ) ^ (1 - (p : ℤ)) * |(m : ℝ)| =
          1 / 2 * (b : ℝ) ^ (1 - (p : ℤ)) * |(m : ℝ) / n| * |(n : ℝ)| := by
        rw [abs_div, mul_assoc (1 / 2 * (b : ℝ) ^ (1 - (p : ℤ))),
          div_mul_cancel₀ _ hn'.ne']
      rw [e1, abs_mul, e2]
      exact mul_lt_mul_of_pos_right hlt hn'
    have one_le : (1 : ℝ) ≤ |(k : ℝ) * n - m| := by
      have hne : k * n - m ≠ 0 := by
        intro h
        exact hnd ⟨k, by linarith⟩
      have := Int.one_le_abs hne
      exact_mod_cast this
    have hz : (b : ℝ) ^ (1 - (p : ℤ)) = b / (b : ℝ) ^ p := by
      rw [zpow_sub₀ hb0.ne', zpow_one, zpow_natCast]
    have hm' : (b : ℝ) * |(m : ℝ)| ≤ 2 * (b : ℝ) ^ p := by exact_mod_cast hm
    rw [hz] at key
    have h3 : 1 / 2 * ((b : ℝ) / (b : ℝ) ^ p) * |(m : ℝ)| ≤ 1 := by
      rw [show 1 / 2 * ((b : ℝ) / (b : ℝ) ^ p) * |(m : ℝ)| = b * |(m : ℝ)| / (2 * (b : ℝ) ^ p)
        by ring]
      rw [div_le_one (by positivity)]
      exact hm'
    linarith

end TAOCP.S4_2_2.Ex13
