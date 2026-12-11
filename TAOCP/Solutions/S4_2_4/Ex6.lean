/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_4.Ex6

namespace TAOCP.S4_2_4.Ex6

open MeasureTheory Real Set

theorem solved : statement := by
  intro μ _ h k hk
  have hset : {x | (1 / 2 : ℝ) ^ (k + 1) ≤ frac 16 x ∧ frac 16 x < (1 / 2) ^ k} =
      {x | 16 * (1 / 2 : ℝ) ^ (k + 1) ≤ 16 * frac 16 x ∧ 16 * frac 16 x < 16 * (1 / 2) ^ k} := by
    ext x
    simp only [mem_ofPred_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hr : 1 ≤ 16 * (1 / 2 : ℝ) ^ (k + 1) := by
    interval_cases k <;> norm_num
  have hk0 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  have hrs : 16 * (1 / 2 : ℝ) ^ (k + 1) ≤ 16 * (1 / 2) ^ k := by
    rw [pow_succ]
    linarith
  have hs : 16 * (1 / 2 : ℝ) ^ k ≤ 16 := by
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  rw [hset, h.prob_Ico (by norm_num) hr hrs hs,
    ← logb_div (x := 16 * (1 / 2 : ℝ) ^ k) (y := 16 * (1 / 2 : ℝ) ^ (k + 1)) (by positivity)
      (by positivity)]
  have hq : 16 * (1 / 2 : ℝ) ^ k / (16 * (1 / 2) ^ (k + 1)) = 2 := by
    rw [pow_succ]
    field_simp
  have hl : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
  rw [hq, logb, show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]
  field_simp
  norm_num

end TAOCP.S4_2_4.Ex6
