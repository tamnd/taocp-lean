/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_3_2.Ex17

open Finset

namespace TAOCP.S3_3_2.Ex17

theorem solved : statement := by
  intro n U V a b ha hb
  have hc : corr U V = (∑ k, a k * b k) / Real.sqrt ((∑ k, a k ^ 2) * ∑ k, b k ^ 2) := by
    rw [corr_eq_dev]
    simp only [← ha, ← hb]
  have hA0 : 0 ≤ ∑ k, a k ^ 2 := sum_nonneg fun k _ => sq_nonneg _
  have hB0 : 0 ≤ ∑ k, b k ^ 2 := sum_nonneg fun k _ => sq_nonneg _
  have hD2 := Real.sq_sqrt (mul_nonneg hA0 hB0)
  have hL := lagrange a b
  have hS : 0 ≤ 1 / 2 * ∑ j, ∑ k, (a k * b j - a j * b k) ^ 2 := by positivity
  have hND : (∑ k, a k * b k) ^ 2 ≤ Real.sqrt ((∑ k, a k ^ 2) * ∑ k, b k ^ 2) ^ 2 := by
    rw [hD2]
    linarith
  have hD : 0 ≤ Real.sqrt ((∑ k, a k ^ 2) * ∑ k, b k ^ 2) := Real.sqrt_nonneg _
  obtain ⟨h1, h2⟩ := abs_le_of_sq_le_sq' hND hD
  have bounds : -1 ≤ corr U V ∧ corr U V ≤ 1 := by
    rw [hc]
    rcases hD.eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]
      norm_num
    · exact ⟨by rw [le_div_iff₀ hpos]; linarith, by rw [div_le_iff₀ hpos]; linarith⟩
  refine ⟨hc, ⟨hND, bounds.1, bounds.2, by rw [hD2]; exact hL⟩, fun h => ?_⟩
  rw [hc] at h
  obtain ⟨hA, hk⟩ := collinear_of_corr a b h
  refine ⟨-(∑ k, a k * b k), ∑ k, a k ^ 2,
    (∑ k, a k ^ 2) * ((∑ j, V j) / n) - (∑ k, a k * b k) * ((∑ j, U j) / n), Or.inr hA,
    fun k => ?_⟩
  have := hk k
  rw [ha k, hb k] at this
  linear_combination this

end TAOCP.S3_3_2.Ex17
