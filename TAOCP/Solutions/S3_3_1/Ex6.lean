/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_3_1.Ex6

namespace TAOCP.S3_3_1.Ex6

theorem solved : statement := by
  intro α _ p X x n hp0 hp hn
  classical
  intro F
  have hFA : F = ∑ a ∈ Finset.univ.filter (fun a => X a ≤ x), p a := rfl
  clear_value F
  have he : ∀ ω : Fin n → α, empirical (fun i => X (ω i)) x =
      (countIn (Finset.univ.filter fun a => X a ≤ x) ω : ℝ) / n := by
    intro ω
    simp only [empirical, countIn, Finset.mem_filter, Finset.mem_univ, true_and]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hq0 : 0 ≤ F := hFA ▸ Finset.sum_nonneg fun a _ => hp0 a
  have hq1 : F ≤ 1 := by
    rw [hFA, ← hp]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a _ _ => hp0 a
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · have hb := prob_countIn_eq hp (Finset.univ.filter fun a => X a ≤ x) n s
    rw [← hFA] at hb
    rw [← hb]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [he, div_left_inj₀ hn', Nat.cast_inj]
  · have hm := mean_countIn hp (Finset.univ.filter fun a => X a ≤ x) n
    rw [← hFA] at hm
    simp only [he, div_mul_eq_mul_div, ← Finset.sum_div, hm]
    exact mul_div_cancel_left₀ F hn'
  · have hv := var_countIn hp (Finset.univ.filter fun a => X a ≤ x) n
    rw [← hFA] at hv
    have h : ∀ ω : Fin n → α, (empirical (fun i => X (ω i)) x - F) ^ 2 * weight p ω =
        ((countIn (Finset.univ.filter fun a => X a ≤ x) ω : ℝ) - n * F) ^ 2 * weight p ω /
          n ^ 2 := by
      intro ω
      have h1 : (countIn (Finset.univ.filter fun a => X a ≤ x) ω : ℝ) / n - F =
          ((countIn (Finset.univ.filter fun a => X a ≤ x) ω : ℝ) - n * F) / n := by
        rw [eq_div_iff hn', sub_mul, div_mul_cancel₀ _ hn']
        ring
      rw [he, h1, div_pow]
      ring
    rw [Finset.sum_congr rfl fun ω _ => h ω, ← Finset.sum_div, hv,
      Real.sq_sqrt (div_nonneg (mul_nonneg hq0 (by linarith)) (Nat.cast_nonneg n)), pow_two,
      mul_assoc, mul_div_mul_left _ _ hn']

end TAOCP.S3_3_1.Ex6
