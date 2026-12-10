/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_3_4.Ex10

namespace TAOCP.S3_3_4.Ex10

open TAOCP.S3_3_4

/-- If `2|d| ≤ Y`, `U Y = m² + d²` and `3 Y² < 4 m²`, then `2|d| ≤ U`. -/
theorem two_abs_le {U Y d m : ℤ} (hY : 0 < Y) (hd : 2 * |d| ≤ Y) (hL : U * Y = m ^ 2 + d ^ 2)
    (h43 : 3 * Y ^ 2 < 4 * m ^ 2) : 2 * |d| ≤ U := by
  have he : d ^ 2 = |d| ^ 2 := (sq_abs d).symm
  have h0 := abs_nonneg d
  by_contra hc
  push Not at hc
  have h1 : U * Y < 2 * |d| * Y := mul_lt_mul_of_pos_right hc hY
  nlinarith [mul_nonneg (show 0 ≤ Y - 2 * |d| by linarith) (show 0 ≤ 3 * Y - 2 * |d| by linarith)]

theorem solved : statement := by
  intro m a y₁ y₂ hm hg hy hlt
  have h43 : 3 * (y₁ ^ 2 + y₂ ^ 2) ^ 2 < 4 * m ^ 2 := by
    have hYr : (0 : ℝ) ≤ (y₁ : ℝ) ^ 2 + (y₂ : ℝ) ^ 2 := by positivity
    have hsq := pow_lt_pow_left₀ hlt hYr two_ne_zero
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    have : (3 : ℝ) * ((y₁ : ℝ) ^ 2 + (y₂ : ℝ) ^ 2) ^ 2 < 4 * (m : ℝ) ^ 2 := by linarith
    exact_mod_cast this
  have hb : y₁ * Int.gcdA y₁ y₂ + y₂ * Int.gcdB y₁ y₂ = 1 := by
    have := Int.gcd_eq_gcd_ab y₁ y₂
    rw [hg] at this
    exact_mod_cast this.symm
  generalize Int.gcdA y₁ y₂ = α at hb
  generalize Int.gcdB y₁ y₂ = β at hb
  -- The vector `(m β, -m α)` has determinant `m` with `y`; reduce it against `y`.
  have hd0 : det2 (y₁, y₂) (m * β, -(m * α)) = -m := by
    simp only [det2]
    linear_combination (-m) * hb
  have hYpos : 0 < dot2 (y₁, y₂) (y₁, y₂) :=
    dot2_pos_of_det (q := (m * β, -(m * α))) (by rw [hd0]; omega)
  have hdot := gaussStep_dot (y₁, y₂) (m * β, -(m * α)) hYpos
  have hdet := det2_gaussStep_right (y₁, y₂) (m * β, -(m * α))
  obtain ⟨u₁, u₂, hu⟩ : ∃ u₁ u₂ : ℤ, gaussStep (y₁, y₂) (m * β, -(m * α)) = (u₁, u₂) :=
    ⟨_, _, rfl⟩
  rw [hu] at hdot hdet
  rw [hd0] at hdet
  simp only [gaussStep, Prod.mk.injEq] at hu
  obtain ⟨hu₁, hu₂⟩ := hu
  generalize (2 * dot2 (y₁, y₂) (m * β, -(m * α)) + dot2 (y₁, y₂) (y₁, y₂)) /
    (2 * dot2 (y₁, y₂) (y₁, y₂)) = k at hu₁ hu₂
  simp only [dot2, det2] at hdot hdet hYpos
  have hdetm : u₁ * y₂ - u₂ * y₁ = m := by linear_combination (-1) * hdet
  have hcongU : m ∣ u₁ + a * u₂ := by
    obtain ⟨c, hc⟩ := hy
    exact ⟨β - a * α - k * c, by linear_combination (-1) * hu₁ - a * hu₂ - k * hc⟩
  have hL : (u₁ ^ 2 + u₂ ^ 2) * (y₁ ^ 2 + y₂ ^ 2) = m ^ 2 + (u₁ * y₁ + u₂ * y₂) ^ 2 := by
    rw [← hdetm]
    ring
  have hY : 0 < y₁ ^ 2 + y₂ ^ 2 := by nlinarith
  have hdY : 2 * |u₁ * y₁ + u₂ * y₂| ≤ y₁ ^ 2 + y₂ ^ 2 := by
    rw [show u₁ * y₁ + u₂ * y₂ = y₁ * u₁ + y₂ * u₂ by ring,
      show y₁ ^ 2 + y₂ ^ 2 = y₁ * y₁ + y₂ * y₂ by ring]
    exact hdot
  have hdU : 2 * |u₁ * y₁ + u₂ * y₂| ≤ u₁ ^ 2 + u₂ ^ 2 := two_abs_le hY hdY hL h43
  refine ⟨u₁, u₂, hcongU, hdetm, le_min hdU hdY,
    by nlinarith [sq_nonneg (u₁ * y₁ + u₂ * y₂)], ?_⟩
  have hspan := inSpan_iff_of_det (a := a) hm.ne' (p := (u₁, u₂)) (q := (y₁, y₂)) hcongU hy
    (by simp only [det2]; linarith)
  have hdu : dot2 (u₁, u₂) (y₁, y₂) = u₁ * y₁ + u₂ * y₂ := rfl
  have hdy : dot2 (y₁, y₂) (u₁, u₂) = u₁ * y₁ + u₂ * y₂ := by simp only [dot2]; ring
  have hnu : dot2 (u₁, u₂) (u₁, u₂) = u₁ ^ 2 + u₂ ^ 2 := by simp only [dot2]; ring
  have hny : dot2 (y₁, y₂) (y₁, y₂) = y₁ ^ 2 + y₂ ^ 2 := by simp only [dot2]; ring
  rcases le_or_gt (u₁ ^ 2 + u₂ ^ 2) (y₁ ^ 2 + y₂ ^ 2) with h | h
  · rw [min_eq_left h, ← hnu]
    refine nuSq_two_of_reduced hm.ne' hspan (by simp only [det2]; intro h0; linarith) ?_
    rw [Reduced, hdu, hnu, hny]
    exact ⟨hdU, h⟩
  · rw [min_eq_right h.le, ← hny]
    refine nuSq_two_of_reduced hm.ne' (fun z => inSpan_swap.trans (hspan z))
      (by simp only [det2]; intro h0; linarith) ?_
    rw [Reduced, hdy, hnu, hny]
    exact ⟨hdY, h.le⟩

end TAOCP.S3_3_4.Ex10
