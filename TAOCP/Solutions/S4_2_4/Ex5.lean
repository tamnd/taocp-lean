/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_4.Ex5

namespace TAOCP.S4_2_4.Ex5

open MeasureTheory Real Set

/-- On the top decade `[1 / 10, 1)` the fraction part of `x` is `x` itself. -/
theorem frac_eq_self {x : ℝ} (h1 : 1 / 10 ≤ x) (h2 : x < 1) : frac 10 x = x := by
  have hx : 0 < x := by linarith
  have hl1 : -1 ≤ logb 10 x := by
    rw [le_logb_iff_rpow_le (by norm_num) hx, rpow_neg_one]
    linarith
  have hl2 : logb 10 x < 0 := logb_neg (by norm_num) hx h2
  have hfl : ⌊logb 10 x⌋ = -1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  unfold frac
  rw [← Int.self_sub_floor, hfl,
    show logb 10 x - ((-1 : ℤ) : ℝ) - 1 = logb 10 x by push_cast; ring,
    rpow_logb (by norm_num) (by norm_num) hx]

/-- Multiplying by `10` does not change the fraction part. -/
theorem frac_ten_mul {x : ℝ} (hx : 0 < x) : frac 10 (10 * x) = frac 10 x := by
  unfold frac
  rw [logb_mul (by norm_num) hx.ne', logb_self_eq_one (by norm_num), add_comm,
    Int.fract_add_one]

theorem solved : statement := by
  rintro r ⟨hr1, hr10⟩
  set S : Set ℝ := {x | 10 * frac 10 x < r} with hSdef
  have hmf : Measurable (fun x : ℝ => frac 10 x) := by
    unfold frac
    exact measurable_const.pow ((measurable_fract.comp (measurable_logb 10)).sub_const 1)
  have hS : MeasurableSet S := measurableSet_lt (measurable_const.mul hmf) measurable_const
  set A : Set ℝ := S ∩ Ioo 0 1 with hAdef
  have hA : MeasurableSet A := hS.inter measurableSet_Ioo
  -- `A` is the top decade `[1 / 10, r / 10)` together with `A / 10`
  have hsplit : A = Ico (1 / 10) (r / 10) ∪ (fun x => 10 * x) ⁻¹' A := by
    ext x
    simp only [hAdef, hSdef, mem_union, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioo,
      mem_Ico]
    constructor
    · rintro ⟨h, h0, h1⟩
      by_cases hx : 1 / 10 ≤ x
      · left
        rw [frac_eq_self hx h1] at h
        exact ⟨hx, by linarith⟩
      · right
        replace hx := not_le.1 hx
        rw [frac_ten_mul h0]
        exact ⟨h, by linarith, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h, h0, h1⟩)
      · have h2' : x < 1 := by linarith
        refine ⟨?_, by linarith, h2'⟩
        rw [frac_eq_self h1 h2']
        linarith
      · have hx : 0 < x := by linarith
        rw [frac_ten_mul hx] at h
        exact ⟨h, hx, by linarith⟩
  have hdisj : Disjoint (Ico (1 / 10 : ℝ) (r / 10)) ((fun x => 10 * x) ⁻¹' A) := by
    refine Set.disjoint_left.2 (fun x h1 h2 => ?_)
    have h3 := h2.2.2
    have h4 := h1.1
    linarith
  have hfin : volume A ≠ ⊤ := by
    refine ((measure_mono inter_subset_right).trans_lt ?_).ne
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have e : volume A = ENNReal.ofReal (r / 10 - 1 / 10) + ENNReal.ofReal |10⁻¹| * volume A := by
    conv_lhs => rw [hsplit]
    rw [measure_union hdisj (hA.preimage (measurable_const.mul measurable_id)),
      Real.volume_Ico, Real.volume_preimage_mul_left (by norm_num)]
  have e' := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by positivity)] at e'
  have hu : unif S = volume A := by
    show volume.restrict (Ico 0 1) S = volume (S ∩ Ioo 0 1)
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm, Measure.restrict_apply hS]
  rw [measureReal_def, hu]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 10⁻¹)] at e'
  linarith

end TAOCP.S4_2_4.Ex5
