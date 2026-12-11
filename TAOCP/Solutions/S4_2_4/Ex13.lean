/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_4.Ex13

namespace TAOCP.S4_2_4.Ex13

open MeasureTheory Real Set

/-- For `X` and `Y` independent and uniform on `[0, 1)`, the event `X + Y ≥ 1` has probability
`1 / 2`. -/
theorem unif_prod_add_ge_one : (unif.prod unif).real {q : ℝ × ℝ | 1 ≤ q.1 + q.2} = 1 / 2 := by
  set T : Set (ℝ × ℝ) := {q | 1 ≤ q.1 + q.2} with hTdef
  have hT : MeasurableSet T := measurableSet_le measurable_const (measurable_fst.add measurable_snd)
  have hae : ∀ᵐ x ∂unif, x ∈ Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico
  have hI : ∫⁻ x, unif (Prod.mk x ⁻¹' T) ∂unif = ∫⁻ x, ENNReal.ofReal x ∂unif := by
    apply lintegral_congr_ae
    filter_upwards [hae] with x hx
    have hm : MeasurableSet {y : ℝ | 1 ≤ x + y} :=
      measurableSet_le measurable_const (measurable_const.add measurable_id)
    rw [unif_apply (S := Prod.mk x ⁻¹' T) hm]
    have : Prod.mk x ⁻¹' T ∩ Ico 0 1 = Ico (1 - x) 1 := by
      ext y
      simp only [hTdef, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ico]
      constructor
      · rintro ⟨h1, _, h3⟩
        exact ⟨by linarith, h3⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, by linarith [hx.2], h2⟩
    rw [this, Real.volume_Ico]
    congr 1
    ring
  have hint : ∫⁻ x, ENNReal.ofReal x ∂unif = ENNReal.ofReal (1 / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      show ∫ x in Ico (0 : ℝ) 1, x = 1 / 2
      rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one, integral_id]
      norm_num
    · exact (continuous_id.integrableOn_Icc).mono_set Ico_subset_Icc_self
    · filter_upwards [hae] with x hx using hx.1
  rw [measureReal_def, Measure.prod_apply hT, hI, hint, ENNReal.toReal_ofReal (by norm_num)]

theorem solved : statement := by
  intro b hb μ ρ _ _ hμ hρ
  have hb0 : 0 < b := by linarith
  have hT : MeasurableSet {q : ℝ × ℝ | 1 ≤ q.1 + q.2} :=
    measurableSet_le measurable_const (measurable_fst.add measurable_snd)
  have hm : Measurable (Prod.map (mant b) (mant b)) :=
    (measurable_mant b).prodMap (measurable_mant b)
  have hset : {p : ℝ × ℝ | 1 / b ≤ frac b p.1 * frac b p.2} =
      Prod.map (mant b) (mant b) ⁻¹' {q : ℝ × ℝ | 1 ≤ q.1 + q.2} := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, Prod.map_fst, Prod.map_snd]
    have e1 : frac b p.1 * frac b p.2 = b ^ (mant b p.1 + mant b p.2 - 2) := by
      unfold frac mant
      rw [← rpow_add hb0]
      congr 1
      ring
    rw [e1, one_div, ← rpow_neg_one, rpow_le_rpow_left_iff hb]
    constructor <;> intro h <;> linarith
  have e : (μ.prod ρ).map (Prod.map (mant b) (mant b)) = unif.prod unif := by
    rw [← Measure.map_prod_map μ ρ (measurable_mant b) (measurable_mant b)]
    rw [isLogLaw_iff hb] at hμ hρ
    exact congrArg₂ Measure.prod hμ hρ
  rw [hset, ← map_measureReal_apply hm hT, e, unif_prod_add_ge_one]

end TAOCP.S4_2_4.Ex13
