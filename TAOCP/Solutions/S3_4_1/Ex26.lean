/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_4_1.Ex26

namespace TAOCP.S3_4_1.Ex26

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- A Poisson law with a positive mean gives positive mass to every value. -/
theorem poissonMeasure_singleton_ne_zero {r : ℝ≥0} (hr : 0 < r) (n : ℕ) :
    poissonMeasure r {n} ≠ 0 := by
  intro h0
  have := poissonMeasure_real_singleton_pos n hr
  rw [measureReal_def, h0] at this
  simp at this

theorem solved : statement := by
  refine ⟨fun Ω _ P N₁ N₂ r₁ r₂ h h₁ h₂ => h.hasLaw_add_poissonMeasure h₁ h₂, ?_⟩
  intro Ω _ P _ N₁ N₂ r₁ r₂ hlt h h₁ h₂
  constructor
  · intro hD
    by_contra hr
    have hr2 : 0 < r₂ := pos_iff_ne_zero.2 hr
    have hr1 : 0 < r₁ := hr2.trans hlt
    -- the difference is never `-1` under a law carried from `ℕ`
    have hpre : (Nat.cast : ℕ → ℤ) ⁻¹' {-1} = ∅ := by
      ext n
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      omega
    have hzero : P ((fun ω => (N₁ ω : ℤ) - N₂ ω) ⁻¹' {-1}) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hD.aemeasurable (measurableSet_singleton _),
        hD.map_eq, Measure.map_apply measurable_from_nat (measurableSet_singleton _), hpre,
        measure_empty]
    -- but `N₁ = 0` and `N₂ = 1` happen together with positive probability
    have hsub : N₁ ⁻¹' {0} ∩ N₂ ⁻¹' {1} ⊆ (fun ω => (N₁ ω : ℤ) - N₂ ω) ⁻¹' {-1} := by
      intro ω hω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hω ⊢
      rw [hω.1, hω.2]
      norm_num
    have h01 : P (N₁ ⁻¹' {0} ∩ N₂ ⁻¹' {1}) ≠ 0 := by
      rw [h.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton 0)
          (measurableSet_singleton 1),
        ← Measure.map_apply_of_aemeasurable h₁.aemeasurable (measurableSet_singleton 0),
        ← Measure.map_apply_of_aemeasurable h₂.aemeasurable (measurableSet_singleton 1),
        h₁.map_eq, h₂.map_eq]
      exact mul_ne_zero (poissonMeasure_singleton_ne_zero hr1 0)
        (poissonMeasure_singleton_ne_zero hr2 1)
    exact h01 (measure_mono_null hsub hzero)
  · rintro rfl
    rw [tsub_zero]
    have hN₂ : ∀ᵐ ω ∂P, N₂ ω = 0 := by
      have hmeas : P {ω | ¬N₂ ω = 0} = 0 := by
        have e : {ω | ¬N₂ ω = 0} = N₂ ⁻¹' {0}ᶜ := rfl
        rw [e, ← Measure.map_apply_of_aemeasurable h₂.aemeasurable
            (measurableSet_singleton 0).compl, h₂.map_eq,
          prob_compl_eq_one_sub (measurableSet_singleton 0), poissonMeasure_singleton]
        simp
      exact ae_iff.2 hmeas
    have hae : (fun ω => (N₁ ω : ℤ) - N₂ ω) =ᵐ[P] (Nat.cast ∘ N₁ : Ω → ℤ) := by
      filter_upwards [hN₂] with ω hω
      simp [hω]
    have hm1 : AEMeasurable (Nat.cast ∘ N₁ : Ω → ℤ) P :=
      measurable_from_nat.comp_aemeasurable h₁.aemeasurable
    refine ⟨hm1.congr hae.symm, ?_⟩
    rw [Measure.map_congr hae,
      ← AEMeasurable.map_map_of_aemeasurable measurable_from_nat.aemeasurable h₁.aemeasurable,
      h₁.map_eq]

end TAOCP.S3_4_1.Ex26
