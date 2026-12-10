/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_4_1.Ex31

namespace TAOCP.S3_4_1.Ex31

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The square of a real number as a nonnegative real. -/
noncomputable def sqNN (x : ℝ) : ℝ≥0 := ⟨x ^ 2, sq_nonneg x⟩

theorem coe_sqNN (x : ℝ) : (sqNN x : ℝ) = x ^ 2 := rfl

/-- A combination `∑ a i X i` of independent standard normal deviates over a finite set is normal
with mean 0 and variance `∑ a i ^ 2`. -/
theorem hasLaw_sum_gaussian {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (a : ι → ℝ) (X : ι → Ω → ℝ) (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (s : Finset ι) :
    HasLaw (fun ω => ∑ i ∈ s, a i * X i ω) (gaussianReal 0 (∑ i ∈ s, sqNN (a i))) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, gaussianReal_zero_var]
    exact ⟨aemeasurable_const, by rw [Measure.map_const, measure_univ, one_smul]⟩
  | @insert i s hi ih =>
    have hi' : HasLaw (fun ω => a i * X i ω) (gaussianReal 0 (sqNN (a i))) P := by
      have h := gaussianReal_const_mul (hX i) (a i)
      rw [mul_zero, mul_one] at h
      exact h
    have hind' : IndepFun (fun ω => ∑ j ∈ s, a j * X j ω) (fun ω => a i * X i ω) P := by
      have h := (hind.comp (fun j x => a j * x) (fun j => measurable_const_mul (a j))
        ).indepFun_finsetSum_of_notMem₀ (fun j => (hX j).aemeasurable.const_mul (a j)) hi
      have e1 : (∑ j ∈ s, (fun x => a j * x) ∘ X j) = fun ω => ∑ j ∈ s, a j * X j ω := by
        funext ω
        simp only [Finset.sum_apply, Function.comp_apply]
      rw [e1] at h
      exact h
    have hmap := gaussianReal_add_gaussianReal_of_indepFun hind' ih hi'
    have e : (fun ω => ∑ j ∈ insert i s, a j * X j ω) =
        (fun ω => ∑ j ∈ s, a j * X j ω) + (fun ω => a i * X i ω) := by
      funext ω
      simp only [Pi.add_apply, sum_insert hi]
      ring
    refine ⟨?_, ?_⟩
    · rw [e]
      exact ih.aemeasurable.add hi'.aemeasurable
    · rw [e, hmap, sum_insert hi, add_zero]
      exact congrArg _ (add_comm _ _)

theorem solved : statement := by
  intro Ω _ P _ n a X ha hind hX
  have h := hasLaw_sum_gaussian a X hind hX univ
  have hv : ∑ i, sqNN (a i) = 1 := by
    apply NNReal.eq
    rw [NNReal.coe_sum, NNReal.coe_one]
    simp only [coe_sqNN]
    exact ha
  rwa [hv] at h

end TAOCP.S3_4_1.Ex31
