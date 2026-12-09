/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_3_1.Ex7

namespace TAOCP.S3_3_1.Ex7

theorem solved : statement := by
  intro m
  refine ⟨fun F x hF hc hb => ?_, ?_, ?_⟩
  · rw [ksPlusSup_eq_sort hF (fun t => (hb t).1) (fun t => (hb t).2),
      ksMinusSup_eq_sort hF hc (fun t => (hb t).1) (fun t => (hb t).2), ksPlus, ksMinus]
    exact ⟨mul_nonneg (Real.sqrt_nonneg _) (ksPlusMax_nonneg fun j => (hb _).2),
      mul_nonneg (Real.sqrt_nonneg _) (ksMinusMax_nonneg fun j => (hb _).1)⟩
  · refine ⟨uniformCDF, fun _ => 0, uniformCDF_monotone, uniformCDF_continuous,
      fun t => ⟨uniformCDF_nonneg t, uniformCDF_le_one t⟩, ?_⟩
    have h0 : uniformCDF 0 = 0 := uniformCDF_of_mem le_rfl zero_le_one
    have hn : (0 : ℝ) < m + 1 := by positivity
    have hK : ksPlusMax (uniformCDF ∘ fun _ : Fin (m + 1) => (0 : ℝ)) = 1 := by
      refine ksPlusMax_eq (fun j => ?_) (Fin.last m) ?_
      · simp only [Function.comp_apply, h0, sub_zero]
        rw [div_le_one hn]
        have : (j : ℕ) + 1 ≤ m + 1 := j.isLt
        exact_mod_cast this
      · simp only [Function.comp_apply, h0, sub_zero, Fin.val_last]
        exact div_self hn.ne'
    rw [ksPlusSup_eq monotone_const uniformCDF_monotone uniformCDF_nonneg uniformCDF_le_one,
      ksPlus, hK, mul_one, Nat.cast_add_one]
  · rintro k ⟨F, x, hF, hc, hb, rfl⟩
    rw [ksPlusSup_eq_sort hF (fun t => (hb t).1) (fun t => (hb t).2), ksPlus, Nat.cast_add_one]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (ksPlusMax_le_one fun j => (hb _).1)

end TAOCP.S3_3_1.Ex7
