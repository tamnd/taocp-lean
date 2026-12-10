/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_3_2
import TAOCP.Problems.S4_3_2.Ex2

namespace TAOCP.S4_3_2.Ex2

theorem solved : statement := by
  refine ⟨fun r m hpos hco a u v w hu1 hu2 hv1 hv2 hu hv => ?_, fun h => ?_⟩
  · obtain ⟨k0, hk0⟩ := hu 0
    obtain ⟨l0, hl0⟩ := hv 0
    set N : ℤ := (k0 - l0) * m 0 with hN
    have hNuv : (N : ℝ) = u - v := by rw [hN]; push_cast; linarith
    have hdvd : ∀ j, (0 : ℤ) ≡ N [ZMOD m j] := by
      intro j
      obtain ⟨k, hk⟩ := hu j
      obtain ⟨l, hl⟩ := hv j
      have : (N : ℝ) = (((k - l) * m j : ℤ) : ℝ) := by push_cast; linarith
      rw [Int.modEq_iff_dvd, sub_zero, Int.cast_inj.1 this]
      exact dvd_mul_left _ _
    have hP := Int.modEq_iff_dvd.1 (TAOCP.S4_3_2.modEq_prod_of_forall hco hdvd)
    rw [sub_zero] at hP
    have hlt : |N| < ∏ j, (m j : ℤ) := by
      have : |(N : ℝ)| < ∏ j, (m j : ℝ) := by
        rw [hNuv, abs_lt]
        constructor <;> linarith
      exact_mod_cast this
    have h0 := Int.eq_zero_of_abs_lt_dvd hP hlt
    rw [h0] at hNuv
    push_cast at hNuv
    linarith
  · obtain ⟨u, -, -, hu⟩ := h 1 ![2, 3] (fun j => by fin_cases j <;> decide)
      (fun i j hij => by
        fin_cases i <;> fin_cases j
        all_goals first
          | exact absurd rfl hij
          | decide)
      0 ![0, 1 / 2]
    obtain ⟨k, hk⟩ := hu 0
    obtain ⟨l, hl⟩ := hu 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hk hl
    push_cast at hk hl
    have : ((2 * (k * 2 - l * 3) : ℤ) : ℝ) = 1 := by push_cast; linarith
    have := Int.cast_eq_one.1 this
    omega

end TAOCP.S4_3_2.Ex2
