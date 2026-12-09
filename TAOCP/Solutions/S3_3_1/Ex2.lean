/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_3_1.Ex2

namespace TAOCP.S3_3_1.Ex2

theorem solved : statement := by
  intro d₁ d₂ h₁ h₂ e₁ e₂
  rw [Fin.sum_univ_six] at h₁ h₂
  have a1 := e₁ 1 (by decide)
  have a2 := e₁ 2 (by decide)
  have a3 := e₁ 3 (by decide)
  have a4 := e₁ 4 (by decide)
  have a5 := e₁ 5 (by decide)
  have b0 := e₂ 0 (by decide)
  have b1 := e₂ 1 (by decide)
  have b2 := e₂ 2 (by decide)
  have b3 := e₂ 3 (by decide)
  have b4 := e₂ 4 (by decide)
  have hd₁ : d₁ = ![2/7, 1/7, 1/7, 1/7, 1/7, 1/7] := by
    funext i
    fin_cases i <;> simp <;> linarith
  have hd₂ : d₂ = ![1/7, 1/7, 1/7, 1/7, 1/7, 2/7] := by
    funext i
    fin_cases i <;> simp <;> linarith
  subst hd₁ hd₂
  decide +kernel

end TAOCP.S3_3_1.Ex2
