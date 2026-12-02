/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_3_2.Ex20

namespace TAOCP.S5_3_2.Ex20

open TAOCP.S5_3_2

theorem solved : statement := by
  intro H m n hmn
  cases m with
  | zero => simp [M_zero_left]
  | succ m =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := M_succ_succ_le m (n + 1)
    have h2 := H m (n + 1) (by omega)
    omega

end TAOCP.S5_3_2.Ex20
