/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_1_2.Ex1

namespace TAOCP.S5_1_2.Ex1

theorem solved : statement := by
  intro α M₁ M₂ a b ha hb
  rw [← ha, ← hb]
  simp

end TAOCP.S5_1_2.Ex1
