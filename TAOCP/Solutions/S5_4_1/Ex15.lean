/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_4_1.Ex15

namespace TAOCP.S5_4_1.Ex15

theorem solved : statement := by
  intro h
  have := h 3 (List.range 10) (by norm_num) (List.range 10) (by decide)
  simp at this

end TAOCP.S5_4_1.Ex15
