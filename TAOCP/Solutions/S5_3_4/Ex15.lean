/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_3_4.Ex15

namespace TAOCP.S5_3_4.Ex15

open TAOCP.S5_3_4

theorem solved : statement := by
  refine ⟨[(2, 1), (0, 3), (0, 2), (1, 3), (1, 2)], rfl, ?_, ?_⟩
  · intro h
    have := h (2, 1) (by simp)
    simp at this
  · exact (zero_one_principle (by decide)).2 (by decide)

end TAOCP.S5_3_4.Ex15
