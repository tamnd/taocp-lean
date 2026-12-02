/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S6_2_1.Ex3

namespace TAOCP.S6_2_1.Ex3

theorem solved : statement := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [mean, succDepths, chain3, BT.intDepths]
    norm_num
  · simp [mean, chain3, BT.extDepths]

end TAOCP.S6_2_1.Ex3
