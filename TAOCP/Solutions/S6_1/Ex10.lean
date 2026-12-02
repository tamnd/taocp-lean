/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S6_1.Ex10

namespace TAOCP.S6_1.Ex10

theorem solved : statement := by
  intro N p hp hs
  refine ⟨fun σ => TAOCP.S6_1.expCost_le_rev hp hs σ, ?_⟩
  have := TAOCP.S6_1.expCost_comp_rev p hs
  linarith

end TAOCP.S6_1.Ex10
