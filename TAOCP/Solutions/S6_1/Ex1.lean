/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S6_1.Ex1

namespace TAOCP.S6_1.Ex1

theorem solved : statement := by
  intro N hN
  rw [TAOCP.S6_1.variance_uniform N hN]

end TAOCP.S6_1.Ex1
