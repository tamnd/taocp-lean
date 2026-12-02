/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_2
import TAOCP.Problems.S5_1_2.Ex16

namespace TAOCP.S5_1_2.Ex16

theorem solved : statement := by
  intro n m c hc
  exact genFun_mul_prod n c hc

end TAOCP.S5_1_2.Ex16
