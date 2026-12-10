/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S4_5_4.Ex5

/-! # Exercise 4.5.4-5: a solution

The search stops at `x = 156`, `y = 115`, so `11111 = (156 - 115)(156 + 115)`,
which is `41 · 271`.
-/

namespace TAOCP.S4_5_4.Ex5

/-- The solution of exercise 4.5.4-5. -/
theorem solved : statement := by
  unfold statement answer
  norm_num

end TAOCP.S4_5_4.Ex5
