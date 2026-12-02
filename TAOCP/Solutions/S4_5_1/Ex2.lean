/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_5_1.Ex2

/-! # Exercise 4.5.1-2: a solution -/

namespace TAOCP.S4_5_1.Ex2

/-- The solution of exercise 4.5.1-2. -/
theorem solved : statement := fun _ _ h =>
  Int.gcd_div_gcd_div_gcd (Int.gcd_pos_iff.2 h)

end TAOCP.S4_5_1.Ex2
