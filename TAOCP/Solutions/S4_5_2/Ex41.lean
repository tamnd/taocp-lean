/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_5_2.Ex41

/-! # Exercise 4.5.2-41: a solution -/

namespace TAOCP.S4_5_2.Ex41

/-- The solution of exercise 4.5.2-41. It is Mathlib's `Nat.pow_sub_one_gcd_pow_sub_one` for the
base `10`. -/
theorem solved : statement := fun m n => Nat.pow_sub_one_gcd_pow_sub_one 10 m n

end TAOCP.S4_5_2.Ex41
