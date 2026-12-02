/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_1_3
import TAOCP.Problems.S3_2_1_3.Ex7

/-! # Exercise 3.2.1.3-7: a solution -/

namespace TAOCP.S3_2_1_3.Ex7

/-- The solution of exercise 3.2.1.3-7. -/
theorem solved : statement := fun m b hm h =>
  inverse_modEq m b _ (dvd_pow_potency m b hm.ne' h)

end TAOCP.S3_2_1_3.Ex7
