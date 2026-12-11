/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1
import TAOCP.Problems.S3_1.Ex5

/-! # Exercise 3.1-5: a solution -/

namespace TAOCP.S3_1.Ex5

open Function

/-- The solution of exercise 3.1-5. -/
theorem solved : statement := fun x hx =>
  ⟨mu algK x, lam algK x, algK_rho hx⟩

end TAOCP.S3_1.Ex5
