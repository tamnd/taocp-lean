/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1
import TAOCP.Problems.S3_1.Ex4

/-! # Exercise 3.1-4: a solution -/

namespace TAOCP.S3_1.Ex4

open Function

/-- The solution of exercise 3.1-4. -/
theorem solved : statement :=
  ⟨fun x hz => ⟨kPass_eq x hz, k11_input_ne_zero x hz⟩, k11_zero, algK_3830951656⟩

end TAOCP.S3_1.Ex4
