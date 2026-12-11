/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1
import TAOCP.Problems.S3_1.Ex21

/-! # Exercise 3.1-21: a solution -/

namespace TAOCP.S3_1.Ex21

/-- The solution of exercise 3.1-21. -/
theorem solved : statement :=
  iff_of_false not_five_cycles (by decide)

end TAOCP.S3_1.Ex21
