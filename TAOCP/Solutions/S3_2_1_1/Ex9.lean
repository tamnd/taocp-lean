/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_1_1
import TAOCP.Problems.S3_2_1_1.Ex9

/-! # Exercise 3.2.1.1-9: a solution -/

namespace TAOCP.S3_2_1_1.Ex9

/-- The solution of exercise 3.2.1.1-9. -/
theorem solved : statement :=
  ⟨schrage_identity, fun m a x ha ham hx => schrage_eq m a x ha ham hx⟩

end TAOCP.S3_2_1_1.Ex9
