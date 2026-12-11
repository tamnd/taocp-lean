/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1
import TAOCP.Problems.S3_1.Ex15

/-! # Exercise 3.1-15: a solution -/

namespace TAOCP.S3_1.Ex15

/-- The solution of exercise 3.1-15. -/
theorem solved : statement :=
  ⟨fun m hm => prob_lam_ne_one hm, tendsto_lam_ne_one⟩

end TAOCP.S3_1.Ex15
