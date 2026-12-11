/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1
import TAOCP.Problems.S3_1.Ex10

/-! # Exercise 3.1-10: a solution -/

namespace TAOCP.S3_1.Ex10

open Function

/-- The solution of exercise 3.1-10. -/
theorem solved : statement := fun b n a hn ha =>
  ⟨msq_iterate_mul_pow ha, reach_zero_iff hn ha, fun hba k hk => msq_eq_zero_of_dvd ha hba hk⟩

end TAOCP.S3_1.Ex10
