/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1
import TAOCP.Problems.S3_1.Ex9

/-! # Exercise 3.1-9: a solution -/

namespace TAOCP.S3_1.Ex9

open Function

/-- The solution of exercise 3.1-9. -/
theorem solved : statement := fun b n x hx =>
  ⟨fun k hk => by
    rw [iterate_succ_apply']
    exact msq_lt_self (msq_iterate_lt hx k).1 (Nat.pos_of_ne_zero hk),
   fun k hk => msq_iterate_eq_zero hx hk⟩

end TAOCP.S3_1.Ex9
