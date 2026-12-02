/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_1_3
import TAOCP.Problems.S3_2_1_3.Ex2

/-! # Exercise 3.2.1.3-2: a solution -/

namespace TAOCP.S3_2_1_3.Ex2

/-- The solution of exercise 3.2.1.3-2. -/
theorem solved : statement := by
  intro B hB
  apply potency_eq_iff
  · rw [Nat.add_sub_cancel, ← pow_mul]
    exact pow_dvd_pow B (by norm_num)
  · intro t ht hdvd
    rw [Nat.add_sub_cancel, ← pow_mul] at hdvd
    have hle := Nat.le_of_dvd (by positivity) hdvd
    have h4 : B ^ (2 * t) ≤ B ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h5 : B ^ 4 < B ^ 5 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    omega

end TAOCP.S3_2_1_3.Ex2
