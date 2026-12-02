/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_5_2.Ex17

/-! # Exercise 4.5.2-17: a solution -/

namespace TAOCP.S4_5_2.Ex17

/-- The solution of exercise 4.5.2-17. If `1 - u v = 2 ^ e k`, then `1 - u' v = (1 - u v) ^ 2`. -/
theorem solved : statement := by
  intro e u v h
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.1 h)
  rw [Int.modEq_iff_dvd]
  refine ⟨k ^ 2, ?_⟩
  unfold answer
  have e2 : (2 : ℤ) ^ (2 * e) = ((2 : ℤ) ^ e) ^ 2 := pow_mul' 2 2 e
  rw [e2]
  calc 1 - u * (2 - u * v) * v = (1 - u * v) ^ 2 := by ring
    _ = ((2 : ℤ) ^ e) ^ 2 * k ^ 2 := by rw [hk]; ring

end TAOCP.S4_5_2.Ex17
