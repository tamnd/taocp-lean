/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex3

/-! # Exercise 1.2.4-3: a solution -/

namespace TAOCP.S1_2_4.Ex3

/-- The solution of exercise 1.2.4-3. -/
theorem solved : statement := by
  intro n x
  refine ⟨Int.floor_lt, Int.le_floor, Int.floor_le_iff, Int.lt_ceil, ⟨Int.floor_eq_iff, ?_⟩, ⟨Int.ceil_eq_iff, ?_⟩⟩
  · rw [Int.floor_eq_iff]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · rw [Int.ceil_eq_iff]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

end TAOCP.S1_2_4.Ex3
