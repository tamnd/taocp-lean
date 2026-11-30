/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex1

/-! # Exercise 1.2.4-1: a solution -/

namespace TAOCP.S1_2_4.Ex1

/-- The solution of exercise 1.2.4-1. -/
theorem solved : statement := by
  unfold statement answer lg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Int.floor_eq_iff]; norm_num
  · rw [Int.ceil_eq_iff]; norm_num
  · rw [Int.floor_eq_iff]; norm_num
  · rw [Int.floor_eq_iff]; norm_num
  · rw [Int.floor_eq_iff]
    constructor
    · rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num
    · rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num

end TAOCP.S1_2_4.Ex1
