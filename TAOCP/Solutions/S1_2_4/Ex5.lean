/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex5

/-! # Exercise 1.2.4-5: a solution -/

namespace TAOCP.S1_2_4.Ex5

/-- The solution of exercise 1.2.4-5. -/
theorem solved : statement := by
  intro x _
  have hk : kmod x 1 = Int.fract x := by
    unfold kmod
    rw [div_one, one_mul]
    rfl
  rw [hk]
  unfold answer
  split_ifs with h
  · rw [Int.floor_eq_iff]
    have := Int.floor_le x
    have h' : Int.fract x = x - ⌊x⌋ := rfl
    constructor <;> linarith
  · push Not at h
    have h' : Int.fract x = x - ⌊x⌋ := rfl
    have hne : Int.fract x ≠ 0 := by intro h0; linarith
    have hc : ⌈x⌉ = ⌊x⌋ + 1 := by
      rw [Int.ceil_eq_iff]
      have := Int.fract_lt_one x
      push_cast
      constructor <;> linarith
    rw [hc, Int.floor_eq_iff]
    have := Int.fract_lt_one x
    push_cast
    constructor <;> linarith

end TAOCP.S1_2_4.Ex5
