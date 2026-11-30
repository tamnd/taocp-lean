/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex16

/-! # Exercise 1.2.4-16: a solution -/

namespace TAOCP.S1_2_4.Ex16

/-- The solution of exercise 1.2.4-16. -/
theorem solved : statement := by
  intro x y z hy ⟨k, hk⟩ h0 hz
  have hxy : x / y = k + z / y := by
    have : x / y = (x - z) / y + z / y := by rw [← add_div]; ring_nf
    rw [this, hk]
  have h1 : 0 ≤ z / y := div_nonneg h0 hy.le
  have h2 : z / y < 1 := (div_lt_one hy).2 hz
  have hf : ⌊x / y⌋ = k := by
    rw [hxy, Int.floor_eq_iff]
    constructor <;> linarith
  have : y * k = x - z := by
    have := hk
    field_simp at this
    linarith
  simp only [kmod, hf]
  linarith

end TAOCP.S1_2_4.Ex16
