/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Solutions.S1_2_6.Basic
import TAOCP.Problems.S1_2_6.Ex16

/-! # Exercise 1.2.6-16: a solution -/

namespace TAOCP.S1_2_6.Ex16

/-- The solution of exercise 1.2.6-16. -/
theorem solved : statement := by
  intro n k hn hk
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  have h1 := eq17 (-(((a + 1 : ℕ) : ℚ))) (((b + 1 : ℕ) : ℤ) - 1)
  have h2 := eq17 (-(((b + 1 : ℕ) : ℚ))) (((a + 1 : ℕ) : ℤ) - 1)
  have e1 : (((b + 1 : ℕ) : ℤ) - 1) = (b : ℤ) := by push_cast; ring
  have e2 : (((a + 1 : ℕ) : ℤ) - 1) = (a : ℤ) := by push_cast; ring
  rw [e1] at h1
  rw [e2] at h2
  have c1 : (((b : ℤ) : ℚ) - -(((a + 1 : ℕ) : ℚ)) - 1) = ((a + b : ℕ) : ℚ) := by push_cast; ring
  have c2 : (((a : ℤ) : ℚ) - -(((b + 1 : ℕ) : ℚ)) - 1) = ((a + b : ℕ) : ℚ) := by push_cast; ring
  rw [c1, zpow_natCast] at h1
  rw [c2, zpow_natCast] at h2
  have h3 := eq6 (R := ℚ) (a + b) (b : ℤ)
  have e3 : ((a + b : ℕ) : ℤ) - b = a := by push_cast; ring
  rw [e3] at h3
  rw [e1, e2, h1, h2, h3]
  ring

end TAOCP.S1_2_6.Ex16
