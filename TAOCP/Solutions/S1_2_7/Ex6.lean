/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_7.Ex6

/-! # Exercise 1.2.7-6: a solution -/

namespace TAOCP.S1_2_7.Ex6

theorem stirling1_one (n : ℕ) : stirling1 (n + 1) 1 = n.factorial := by
  induction n with
  | zero => simp [stirling1, Nat.stirlingFirst]
  | succ n ih =>
    have h := stirling1_succ_succ (n + 1) 0
    have h0 : stirling1 (n + 1) 0 = 0 := by simp [stirling1, Nat.stirlingFirst]
    rw [h0] at h
    rw [h, ih, Nat.factorial_succ]
    simp

/-- The solution of exercise 1.2.7-6. -/
theorem solved : statement := by
  intro n
  induction n with
  | zero => simp [stirling1, Nat.stirlingFirst]
  | succ n ih =>
    have e : stirling1 (n + 1 + 1) 2 = (n + 1) * stirling1 (n + 1) 2 + stirling1 (n + 1) 1 :=
      stirling1_succ_succ (n + 1) 1
    rw [harmonic_succ, ih, e, stirling1_one, Nat.factorial_succ]
    push_cast
    have : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp

end TAOCP.S1_2_7.Ex6
