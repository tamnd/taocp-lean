/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_2.Ex13

/-! # Exercise 1.2.2-13: a solution -/

namespace TAOCP.S1_2_2.Ex13

/-- The solution of exercise 1.2.2-13. -/
theorem solved : statement := by
  intro x hx n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := rpow_one_add_le_one_add_mul_self (s := x) (p := (1 : ℝ) / n) (by linarith)
    (by positivity) (by rw [div_le_one hn']; exact_mod_cast hn)
  rw [one_div_mul_eq_div] at h
  linarith

end TAOCP.S1_2_2.Ex13
