/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_3.Ex2

/-! # Exercise 1.2.3-2: a solution -/

namespace TAOCP.S1_2_3.Ex2

/-- The solution of exercise 1.2.3-2. -/
theorem solved : statement := by
  intro j
  simp only [answer, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    have : j ≤ 3 := by
      by_contra h
      have : (4 : ℝ) ≤ j := by exact_mod_cast (by omega : (4 : ℤ) ≤ j)
      linarith
    omega
  · rintro (rfl | rfl | rfl) <;> constructor <;> norm_num

end TAOCP.S1_2_3.Ex2
