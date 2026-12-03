/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_1.Ex3

/-! # Exercise 4.1-3: a solution -/

namespace TAOCP.S4_1.Ex3

/-- The solution of exercise 4.1-3, by evaluation. -/
theorem solved : statement := by
  refine ⟨by decide, ?_⟩
  rw [Zsqrtd.ext_iff]
  norm_num [answer, Nat.ofDigits]

end TAOCP.S4_1.Ex3
