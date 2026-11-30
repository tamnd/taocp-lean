/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex17

/-! # Exercise 1.2.4-17: a solution -/

namespace TAOCP.S1_2_4.Ex17

/-- The solution of exercise 1.2.4-17. -/
theorem solved : statement := by
  refine ⟨fun m a b x y h1 h2 => ⟨h1.add h2, h1.sub h2, h1.mul h2⟩, fun r s a b h => ⟨h.of_mul_right _, h.of_mul_left _⟩⟩

end TAOCP.S1_2_4.Ex17
