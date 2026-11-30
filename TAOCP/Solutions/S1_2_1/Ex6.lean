/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_1
import TAOCP.Problems.S1_2_1.Ex6

/-! # Exercise 1.2.1-6: a solution -/

namespace TAOCP.S1_2_1.Ex6

/-- The solution of exercise 1.2.1-6. -/
theorem solved : statement := by
  rintro s ⟨h1, h2⟩ hc
  refine ⟨?_, ?_⟩
  · simpa [Store.e4] using h2
  · simp only [Store.e4]
    linear_combination h1 - (s.q : ℤ) * h2 + hc

end TAOCP.S1_2_1.Ex6
