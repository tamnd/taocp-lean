/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_1.Ex2

/-! # Exercise 1.2.1-2: a solution -/

namespace TAOCP.S1_2_1.Ex2

/-- The solution of exercise 1.2.1-2. -/
theorem solved : statement := by
  ext a
  simp only [Set.mem_setOf_eq, answer, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, h⟩
    simpa using h 2 (by norm_num)
  · rintro rfl
    exact ⟨one_pos, fun n _ => one_pow _⟩

end TAOCP.S1_2_1.Ex2
