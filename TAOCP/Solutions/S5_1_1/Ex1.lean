/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_1_1.Ex1

/-! # Exercise 5.1.1-1: a solution -/

namespace TAOCP.S5_1_1.Ex1

open TAOCP.S5_1_1

/-- The inverse of `permA`. -/
def invA : Fin 9 → Fin 9 := ![2, 0, 7, 4, 5, 8, 1, 3, 6]

/-- The inverse of `permB`. -/
def invB : Fin 8 → Fin 8 := ![5, 0, 2, 4, 3, 7, 1, 6]

/-- The solution of exercise 5.1.1-1. -/
theorem solved : statement := by
  refine ⟨⟨⟨permA, invA, by decide, by decide⟩, fun i => rfl, by decide⟩,
    ⟨⟨permB, invB, by decide, by decide⟩, fun i => rfl, by decide⟩⟩

end TAOCP.S5_1_1.Ex1
