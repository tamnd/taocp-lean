/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_1_1.Ex8
import TAOCP.Solutions.S5_1_1.Basic

/-! # Exercise 5.1.1-8: a solution -/

namespace TAOCP.S5_1_1.Ex8

open TAOCP.S5_1_1

/-- The solution of exercise 5.1.1-8. -/
theorem solved : statement := by
  intro n σ j
  refine ⟨invTable_symm σ j, invTableFst_symm σ j, invTablePos_symm σ j,
    invTableFstPos_symm σ j, perm_apply_eq σ j, ?_⟩
  have h := perm_apply_eq σ.symm j
  rw [invTableFstPos_symm, invTablePos_symm] at h
  exact h

end TAOCP.S5_1_1.Ex8
