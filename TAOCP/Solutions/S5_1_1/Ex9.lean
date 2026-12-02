/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_1_1.Ex9
import TAOCP.Solutions.S5_1_1.Basic

/-! # Exercise 5.1.1-9: a solution -/

namespace TAOCP.S5_1_1.Ex9

open TAOCP.S5_1_1

/-- The solution of exercise 5.1.1-9. -/
theorem solved : statement := by
  intro n σ
  constructor
  · intro h j
    rw [← invTableFstPos_symm σ j, h]
  · intro h
    have h' : invTable σ.symm = invTable σ := by
      funext j
      rw [invTable_symm, h j]
    have := invTable_injective h'
    -- `this : σ.symm = σ`
    exact this

end TAOCP.S5_1_1.Ex9
