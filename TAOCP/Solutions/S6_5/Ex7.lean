/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S6_5.Ex7
import TAOCP.V3.S6_5

namespace TAOCP.S6_5.Ex7

/-- The totals of the two tables: `4, 18, 21, 8` and `4, 26, 56, 50, 16`. -/
theorem totals :
    (tableTotal ex7a ex7aLoc 0 = 4 ∧ tableTotal ex7a ex7aLoc 1 = 18 ∧
      tableTotal ex7a ex7aLoc 2 = 21 ∧ tableTotal ex7a ex7aLoc 3 = 8) ∧
    (tableTotal ex7b ex7bLoc 0 = 4 ∧ tableTotal ex7b ex7bLoc 1 = 26 ∧
      tableTotal ex7b ex7bLoc 2 = 56 ∧ tableTotal ex7b ex7bLoc 3 = 50 ∧
      tableTotal ex7b ex7bLoc 4 = 16) := by
  decide +kernel

theorem solved : statement := by
  obtain ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3, b4⟩⟩ := totals
  unfold statement
  simp only [avgLocs_tableHash ex7a_partition, avgLocs_tableHash ex7b_partition, a0, a1, a2, a3,
    b0, b1, b2, b3, b4, Fintype.card_fin]
  norm_num [Nat.choose]

end TAOCP.S6_5.Ex7
