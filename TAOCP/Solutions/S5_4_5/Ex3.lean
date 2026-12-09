/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_4_5.Ex3

namespace TAOCP.S5_4_5.Ex3

/-- After the first `15` operations of Algorithm B the input is exhausted: tape `0` is empty,
tape `1` holds `A4` and tape `2` holds `A1` on top of `A4`. Algorithm B goes on with dummy runs
and four more merges before the final one. Merging `A4` and `A1` onto tape `0` and then doing the
final merge onto tape `1` sorts the nine runs for a cost of `39` instead of `41`. -/
theorem solved : statement := by
  have h : (match exec 3 ((opsB 2 9).take 15 ++ [.merge 0, .final 1]) (St.init 9) with
      | some s => decide (Sorted 3 9 s ∧ s.cost < costB 2 9)
      | none => false) = true := by
    decide +kernel
  refine ⟨15, [.merge 0, .final 1], ?_⟩
  revert h
  cases exec 3 ((opsB 2 9).take 15 ++ [.merge 0, .final 1]) (St.init 9) with
  | none => simp
  | some s =>
    intro h
    simp only [decide_eq_true_eq] at h
    exact ⟨s, rfl, h⟩

end TAOCP.S5_4_5.Ex3
