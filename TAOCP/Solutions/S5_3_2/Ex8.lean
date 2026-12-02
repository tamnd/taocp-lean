/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_3_2.Ex8

namespace TAOCP.S5_3_2.Ex8

open TAOCP.S5_3_2

/-- A comparison of `A_i` with `B_j`, with the bounds checked by `omega`. -/
def nd (i j : ℕ) (l r : MTree 2 8 (List Bool)) (hi : i < 2 := by omega) (hj : j < 8 := by omega) :
    MTree 2 8 (List Bool) :=
  .node ⟨i, hi⟩ ⟨j, hj⟩ l r

/-- A merging tree for two records and eight records, found by a search. Its leaves are the 45
merged orders. -/
def tree : MTree 2 8 (List Bool) :=
  nd 0 2
    (nd 1 4
      (nd 1 2
        (nd 0 0
          (nd 1 0
            (.leaf [true, true, false, false, false, false, false, false, false, false])
            (nd 1 1
              (.leaf [true, false, true, false, false, false, false, false, false, false])
              (.leaf [true, false, false, true, false, false, false, false, false, false])))
          (nd 0 1
            (nd 1 1
              (.leaf [false, true, true, false, false, false, false, false, false, false])
              (.leaf [false, true, false, true, false, false, false, false, false, false]))
            (.leaf [false, false, true, true, false, false, false, false, false, false])))
        (nd 1 3
          (nd 0 0
            (.leaf [true, false, false, false, true, false, false, false, false, false])
            (nd 0 1
              (.leaf [false, true, false, false, true, false, false, false, false, false])
              (.leaf [false, false, true, false, true, false, false, false, false, false])))
          (nd 0 0
            (.leaf [true, false, false, false, false, true, false, false, false, false])
            (nd 0 1
              (.leaf [false, true, false, false, false, true, false, false, false, false])
              (.leaf [false, false, true, false, false, true, false, false, false, false])))))
      (nd 1 6
        (nd 1 5
          (nd 0 0
            (.leaf [true, false, false, false, false, false, true, false, false, false])
            (nd 0 1
              (.leaf [false, true, false, false, false, false, true, false, false, false])
              (.leaf [false, false, true, false, false, false, true, false, false, false])))
          (nd 0 0
            (.leaf [true, false, false, false, false, false, false, true, false, false])
            (nd 0 1
              (.leaf [false, true, false, false, false, false, false, true, false, false])
              (.leaf [false, false, true, false, false, false, false, true, false, false]))))
        (nd 1 7
          (nd 0 0
            (.leaf [true, false, false, false, false, false, false, false, true, false])
            (nd 0 1
              (.leaf [false, true, false, false, false, false, false, false, true, false])
              (.leaf [false, false, true, false, false, false, false, false, true, false])))
          (nd 0 0
            (.leaf [true, false, false, false, false, false, false, false, false, true])
            (nd 0 1
              (.leaf [false, true, false, false, false, false, false, false, false, true])
              (.leaf [false, false, true, false, false, false, false, false, false, true]))))))
    (nd 0 4
      (nd 0 3
        (nd 1 5
          (nd 1 3
            (.leaf [false, false, false, true, true, false, false, false, false, false])
            (nd 1 4
              (.leaf [false, false, false, true, false, true, false, false, false, false])
              (.leaf [false, false, false, true, false, false, true, false, false, false])))
          (nd 1 6
            (.leaf [false, false, false, true, false, false, false, true, false, false])
            (nd 1 7
              (.leaf [false, false, false, true, false, false, false, false, true, false])
              (.leaf [false, false, false, true, false, false, false, false, false, true]))))
        (nd 1 5
          (nd 1 4
            (.leaf [false, false, false, false, true, true, false, false, false, false])
            (.leaf [false, false, false, false, true, false, true, false, false, false]))
          (nd 1 6
            (.leaf [false, false, false, false, true, false, false, true, false, false])
            (nd 1 7
              (.leaf [false, false, false, false, true, false, false, false, true, false])
              (.leaf [false, false, false, false, true, false, false, false, false, true])))))
      (nd 0 5
        (nd 1 6
          (nd 1 5
            (.leaf [false, false, false, false, false, true, true, false, false, false])
            (.leaf [false, false, false, false, false, true, false, true, false, false]))
          (nd 1 7
            (.leaf [false, false, false, false, false, true, false, false, true, false])
            (.leaf [false, false, false, false, false, true, false, false, false, true])))
        (nd 0 6
          (nd 1 6
            (.leaf [false, false, false, false, false, false, true, true, false, false])
            (nd 1 7
              (.leaf [false, false, false, false, false, false, true, false, true, false])
              (.leaf [false, false, false, false, false, false, true, false, false, true])))
          (nd 0 7
            (nd 1 7
              (.leaf [false, false, false, false, false, false, false, true, true, false])
              (.leaf [false, false, false, false, false, false, false, true, false, true]))
            (.leaf [false, false, false, false, false, false, false, false, true, true])))))

/-- The tree merges, checked by evaluating it on the 45 inputs with the kernel. -/
theorem tree_merges : tree.Merges := by
  unfold MTree.Merges
  decide +kernel

/-- The tree has height at most six. -/
theorem tree_height : tree.height ≤ 6 := by decide +kernel

theorem solved : statement := (M_le_height tree tree_merges).trans tree_height

end TAOCP.S5_3_2.Ex8
