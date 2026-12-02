/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_3_2.Ex9

namespace TAOCP.S5_3_2.Ex9

open TAOCP.S5_3_2

/-- A comparison of `A_i` with `B_j`, with the bounds checked by `omega`. -/
def nd (i j : ℕ) (l r : MTree 3 6 (List Bool)) (hi : i < 3 := by omega) (hj : j < 6 := by omega) :
    MTree 3 6 (List Bool) :=
  .node ⟨i, hi⟩ ⟨j, hj⟩ l r

/-- A merging tree for three records and six records, found by a search. Its leaves are the 45
merged orders. -/
def tree : MTree 3 6 (List Bool) :=
  nd 0 1
    (nd 2 4
      (nd 1 1
        (nd 2 2
          (nd 1 0
            (nd 2 0
              (.leaf [true, true, true, false, false, false, false, false, false])
              (nd 2 1
                (.leaf [true, true, false, true, false, false, false, false, false])
                (.leaf [true, true, false, false, true, false, false, false, false])))
            (nd 0 0
              (nd 2 1
                (.leaf [true, false, true, true, false, false, false, false, false])
                (.leaf [true, false, true, false, true, false, false, false, false]))
              (nd 2 1
                (.leaf [false, true, true, true, false, false, false, false, false])
                (.leaf [false, true, true, false, true, false, false, false, false]))))
          (nd 2 3
            (nd 0 0
              (nd 1 0
                (.leaf [true, true, false, false, false, true, false, false, false])
                (.leaf [true, false, true, false, false, true, false, false, false]))
              (.leaf [false, true, true, false, false, true, false, false, false]))
            (nd 0 0
              (nd 1 0
                (.leaf [true, true, false, false, false, false, true, false, false])
                (.leaf [true, false, true, false, false, false, true, false, false]))
              (.leaf [false, true, true, false, false, false, true, false, false]))))
        (nd 0 0
          (nd 1 2
            (nd 2 2
              (.leaf [true, false, false, true, true, false, false, false, false])
              (nd 2 3
                (.leaf [true, false, false, true, false, true, false, false, false])
                (.leaf [true, false, false, true, false, false, true, false, false])))
            (nd 1 3
              (nd 2 3
                (.leaf [true, false, false, false, true, true, false, false, false])
                (.leaf [true, false, false, false, true, false, true, false, false]))
              (.leaf [true, false, false, false, false, true, true, false, false])))
          (nd 1 2
            (nd 2 2
              (.leaf [false, true, false, true, true, false, false, false, false])
              (nd 2 3
                (.leaf [false, true, false, true, false, true, false, false, false])
                (.leaf [false, true, false, true, false, false, true, false, false])))
            (nd 1 3
              (nd 2 3
                (.leaf [false, true, false, false, true, true, false, false, false])
                (.leaf [false, true, false, false, true, false, true, false, false]))
              (.leaf [false, true, false, false, false, true, true, false, false])))))
      (nd 0 0
        (nd 1 2
          (nd 2 5
            (nd 1 0
              (.leaf [true, true, false, false, false, false, false, true, false])
              (nd 1 1
                (.leaf [true, false, true, false, false, false, false, true, false])
                (.leaf [true, false, false, true, false, false, false, true, false])))
            (nd 1 0
              (.leaf [true, true, false, false, false, false, false, false, true])
              (nd 1 1
                (.leaf [true, false, true, false, false, false, false, false, true])
                (.leaf [true, false, false, true, false, false, false, false, true]))))
          (nd 1 4
            (nd 1 3
              (nd 2 5
                (.leaf [true, false, false, false, true, false, false, true, false])
                (.leaf [true, false, false, false, true, false, false, false, true]))
              (nd 2 5
                (.leaf [true, false, false, false, false, true, false, true, false])
                (.leaf [true, false, false, false, false, true, false, false, true])))
            (nd 1 5
              (nd 2 5
                (.leaf [true, false, false, false, false, false, true, true, false])
                (.leaf [true, false, false, false, false, false, true, false, true]))
              (.leaf [true, false, false, false, false, false, false, true, true]))))
        (nd 1 3
          (nd 2 5
            (nd 1 1
              (.leaf [false, true, true, false, false, false, false, true, false])
              (nd 1 2
                (.leaf [false, true, false, true, false, false, false, true, false])
                (.leaf [false, true, false, false, true, false, false, true, false])))
            (nd 1 1
              (.leaf [false, true, true, false, false, false, false, false, true])
              (nd 1 2
                (.leaf [false, true, false, true, false, false, false, false, true])
                (.leaf [false, true, false, false, true, false, false, false, true]))))
          (nd 1 4
            (nd 2 5
              (.leaf [false, true, false, false, false, true, false, true, false])
              (.leaf [false, true, false, false, false, true, false, false, true]))
            (nd 1 5
              (nd 2 5
                (.leaf [false, true, false, false, false, false, true, true, false])
                (.leaf [false, true, false, false, false, false, true, false, true]))
              (.leaf [false, true, false, false, false, false, false, true, true]))))))
    (nd 0 2
      (nd 1 3
        (nd 1 2
          (nd 2 3
            (nd 2 2
              (.leaf [false, false, true, true, true, false, false, false, false])
              (.leaf [false, false, true, true, false, true, false, false, false]))
            (nd 2 4
              (.leaf [false, false, true, true, false, false, true, false, false])
              (nd 2 5
                (.leaf [false, false, true, true, false, false, false, true, false])
                (.leaf [false, false, true, true, false, false, false, false, true]))))
          (nd 2 4
            (nd 2 3
              (.leaf [false, false, true, false, true, true, false, false, false])
              (.leaf [false, false, true, false, true, false, true, false, false]))
            (nd 2 5
              (.leaf [false, false, true, false, true, false, false, true, false])
              (.leaf [false, false, true, false, true, false, false, false, true]))))
        (nd 1 4
          (nd 2 4
            (.leaf [false, false, true, false, false, true, true, false, false])
            (nd 2 5
              (.leaf [false, false, true, false, false, true, false, true, false])
              (.leaf [false, false, true, false, false, true, false, false, true])))
          (nd 1 5
            (nd 2 5
              (.leaf [false, false, true, false, false, false, true, true, false])
              (.leaf [false, false, true, false, false, false, true, false, true]))
            (.leaf [false, false, true, false, false, false, false, true, true]))))
      (nd 0 3
        (nd 1 3
          (nd 2 4
            (nd 2 3
              (.leaf [false, false, false, true, true, true, false, false, false])
              (.leaf [false, false, false, true, true, false, true, false, false]))
            (nd 2 5
              (.leaf [false, false, false, true, true, false, false, true, false])
              (.leaf [false, false, false, true, true, false, false, false, true])))
          (nd 1 4
            (nd 2 4
              (.leaf [false, false, false, true, false, true, true, false, false])
              (nd 2 5
                (.leaf [false, false, false, true, false, true, false, true, false])
                (.leaf [false, false, false, true, false, true, false, false, true])))
            (nd 1 5
              (nd 2 5
                (.leaf [false, false, false, true, false, false, true, true, false])
                (.leaf [false, false, false, true, false, false, true, false, true]))
              (.leaf [false, false, false, true, false, false, false, true, true]))))
        (nd 0 4
          (nd 1 4
            (nd 2 4
              (.leaf [false, false, false, false, true, true, true, false, false])
              (nd 2 5
                (.leaf [false, false, false, false, true, true, false, true, false])
                (.leaf [false, false, false, false, true, true, false, false, true])))
            (nd 1 5
              (nd 2 5
                (.leaf [false, false, false, false, true, false, true, true, false])
                (.leaf [false, false, false, false, true, false, true, false, true]))
              (.leaf [false, false, false, false, true, false, false, true, true])))
          (nd 1 5
            (nd 2 5
              (.leaf [false, false, false, false, false, true, true, true, false])
              (.leaf [false, false, false, false, false, true, true, false, true]))
            (nd 0 5
              (.leaf [false, false, false, false, false, true, false, true, true])
              (.leaf [false, false, false, false, false, false, true, true, true]))))))

/-- The tree merges, checked by evaluating it on the 84 inputs with the kernel. -/
theorem tree_merges : tree.Merges := by
  unfold MTree.Merges
  decide +kernel

/-- The tree has height at most seven. -/
theorem tree_height : tree.height ≤ 7 := by decide +kernel

theorem solved : statement := (M_le_height tree tree_merges).trans tree_height

end TAOCP.S5_3_2.Ex9
