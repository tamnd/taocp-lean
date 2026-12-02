/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_3

/-!
# Exercise 6.3-6 [15]

The fifteen 4-bit keys 0001, 0010, ..., 1111 are put into an empty digital search tree by Algorithm D in increasing order, the first key at the root. The statement gives the tree that results: in the notation `node key left right`, it is spelled out below, and the internal path length of this tree is `37` when the root has depth `0`.

Kind: K3.
-/

namespace TAOCP.S6_3.Ex6

open TAOCP.S6_3

/-- The 4-bit key of the number `n`, most significant bit first. -/
def bits4 (n : ℕ) : List Bool :=
  [n / 8 % 2 == 1, n / 4 % 2 == 1, n / 2 % 2 == 1, n % 2 == 1]

/-- The node of the number `i` with two subtrees. -/
def N (i : ℕ) (l r : Dst) : Dst := Dst.node (bits4 i) l r

/-- The tree of the answer. -/
def answer : Dst :=
  N 1 (N 2 (N 3 .nil .nil) (N 4 (N 5 .nil .nil) (N 6 .nil (N 7 .nil .nil))))
    (N 8 (N 9 .nil (N 10 .nil (N 11 .nil .nil)))
      (N 12 (N 13 .nil .nil) (N 14 .nil (N 15 .nil .nil))))

def statement : Prop :=
  Dst.ofList ((List.range 15).map fun i => bits4 (i + 1)) = answer ∧ Dst.ipl answer = 37

end TAOCP.S6_3.Ex6
