/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_1

/-!
# Exercise 6.1-16 [M22]

Several conditions must all hold. Condition `j` costs `Tⱼ` to test and holds with probability `pⱼ`, independently of the others, and testing stops at the first failure. In what order should the tests be made? The answer is by increasing ratio `T / (1 - p)`. A condition is a pair `(T, p)` and the cost of an order is `TAOCP.S6_1.testCost`. The statement takes probabilities in `[0, 1)`. It says that a rearrangement sorted by the ratio exists, and that every such rearrangement costs at most any other rearrangement. The converse, that only sorted orders are optimal, fails when some probability is `0`, and is not part of the statement.

Kind: K3.
-/

namespace TAOCP.S6_1.Ex16

def statement : Prop :=
  ∀ l : List (ℚ × ℚ), (∀ x ∈ l, 0 ≤ x.2 ∧ x.2 < 1) →
    (∃ l' : List (ℚ × ℚ), l'.Perm l ∧ l'.Pairwise (fun x y => TAOCP.S6_1.ratio x ≤ TAOCP.S6_1.ratio y)) ∧
    ∀ l' : List (ℚ × ℚ), l'.Perm l → l'.Pairwise (fun x y => TAOCP.S6_1.ratio x ≤ TAOCP.S6_1.ratio y) →
      ∀ l'' : List (ℚ × ℚ), l''.Perm l → TAOCP.S6_1.testCost l' ≤ TAOCP.S6_1.testCost l''

end TAOCP.S6_1.Ex16
