/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_1

/-!
# Exercise 5.4.1-15 [20]

True or false: the final run produced by replacement selection never contains more than `P` records. The answer is false. For `P = 3` and the sorted input `1, ..., 10` there is a single run, and it has ten records. The statement is the negation of the claim.

Kind: K3.
-/

namespace TAOCP.S5_4_1.Ex15

def statement : Prop :=
  ¬ ∀ (P : ℕ) (l : List ℕ), 1 ≤ P → ∀ r, (TAOCP.S5_4_1.runs id P l).getLast? = some r → r.length ≤ P

end TAOCP.S5_4_1.Ex15
