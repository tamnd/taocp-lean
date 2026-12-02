/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_1

/-!
# Exercise 5.4.1-15 [20]

Claim: the last run of replacement selection with memory `P` has at most `P` records. This fails. With `P = 3` and the sorted input `0, ..., 9` there is one run of ten records. The statement below denies the claim.

Kind: K3.
-/

namespace TAOCP.S5_4_1.Ex15

def statement : Prop :=
  ¬ ∀ (P : ℕ) (l : List ℕ), 1 ≤ P → ∀ r, (TAOCP.S5_4_1.runs id P l).getLast? = some r → r.length ≤ P

end TAOCP.S5_4_1.Ex15
