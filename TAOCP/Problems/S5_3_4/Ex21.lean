/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_3_4

/-!
# Exercise 5.3.4-21 [21]

True or false: putting one more standard comparator at any place into a standard sorting network gives a standard sorting network again. The answer is false. The statement below is the negation of the claim: some standard network `a ++ b` sorts `n` lines, and a standard comparator `c` can be inserted between `a` and `b` so that the result does not sort.

Kind: K1.
-/

namespace TAOCP.S5_3_4.Ex21

open TAOCP.S5_3_4

def statement : Prop :=
  ¬ ∀ (n : ℕ) (a b : Network) (c : Comp),
    IsStandard (a ++ b) → Sorts n (a ++ b) → c.1 < c.2 → Sorts n (a ++ c :: b)

end TAOCP.S5_3_4.Ex21
