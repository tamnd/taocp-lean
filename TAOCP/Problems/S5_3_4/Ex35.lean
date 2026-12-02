/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_3_4

/-!
# Exercise 5.3.4-35 [20]

Show that a standard sorting network on `n` lines contains each adjacent comparator `(i, i + 1)` at least once. Lines are numbered from `0`, so the claim is for every `i` with `i + 1 < n`.

Kind: K1.
-/

namespace TAOCP.S5_3_4.Ex35

open TAOCP.S5_3_4

def statement : Prop :=
  ∀ (n : ℕ) (net : Network), IsStandard net → Sorts n net →
    ∀ i : ℕ, i + 1 < n → (i, i + 1) ∈ net

end TAOCP.S5_3_4.Ex35
