/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-7 [M15]

Show that `⌊x⌋ + ⌊y⌋ ≤ ⌊x + y⌋`, with equality if and only if `x mod 1 + y mod 1 < 1`. Is there a like rule for ceilings? The statement has the rule for floors, and for ceilings the rule `⌈x + y⌉ ≤ ⌈x⌉ + ⌈y⌉`, with equality if and only if `(-x) mod 1 + (-y) mod 1 < 1`. The `mod` is `kmod` of `TAOCP/Notation`.

Kind: K1.
-/

namespace TAOCP.S1_2_4.Ex7

def statement : Prop :=
  ∀ x y : ℝ,
    (⌊x⌋ + ⌊y⌋ ≤ ⌊x + y⌋ ∧ (⌊x⌋ + ⌊y⌋ = ⌊x + y⌋ ↔ kmod x 1 + kmod y 1 < 1)) ∧
    (⌈x + y⌉ ≤ ⌈x⌉ + ⌈y⌉ ∧ (⌈x + y⌉ = ⌈x⌉ + ⌈y⌉ ↔ kmod (-x) 1 + kmod (-y) 1 < 1))

end TAOCP.S1_2_4.Ex7
