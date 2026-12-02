/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_3_1

/-!
# Exercise 4.3.1-23 [M23]

Let `b` and `v` be integers with `1 ≤ v < b`, and let `d = ⌊b / (v + 1)⌋`. Show that `⌊b / 2⌋ ≤ v d < (v + 1) d ≤ b`. This is the fact that multiplying the divisor by `d` makes its leading digit large enough for Algorithm D. The quantities are natural numbers with floor division, and no subtraction occurs.

Kind: K3.
-/

namespace TAOCP.S4_3_1.Ex23

open TAOCP.S4_3_1

def statement : Prop :=
  ∀ b v : ℕ, 1 ≤ v → v < b →
    b / 2 ≤ v * (b / (v + 1)) ∧ v * (b / (v + 1)) < (v + 1) * (b / (v + 1)) ∧
      (v + 1) * (b / (v + 1)) ≤ b

end TAOCP.S4_3_1.Ex23
