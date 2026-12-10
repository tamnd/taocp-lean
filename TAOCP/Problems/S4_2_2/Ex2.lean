/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_2

/-!
# Exercise 4.2.2-2 [M20]

Using the laws (2) to (8), show that `(u ⊕ x) ⊕ (v ⊕ y) ≥ u ⊕ v` for floating point numbers
`u`, `v`, `x`, `y` with `x ≥ 0` and `y ≥ 0`.

The statement is about `p`-digit base `b` floating point numbers with rounded addition `fadd`
of Section 4.2.1, in any base `b > 1` and precision `p ≥ 1`.

Kind: K1.
-/

namespace TAOCP.S4_2_2.Ex2

open TAOCP.S4_2_1

def statement : Prop :=
  ∀ b p : ℕ, 1 < b → 1 ≤ p → ∀ u v x y : ℝ, IsFP b p u → IsFP b p v → IsFP b p x →
    IsFP b p y → 0 ≤ x → 0 ≤ y → fadd b p u v ≤ fadd b p (fadd b p u x) (fadd b p v y)

end TAOCP.S4_2_2.Ex2
