/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_2

/-!
# Exercise 4.2.2-6 [M22]

Which of these laws hold for every floating point number `u`?
(a) `0 ⊖ (0 ⊖ u) = u`; (b) `1 ⊘ (1 ⊘ u) = u`.

The answer: (a) holds in every base `b > 1` and precision `p ≥ 1`, while (b) does not; it fails
already in eight-digit decimal arithmetic.

Kind: K2.
-/

namespace TAOCP.S4_2_2.Ex6

open TAOCP.S4_2_1

def statement : Prop :=
  (∀ b p : ℕ, 1 < b → 1 ≤ p → ∀ u : ℝ, IsFP b p u → fsub b p 0 (fsub b p 0 u) = u) ∧
    ¬ ∀ u : ℚ, IsFP 10 8 u → u ≠ 0 → fdiv 10 8 1 (fdiv 10 8 1 u) = u

end TAOCP.S4_2_2.Ex6
