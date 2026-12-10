/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_2

/-!
# Exercise 4.2.2-15 [M24]

(H. Björk.) Is the computed midpoint of an interval always between its endpoints, that is,
does `u ≤ v` give `u ≤ (u ⊕ v) ⊘ 2 ≤ v`?

The answer: not in general. It holds in binary, for every precision `p ≥ 1`, but it fails in
eight-digit decimal arithmetic.

Kind: K2.
-/

namespace TAOCP.S4_2_2.Ex15

open TAOCP.S4_2_1

def statement : Prop :=
  (∀ p : ℕ, 1 ≤ p → ∀ u v : ℝ, IsFP 2 p u → IsFP 2 p v → u ≤ v →
      u ≤ fdiv 2 p (fadd 2 p u v) 2 ∧ fdiv 2 p (fadd 2 p u v) 2 ≤ v) ∧
    ¬ ∀ u v : ℚ, IsFP 10 8 u → IsFP 10 8 v → u ≤ v →
      u ≤ fdiv 10 8 (fadd 10 8 u v) 2 ∧ fdiv 10 8 (fadd 10 8 u v) 2 ≤ v

end TAOCP.S4_2_2.Ex15
