/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_2

/-!
# Exercise 4.2.2-1 [M18]

Show that the law (7), `u ⊖ v = -(v ⊖ u)`, follows from the laws (2) to (6) alone.

The floating point numbers are a set `S` of reals closed under negation, and `⊕`, `⊖` are any
two operations. The hypotheses are the laws (2) commutativity, (3) `u ⊖ v = u ⊕ -v`,
(4) `-(u ⊕ v) = -u ⊕ -v`, (5) `u ⊕ v = 0` exactly when `v = -u`, and (6) `u ⊕ 0 = u`, for
`u` and `v` in `S`.

Kind: K1.
-/

namespace TAOCP.S4_2_2.Ex1

def statement : Prop :=
  ∀ (S : Set ℝ) (fa fs : ℝ → ℝ → ℝ), (∀ u ∈ S, -u ∈ S) →
    (∀ u ∈ S, ∀ v ∈ S, fa u v = fa v u) →
    (∀ u ∈ S, ∀ v ∈ S, fs u v = fa u (-v)) →
    (∀ u ∈ S, ∀ v ∈ S, -fa u v = fa (-u) (-v)) →
    (∀ u ∈ S, ∀ v ∈ S, fa u v = 0 ↔ v = -u) →
    (∀ u ∈ S, fa u 0 = u) →
    ∀ u ∈ S, ∀ v ∈ S, fs u v = -fs v u

end TAOCP.S4_2_2.Ex1
