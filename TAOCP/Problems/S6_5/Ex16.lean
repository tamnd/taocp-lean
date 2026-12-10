/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_5

/-!
# Exercise 6.5-16 [25]

The exercise asks to show that a Steiner triple system on `v` objects gives `v (v - 1) / 6` codewords of `v` bits such that no codeword is contained in the superposition (bitwise or) of two other codewords. The codeword of a triple has its three `1`s at the members of the triple, so a codeword is the triple itself, the superposition is the union and containment is inclusion.

The statement: there are `v (v - 1) / 6` triples, written `6 b = v (v - 1)` (where `v - 1` only truncates for `v = 0`, and then both sides are `0`), and no triple lies inside the union of two others.

Kind: K1.
-/

namespace TAOCP.S6_5.Ex16

def statement : Prop :=
  ∀ (α : Type) [DecidableEq α] (V : Finset α) (B : Finset (Finset α)), IsSteiner V B 3 →
    6 * B.card = V.card * (V.card - 1) ∧
      ∀ b ∈ B, ∀ b₁ ∈ B, ∀ b₂ ∈ B, b ≠ b₁ → b ≠ b₂ → ¬ b ⊆ b₁ ∪ b₂

end TAOCP.S6_5.Ex16
