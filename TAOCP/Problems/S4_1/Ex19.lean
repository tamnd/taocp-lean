/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_1

/-!
# Exercise 4.1-19 [23]

(D. W. Matula.) Let `b ≥ 2` and let `D` be a set of integers that contains exactly one element of
each residue class modulo `b`. Show that every integer `m` is a radix-`b` number
`(a_n ... a_1 a_0)_b` with all digits in `D` if and only if every `m` with `l ≤ m ≤ u` is, where
`l = -max D / (b - 1)` and `u = -min D / (b - 1)`.

A representation of `m` is a nonempty digit list `L` (least significant digit first) with entries
in `D` and `eval id b L = m`. The bounds are stated without division: `l ≤ m ≤ u` is
`-max D ≤ (b - 1) m ≤ -min D`, which is the same since `b - 1 > 0`.

Kind: K3.
-/

namespace TAOCP.S4_1.Ex19

/-- `m` is a radix-`b` number with at least one digit, all digits in `D`. -/
def Rep (b : ℤ) (D : Finset ℤ) (m : ℤ) : Prop :=
  ∃ L : List ℤ, L ≠ [] ∧ (∀ a ∈ L, a ∈ D) ∧ eval id b L = m

def statement : Prop :=
  ∀ (b : ℤ) (D : Finset ℤ) (hne : D.Nonempty), 2 ≤ b →
    (∀ j : ℤ, ∃! a, a ∈ D ∧ a ≡ j [ZMOD b]) →
    ((∀ m, Rep b D m) ↔
      ∀ m, -D.max' hne ≤ (b - 1) * m → (b - 1) * m ≤ -D.min' hne → Rep b D m)

end TAOCP.S4_1.Ex19
