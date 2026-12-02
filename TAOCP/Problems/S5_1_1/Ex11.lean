/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_1

/-!
# Exercise 5.1.1-11 [M25]

For a permutation `π`, let `E(π)` be the set of its inversions as pairs of values `(x, y)` with `x > y` and `x` to the left of `y`, and let `Ē(π)` be the set of the non-inversions, the pairs `(x, y)` with `x > y` and `x` to the right of `y`. A set of pairs is transitive when `(a, b)` and `(b, c)` in the set give `(a, c)` in the set. (a) Show that `E(π)` and `Ē(π)` are transitive. (b) Let `E` be a transitive set of pairs `(x, y)` with `x > y`, such that the other pairs with `x > y` also form a transitive set. Show that `E = E(π)` for some permutation `π`. The sets are `TAOCP.S5_1_1.invPairs` and `nonInvPairs`, and the values are numbered from `0`.

Kind: K1.
-/

namespace TAOCP.S5_1_1.Ex11

open TAOCP.S5_1_1

/-- A set of pairs is transitive. -/
def IsTransitive {n : ℕ} (S : Set (Fin n × Fin n)) : Prop :=
  ∀ a b c : Fin n, (a, b) ∈ S → (b, c) ∈ S → (a, c) ∈ S

def statement : Prop :=
  (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), IsTransitive (invPairs σ) ∧ IsTransitive (nonInvPairs σ)) ∧
  ∀ (n : ℕ) (E : Set (Fin n × Fin n)), E ⊆ {p | p.2 < p.1} → IsTransitive E →
    IsTransitive ({p | p.2 < p.1} \ E) → ∃ σ : Equiv.Perm (Fin n), invPairs σ = E

end TAOCP.S5_1_1.Ex11
