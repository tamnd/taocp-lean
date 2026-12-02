/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.2-4 [M21]

Let `u` and `v` be positive integers. Show that `u` has a divisor `u'` and `v` has a divisor `v'` such that `u'` and `v'` are relatively prime and `u' v' = lcm(u, v)`.

Kind: K1.
-/

namespace TAOCP.S4_5_2.Ex4

def statement : Prop :=
  ∀ u v : ℕ, 0 < u → 0 < v →
    ∃ u' v' : ℕ, u' ∣ u ∧ v' ∣ v ∧ Nat.Coprime u' v' ∧ u' * v' = Nat.lcm u v

end TAOCP.S4_5_2.Ex4
