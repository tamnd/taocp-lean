/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.3.2-6 [M22]

Let `e`, `f`, `g`, `c` and `d` be natural numbers.

(a) `2^e ≡ 2^f (modulo 2^g - 1)` holds exactly when `e ≡ f (modulo g)`.

(b) If `e mod f = d` and `c e mod f = 1`, then
`((1 + 2^d + 2^(2d) + ⋯ + 2^((c-1)d)) (2^e - 1)) mod (2^f - 1) = 1`. This is an explicit inverse of
`2^e - 1` modulo `2^f - 1`, as the constants (23) need for moduli of that form.

The subtractions `2^e - 1`, `2^f - 1` and `2^g - 1` cannot truncate, since every power of `2` is
at least `1`.

Kind: K1.
-/

namespace TAOCP.S4_3_2.Ex6

def statement : Prop :=
  (∀ e f g : ℕ, 2 ^ e ≡ 2 ^ f [MOD 2 ^ g - 1] ↔ e ≡ f [MOD g]) ∧
  (∀ c d e f : ℕ, e % f = d → c * e % f = 1 →
    ((∑ k ∈ Finset.range c, 2 ^ (k * d)) * (2 ^ e - 1)) % (2 ^ f - 1) = 1)

end TAOCP.S4_3_2.Ex6
