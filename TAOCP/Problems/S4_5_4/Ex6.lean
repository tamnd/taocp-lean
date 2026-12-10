/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.4-6 [M24]

Let `p` be an odd prime that does not divide `N`. Count the `x` with
`0 ≤ x < p` for which `x^2 - N` is congruent to a square `y^2` modulo `p`,
and show that the count is `(p + 1)/2` or `(p - 1)/2`. The congruence is
written `x^2 ≡ y^2 + N` to stay in the natural numbers, and `y` may be taken
below `p`. The conclusion says that twice the count is `p + 1` or `p - 1`.

Kind: K1.
-/

namespace TAOCP.S4_5_4.Ex6

def statement : Prop :=
  ∀ p N : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ N →
    2 * ((Finset.range p).filter (fun x => ∃ y < p, x ^ 2 % p = (y ^ 2 + N) % p)).card = p + 1 ∨
    2 * ((Finset.range p).filter (fun x => ∃ y < p, x ^ 2 % p = (y ^ 2 + N) % p)).card + 1 = p

end TAOCP.S4_5_4.Ex6
