/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.6.2-6 [M21]

A result of Lagrange (1771): for every prime `p`, the polynomial `x ^ p - x` and the product
`x (x - 1) (x - 2) ... (x - p + 1)` agree modulo `p`. The statement is the identity in
`(ZMod p)[x]`, with the product taken over `x - k` for `0 ≤ k < p`.

Kind: K1.
-/

namespace TAOCP.S4_6_2.Ex6

open Polynomial

def statement : Prop :=
  ∀ p : ℕ, p.Prime →
    (X ^ p - X : (ZMod p)[X]) = ∏ k ∈ Finset.range p, (X - C (k : ZMod p))

end TAOCP.S4_6_2.Ex6
