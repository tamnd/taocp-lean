/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.2-3 [M23]

For a positive integer `n`, show that the number of ordered pairs `(u, v)` of positive integers with `lcm(u, v) = n` equals the number of divisors of `n ^ 2`. Both `u` and `v` divide `lcm(u, v)`, so the statement counts the pairs inside the divisors of `n`.

Kind: K1.
-/

namespace TAOCP.S4_5_2.Ex3

def statement : Prop :=
  ∀ n : ℕ, 0 < n →
    ((n.divisors ×ˢ n.divisors).filter (fun p : ℕ × ℕ => Nat.lcm p.1 p.2 = n)).card =
      (n ^ 2).divisors.card

end TAOCP.S4_5_2.Ex3
