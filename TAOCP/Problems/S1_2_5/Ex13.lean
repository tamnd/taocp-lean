/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-13 [M23]

Wilson's theorem: if `p` is prime then `(p - 1)! mod p = p - 1`. The exercise suggests pairing the numbers of `{1, ..., p - 1}` whose product modulo `p` is 1. The statement is the theorem, and the method is in the handbook. The subtraction `p - 1` on `ℕ` does not truncate, because a prime is at least 2.

Kind: K1.
-/

namespace TAOCP.S1_2_5.Ex13

def statement : Prop :=
  ∀ p : ℕ, p.Prime → (p - 1).factorial % p = p - 1

end TAOCP.S1_2_5.Ex13
