/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_6_3

/-!
# Exercise 4.6.3-1 [15]

What does the register `Z` hold when Algorithm A (the right-to-left binary method) stops? The statement says that, for every monoid and every `n > 0`, the final `Z` is `x` raised to the power `2 ^ ⌊lg n⌋`, the largest power of two not above `n`.

Kind: K1.
-/

namespace TAOCP.S4_6_3.Ex1

open TAOCP.S4_6_3

def statement : Prop :=
  ∀ (M : Type) [Monoid M] (x : M) (n : ℕ), 0 < n →
    (algA n none x).2.1 = x ^ (2 ^ Nat.log 2 n)

end TAOCP.S4_6_3.Ex1
