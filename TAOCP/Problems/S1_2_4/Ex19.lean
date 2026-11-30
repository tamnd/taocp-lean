/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-19 [M10]

The law of inverses: if `n` and `m` are relatively prime, there is an integer `n'` with `n n' ≡ 1` modulo `m`. The exercise asks for a proof with the extended Euclid algorithm of Section 1.2.1. The statement is the law, and the method is in the handbook.

Kind: K1.
-/

namespace TAOCP.S1_2_4.Ex19

def statement : Prop :=
  ∀ n m : ℤ, Int.gcd n m = 1 → ∃ n' : ℤ, n * n' ≡ 1 [ZMOD m]

end TAOCP.S1_2_4.Ex19
