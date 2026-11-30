/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-28 [M25]

Euler's theorem: `a^φ(m) ≡ 1` modulo `m` for every positive integer `m` and every `a` that is relatively prime to `m`. Here `φ` is the function of exercise 27. The exercise asks for a proof by the method of Theorem F. The statement is the theorem.

Kind: K1.
-/

namespace TAOCP.S1_2_4.Ex28

/-- `φ(n)` of the exercise: the number of `k` in `{0, ..., n - 1}` that are relatively prime to `n`. -/
def phi (n : ℕ) : ℕ := ((Finset.range n).filter fun k => Nat.gcd k n = 1).card

def statement : Prop :=
  ∀ m : ℕ, 0 < m → ∀ a : ℤ, Int.gcd a m = 1 → a ^ phi m ≡ 1 [ZMOD m]

end TAOCP.S1_2_4.Ex28
