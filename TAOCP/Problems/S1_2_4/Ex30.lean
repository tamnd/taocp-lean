/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-30 [M30]

Prove that `φ` of exercise 27 is multiplicative, and find `φ(1000000)`. The exercise also asks for a method to compute `φ(n)` from the factors of `n`. The method is in the handbook.

Kinds: K1, K3.
-/

namespace TAOCP.S1_2_4.Ex30

/-- `φ(n)` of the exercise: the number of `k` in `{0, ..., n - 1}` that are relatively prime to `n`. -/
def phi (n : ℕ) : ℕ := ((Finset.range n).filter fun k => Nat.gcd k n = 1).card

/-- `f` is multiplicative: `f (r s) = f r f s` for relatively prime positive `r` and `s`. -/
def IsMultiplicative (f : ℕ → ℕ) : Prop :=
  ∀ r s : ℕ, 0 < r → 0 < s → Nat.Coprime r s → f (r * s) = f r * f s

def answer : ℕ := 400000

def statement : Prop :=
  IsMultiplicative phi ∧ phi 1000000 = answer

end TAOCP.S1_2_4.Ex30
