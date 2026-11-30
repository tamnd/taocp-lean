/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.1-5 [21]

Show by induction that every integer greater than 1 is a product of one or more primes. The exercise defines a prime as an integer greater than 1 whose only positive divisors are 1 and itself. The statement uses that definition, as `IsPrime`, and not `Nat.Prime` of Mathlib. The file `TAOCP/Fidelity/S1_2_1.lean` shows that the two agree.

Kind: K1.
-/

namespace TAOCP.S1_2_1.Ex5

/-- The exercise's definition of a prime. -/
def IsPrime (p : ℕ) : Prop := 1 < p ∧ ∀ d : ℕ, 0 < d → d ∣ p → d = 1 ∨ d = p

def statement : Prop :=
  ∀ n : ℕ, 1 < n → ∃ l : List ℕ, l ≠ [] ∧ (∀ p ∈ l, IsPrime p) ∧ l.prod = n

end TAOCP.S1_2_1.Ex5
