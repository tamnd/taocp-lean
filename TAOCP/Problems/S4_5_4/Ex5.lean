/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.4-5 [21]

Factor 11111 by Fermat's method (Algorithm D, with the sieve moduli 3, 5, 7,
8 and 11). The answer is the pair of factors found, smaller one first; the
statement says that they are primes whose product is 11111. The search
itself, which stops at `x = 156` and `y = 115`, is `fermat_11111` in the
section file.

Kind: K3.
-/

namespace TAOCP.S4_5_4.Ex5

def answer : ℕ × ℕ := (41, 271)

def statement : Prop :=
  answer.1 * answer.2 = 11111 ∧ answer.1.Prime ∧ answer.2.Prime ∧ answer.1 ≤ answer.2

end TAOCP.S4_5_4.Ex5
