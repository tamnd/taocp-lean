/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-4 [10]

Write the number of bridge hands of exercise 3 as a product of primes. The answer is the list of the prime factors, with repetition, in increasing order.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex4

def answer : List ℕ := [2, 2, 2, 2, 5, 5, 7, 7, 17, 23, 41, 43, 47]

def statement : Prop :=
  Nat.primeFactorsList (Nat.choose 52 13) = answer

end TAOCP.S1_2_6.Ex4
