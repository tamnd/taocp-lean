/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-6 [17]

Use Eq. (8) to write `20!` as a product of prime powers. The statement gives the factorization of `20!` as a finitely supported function from primes to exponents.

Kind: K3.
-/

namespace TAOCP.S1_2_5.Ex6

noncomputable def answer : ℕ →₀ ℕ :=
  Finsupp.single 2 18 + Finsupp.single 3 8 + Finsupp.single 5 4 + Finsupp.single 7 2 +
    Finsupp.single 11 1 + Finsupp.single 13 1 + Finsupp.single 17 1 + Finsupp.single 19 1

def statement : Prop :=
  (Nat.factorial 20).factorization = answer

end TAOCP.S1_2_5.Ex6
