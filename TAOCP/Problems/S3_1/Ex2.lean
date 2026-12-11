/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1

/-!
# Exercise 3.1-2 [M22]

A sequence of a million decimal digits is chosen at random. Find the probability that each of the
ten digits occurs exactly 100000 times. The sequences are the maps `Fin 1000000 → Fin 10`, all
`10 ^ 1000000` of them equally likely. The statement says that the probability is the multinomial
coefficient `1000000! / (100000!) ^ 10` divided by `10 ^ 1000000`, with the quotient taken in `ℚ`.

Kind: K3.
-/

namespace TAOCP.S3_1.Ex2

def statement : Prop :=
  (Nat.card {s : Fin 1000000 → Fin 10 //
      ∀ d, (Finset.univ.filter fun i => s i = d).card = 100000} : ℚ) / 10 ^ 1000000 =
    ((Nat.factorial 1000000 : ℚ) / (Nat.factorial 100000 : ℚ) ^ 10) / 10 ^ 1000000

end TAOCP.S3_1.Ex2
