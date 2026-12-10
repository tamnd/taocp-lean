/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.4-9 [M25]

Let `n ≥ 3` be odd, and suppose that the Carmichael function `λ(n)` (the
exponent of the group of units modulo `n`, Mathlib's
`ArithmeticFunction.carmichael`) divides `n - 1` but is not `n - 1`. Show that
`n` is a product of distinct primes, at least three of them: `n` is
squarefree with at least three prime factors. The subtraction `n - 1` does
not truncate, as `n ≥ 3`.

Kind: K1.
-/

namespace TAOCP.S4_5_4.Ex9

def statement : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n → ArithmeticFunction.carmichael n ∣ n - 1 →
    ArithmeticFunction.carmichael n ≠ n - 1 → Squarefree n ∧ 3 ≤ n.primeFactors.card

end TAOCP.S4_5_4.Ex9
