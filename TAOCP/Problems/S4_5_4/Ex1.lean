/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_5_4

/-!
# Exercise 4.5.4-1 [10]

The trial divisors of Algorithm A may include numbers that are not prime.
Explain why such a number never appears in the output. Here the divisors are
any increasing sequence, starting at 2 or more, that contains every prime
(`TrialDivisors`), and the output of Algorithm A on `N > 0` is `trial d N`.
The statement says that a divisor `d k` that is not prime is never output.

Kind: K1.
-/

namespace TAOCP.S4_5_4.Ex1

open TAOCP.S4_5_4

def statement : Prop :=
  ∀ d : ℕ → ℕ, TrialDivisors d → ∀ N k : ℕ, 0 < N → ¬ (d k).Prime → d k ∉ trial d N

end TAOCP.S4_5_4.Ex1
