/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.9-17 [M25]

What are the coefficients of `1 / (1 - z)^w` when it is expanded as a double power series in `z` and `w`? The coefficient of `z^n w^m` is `[n, m] / n!`, with the Stirling numbers of the first kind. The statement pins these coefficients through the natural exponents: for each `n`, the coefficient of `z^n` in `(1 - z)^(-r)` is `C(r + n - 1, n)`, and it is `∑_m ([n, m] / n!) r^m`. A polynomial in `r` of degree at most `n` is fixed by its values at the natural numbers.

Kind: K3.
-/

namespace TAOCP.S1_2_9.Ex17

/-- The coefficient of `z^n w^m`. -/
def answer (n m : ℕ) : ℚ := (stirling1 n m : ℚ) / n.factorial

def statement : Prop :=
  ∀ n r : ℕ, (Nat.multichoose r n : ℚ) = ∑ m ∈ Finset.range (n + 1), answer n m * (r : ℚ) ^ m

end TAOCP.S1_2_9.Ex17
