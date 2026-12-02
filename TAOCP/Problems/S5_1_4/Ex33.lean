/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 5.1.4-33 [M25]

For integers `a₁, ..., a_m`, the product of the differences `a_j - a_i` over `i < j`, divided by the product of the differences `j - i`, is an integer. The answer is true, and the statement says so by asserting that the denominator divides the numerator.

Kind: K3.
-/

namespace TAOCP.S5_1_4.Ex33

def statement : Prop :=
  ∀ (m : ℕ) (a : Fin m → ℤ),
    (∏ p ∈ Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2,
        ((p.2 : ℕ) - (p.1 : ℕ) : ℤ)) ∣
      ∏ p ∈ Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2, (a p.2 - a p.1)

end TAOCP.S5_1_4.Ex33
