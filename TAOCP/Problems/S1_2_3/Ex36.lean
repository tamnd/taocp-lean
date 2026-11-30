/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-36 [M23]

The determinant of the `n × n` combinatorial matrix is `x^(n-1) (x + n y)`. The statement takes `n ≥ 1` and a commutative ring.

Kind: K1.
-/

namespace TAOCP.S1_2_3.Ex36

/-- The combinatorial matrix of the section: `y` in every entry, and `x + y` on the diagonal. -/
def comb (R : Type) [CommRing R] (n : ℕ) (x y : R) : Matrix (Fin n) (Fin n) R :=
  fun i j => y + if i = j then x else 0

def statement : Prop :=
  ∀ (R : Type) [CommRing R] (n : ℕ) (x y : R), 1 ≤ n → (comb R n x y).det = x ^ (n - 1) * (x + n * y)

end TAOCP.S1_2_3.Ex36
