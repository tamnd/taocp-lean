/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-39 [M23]

The inverse of the combinatorial matrix is the combinatorial matrix with the entries `(-y + δ_ij (x + n y)) / (x (x + n y))`. The statement takes `x ≠ 0` and `x + n y ≠ 0`, so that the matrix is invertible.

Kind: K1.
-/

namespace TAOCP.S1_2_3.Ex39

/-- The combinatorial matrix of the section: `y` in every entry, and `x + y` on the diagonal. -/
def comb (K : Type) [Field K] (n : ℕ) (x y : K) : Matrix (Fin n) (Fin n) K :=
  fun i j => y + if i = j then x else 0

def statement : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (x y : K), x ≠ 0 → x + n * y ≠ 0 →
    (comb K n x y)⁻¹ = fun i j => (-y + if i = j then x + n * y else 0) / (x * (x + n * y))

end TAOCP.S1_2_3.Ex39
