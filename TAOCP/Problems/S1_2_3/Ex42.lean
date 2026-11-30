/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-42 [M18]

Find the sum of all `n²` entries of the inverse of the combinatorial matrix. The statement takes `x ≠ 0` and `x + n y ≠ 0`.

Kind: K3.
-/

namespace TAOCP.S1_2_3.Ex42

/-- The combinatorial matrix of the section: `y` in every entry, and `x + y` on the diagonal. -/
def comb (K : Type) [Field K] (n : ℕ) (x y : K) : Matrix (Fin n) (Fin n) K :=
  fun i j => y + if i = j then x else 0

def answer (K : Type) [Field K] (n : ℕ) (x y : K) : K := n / (x + n * y)

def statement : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (x y : K), x ≠ 0 → x + n * y ≠ 0 →
    ∑ i, ∑ j, (comb K n x y)⁻¹ i j = answer K n x y

end TAOCP.S1_2_3.Ex42
