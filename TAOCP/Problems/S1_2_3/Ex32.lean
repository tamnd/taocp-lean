/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-32 [M20]

The product over `j` from 1 to `n` of the sum over `i` from 1 to `m` of `a_ij` is the sum, over all choices `i₁, ..., i_n` in `1..m`, of the product `a_(i₁ 1) ... a_(i_n n)`. The statement writes a choice as a function from `Fin n` to `1..m`, where the element `j` of `Fin n` is the column `j + 1`.

Kind: K1.
-/

namespace TAOCP.S1_2_3.Ex32

def statement : Prop :=
  ∀ (R : Type) [CommRing R] (m n : ℕ) (a : ℕ → ℕ → R),
    ∏ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 m, a i j =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 m), ∏ j : Fin n, a (f j) (j.val + 1)

end TAOCP.S1_2_3.Ex32
