/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_1

/-!
# Exercise 6.1-14 [M21]

Two lists of real numbers `x₁, ..., xₙ` and `y₁, ..., yₙ` are given. Which permutation `a` of the subscripts makes the sum of `xᵢ y_{aᵢ}` largest, and which makes it smallest? The largest sum comes from pairing the numbers in the same order, and the smallest from pairing them in opposite order. The statement says that an arrangement `a` such that `x` and `y ∘ a` vary together (`Monovary`) exists and gives a sum at least as large as every other arrangement, and that an arrangement such that they vary in opposite ways (`Antivary`) exists and gives a sum at most as large.

Kind: K3.
-/

namespace TAOCP.S6_1.Ex14

def statement : Prop :=
  ∀ (n : ℕ) (x y : Fin n → ℝ),
    ((∃ a : Equiv.Perm (Fin n), Monovary x (y ∘ a)) ∧
      ∀ a : Equiv.Perm (Fin n), Monovary x (y ∘ a) →
        ∀ σ : Equiv.Perm (Fin n), ∑ i, x i * y (σ i) ≤ ∑ i, x i * y (a i)) ∧
    ((∃ a : Equiv.Perm (Fin n), Antivary x (y ∘ a)) ∧
      ∀ a : Equiv.Perm (Fin n), Antivary x (y ∘ a) →
        ∀ σ : Equiv.Perm (Fin n), ∑ i, x i * y (a i) ≤ ∑ i, x i * y (σ i))

end TAOCP.S6_1.Ex14
