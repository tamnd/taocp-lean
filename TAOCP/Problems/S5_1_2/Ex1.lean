/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 5.1.2-1 [M05]

True or false: if `α` is a permutation of the multiset `M₁` and `β` is a permutation of the multiset `M₂`, then the concatenation `α β` is a permutation of the union of `M₁` and `M₂`. The union of multisets in the section adds the multiplicities, which is `+` on `Multiset`. A permutation of a multiset is a list with those elements. The answer is true, and the statement says so.

Kind: K3.
-/

namespace TAOCP.S5_1_2.Ex1

def statement : Prop :=
  ∀ (α : Type) (M₁ M₂ : Multiset α) (a b : List α),
    (a : Multiset α) = M₁ → (b : Multiset α) = M₂ → ((a ++ b : List α) : Multiset α) = M₁ + M₂

end TAOCP.S5_1_2.Ex1
