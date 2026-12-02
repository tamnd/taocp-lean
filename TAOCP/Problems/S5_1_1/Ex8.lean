/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_1

/-!
# Exercise 5.1.1-8 [M24]

With the tables `b`, `c`, `B`, `C` of exercise 7, find relations between the tables of a permutation and the tables of its inverse. The exercise has no single answer. The statement collects the following relations, where `σ⁻¹` is the inverse. The table `b` of `σ⁻¹` is `C` of `σ`, the table `c` of `σ⁻¹` is `B` of `σ`, the table `B` of `σ⁻¹` is `c` of `σ`, and the table `C` of `σ⁻¹` is `b` of `σ`. Also `σ j = j + C_j - B_j` and `σ⁻¹ j = j + b_j - c_j`, as whole numbers. The places and the values are numbered from `0`.

Kind: K3.
-/

namespace TAOCP.S5_1_1.Ex8

open TAOCP.S5_1_1

def statement : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (j : Fin n),
    invTable σ.symm j = invTableFstPos σ j ∧
    invTableFst σ.symm j = invTablePos σ j ∧
    invTablePos σ.symm j = invTableFst σ j ∧
    invTableFstPos σ.symm j = invTable σ j ∧
    (σ j : ℤ) = j + invTableFstPos σ j - invTablePos σ j ∧
    (σ.symm j : ℤ) = j + invTable σ j - invTableFst σ j

end TAOCP.S5_1_1.Ex8
