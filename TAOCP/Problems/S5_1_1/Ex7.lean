/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_1

/-!
# Exercise 5.1.1-7 [20]

Besides the table `b`, a permutation `a_1 ... a_n` has three more inversion tables. The table `c` has `c_j` equal to the number of entries to the right of the value `j` that are smaller than `j`. The tables `B` and `C` are `B_j = b_(a_j)` and `C_j = c_(a_j)`, indexed by the places. Show that `0 ≤ B_j < j` and `0 ≤ C_j ≤ n - j`, and that each of `c`, `B` and `C` determines the permutation. The statement numbers the places and the values from `0`, so the bounds are `B_j < j + 1` and `C_j + j + 1 ≤ n`, written without subtraction. The tables are `TAOCP.S5_1_1.invTableFst`, `invTablePos` and `invTableFstPos`.

Kind: K1.
-/

namespace TAOCP.S5_1_1.Ex7

open TAOCP.S5_1_1

def statement : Prop :=
  ∀ n : ℕ,
    (∀ (σ : Equiv.Perm (Fin n)) (j : Fin n),
      invTablePos σ j < j + 1 ∧ invTableFstPos σ j + j + 1 ≤ n) ∧
    Function.Injective (fun σ : Equiv.Perm (Fin n) => invTableFst σ) ∧
    Function.Injective (fun σ : Equiv.Perm (Fin n) => invTablePos σ) ∧
    Function.Injective (fun σ : Equiv.Perm (Fin n) => invTableFstPos σ)

end TAOCP.S5_1_1.Ex7
