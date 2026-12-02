/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_1

/-!
# Exercise 5.1.1-29 [28]

The product of two permutations `π = a_1 ... a_n` and `π' = a'_1 ... a'_n` is `a'_(a_1) ... a'_(a_n)`, which is `π'` after `π` as functions. Show that `inv (π π') ≤ inv π + inv π'`, and that equality holds exactly when `π π'` lies below `π'`, that is, when `E(π') ⊆ E(π π')` for the sets `E` of exercise 11. In the statement, the product `π π'` is `σ' * σ`, and the sets are `TAOCP.S5_1_1.invPairs`.

Kind: K1.
-/

namespace TAOCP.S5_1_1.Ex29

open TAOCP.S5_1_1

def statement : Prop :=
  ∀ (n : ℕ) (σ σ' : Equiv.Perm (Fin n)),
    inv (σ' * σ) ≤ inv σ + inv σ' ∧
      (inv (σ' * σ) = inv σ + inv σ' ↔ invPairs σ' ⊆ invPairs (σ' * σ))

end TAOCP.S5_1_1.Ex29
