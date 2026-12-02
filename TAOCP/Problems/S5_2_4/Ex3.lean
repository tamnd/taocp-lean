/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_2_4

/-!
# Exercise 5.2.4-3 [20]

Updating. Two files of records have distinct keys in increasing order. The merge is changed so that a record of the first file is discarded when its key also occurs in the second file. The statement is about `TAOCP.S5_2_4.mergeU`, which keeps the record of the second file when keys are equal. For records that are pairs of naturals with the first component as key, the output has strictly increasing keys, and its records are exactly the records of the second file together with the records of the first file whose key is not a key of the second file.

Kind: K3.
-/

namespace TAOCP.S5_2_4.Ex3

def statement : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    xs.Pairwise (fun a b => a.1 < b.1) → ys.Pairwise (fun a b => a.1 < b.1) →
      (TAOCP.S5_2_4.mergeU Prod.fst xs ys).Pairwise (fun a b => a.1 < b.1) ∧
        ∀ z : ℕ × ℕ, z ∈ TAOCP.S5_2_4.mergeU Prod.fst xs ys ↔
          z ∈ ys ∨ (z ∈ xs ∧ ∀ y ∈ ys, y.1 ≠ z.1)

end TAOCP.S5_2_4.Ex3
