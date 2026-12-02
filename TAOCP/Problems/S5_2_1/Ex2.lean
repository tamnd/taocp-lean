/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_2_1

/-!
# Exercise 5.2.1-2 [11]

Does straight insertion still sort correctly if a new record is placed in front of the first record with an equal key, instead of behind it? The answer is yes. The statement says that both variants return a list of increasing keys that is a permutation of the input: the variant that passes equal keys (`TAOCP.S5_2_1.isort`) and the variant of Mathlib, which stops at an equal key (`List.insertionSort`).

Kind: K3.
-/

namespace TAOCP.S5_2_1.Ex2

def statement : Prop :=
  ∀ l : List ℕ,
    ((TAOCP.S5_2_1.isort (fun b : ℕ => b) l).Pairwise (· ≤ ·) ∧
        (TAOCP.S5_2_1.isort (fun b : ℕ => b) l).Perm l) ∧
      ((l.insertionSort (· ≤ ·)).Pairwise (· ≤ ·) ∧ (l.insertionSort (· ≤ ·)).Perm l)

end TAOCP.S5_2_1.Ex2
