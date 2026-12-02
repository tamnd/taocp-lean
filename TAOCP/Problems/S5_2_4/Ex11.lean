/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_2_4

/-!
# Exercise 5.2.4-11 [21]

Is straight two-way list merge sort stable? The answer is yes. The statement is about the bottom-up merge sort `TAOCP.S5_2_4.bsort`, which merges neighbouring runs and puts the record of the left run first when keys are equal. The records are pairs of naturals, the key is the first component, and for each key `k` the records with key `k` appear in the output in the same order as in the input.

Kind: K3.
-/

namespace TAOCP.S5_2_4.Ex11

def statement : Prop :=
  ∀ (l : List (ℕ × ℕ)) (k : ℕ),
    (TAOCP.S5_2_4.bsort Prod.fst l).filter (fun y => decide (y.1 = k)) =
      l.filter (fun y => decide (y.1 = k))

end TAOCP.S5_2_4.Ex11
