/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_2_1

/-!
# Exercise 5.2.1-1 [10]

Is straight insertion a stable sorting method? The answer is yes. A method is stable when records with equal keys stay in their input order. The records here are pairs of naturals, the key is the first component, and the statement says that for each key `k`, the records with key `k` appear in the same order in the output as in the input.

Kind: K3.
-/

namespace TAOCP.S5_2_1.Ex1

def statement : Prop :=
  ∀ (l : List (ℕ × ℕ)) (k : ℕ),
    (TAOCP.S5_2_1.isort Prod.fst l).filter (fun y => decide (y.1 = k)) =
      l.filter (fun y => decide (y.1 = k))

end TAOCP.S5_2_1.Ex1
