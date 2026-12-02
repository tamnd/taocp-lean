/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_2_2

/-!
# Exercise 5.2.2-3 [10]

The bubble sort is stable: records with equal keys keep their relative order.

Kind: K3.
-/

namespace TAOCP.S5_2_2.Ex3

/-- For records `(key, tag)` sorted by the key, the records with a given key come out in the order they went in. -/
def statement : Prop :=
  ∀ (l : List (ℕ × ℕ)) (k : ℕ),
    (bubbleSort Prod.fst l).filter (fun x => decide (x.1 = k)) = l.filter (fun x => decide (x.1 = k))

end TAOCP.S5_2_2.Ex3
