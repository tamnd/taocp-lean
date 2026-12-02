/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_2_5

/-!
# Exercise 5.2.5-2 [13]

Is Algorithm R a stable sorting method? The answer is no: it is anti-stable. The first pass reads the records from the last to the first, so records with equal keys leave in the reverse of their input order. The model is `TAOCP.S5_2_5.algR`, with records that are pairs of naturals and the first component as the key. The statement has two parts, for every radix `M > 0` and every number of passes `p`. The first part says that the sort is not stable in the sense of the previous sections, and the second says that for each key `k` the records with key `k` leave in the reverse order.

Kind: K2.
-/

namespace TAOCP.S5_2_5.Ex2

def statement : Prop :=
  (¬ ∀ (M p : ℕ), 0 < M → ∀ (l : List (ℕ × ℕ)) (k : ℕ),
      (TAOCP.S5_2_5.algR M p Prod.fst l).filter (fun y => decide (y.1 = k)) =
        l.filter (fun y => decide (y.1 = k))) ∧
  ∀ (M p : ℕ), 0 < M → ∀ (l : List (ℕ × ℕ)) (k : ℕ),
    (TAOCP.S5_2_5.algR M p Prod.fst l).filter (fun y => decide (y.1 = k)) =
      (l.filter (fun y => decide (y.1 = k))).reverse

end TAOCP.S5_2_5.Ex2
