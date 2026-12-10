/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_5

/-!
# Exercise 6.5-19 [M22]

The exercise asks to analyze the design (15), which sends the bytes to `32` locations, as (14) analyzes (13): for a basic query with `k` unspecified bits, how many locations must be read on the average, and how many in the worst case?

The answer, for `k = 8, 7, ..., 0`: the means are `32, 22, 104/7, 69/7, 45/7, 33/8, 73/28, 13/8, 1`, and the worst cases are `32, 22, 18, 15, 11, 8, 4, 2, 1`. The statement indexes by `t = 8 - k` specified bits, so no subtraction appears, and uses `avgLocs`, `tableHash` and `tableLocs` of the section file with row `r` of (15) at location `r`.

Kind: K7.
-/

namespace TAOCP.S6_5.Ex19

open Finset

/-- The means for `t = 0, ..., 8` specified bits. -/
def means : List ℚ := [32, 22, 104 / 7, 69 / 7, 45 / 7, 33 / 8, 73 / 28, 13 / 8, 1]

/-- The worst cases for `t = 0, ..., 8` specified bits. -/
def worst : List ℕ := [32, 22, 18, 15, 11, 8, 4, 2, 1]

def statement : Prop :=
  ∀ t : Fin 9,
    avgLocs (tableHash brouwer15 id) t = means[t]! ∧
    (∀ q : Query (Fin 8), nspec q = t → tableLocs brouwer15 id q ≤ worst[t]!) ∧
    ∃ q : Query (Fin 8), nspec q = t ∧ tableLocs brouwer15 id q = worst[t]!

end TAOCP.S6_5.Ex19
