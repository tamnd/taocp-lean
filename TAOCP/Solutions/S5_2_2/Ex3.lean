/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_2_2.Ex3

/-!
# Exercise 5.2.2-3: a solution

A sweep of the carried element exchanges only strictly out of order neighbours, so two records with equal keys never trade places. The lemma `carry_filter` shows this for one sweep, and `bubbleSort_stable` repeats it over all the passes.
-/

namespace TAOCP.S5_2_2.Ex3

theorem solved : statement := by
  intro l k
  exact bubbleSort_stable Prod.fst k l

end TAOCP.S5_2_2.Ex3
