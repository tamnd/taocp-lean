/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_3.Ex24

/-! # Exercise 1.2.3-24: a solution -/

namespace TAOCP.S1_2_3.Ex24

/-- The solution of exercise 1.2.3-24. -/
theorem solved : statement := by
  intro S a b hb hb1 hpos
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      Real.logb_mul (hpos j (Finset.mem_insert_self _ _)).ne'
        (Finset.prod_pos fun i hi => hpos i (Finset.mem_insert_of_mem hi)).ne',
      ih fun i hi => hpos i (Finset.mem_insert_of_mem hi)]

end TAOCP.S1_2_3.Ex24
