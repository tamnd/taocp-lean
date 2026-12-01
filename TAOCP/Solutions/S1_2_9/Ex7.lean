/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_9
import TAOCP.Solutions.S1_2_9.Basic
import TAOCP.Problems.S1_2_9.Ex7

/-! # Exercise 1.2.9-7: a solution -/

namespace TAOCP.S1_2_9.Ex7

/-- The solution of exercise 1.2.9-7. The sums `h_m` start with `h_0 = 1` and obey Eq. (39), so they are the sums over partitions of Eq. (38). -/
theorem solved : statement := by
  intro ι s x m
  exact partition_formula (powSum s x) (hh s x) (hh_zero s x) (eq39 s x) m

end TAOCP.S1_2_9.Ex7
