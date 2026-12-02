/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_2_3.Ex1

namespace TAOCP.S5_2_3.Ex1

theorem solved : statement := by
  unfold statement
  simp only [answer, Bool.false_eq_true, iff_false]
  exact TAOCP.S5_2_3.ssort_not_stable

end TAOCP.S5_2_3.Ex1
