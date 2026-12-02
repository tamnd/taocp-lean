/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_2_3.Ex22

namespace TAOCP.S5_2_3.Ex22

/-- A check of the 120 permutations by kernel evaluation. -/
theorem solved : statement := by
  unfold statement
  decide +kernel

end TAOCP.S5_2_3.Ex22
