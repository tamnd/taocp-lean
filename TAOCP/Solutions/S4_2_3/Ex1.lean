/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_3.Ex1

namespace TAOCP.S4_2_3.Ex1

/-- The quotient `.180 / .314` truncated to six places is `.573248`, the correction
`.573 × .000159 / .314` truncated to six places is `.000290`, and the difference is `.572958`. -/
theorem solved : statement := by
  unfold statement
  decide +kernel

end TAOCP.S4_2_3.Ex1
