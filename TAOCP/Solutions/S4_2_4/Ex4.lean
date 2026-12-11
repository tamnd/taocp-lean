/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_4.Ex4

namespace TAOCP.S4_2_4.Ex4

theorem solved : statement := by
  intro μ _ h u v hu huv hv
  exact h.prob_mant_Ico (by norm_num) hu huv hv

end TAOCP.S4_2_4.Ex4
