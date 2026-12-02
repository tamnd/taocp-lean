/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_2_5.Ex2

namespace TAOCP.S5_2_5.Ex2

theorem solved : statement := by
  refine ⟨fun h => ?_, fun M p hM l k => TAOCP.S5_2_5.algR_filter hM p Prod.fst l k⟩
  have := h 10 1 (by norm_num) [(1, 0), (1, 1)] 1
  revert this
  decide

end TAOCP.S5_2_5.Ex2
