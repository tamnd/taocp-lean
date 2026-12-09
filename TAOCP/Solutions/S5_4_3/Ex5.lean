/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_4_3.Ex5

namespace TAOCP.S5_4_3.Ex5

theorem solved : statement := by
  intro n k hk
  have h := TAOCP.S5_4_3.conv (P := 5) (by norm_num) hk
  simpa [Finset.sum_range_succ] using h

end TAOCP.S5_4_3.Ex5
