/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_3_1.Ex14

namespace TAOCP.S5_3_1.Ex14

open TAOCP.S5_3_1

theorem solved : statement := fun n hn => by
  have h := F_closed n hn
  rw [F_eq_sum] at h
  exact h

end TAOCP.S5_3_1.Ex14
