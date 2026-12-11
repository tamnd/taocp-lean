/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_4.Ex11

namespace TAOCP.S4_2_4.Ex11

theorem solved : statement := by
  intro b hb μ _ h
  simpa only [one_div] using h.inv hb

end TAOCP.S4_2_4.Ex11
