/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_3_1.Ex12

namespace TAOCP.S4_3_1.Ex12

theorem solved : statement := by
  intro b hb u v hl hu hv hne
  exact TAOCP.S4_3_1.subDigits_complement hb hl hu hv hne

end TAOCP.S4_3_1.Ex12
