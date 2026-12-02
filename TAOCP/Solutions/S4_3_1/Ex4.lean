/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_3_1.Ex4

namespace TAOCP.S4_3_1.Ex4

theorem solved : statement := by
  intro b hb u v hl hu hv
  exact TAOCP.S4_3_1.addDigits_spec hb hl hu hv

end TAOCP.S4_3_1.Ex4
