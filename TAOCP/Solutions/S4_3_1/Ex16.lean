/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_3_1.Ex16

namespace TAOCP.S4_3_1.Ex16

theorem solved : statement := by
  intro b v hv _ u hu
  exact TAOCP.S4_3_1.divShort_spec hv u hu

end TAOCP.S4_3_1.Ex16
