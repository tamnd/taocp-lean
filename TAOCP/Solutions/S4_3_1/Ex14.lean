/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_3_1.Ex14

namespace TAOCP.S4_3_1.Ex14

theorem solved : statement := by
  intro b hb u v hu hv
  exact TAOCP.S4_3_1.mulDigits_spec hb hu hv

end TAOCP.S4_3_1.Ex14
