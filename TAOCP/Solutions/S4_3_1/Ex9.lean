/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_3_1.Ex9

namespace TAOCP.S4_3_1.Ex9

theorem solved : statement := by
  intro bs u v hu hv hfu hfv
  have := TAOCP.S4_3_1.addMixed_spec bs u v 0 hu hv hfu hfv (by omega)
  simpa using this

end TAOCP.S4_3_1.Ex9
