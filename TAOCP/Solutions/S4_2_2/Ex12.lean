/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_2.Ex12

namespace TAOCP.S4_2_2.Ex12

/-- The relations (46) and Theorem B hold for all `u` and `v`, so in particular in the case of
the exercise. -/
theorem solved : statement :=
  fun _ _ hb hp _ _ hu hv _ => ⟨(thmB_exact hb hp hu hv).1, (thmB_exact hb hp hu hv).2.1,
    (thmB_exact hb hp hu hv).2.2, thmB hb hp hu hv⟩

end TAOCP.S4_2_2.Ex12
