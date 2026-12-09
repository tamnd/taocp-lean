/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_4_5.Ex1

namespace TAOCP.S5_4_5.Ex1

/-- The recursive form `sobel` of the method does it; the iterative steps O1 to O4 of the answer
give the same operations (`TAOCP.S5_4_5.oscOps_eq_sobel` checks small cases). -/
theorem solved : statement :=
  ⟨sobel, fun P L hP => ⟨_, sobel_tape_lt P L,
    sobel_sorts (by omega) L _ _ (sobel_tape_lt P L) le_rfl⟩, textPhases_eq.symm⟩

end TAOCP.S5_4_5.Ex1
