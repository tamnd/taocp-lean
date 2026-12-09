/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S6_5.Ex6
import TAOCP.V3.S6_5

namespace TAOCP.S6_5.Ex6

theorem solved : statement := by
  intro ι κ α β _ _ _ _ _ _ h₁ h₂ t
  exact avgLocs_composite h₁ h₂ t

end TAOCP.S6_5.Ex6
