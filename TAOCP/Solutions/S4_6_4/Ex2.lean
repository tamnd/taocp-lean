/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_6_4.Ex2

namespace TAOCP.S4_6_4.Ex2

open TAOCP.S4_6_4

theorem solved : statement := fun R _ x0 l => by
  rw [horner_map_C, ofList_taylor]

end TAOCP.S4_6_4.Ex2
