/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S6_2_1.Ex28

namespace TAOCP.S6_2_1.Ex28

theorem solved : statement :=
  ⟨leaves_thue, fun _ op h m n x => thue_comp op h m n x⟩

end TAOCP.S6_2_1.Ex28
