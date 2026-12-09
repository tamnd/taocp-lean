/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_6_4.Ex1

namespace TAOCP.S4_6_4.Ex1

open TAOCP.S4_6_4

theorem solved : statement := fun R _ a w x => oddE_correct a w x

end TAOCP.S4_6_4.Ex1
