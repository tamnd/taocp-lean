/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_2.Ex8

namespace TAOCP.S4_2_2.Ex8

open TAOCP.S4_2_1

theorem solved : statement := by
  unfold statement Verdict Prec Sim Succ Approx scale val
  decide +kernel

end TAOCP.S4_2_2.Ex8
