/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_6_4.Ex5

namespace TAOCP.S4_6_4.Ex5

open TAOCP.S4_6_4

theorem solved : statement := fun R _ a b l n hn x => secondE_correct a b l n hn x

end TAOCP.S4_6_4.Ex5
