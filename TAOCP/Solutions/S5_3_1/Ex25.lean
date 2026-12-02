/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_3_1.Ex25

namespace TAOCP.S5_3_1.Ex25

open TAOCP.S5_3_1

theorem solved : statement := fun t hN hmin => BTree.levels_of_7 t hN hmin

end TAOCP.S5_3_1.Ex25
