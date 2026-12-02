/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_3_1.Ex21

namespace TAOCP.S5_3_1.Ex21

open TAOCP.S5_3_1

theorem solved : statement := fun t h => BTree.height_minimal_of_cond t h

end TAOCP.S5_3_1.Ex21
