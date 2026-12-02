/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_2_3.Ex16

namespace TAOCP.S5_2_3.Ex16

theorem solved : statement := fun a n x h =>
  ⟨(TAOCP.S5_2_3.heapInsert_heap h x).1, (TAOCP.S5_2_3.heapInsert_heap h x).2,
    TAOCP.S5_2_3.heapInsertMoves_le a n x⟩

end TAOCP.S5_2_3.Ex16
