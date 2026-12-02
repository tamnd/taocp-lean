/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_2_4.Ex3

namespace TAOCP.S5_2_4.Ex3

theorem solved : statement := fun xs ys hx hy =>
  ⟨TAOCP.S5_2_4.mergeU_sorted xs ys hx hy, fun z => TAOCP.S5_2_4.mem_mergeU xs ys z hx hy⟩

end TAOCP.S5_2_4.Ex3
