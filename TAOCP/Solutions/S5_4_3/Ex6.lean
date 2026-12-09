/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_4_3.Ex6

namespace TAOCP.S5_4_3.Ex6

theorem solved : statement :=
  ⟨TAOCP.S5_4_3.Qmat 5, fun n i => TAOCP.S5_4_3.Qmat_pow_row (by norm_num) n i⟩

end TAOCP.S5_4_3.Ex6
