/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_2_4.Ex21

namespace TAOCP.S5_2_4.Ex21

theorem solved : statement := fun l =>
  ⟨TAOCP.S5_2_4.msortInv_eq_invs l, TAOCP.S5_2_4.msort_sorted l, TAOCP.S5_2_4.msort_perm l⟩

end TAOCP.S5_2_4.Ex21
