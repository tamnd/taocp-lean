/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_4_4.Ex2

namespace TAOCP.S5_4_4.Ex2

theorem solved : statement := fun _ hP _ _ hnm _ _ _ hj =>
  TAOCP.S5_4_4.dist_le_of_lt hP hnm hj

end TAOCP.S5_4_4.Ex2
