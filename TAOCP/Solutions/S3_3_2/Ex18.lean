/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_3_2.Ex18

namespace TAOCP.S3_3_2.Ex18

theorem solved : statement :=
  ⟨serialCorr_two, serialCorr_three, fun _ U => serialDen_eq_zero_iff U⟩

end TAOCP.S3_3_2.Ex18
