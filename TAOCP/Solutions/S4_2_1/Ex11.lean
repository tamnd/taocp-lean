/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_1.Ex11

namespace TAOCP.S4_2_1.Ex11

theorem solved : statement :=
  ⟨(50, 10000001 / 10 ^ 8), (50, 99999990 / 10 ^ 8),
    normalized_of_mul (by norm_num) (by norm_num) 10000001 (by norm_num) (by decide) (by decide),
    normalized_of_mul (by norm_num) (by norm_num) 99999990 (by norm_num) (by decide) (by decide),
    by decide +kernel⟩

end TAOCP.S4_2_1.Ex11
