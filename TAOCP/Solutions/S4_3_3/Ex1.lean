/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_3_3.Ex1

namespace TAOCP.S4_3_3.Ex1

theorem solved : statement := by
  refine ⟨fun n U1 U0 V1 V0 => by ring, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

end TAOCP.S4_3_3.Ex1
