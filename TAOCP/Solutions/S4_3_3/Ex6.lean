/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_3_3.Ex6
import TAOCP.V2.S4_3_3

namespace TAOCP.S4_3_3.Ex6

theorem solved : statement := by
  intro k q h
  have hq : q = TAOCP.S4_3_3.qmod k := by
    have := TAOCP.S4_3_3.qmod_closed k
    omega
  subst hq
  exact TAOCP.S4_3_3.six_pairwise_coprime_qmod k

end TAOCP.S4_3_3.Ex6
