/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S6_2_1.Ex1

namespace TAOCP.S6_2_1.Ex1

theorem solved : statement := by
  intro K k N h
  exact search_fail K k N 0 N (by simp) (Nat.zero_le _) h

end TAOCP.S6_2_1.Ex1
