/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_3_2.Ex12

namespace TAOCP.S4_3_2.Ex12

theorem solved : statement := by
  intro m u v hu hv
  rcases Nat.lt_or_ge (u + v) m with h | h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    omega

end TAOCP.S4_3_2.Ex12
