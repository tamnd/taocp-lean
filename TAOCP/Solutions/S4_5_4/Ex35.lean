/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S4_5_4.Ex35

/-! # Exercise 4.5.4-35: a solution

Here `N mod 8 = 21 mod 8 = 5`. So `(-1/N) = 1` because `N mod 4 = 1`, and
`(2/N) = -1` because `N mod 8` is neither 1 nor 7.
-/

namespace TAOCP.S4_5_4.Ex35

/-- The solution of exercise 4.5.4-35. -/
theorem solved : statement := by
  intro p q _ _ hp8 hq8
  have h8 : p * q % 8 = 5 := by
    rw [Nat.mul_mod, hp8, hq8]
  have hodd : Odd (p * q) := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_neg_one hodd, jacobiSym.at_two hodd, ZMod.χ₄_nat_one_mod_four (by omega),
    ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right (by omega), ite_eq_right (by omega)]
  norm_num

end TAOCP.S4_5_4.Ex35
