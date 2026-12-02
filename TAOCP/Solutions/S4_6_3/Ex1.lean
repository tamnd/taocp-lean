/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_6_3.Ex1

/-! # Exercise 4.6.3-1: a solution -/

namespace TAOCP.S4_6_3.Ex1

open TAOCP.S4_6_3

/-- The solution of exercise 4.6.3-1. -/
theorem solved : statement := fun _ _ x n hn => algA_final_z x n hn

end TAOCP.S4_6_3.Ex1
