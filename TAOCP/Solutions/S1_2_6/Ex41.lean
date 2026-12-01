/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Solutions.S1_2_6.Ex40
import TAOCP.Problems.S1_2_6.Ex41

/-! # Exercise 1.2.6-41: a solution -/

namespace TAOCP.S1_2_6.Ex41

/-- The solution of exercise 1.2.6-41, from the Gamma form of the complex beta integral. -/
theorem solved : statement := fun _ _ hx hy => Ex40.beta_eq_Gamma hx hy

end TAOCP.S1_2_6.Ex41
