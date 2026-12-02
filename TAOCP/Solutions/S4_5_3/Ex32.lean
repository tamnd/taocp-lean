/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_5_3
import TAOCP.Problems.S4_5_3.Ex32

/-! # Exercise 4.5.3-32: a solution -/

namespace TAOCP.S4_5_3.Ex32

/-- The solution of exercise 4.5.3-32. -/
theorem solved : statement :=
  ⟨fun xs => cont_eq_sum_morse xs, fun xs ys hx hy => cont_append xs ys hx hy⟩

end TAOCP.S4_5_3.Ex32
