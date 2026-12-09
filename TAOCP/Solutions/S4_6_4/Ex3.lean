/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_6_4.Ex3

namespace TAOCP.S4_6_4.Ex3

open TAOCP.S4_6_4

theorem solved : statement := fun R _ n u x y =>
  ⟨eval_hornerTwo n u x y, muls_hornerTwo n u, adds_hornerTwo n u⟩

end TAOCP.S4_6_4.Ex3
