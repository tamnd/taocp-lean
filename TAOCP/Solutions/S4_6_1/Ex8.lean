/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_6_1.Ex8

namespace TAOCP.S4_6_1.Ex8

open Polynomial

theorem solved : statement := by
  intro u hu hdeg
  have hprim : u.IsPrimitive := hu.isPrimitive hdeg.ne'
  have := (hprim.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hu
  convert this using 2

end TAOCP.S4_6_1.Ex8
