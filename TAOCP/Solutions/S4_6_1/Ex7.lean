/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_6_1.Ex7

namespace TAOCP.S4_6_1.Ex7

open Polynomial

theorem solved : statement := by
  intro S _ _ _ p
  rw [Polynomial.isUnit_iff]
  constructor
  · rintro ⟨c, hc, h⟩; exact ⟨c, hc, h.symm⟩
  · rintro ⟨c, hc, h⟩; exact ⟨c, hc, h.symm⟩

end TAOCP.S4_6_1.Ex7
