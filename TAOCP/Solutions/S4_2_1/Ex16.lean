/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_1.Ex16

namespace TAOCP.S4_2_1.Ex16

theorem solved : statement := by
  intro a b c d h
  obtain ⟨h1, h2⟩ := smith_spec a b c d h
  have hz : (c : ℂ) + d * Complex.I ≠ 0 := by
    intro h0
    have hr := congrArg Complex.re h0
    have hi := congrArg Complex.im h0
    simp at hr hi
    tauto
  rw [eq_div_iff hz]
  apply Complex.ext <;> simp <;> linarith

end TAOCP.S4_2_1.Ex16
