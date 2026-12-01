/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_5.Ex13

/-! # Exercise 1.2.5-13: a solution -/

namespace TAOCP.S1_2_5.Ex13

/-- The solution of exercise 1.2.5-13 (Wilson's theorem). -/
theorem solved : statement := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have h := ZMod.wilsons_lemma (p := p)
  have h3 : (((p - 1).factorial : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
    rw [h]
    have : 1 ≤ p := hp.one_lt.le
    push_cast [Nat.cast_sub this]
    simp
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h3
  rw [this]
  exact Nat.mod_eq_of_lt (by have := hp.two_le; omega)

end TAOCP.S1_2_5.Ex13
