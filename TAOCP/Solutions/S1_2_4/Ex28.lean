/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex28

/-! # Exercise 1.2.4-28: a solution -/

namespace TAOCP.S1_2_4.Ex28

/-- The solution of exercise 1.2.4-28. -/
theorem solved : statement := by
  intro m hm a h
  have hphi : phi m = Nat.totient m := by
    unfold phi Nat.totient
    congr 1
    apply Finset.filter_congr
    intro k _
    rw [Nat.coprime_comm]
  rw [hphi]
  haveI : NeZero m := ⟨hm.ne'⟩
  have hc : IsCoprime a m := by rw [Int.isCoprime_iff_gcd_eq_one]; exact h
  obtain ⟨u, v, huv⟩ := hc
  have hu : IsUnit (a : ZMod m) := by
    refine isUnit_iff_exists_inv.2 ⟨(u : ZMod m), ?_⟩
    have := congrArg (Int.cast : ℤ → ZMod m) huv
    simp at this
    rw [mul_comm]; exact this
  have h2 : (a : ZMod m) ^ Nat.totient m = 1 := by
    have := ZMod.pow_totient hu.unit
    have h := congrArg Units.val this
    simp only [Units.val_pow_eq_pow_val, Units.val_one, IsUnit.unit_spec] at h
    exact h
  exact (ZMod.intCast_eq_intCast_iff _ _ m).1 (by simpa using h2)

end TAOCP.S1_2_4.Ex28
