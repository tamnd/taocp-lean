/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_6.Ex11

/-! # Exercise 1.2.6-11: a solution (Kummer's theorem) -/

namespace TAOCP.S1_2_6.Ex11

/-- The solution of exercise 1.2.6-11. -/
theorem solved : statement := by
  intro p a b hp
  have : Fact p.Prime := ⟨hp⟩
  have h := multiplicity_choose (p := p) (n := a + b) (k := a) (b := a + b + 2)
    (Nat.le_add_right a b) (lt_of_le_of_lt (Nat.log_le_self p (a + b)) (by omega))
  rw [Nat.add_sub_cancel_left] at h
  have e : ((Finset.range (a + b + 1)).filter fun i =>
        p ^ (i + 1) ≤ a % p ^ (i + 1) + b % p ^ (i + 1)).card =
      ((Finset.Ico 1 (a + b + 2)).filter fun i => p ^ i ≤ a % p ^ i + b % p ^ i).card := by
    simp only [Finset.card_filter]
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add'
      (fun i => if p ^ i ≤ a % p ^ i + b % p ^ i then 1 else 0) 0 (a + b + 1) 1]
  unfold carries
  rw [e, Nat.padicValNat_def]
  exact h

end TAOCP.S1_2_6.Ex11
