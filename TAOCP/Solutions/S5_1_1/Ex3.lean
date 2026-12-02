/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_1_1.Ex3
import TAOCP.Solutions.S5_1_1.Basic

/-! # Exercise 5.1.1-3: a solution -/

namespace TAOCP.S5_1_1.Ex3

open TAOCP.S5_1_1 Finset

/-- The solution of exercise 5.1.1-3. -/
theorem solved : statement := by
  intro n σ j
  set p := σ.symm j with hp
  have hnp : ¬ (j < σ p) := by simp [hp]
  have hsplit := card_split (fun i => j < σ i) id Function.injective_id p hnp
  have htot : #(univ.filter fun i => j < σ i) = n - 1 - j := by
    rw [← card_filter_gt j]
    exact card_filter_eq_of_equiv σ _ _ fun i => Iff.rfl
  have hrev : invTable (σ * Fin.revPerm) j =
      #(univ.filter fun i => p < i ∧ j < σ i) := by
    unfold invTable
    have hs : (σ * Fin.revPerm).symm j = Fin.rev p := by
      rw [Equiv.symm_apply_eq]
      simp [hp, Equiv.Perm.mul_apply]
    rw [hs]
    refine card_filter_eq_of_equiv Fin.revPerm _ _ fun i => ?_
    simp [Equiv.Perm.mul_apply, Fin.lt_rev_iff]
  have hb : invTable σ j = #(univ.filter fun i => i < p ∧ j < σ i) := rfl
  simp only [id] at hsplit
  rw [hrev, hb]
  omega

end TAOCP.S5_1_1.Ex3
