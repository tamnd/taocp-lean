/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_1_1.Ex7
import TAOCP.Solutions.S5_1_1.Basic

/-! # Exercise 5.1.1-7: a solution -/

namespace TAOCP.S5_1_1.Ex7

open TAOCP.S5_1_1 Finset

variable {n : ℕ}

/-- Reflect both the places and the values of a permutation. -/
def conj (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := Fin.revPerm * τ * Fin.revPerm

theorem conj_apply (τ : Equiv.Perm (Fin n)) (i : Fin n) : conj τ i = Fin.rev (τ (Fin.rev i)) := by
  simp [conj, Equiv.Perm.mul_apply]

theorem conj_injective : Function.Injective (conj (n := n)) := by
  intro a b h
  refine Equiv.ext fun i => ?_
  have := congrArg (fun f => f (Fin.rev i)) (congrArg DFunLike.coe h)
  simp only [conj_apply, Fin.rev_inj] at this
  simpa using this

/-- The table `c` of a permutation is the table `b` of its reflection, read backwards. -/
theorem invTableFst_eq_conj (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    invTableFst σ j = invTable (conj σ) (Fin.rev j) := by
  have hs : (conj σ).symm (Fin.rev j) = Fin.rev (σ.symm j) := by
    rw [Equiv.symm_apply_eq]
    simp [conj_apply]
  unfold invTableFst invTable
  rw [hs]
  refine card_filter_eq_of_equiv Fin.revPerm _ _ fun i => ?_
  simp [conj_apply, Fin.rev_lt_rev]

/-- The solution of exercise 5.1.1-7. -/
theorem solved : statement := by
  intro n
  have hFst : Function.Injective (fun σ : Equiv.Perm (Fin n) => invTableFst σ) := by
    intro σ σ' h
    apply conj_injective
    apply invTable_injective
    funext k
    have := congrFun h (Fin.rev k)
    simpa [invTableFst_eq_conj] using this
  refine ⟨fun σ j => ?_, hFst, ?_, ?_⟩
  · have hj := j.isLt
    constructor
    · rw [invTablePos_eq]
      have : #(univ.filter fun i : Fin n => i < j ∧ σ j < σ i) ≤ #(univ.filter fun i : Fin n => i < j) :=
        card_le_card fun i hi => by
          simp only [mem_filter, mem_univ, true_and] at hi ⊢
          exact hi.1
      have := card_filter_lt j
      omega
    · rw [invTableFstPos_eq]
      have : #(univ.filter fun i : Fin n => j < i ∧ σ i < σ j) ≤ #(univ.filter fun i : Fin n => j < i) :=
        card_le_card fun i hi => by
          simp only [mem_filter, mem_univ, true_and] at hi ⊢
          exact hi.1
      have := card_filter_gt j
      omega
  · intro σ σ' h
    have h' : invTableFst σ.symm = invTableFst σ'.symm := by
      funext j
      rw [invTableFst_symm, invTableFst_symm]
      exact congrFun h j
    exact Equiv.symm_bijective.injective (hFst h')
  · intro σ σ' h
    have h' : invTable σ.symm = invTable σ'.symm := by
      funext j
      rw [invTable_symm, invTable_symm]
      exact congrFun h j
    exact Equiv.symm_bijective.injective (invTable_injective h')

end TAOCP.S5_1_1.Ex7
