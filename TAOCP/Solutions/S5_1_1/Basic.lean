/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_1

/-!
# Helpers for the solutions of Section 5.1.1

Counting lemmas for the inversion tables, and the relations between the tables of a permutation and the tables of its inverse (exercise 8). The tables are in `TAOCP/V3/S5_1_1.lean`.
-/

open Finset

namespace TAOCP.S5_1_1

variable {n : ℕ}

/-- Two sets of places have the same size when a permutation maps one onto the other. -/
theorem card_filter_eq_of_equiv (e : Equiv.Perm (Fin n)) (p q : Fin n → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ i, p i ↔ q (e i)) :
    #(univ.filter p) = #(univ.filter q) := by
  refine card_bij (fun i _ => e i) ?_ (fun a _ b _ hab => e.injective hab) ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact (h i).1 hi
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    refine ⟨e.symm b, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and]
    exact (h _).2 (by simpa using hb)

/-- A set of places that avoids `k` splits into the places before `k` and the places after `k`, in the order given by an injective map `f`. -/
theorem card_split {α : Type*} [LinearOrder α] (P : Fin n → Prop) [DecidablePred P]
    (f : Fin n → α) (hf : Function.Injective f) (k : Fin n) (hk : ¬ P k) :
    #(univ.filter P) = #(univ.filter fun i => f i < f k ∧ P i) +
      #(univ.filter fun i => f k < f i ∧ P i) := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro h
      rcases lt_trichotomy (f i) (f k) with h1 | h1 | h1
      · exact Or.inl ⟨h1, h⟩
      · exact absurd (hf h1 ▸ h) hk
      · exact Or.inr ⟨h1, h⟩
    · rintro (h | h) <;> exact h.2
  · rw [disjoint_filter]
    intro i _ h1 h2
    exact absurd h1.1 (not_lt_of_gt h2.1)

theorem card_filter_lt (j : Fin n) : #(univ.filter fun i : Fin n => i < j) = j := by
  have : (univ.filter fun i : Fin n => i < j) = Iio j := by ext; simp
  rw [this, Fin.card_Iio]

theorem card_filter_gt (j : Fin n) : #(univ.filter fun i : Fin n => j < i) = n - 1 - j := by
  have : (univ.filter fun i : Fin n => j < i) = Ioi j := by ext; simp
  rw [this, Fin.card_Ioi]

/-- The table `b` of the inverse is the table `C` of the permutation. -/
theorem invTable_symm (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    invTable σ.symm j = invTableFstPos σ j := by
  unfold invTable invTableFstPos invTableFst
  refine card_filter_eq_of_equiv σ.symm _ _ fun i => ?_
  simp only [Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  exact and_comm

/-- The table `c` of the inverse is the table `B` of the permutation. -/
theorem invTableFst_symm (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    invTableFst σ.symm j = invTablePos σ j := by
  unfold invTableFst invTablePos invTable
  refine card_filter_eq_of_equiv σ.symm _ _ fun i => ?_
  simp only [Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  exact and_comm

/-- The table `B` of the inverse is the table `c` of the permutation. -/
theorem invTablePos_symm (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    invTablePos σ.symm j = invTableFst σ j := by
  unfold invTablePos invTableFst invTable
  refine card_filter_eq_of_equiv σ.symm _ _ fun i => ?_
  simp only [Equiv.symm_symm, Equiv.apply_symm_apply]
  exact and_comm

/-- The table `C` of the inverse is the table `b` of the permutation. -/
theorem invTableFstPos_symm (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    invTableFstPos σ.symm j = invTable σ j := by
  unfold invTableFstPos invTableFst invTable
  refine card_filter_eq_of_equiv σ.symm _ _ fun i => ?_
  simp only [Equiv.symm_symm, Equiv.apply_symm_apply]
  exact and_comm

theorem invTablePos_eq (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    invTablePos σ j = #(univ.filter fun i => i < j ∧ σ j < σ i) := by
  simp [invTablePos, invTable]

theorem invTableFstPos_eq (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    invTableFstPos σ j = #(univ.filter fun i => j < i ∧ σ i < σ j) := by
  simp [invTableFstPos, invTableFst]

/-- The value at a place is the place plus `C` minus `B`. -/
theorem perm_apply_eq (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (σ j : ℤ) = j + invTableFstPos σ j - invTablePos σ j := by
  rw [invTablePos_eq, invTableFstPos_eq]
  have h1 : #(univ.filter fun i => σ i < σ j) = σ j := by
    rw [← card_filter_lt (σ j)]
    exact card_filter_eq_of_equiv σ _ _ fun i => Iff.rfl
  have h2 := card_split (fun i => σ i < σ j) id Function.injective_id j (lt_irrefl _)
  have h3 := card_split (fun i : Fin n => i < j) σ σ.injective j (lt_irrefl _)
  have h4 := card_filter_lt j
  have e1 : (univ.filter fun i => id i < id j ∧ σ i < σ j) =
      univ.filter fun i => σ i < σ j ∧ i < j := by
    ext i; simp [and_comm]
  have e2 : (univ.filter fun i => id j < id i ∧ σ i < σ j) =
      univ.filter fun i => j < i ∧ σ i < σ j := by
    ext i; simp
  have e3 : (univ.filter fun i => σ j < σ i ∧ i < j) =
      univ.filter fun i => i < j ∧ σ j < σ i := by
    ext i; simp [and_comm]
  rw [e1, e2] at h2
  rw [e3] at h3
  omega

end TAOCP.S5_1_1
