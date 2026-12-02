/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_1_1.Ex29

/-! # Exercise 5.1.1-29: a solution -/

namespace TAOCP.S5_1_1.Ex29

open TAOCP.S5_1_1 Finset

variable {n : ℕ}

/-- The number of inversions as a count of pairs of values `(a, b)`, for any permutation `ρ`
and any reading `f` of the places: it is the pairs with `ρ⁻¹ a < ρ⁻¹ b` that are inverted. -/
theorem inv_reindex (ρ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin n)) :
    inv τ = ∑ p : Fin n × Fin n, if ρ.symm p.1 < ρ.symm p.2 ∧ τ (ρ.symm p.2) < τ (ρ.symm p.1)
      then 1 else 0 := by
  unfold inv inversions
  rw [card_filter]
  exact (Equiv.sum_comp (Equiv.prodCongr ρ.symm ρ.symm)
    (fun p : Fin n × Fin n => if p.1 < p.2 ∧ τ p.2 < τ p.1 then 1 else 0)).symm

/-- The solution of exercise 5.1.1-29. -/
theorem solved : statement := by
  intro n σ σ'
  set τ := σ' * σ with hτ
  have hτapply : ∀ i, τ i = σ' (σ i) := fun i => rfl
  have hτsymm : ∀ x, τ.symm x = σ.symm (σ'.symm x) := fun x => rfl
  -- the three counts as sums over pairs of values
  have e1 : inv τ = ∑ p : Fin n × Fin n,
      if σ.symm p.1 < σ.symm p.2 ∧ σ' p.2 < σ' p.1 then 1 else 0 := by
    rw [inv_reindex σ τ]
    refine sum_congr rfl fun p _ => ?_
    simp [hτapply]
  have e2 : inv σ = ∑ p : Fin n × Fin n,
      if σ.symm p.1 < σ.symm p.2 ∧ p.2 < p.1 then 1 else 0 := by
    rw [inv_reindex σ σ]
    refine sum_congr rfl fun p _ => ?_
    simp
  have e3 : inv σ' = ∑ p : Fin n × Fin n,
      if p.1 < p.2 ∧ σ' p.2 < σ' p.1 then 1 else 0 := by
    unfold inv inversions
    rw [card_filter]
  -- the correction term and its mirror image
  have e4 : (∑ p : Fin n × Fin n,
      if p.1 < p.2 ∧ σ' p.2 < σ' p.1 ∧ σ.symm p.2 < σ.symm p.1 then 1 else 0) =
      ∑ p : Fin n × Fin n,
        if σ.symm p.1 < σ.symm p.2 ∧ p.2 < p.1 ∧ σ' p.1 < σ' p.2 then 1 else 0 := by
    refine (Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n)) _).symm.trans ?_
    refine sum_congr rfl fun p _ => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    exact if_congr (by tauto) rfl rfl
  have key : inv τ + 2 * (∑ p : Fin n × Fin n,
      if p.1 < p.2 ∧ σ' p.2 < σ' p.1 ∧ σ.symm p.2 < σ.symm p.1 then 1 else 0) =
      inv σ + inv σ' := by
    have e5 : (∑ p : Fin n × Fin n,
        if p.1 < p.2 ∧ σ' p.2 < σ' p.1 ∧ σ.symm p.2 < σ.symm p.1 then 1 else 0) +
        (∑ p : Fin n × Fin n,
        if σ.symm p.1 < σ.symm p.2 ∧ p.2 < p.1 ∧ σ' p.1 < σ' p.2 then 1 else 0) +
        inv τ = inv σ + inv σ' := by
      rw [e1, e2, e3]
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      obtain ⟨a, b⟩ := p
      simp only
      have h1 : (σ.symm a : ℕ) = σ.symm b ↔ (a : ℕ) = b := by
        rw [← Fin.ext_iff, ← Fin.ext_iff]; exact σ.symm.injective.eq_iff
      have h2 : (σ' a : ℕ) = σ' b ↔ (a : ℕ) = b := by
        rw [← Fin.ext_iff, ← Fin.ext_iff]; exact σ'.injective.eq_iff
      simp only [Fin.lt_def]
      split_ifs <;> omega
    omega
  refine ⟨by omega, ?_⟩
  -- the criterion
  have hc : (∑ p : Fin n × Fin n,
      if p.1 < p.2 ∧ σ' p.2 < σ' p.1 ∧ σ.symm p.2 < σ.symm p.1 then 1 else 0) = 0 ↔
      ∀ a b : Fin n, a < b → σ' b < σ' a → σ.symm a < σ.symm b := by
    rw [Finset.sum_eq_zero_iff]
    constructor
    · intro h a b hab hq
      by_contra hm
      have := h (a, b) (mem_univ _)
      have hne : σ.symm b < σ.symm a := by
        rcases lt_trichotomy (σ.symm a) (σ.symm b) with h | h | h
        · exact absurd h hm
        · exact absurd (σ.symm.injective h) (ne_of_lt hab)
        · exact h
      simp [hab, hq, hne] at this
    · intro h p _
      obtain ⟨a, b⟩ := p
      by_cases hc : a < b ∧ σ' b < σ' a ∧ σ.symm b < σ.symm a
      · exact absurd (h a b hc.1 hc.2.1) (not_lt_of_gt hc.2.2)
      · simp only [hc, ite_false]
  have hsub : invPairs σ' ⊆ invPairs τ ↔
      ∀ a b : Fin n, a < b → σ' b < σ' a → σ.symm a < σ.symm b := by
    constructor
    · intro h a b hab hq
      have hmem : (σ' a, σ' b) ∈ invPairs σ' :=
        (show σ' b < σ' a ∧ σ'.symm (σ' a) < σ'.symm (σ' b) from ⟨hq, by simpa using hab⟩)
      have := h hmem
      obtain ⟨_, h2⟩ := this
      simpa [hτsymm] using h2
    · intro h ⟨x, y⟩ hxy
      obtain ⟨hyx, h2⟩ := hxy
      refine ⟨hyx, ?_⟩
      show σ.symm (σ'.symm x) < σ.symm (σ'.symm y)
      exact h _ _ h2 (by simpa using hyx)
  rw [hsub, ← hc]
  omega

end TAOCP.S5_1_1.Ex29
