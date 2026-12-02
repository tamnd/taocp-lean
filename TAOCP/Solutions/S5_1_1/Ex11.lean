/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_1_1.Ex11

/-! # Exercise 5.1.1-11: a solution -/

namespace TAOCP.S5_1_1.Ex11

open TAOCP.S5_1_1 Finset

/-- Part (b): a transitive set of pairs with a transitive complement is a set of inversions. -/
theorem part_b (n : ℕ) (E : Set (Fin n × Fin n)) (hE : E ⊆ {p | p.2 < p.1})
    (htr : IsTransitive E) (hctr : IsTransitive ({p | p.2 < p.1} \ E)) :
    ∃ σ : Equiv.Perm (Fin n), invPairs σ = E := by
  classical
  -- `R x y` says that `x` stands to the left of `y`
  let R : Fin n → Fin n → Prop := fun x y => (y < x ∧ (x, y) ∈ E) ∨ (x < y ∧ (y, x) ∉ E)
  have hirr : ∀ x, ¬ R x x := by
    intro x h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact lt_irrefl _ h1
  have htot : ∀ x y, x ≠ y → R x y ∨ R y x := by
    intro x y hxy
    rcases lt_or_gt_of_ne hxy with h | h
    · by_cases hy : (y, x) ∈ E
      · exact Or.inr (Or.inl ⟨h, hy⟩)
      · exact Or.inl (Or.inr ⟨h, hy⟩)
    · by_cases hx : (x, y) ∈ E
      · exact Or.inl (Or.inl ⟨h, hx⟩)
      · exact Or.inr (Or.inr ⟨h, hx⟩)
  have htrans : ∀ x y z, R x y → R y z → R x z := by
    intro x y z hxy hyz
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hyz with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨lt_trans h3 h1, htr x y z h2 h4⟩
    · rcases lt_trichotomy x z with h | h | h
      · exact Or.inr ⟨h, fun hzx => h4 (htr z x y hzx h2)⟩
      · subst h
        exact absurd h2 h4
      · refine Or.inl ⟨h, ?_⟩
        by_contra hn
        have hxz : (x, z) ∈ ({p | p.2 < p.1} \ E : Set (Fin n × Fin n)) := ⟨h, hn⟩
        have hzy : (z, y) ∈ ({p | p.2 < p.1} \ E : Set (Fin n × Fin n)) := ⟨h3, h4⟩
        exact (hctr x z y hxz hzy).2 h2
    · rcases lt_trichotomy x z with h | h | h
      · exact Or.inr ⟨h, fun hzx => h2 (htr y z x h4 hzx)⟩
      · subst h
        exact absurd h4 h2
      · refine Or.inl ⟨h, ?_⟩
        by_contra hn
        have hxz : (x, z) ∈ ({p | p.2 < p.1} \ E : Set (Fin n × Fin n)) := ⟨h, hn⟩
        have hyx : (y, x) ∈ ({p | p.2 < p.1} \ E : Set (Fin n × Fin n)) := ⟨h1, h2⟩
        exact (hctr y x z hyx hxz).2 h4
    · exact Or.inr ⟨lt_trans h1 h3, fun hzx =>
        (hctr z y x ⟨h3, h4⟩ ⟨h1, h2⟩).2 hzx⟩
  let rank : Fin n → ℕ := fun x => #(univ.filter fun z => R z x)
  have hmono : ∀ x y, R x y → rank x < rank y := by
    intro x y hxy
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · refine ⟨x, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]; exact hxy
      · simp only [mem_filter, mem_univ, true_and]; exact hirr x
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      exact htrans z x y hz hxy
  have hlt : ∀ x, rank x < n := by
    intro x
    have : rank x < #(univ : Finset (Fin n)) := by
      apply card_lt_card
      rw [ssubset_iff_of_subset (subset_univ _)]
      exact ⟨x, mem_univ _, by simp only [mem_filter, mem_univ, true_and]; exact hirr x⟩
    simpa using this
  let f : Fin n → Fin n := fun x => ⟨rank x, hlt x⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hv : rank x = rank y := congrArg Fin.val hxy
    rcases htot x y hne with h | h
    · exact absurd hv (ne_of_lt (hmono x y h))
    · exact absurd hv (ne_of_gt (hmono y x h))
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  refine ⟨e.symm, ?_⟩
  ext ⟨x, y⟩
  have hs : ∀ z, e.symm.symm z = f z := fun z => by simp [e]
  change (y < x ∧ e.symm.symm x < e.symm.symm y) ↔ (x, y) ∈ E
  rw [hs, hs]
  constructor
  · rintro ⟨hyx, h⟩
    by_contra hn
    have : R y x := Or.inr ⟨hyx, hn⟩
    have := hmono y x this
    have h' : rank x < rank y := h
    omega
  · intro h
    have hyx : y < x := hE h
    exact ⟨hyx, hmono x y (Or.inl ⟨hyx, h⟩)⟩

/-- The solution of exercise 5.1.1-11. -/
theorem solved : statement := by
  refine ⟨fun n σ => ⟨?_, ?_⟩, part_b⟩
  · intro a b c hab hbc
    obtain ⟨h1, h2⟩ := hab
    obtain ⟨h3, h4⟩ := hbc
    exact ⟨lt_trans h3 h1, lt_trans h2 h4⟩
  · intro a b c hab hbc
    obtain ⟨h1, h2⟩ := hab
    obtain ⟨h3, h4⟩ := hbc
    exact ⟨lt_trans h3 h1, lt_trans h4 h2⟩

end TAOCP.S5_1_1.Ex11
