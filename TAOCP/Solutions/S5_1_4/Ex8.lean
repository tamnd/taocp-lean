/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_1_4.Ex8

/-!
# Exercise 5.1.4-8: a solution

For the first part, label each place `i` of the sequence with the pair of the longest increasing and the longest decreasing run that ends at `i`. Two places get different labels, so a sequence with no long monotone run has few labels. For the second part, cut the places into `n` blocks of `n` consecutive places, and let the values increase inside a block and fall from one block to the next.
-/

open Finset

namespace TAOCP.S5_1_4.Ex8

section Labels

variable {β : Type*} [LinearOrder β] {m : ℕ}

/-- The length of the longest strictly increasing run that ends at the place `i`. -/
private noncomputable def incLen (a : Fin m → β) (i : Fin m) : ℕ :=
  open scoped Classical in
  (univ.filter fun t : Finset (Fin m) =>
    i ∈ t ∧ (∀ x ∈ t, x ≤ i) ∧ StrictMonoOn a (t : Set (Fin m))).sup Finset.card

private lemma singleton_mono (a : Fin m → β) (i : Fin m) :
    StrictMonoOn a (({i} : Finset (Fin m)) : Set (Fin m)) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, mem_singleton] at hx hy
  subst hx
  subst hy
  exact absurd hxy (lt_irrefl _)

private lemma incLen_spec (a : Fin m → β) (i : Fin m) :
    ∃ t : Finset (Fin m), i ∈ t ∧ (∀ x ∈ t, x ≤ i) ∧ StrictMonoOn a (t : Set (Fin m)) ∧
      t.card = incLen a i := by
  classical
  have hne : (univ.filter fun t : Finset (Fin m) =>
      i ∈ t ∧ (∀ x ∈ t, x ≤ i) ∧ StrictMonoOn a (t : Set (Fin m))).Nonempty := by
    refine ⟨{i}, ?_⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨mem_singleton_self i, fun x hx => (mem_singleton.1 hx).le, singleton_mono a i⟩
  obtain ⟨t, ht, hc⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  simp only [mem_filter, mem_univ, true_and] at ht
  exact ⟨t, ht.1, ht.2.1, ht.2.2, hc.symm⟩

private lemma le_incLen (a : Fin m → β) {i : Fin m} {t : Finset (Fin m)} (hi : i ∈ t)
    (hle : ∀ x ∈ t, x ≤ i) (hm : StrictMonoOn a (t : Set (Fin m))) : t.card ≤ incLen a i := by
  classical
  unfold incLen
  exact Finset.le_sup (f := Finset.card) (mem_filter.2 ⟨mem_univ _, hi, hle, hm⟩)

private lemma one_le_incLen (a : Fin m → β) (i : Fin m) : 1 ≤ incLen a i := by
  have := le_incLen a (t := {i}) (i := i) (mem_singleton_self i)
    (fun x hx => (mem_singleton.1 hx).le) (singleton_mono a i)
  simpa using this

private lemma incLen_lt (a : Fin m → β) {i j : Fin m} (hij : i < j) (hf : a i < a j) :
    incLen a i < incLen a j := by
  obtain ⟨t, hit, htle, htm, htc⟩ := incLen_spec a i
  have hjt : j ∉ t := fun h => absurd (htle j h) (not_le.2 hij)
  have hlt : ∀ x ∈ t, a x < a j := by
    intro x hx
    rcases (htle x hx).eq_or_lt with rfl | hlt
    · exact hf
    · exact (htm (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hit) hlt).trans hf
  have hmono : StrictMonoOn a ((insert j t : Finset (Fin m)) : Set (Fin m)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, mem_insert] at hx hy
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact absurd hxy (lt_irrefl _)
      · exact absurd hxy (not_lt.2 (lt_of_le_of_lt (htle y hy) hij).le)
    · rcases hy with rfl | hy
      · exact hlt x hx
      · exact htm (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) hxy
  have := le_incLen a (t := insert j t) (i := j) (mem_insert_self _ _)
    (by
      intro x hx
      rcases mem_insert.1 hx with rfl | h
      · exact le_rfl
      · exact (htle x h).trans hij.le) hmono
  rw [card_insert_of_notMem hjt] at this
  omega

end Labels

private theorem part_one (n m : ℕ) (a : Fin m → ℕ) (ha : Function.Injective a) (h : n ^ 2 < m) :
    ∃ s : Finset (Fin m), n < s.card ∧ (StrictMonoOn a s ∨ StrictAntiOn a s) := by
  classical
  by_contra hcon
  have hcon' : ∀ s : Finset (Fin m), n < s.card → ¬ StrictMonoOn a (s : Set (Fin m)) ∧
      ¬ StrictAntiOn a (s : Set (Fin m)) :=
    fun s hs => ⟨fun h => hcon ⟨s, hs, Or.inl h⟩, fun h => hcon ⟨s, hs, Or.inr h⟩⟩
  let b : Fin m → ℕᵒᵈ := fun i => OrderDual.toDual (a i)
  have hinc : ∀ i, incLen a i ≤ n := by
    intro i
    by_contra hlt
    have hlt := lt_of_not_ge hlt
    obtain ⟨t, -, -, hm, hc⟩ := incLen_spec a i
    exact (hcon' t (hc ▸ hlt)).1 hm
  have hdec : ∀ i, incLen b i ≤ n := by
    intro i
    by_contra hlt
    have hlt := lt_of_not_ge hlt
    obtain ⟨t, -, -, hm, hc⟩ := incLen_spec b i
    exact (hcon' t (hc ▸ hlt)).2 hm
  let f : Fin m → ℕ × ℕ := fun i => (incLen a i, incLen b i)
  have key : ∀ i j : Fin m, i < j → f i ≠ f j := by
    intro i j hij hf
    rcases lt_or_gt_of_ne (ha.ne hij.ne) with hlt | hlt
    · have := incLen_lt a hij hlt
      exact this.ne (congrArg Prod.fst hf)
    · have := incLen_lt b hij (OrderDual.toDual_lt_toDual.2 hlt)
      exact this.ne (congrArg Prod.snd hf)
  have hinj : Set.InjOn f (univ : Finset (Fin m)) := by
    intro i _ j _ hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key i j hlt hij
    · exact key j i hlt hij.symm
  have hmaps : ∀ i ∈ (univ : Finset (Fin m)), f i ∈ Icc 1 n ×ˢ Icc 1 n := by
    intro i _
    simp only [f, mem_product, mem_Icc]
    exact ⟨⟨one_le_incLen a i, hinc i⟩, one_le_incLen b i, hdec i⟩
  have hcard := card_le_card_of_injOn f hmaps hinj
  simp only [card_univ, Fintype.card_fin, card_product, Nat.card_Icc, Nat.add_sub_cancel] at hcard
  nlinarith [hcard, h]

/-- The sequence of the second part: `n` blocks of `n` places, rising inside a block and falling
from block to block. -/
private def blocks (n : ℕ) (p : Fin (n ^ 2)) : ℕ := (n - 1 - p.1 / n) * n + p.1 % n

private lemma pos_of_fin {n : ℕ} (p : Fin (n ^ 2)) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exact absurd p.2 (by simp)
  · exact h

private lemma div_lt {n : ℕ} (p : Fin (n ^ 2)) : p.1 / n < n :=
  Nat.div_lt_of_lt_mul (by rw [← pow_two]; exact p.2)

private lemma blocks_div {n : ℕ} (p : Fin (n ^ 2)) : blocks n p / n = n - 1 - p.1 / n := by
  have hn := pos_of_fin p
  unfold blocks
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt (Nat.mod_lt _ hn), zero_add]

private lemma blocks_mod {n : ℕ} (p : Fin (n ^ 2)) : blocks n p % n = p.1 % n := by
  have hn := pos_of_fin p
  unfold blocks
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hn)]

private lemma eq_of_div_mod {n : ℕ} {p q : Fin (n ^ 2)} (h1 : p.1 / n = q.1 / n)
    (h2 : p.1 % n = q.1 % n) : p = q := by
  apply Fin.ext
  have e1 := Nat.div_add_mod p.1 n
  have e2 := Nat.div_add_mod q.1 n
  rw [h1, h2] at e1
  omega

private lemma blocks_injective (n : ℕ) : Function.Injective (blocks n) := by
  intro p q h
  have h1 := blocks_div p
  have h2 := blocks_div q
  have h3 := blocks_mod p
  have h4 := blocks_mod q
  rw [h] at h1 h3
  have := div_lt p
  have := div_lt q
  exact eq_of_div_mod (by omega) (by rw [← h3, h4])

private lemma blocks_mono (n : ℕ) (s : Finset (Fin (n ^ 2))) (hs : StrictMonoOn (blocks n) s) :
    s.card ≤ n := by
  have hblk : ∀ p ∈ s, ∀ q ∈ s, p < q → p.1 / n = q.1 / n := by
    intro p hp q hq hpq
    have h1 := hs (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) hpq
    have h2 : blocks n p / n ≤ blocks n q / n := Nat.div_le_div_right h1.le
    rw [blocks_div, blocks_div] at h2
    have h3 : p.1 / n ≤ q.1 / n := Nat.div_le_div_right (by exact_mod_cast hpq.le)
    have := div_lt p
    have := div_lt q
    omega
  have := card_le_card_of_injOn (fun p : Fin (n ^ 2) => p.1 % n) (s := s) (t := range n)
    (by
      intro p _
      have hn := pos_of_fin p
      exact mem_range.2 (Nat.mod_lt _ hn))
    (by
      intro p hp q hq hpq
      rcases lt_trichotomy p q with h | h | h
      · exact eq_of_div_mod (hblk p hp q hq h) hpq
      · exact h
      · exact (eq_of_div_mod (hblk q hq p hp h) hpq.symm).symm)
  simpa using this

private lemma blocks_anti (n : ℕ) (s : Finset (Fin (n ^ 2))) (hs : StrictAntiOn (blocks n) s) :
    s.card ≤ n := by
  have hblk : ∀ p ∈ s, ∀ q ∈ s, p < q → p.1 / n ≠ q.1 / n := by
    intro p hp q hq hpq heq
    have h1 := hs (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) hpq
    have e1 := Nat.div_add_mod p.1 n
    have e2 := Nat.div_add_mod q.1 n
    rw [heq] at e1
    have hpq' : p.1 < q.1 := hpq
    have h5 : p.1 % n < q.1 % n := by omega
    have h6 : blocks n p < blocks n q := by
      unfold blocks
      rw [heq]
      omega
    exact absurd h1 (not_lt.2 h6.le)
  have := card_le_card_of_injOn (fun p : Fin (n ^ 2) => p.1 / n) (s := s) (t := range n)
    (by
      intro p _
      exact mem_range.2 (div_lt p))
    (by
      intro p hp q hq hpq
      rcases lt_trichotomy p q with h | h | h
      · exact absurd hpq (hblk p hp q hq h)
      · exact h
      · exact absurd hpq.symm (hblk q hq p hp h))
  simpa using this

theorem solved : statement :=
  ⟨fun n m a ha h => part_one n m a ha h,
    fun n => ⟨blocks n, blocks_injective n, fun s hs =>
      hs.elim (blocks_mono n s) (blocks_anti n s)⟩⟩

end TAOCP.S5_1_4.Ex8
