/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 5.1.3: runs

A descent of a word `w : Fin n → Fin m` is a place `i` with `w (i + 1) < w i`, and an ascent is a place `i` with `w i < w (i + 1)`. The places are numbered from `0`, and a descent is stored as the pair `(i, i + 1)`. A permutation with `k` descents has `k + 1` ascending runs.

The Eulerian number `eulerian n k` is the number of permutations of `Fin n` with exactly `k` descents. It is defined by that count, not by a recurrence.

The results proved here are the symmetry `eulerian_symm`, the total `sum_eulerian` (the Eulerian numbers add up to `n!`), the mean `two_mul_sum_runs` (the average number of runs of a permutation of `n ≥ 1` elements is `(n + 1) / 2`) and a few small values. The recurrence for the Eulerian numbers is stated in `eulerianRecurrence`.
-/

open Finset

namespace TAOCP.S5_1_3

/-- The pairs `(i, i + 1)` of neighbouring places of `Fin n`. -/
def adjPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun p => (p.2 : ℕ) = p.1 + 1

/-- The number of descents of a word: the places `i` with `w (i + 1) < w i`. -/
def des {n m : ℕ} (w : Fin n → Fin m) : ℕ :=
  #((adjPairs n).filter fun p => w p.2 < w p.1)

/-- The number of ascents of a word: the places `i` with `w i < w (i + 1)`. -/
def asc {n m : ℕ} (w : Fin n → Fin m) : ℕ :=
  #((adjPairs n).filter fun p => w p.1 < w p.2)

/-- The Eulerian number: the number of permutations of `Fin n` with exactly `k` descents. -/
def eulerian (n k : ℕ) : ℕ :=
  #(univ.filter fun σ : Equiv.Perm (Fin n) => des σ = k)

/-- The statement of the recurrence of the Eulerian numbers, `⟨n+1, k⟩ = (k+1) ⟨n, k⟩ + (n+1-k) ⟨n, k-1⟩`, found by inserting the largest element into a permutation of the others. -/
def eulerianRecurrence : Prop :=
  ∀ n k : ℕ, 1 ≤ k → eulerian (n + 1) k = (k + 1) * eulerian n k + (n + 1 - k) * eulerian n (k - 1)

theorem card_adjPairs (n : ℕ) : #(adjPairs n) = n - 1 := by
  rw [← card_range (n - 1)]
  refine Finset.card_bij (fun p _ => (p.1 : ℕ)) ?_ ?_ ?_
  · intro p hp
    simp only [adjPairs, mem_filter, mem_univ, true_and] at hp
    have := p.2.isLt
    simp only [mem_range]
    omega
  · intro p hp q hq h
    simp only [adjPairs, mem_filter, mem_univ, true_and] at hp hq
    refine Prod.ext (Fin.ext h) (Fin.ext ?_)
    omega
  · intro b hb
    simp only [mem_range] at hb
    refine ⟨(⟨b, by omega⟩, ⟨b + 1, by omega⟩), ?_, rfl⟩
    simp [adjPairs]

theorem des_le {n m : ℕ} (w : Fin n → Fin m) : des w ≤ n - 1 := by
  rw [← card_adjPairs]
  exact card_filter_le _ _

/-- A word without repeated letters has at each place either a descent or an ascent. -/
theorem des_add_asc {n m : ℕ} {w : Fin n → Fin m} (hw : Function.Injective w) :
    des w + asc w = n - 1 := by
  rw [des, asc, ← card_adjPairs,
    ← card_filter_add_card_filter_not (s := adjPairs n) (fun p => w p.2 < w p.1)]
  congr 1
  refine congrArg card (filter_congr ?_)
  intro p hp
  simp only [adjPairs, mem_filter, mem_univ, true_and] at hp
  have hne : w p.1 ≠ w p.2 := by
    intro h
    have := hw h
    have h2 : (p.1 : ℕ) = p.2 := congrArg Fin.val this
    omega
  rw [not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩

/-- Complementing the values of a permutation turns its descents into ascents. -/
def comp {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := σ.trans Fin.revPerm

theorem comp_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : comp σ i = Fin.rev (σ i) := rfl

theorem comp_comp {n : ℕ} (σ : Equiv.Perm (Fin n)) : comp (comp σ) = σ := by
  ext i
  simp [comp_apply]

theorem des_comp {n : ℕ} (σ : Equiv.Perm (Fin n)) : des (comp σ) = asc σ := by
  refine congrArg card (filter_congr ?_)
  intro p _
  simp only [comp_apply, Fin.rev_lt_rev]

theorem asc_comp {n : ℕ} (σ : Equiv.Perm (Fin n)) : asc (comp σ) = des σ := by
  rw [← des_comp, comp_comp]

theorem des_comp_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) : des (comp σ) = n - 1 - des σ := by
  have := des_add_asc σ.injective
  rw [des_comp]
  omega

/-- The symmetry of the Eulerian numbers: `⟨n, k⟩ = ⟨n, n - 1 - k⟩` for `k < n`. -/
theorem eulerian_symm {n k : ℕ} (hk : k < n) : eulerian n k = eulerian n (n - 1 - k) := by
  unfold eulerian
  refine Finset.card_bij (fun σ _ => comp σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    rw [des_comp_eq, hσ]
  · intro σ _ τ _ h
    have := congrArg comp h
    rwa [comp_comp, comp_comp] at this
  · intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ
    refine ⟨comp τ, ?_, comp_comp τ⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [des_comp_eq, hτ]
    omega

/-- The Eulerian numbers `⟨n, 0⟩, ..., ⟨n, n⟩` add up to `n!`. -/
theorem sum_eulerian (n : ℕ) : ∑ k ∈ range (n + 1), eulerian n k = n.factorial := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm (Fin n))))
    (t := range (n + 1)) (f := fun σ : Equiv.Perm (Fin n) => des (⇑σ)) (by
      intro σ _
      exact mem_range.2 (Nat.lt_succ_of_le (le_trans (des_le (⇑σ)) (Nat.sub_le n 1))))
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h
  exact h.symm

/-- The sum of the numbers of descents over all permutations of `Fin n`. -/
theorem two_mul_sum_des (n : ℕ) :
    2 * ∑ σ : Equiv.Perm (Fin n), des σ = (n - 1) * n.factorial := by
  have h1 : ∑ σ : Equiv.Perm (Fin n), (des σ + asc σ) = ∑ σ : Equiv.Perm (Fin n), (n - 1) :=
    sum_congr rfl fun σ _ => des_add_asc σ.injective
  have h2 : ∑ σ : Equiv.Perm (Fin n), asc σ = ∑ σ : Equiv.Perm (Fin n), des σ :=
    Fintype.sum_equiv ⟨comp, comp, comp_comp, comp_comp⟩ _ _ (fun σ => (des_comp σ).symm)
  rw [sum_add_distrib, h2] at h1
  simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul] at h1
  rw [mul_comm (n - 1)]
  omega

/-- The mean number of runs: for `n ≥ 1` the permutations of `n` elements have `(n + 1) / 2` runs on average, that is, `2 · (the total number of runs) = (n + 1) · n!`. A permutation with `d` descents has `d + 1` runs. -/
theorem two_mul_sum_runs {n : ℕ} (hn : 1 ≤ n) :
    2 * ∑ σ : Equiv.Perm (Fin n), (des σ + 1) = (n + 1) * n.factorial := by
  rw [sum_add_distrib, mul_add, two_mul_sum_des]
  simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul, mul_one]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

theorem eulerian_three : (eulerian 3 0, eulerian 3 1, eulerian 3 2) = (1, 4, 1) := by
  decide

end TAOCP.S5_1_3
