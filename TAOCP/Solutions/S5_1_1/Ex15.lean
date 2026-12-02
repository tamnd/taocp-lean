/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_1_1.Ex15

/-! # Exercise 5.1.1-15: a solution -/

namespace TAOCP.S5_1_1.Ex15

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

/-- The conjugate of a partition has at most `n` parts exactly when every part of the partition is at most `n`. -/
theorem card_conjugate_le_iff {m : ℕ} (p : m.Partition) (n : ℕ) :
    p.conjugate.parts.card ≤ n ↔ ∀ i ∈ p.parts, i ≤ n := by
  have h1 : p.conjugate.parts.card = (YoungDiagram.ofPartition p).rowLen 0 := by
    show (↑((YoungDiagram.ofPartition p).transpose.rowLens) : Multiset ℕ).card = _
    rw [Multiset.coe_card, YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose]
  have h2 : (YoungDiagram.ofPartition p).rowLen 0 ≤ n ↔
      ¬ ((0, n) ∈ YoungDiagram.ofPartition p) := by
    rw [YoungDiagram.mem_iff_lt_rowLen]
    omega
  rw [h1, h2]
  unfold YoungDiagram.ofPartition
  rw [YoungDiagram.mem_ofRowLens]
  set w := p.parts.sort (· ≥ ·) with hw
  have hmem : ∀ i, i ∈ p.parts ↔ i ∈ w := fun i => by
    rw [hw, Multiset.mem_sort]
  have hsorted : w.SortedGE := (Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE
  constructor
  · intro h i hi
    by_contra hlt
    have hlt' : n < i := not_le.1 hlt
    apply h
    obtain ⟨k, hk, hki⟩ := List.mem_iff_getElem.1 ((hmem i).1 hi)
    have hpos : 0 < w.length := by omega
    refine ⟨hpos, ?_⟩
    have := hsorted.getElem_ge_getElem_of_le (i := k) (j := 0) (hi := hk) (hj := hpos)
      (Nat.zero_le k)
    show n < w[0]
    omega
  · rintro h ⟨hpos, hlt⟩
    have h0 : w[0] ∈ p.parts := (hmem _).2 (List.getElem_mem hpos)
    have := h _ h0
    change n < w[0] at hlt
    omega

/-- The solution of exercise 5.1.1-15. -/
theorem solved : statement := by
  intro n
  have hbij : ∀ m : ℕ, #(univ.filter fun p : m.Partition => p.parts.card ≤ n) =
      #(Nat.Partition.restricted m (· ≤ n)) := by
    intro m
    refine card_bij (fun p _ => p.conjugate) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      simp only [Nat.Partition.restricted, mem_filter, mem_univ, true_and]
      exact (card_conjugate_le_iff p.conjugate n).1 (by rwa [Nat.Partition.conjugate_conjugate])
    · intro a _ b _ h
      have := congrArg Nat.Partition.conjugate h
      simpa using this
    · intro b hb
      simp only [Nat.Partition.restricted, mem_filter, mem_univ, true_and] at hb
      refine ⟨b.conjugate, ?_, Nat.Partition.conjugate_conjugate b⟩
      simp only [mem_filter, mem_univ, true_and]
      exact (card_conjugate_le_iff b n).2 hb
  have e : (PowerSeries.mk fun m => (#(univ.filter fun p : m.Partition => p.parts.card ≤ n) : ℤ))
      = PowerSeries.mk fun m => (#(Nat.Partition.restricted m (· ≤ n)) : ℤ) := by
    congr 1
    funext m
    rw [hbij m]
  rw [e, Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (fun k => k ≤ n)]
  rw [tprod_eq_prod (s := range n) (fun i hi => by
    have : ¬ (i + 1 ≤ n) := by simp at hi; omega
    simp [this])]
  have hI : ∏ k ∈ Icc 1 n, ((1 : ℤ⟦X⟧) - X ^ k) = ∏ i ∈ range n, (1 - X ^ (i + 1)) := by
    rw [range_eq_Ico, prod_Ico_add' (fun k => (1 : ℤ⟦X⟧) - X ^ k) 0 n 1]
    refine prod_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hI, ← prod_mul_distrib]
  refine prod_eq_one fun i hi => ?_
  have hi' : i + 1 ≤ n := by simp at hi; omega
  have := PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero
    (f := (X : ℤ⟦X⟧) ^ (i + 1)) (by simp)
  simpa [hi', pow_mul] using this

end TAOCP.S5_1_1.Ex15
