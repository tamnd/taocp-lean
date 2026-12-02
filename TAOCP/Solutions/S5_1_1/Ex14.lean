/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_1_1.Ex14

/-! # Exercise 5.1.1-14: a solution -/

namespace TAOCP.S5_1_1.Ex14

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

/-- The weight of a part used `c` times: `-1` for one use and `0` for more. -/
def wt : ℕ → ℕ → ℤ := fun _ c => if c = 1 then -1 else 0

theorem prod_wt {n : ℕ} (p : n.Partition) :
    p.parts.toFinsupp.prod wt = if p.parts.Nodup then (-1 : ℤ) ^ p.parts.card else 0 := by
  unfold Finsupp.prod
  split_ifs with hn
  · rw [Multiset.toFinsupp_support]
    rw [prod_congr rfl (g := fun _ => (-1 : ℤ))]
    · rw [prod_const, Multiset.toFinset_card_of_nodup hn]
    · intro i hi
      rw [Multiset.mem_toFinset] at hi
      simp [wt, Multiset.toFinsupp_apply, Multiset.count_eq_one_of_mem hn hi]
  · rw [Multiset.nodup_iff_count_le_one] at hn
    push Not at hn
    obtain ⟨a, ha⟩ := hn
    refine prod_eq_zero (i := a) ?_ ?_
    · rw [Multiset.toFinsupp_support, Multiset.mem_toFinset]
      exact Multiset.count_pos.1 (by omega)
    · have hne : ¬ Multiset.toFinsupp p.parts a = 1 := by
        rw [Multiset.toFinsupp_apply]
        omega
      simp only [wt, Multiset.toFinsupp_apply]
      exact ite_eq_right_iff.2 fun h => absurd h (by omega)

theorem card_parts_le {n : ℕ} (p : n.Partition) : p.parts.card ≤ n := by
  have := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) (fun x hx => p.parts_pos hx)
  rw [p.parts_sum] at this
  simpa using this

theorem coeff_genFun_wt (n : ℕ) :
    (Nat.Partition.genFun wt : ℤ⟦X⟧).coeff n =
      ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * distinctParts k n := by
  rw [Nat.Partition.coeff_genFun]
  simp_rw [prod_wt]
  have hp : ∀ p : n.Partition, (if p.parts.Nodup then (-1 : ℤ) ^ p.parts.card else 0) =
      ∑ k ∈ range (n + 1), if (p.parts.Nodup ∧ p.parts.card = k) then (-1 : ℤ) ^ k else 0 := by
    intro p
    have hc : p.parts.card < n + 1 := Nat.lt_succ_of_le (card_parts_le p)
    by_cases hn : p.parts.Nodup
    · simp [hn, Finset.sum_ite_eq, hc]
    · simp [hn]
  rw [sum_congr rfl fun p _ => hp p, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  unfold distinctParts
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem genFun_wt : (Nat.Partition.genFun wt : ℤ⟦X⟧) = pentagonalSeries ℤ := by
  have h1 := Nat.Partition.hasProd_genFun (R := ℤ) wt
  have h2 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ
  have h3 : HasProd (fun n : ℕ => (1 - X ^ (n + 1) : ℤ⟦X⟧)) (Nat.Partition.genFun wt) := by
    convert h1 using 1
    funext i
    rw [tsum_eq_single 0]
    · simp [wt, sub_eq_add_neg]
      exact (neg_one_smul ℤ _).symm
    · intro j hj
      simp [wt, hj]
      exact zero_smul ℤ _
  exact h3.unique h2

/-- The solution of exercise 5.1.1-14. -/
theorem solved : statement := by
  intro n
  have hc : ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * distinctParts k n =
      (pentagonalSeries ℤ).coeff n := by
    rw [← coeff_genFun_wt n, genFun_wt]
  constructor
  · intro hno
    rw [hc]
    refine PowerSeries.coeff_pentagonalSeries_eq_zero ℤ ?_
    rintro ⟨k, rfl⟩
    obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · have := two_mul_natCast_pentagonal (j : ℤ)
      apply hno j
      left
      zify
      linear_combination this
    · have := two_mul_natCast_pentagonal_neg (j : ℤ)
      apply hno j
      right
      zify
      linear_combination this
  · intro j hj
    rw [hc]
    rcases hj with h | h
    · have h2 : (2 : ℤ) * n = 2 * (pentagonal j : ℕ) := by
        rw [two_mul_natCast_pentagonal]
        zify at h
        linear_combination h
      have : n = pentagonal j := by
        have : (n : ℤ) = pentagonal j := by omega
        exact_mod_cast this
      rw [this, coeff_pentagonalSeries_pentagonal]
      simp [Int.coe_negOnePow_natCast]
    · have h2 : (2 : ℤ) * n = 2 * (pentagonal (-(j : ℤ)) : ℕ) := by
        rw [two_mul_natCast_pentagonal_neg]
        zify at h
        linear_combination h
      have : n = pentagonal (-(j : ℤ)) := by
        have : (n : ℤ) = pentagonal (-(j : ℤ)) := by omega
        exact_mod_cast this
      rw [this, coeff_pentagonalSeries_pentagonal]
      simp [Int.negOnePow_neg, Int.coe_negOnePow_natCast]

end TAOCP.S5_1_1.Ex14
