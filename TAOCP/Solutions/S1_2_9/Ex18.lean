/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_9.Ex18

/-! # Exercise 1.2.9-18: a solution -/

open Finset

namespace TAOCP.S1_2_9.Ex18

theorem Icc_succ (n : ℕ) : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
  ext x
  simp only [mem_Icc, mem_insert]
  omega

theorem succ_notMem_Icc (n : ℕ) : n + 1 ∉ Icc 1 n := by simp

/-- The sum of part (a). -/
def E (n r : ℕ) : ℕ := ∑ t ∈ (Icc 1 n).powersetCard r, ∏ k ∈ t, k

/-- The sum of part (b). -/
def H (n r : ℕ) : ℕ := ∑ m ∈ (Icc 1 n).sym r, m.1.prod

theorem E_zero_right (n : ℕ) : E n 0 = 1 := by simp [E]

theorem E_zero_succ (r : ℕ) : E 0 (r + 1) = 0 := by simp [E]

/-- A subset of `{1, ..., n + 1}` either avoids `n + 1` or is a subset of `{1, ..., n}` with
`n + 1` added. -/
theorem E_succ_succ (n r : ℕ) : E (n + 1) (r + 1) = E n (r + 1) + (n + 1) * E n r := by
  have hn := succ_notMem_Icc n
  have hout : ∀ t ∈ (Icc 1 n).powersetCard r, n + 1 ∉ t :=
    fun t ht h => hn ((mem_powersetCard.mp ht).1 h)
  rw [E, Icc_succ, powersetCard_succ_insert hn, sum_union, sum_image, E, E, mul_sum]
  · congr 1
    refine sum_congr rfl fun t ht => ?_
    rw [prod_insert (hout t ht)]
  · intro t ht u hu h
    rw [← erase_insert (hout t (mem_coe.mp ht)), h, erase_insert (hout u (mem_coe.mp hu))]
  · refine disjoint_left.mpr fun t h1 h2 => ?_
    obtain ⟨u, _, rfl⟩ := mem_image.mp h2
    exact hn ((mem_powersetCard.mp h1).1 (mem_insert_self _ _))

theorem partA (n r : ℕ) : E n r = stirling1 (n + 1) (n + 1 - r) := by
  simp only [stirling1]
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp [E_zero_right, Nat.stirlingFirst_self]
    | succ r => simp [E_zero_succ, Nat.stirlingFirst_succ_zero]
  | succ n ih =>
    cases r with
    | zero => simp [E_zero_right, Nat.stirlingFirst_self]
    | succ r =>
      rw [E_succ_succ, ih, ih]
      rcases Nat.lt_or_ge n r with h | h
      · rw [show n + 1 - (r + 1) = 0 by omega, show n + 1 - r = 0 by omega,
          show n + 1 + 1 - (r + 1) = 0 by omega]
        simp [Nat.stirlingFirst_succ_zero]
      · rw [show n + 1 - (r + 1) = n - r by omega, show n + 1 - r = n - r + 1 by omega,
          show n + 1 + 1 - (r + 1) = n - r + 1 by omega, Nat.stirlingFirst_succ_succ (n + 1) (n - r)]
        ring

/-- A multiset on `{1, ..., n + 1}` is `i` copies of `n + 1` and a multiset on `{1, ..., n}`. -/
theorem H_succ (n r : ℕ) : H (n + 1) r = ∑ i ∈ range (r + 1), (n + 1) ^ i * H n (r - i) := by
  have hn := succ_notMem_Icc n
  calc H (n + 1) r = ∑ m : (insert (n + 1) (Icc 1 n)).sym r, m.1.1.prod := by
        rw [H, Icc_succ]
        exact (Finset.sum_coe_sort _ _).symm
    _ = ∑ m : (Σ i : Fin (r + 1), (Icc 1 n).sym (r - i)),
          ((symInsertEquiv (n := r) hn).symm m).1.1.prod :=
        ((symInsertEquiv (n := r) hn).symm.sum_comp (fun m => m.1.1.prod)).symm
    _ = ∑ i : Fin (r + 1), ∑ y : (Icc 1 n).sym (r - i),
          ((symInsertEquiv (n := r) hn).symm ⟨i, y⟩).1.1.prod :=
        Fintype.sum_sigma _
    _ = ∑ i : Fin (r + 1), (n + 1) ^ (i : ℕ) * H n (r - i) := by
        refine Fintype.sum_congr _ _ fun i => ?_
        have h : ∑ m ∈ (Icc 1 n).sym (r - i), m.1.prod =
            ∑ m : (Icc 1 n).sym (r - i), m.1.1.prod := (Finset.sum_coe_sort _ _).symm
        rw [H, h, mul_sum]
        refine Fintype.sum_congr _ _ fun y => ?_
        rw [symInsertEquiv_symm_apply_coe, show (Sym.fill (n + 1) i y.1).1 =
          y.1.1 + Multiset.replicate i (n + 1) from rfl, Multiset.prod_add, Multiset.prod_replicate,
          mul_comm]
    _ = ∑ i ∈ range (r + 1), (n + 1) ^ i * H n (r - i) :=
        Fin.sum_univ_eq_sum_range (fun i => (n + 1) ^ i * H n (r - i)) (r + 1)

theorem stirling2_conv (n r : ℕ) : Nat.stirlingSecond (n + 1 + r) (n + 1) =
    ∑ i ∈ range (r + 1), (n + 1) ^ i * Nat.stirlingSecond (n + (r - i)) n := by
  induction r with
  | zero => simp [Nat.stirlingSecond_self]
  | succ r ih =>
    rw [sum_range_succ', ← add_assoc, Nat.stirlingSecond_succ_succ, ih, mul_sum]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [Nat.add_sub_add_right, pow_succ]
      ring
    · simp only [pow_zero, one_mul, Nat.sub_zero]
      ring_nf

theorem partB (n r : ℕ) : H n r = stirling2 (n + r) n := by
  simp only [stirling2]
  induction n generalizing r with
  | zero =>
    cases r with
    | zero =>
      simp only [H, Finset.sym_zero, sum_singleton]
      rfl
    | succ r => simp [H, Nat.stirlingSecond_succ_zero]
  | succ n ih =>
    rw [H_succ, stirling2_conv]
    exact sum_congr rfl fun i _ => by rw [ih]

/-- The solution of exercise 1.2.9-18. -/
theorem solved : statement := fun n r => ⟨partA n r, partB n r⟩

end TAOCP.S1_2_9.Ex18
