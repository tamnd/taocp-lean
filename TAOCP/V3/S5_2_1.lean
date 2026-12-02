/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_1

/-!
# Section 5.2.1: Sorting by insertion

Straight insertion is run on a list. The records are the elements of a type `α`, compared through a key `f : α → β` into a linear order `β`, so that records with equal keys can be told apart. The sorted prefix is kept in increasing key order. A new record `x` goes in front of the first record whose key is larger than the key of `x` (`ins`), and the records it passes are the ones that move one place to the right (`shifts`). The sort feeds the records in from the left (`isort`), and `moves` is the total number of such moves.

The file proves that `isort` returns a list of increasing keys that is a permutation of the input (`isort_sorted`, `isort_perm`), that the total number of moves equals the number of inversions of the list (`moves_eq_invs`), and that a permutation of `Fin n`, written as a list, is sorted to the identity with exactly `inv σ` moves, the inversion count of Section 5.1.1 (`moves_ofFn`). The mean `n (n - 1) / 4` (`mean_moves`) and the maximum `n (n - 1) / 2` (`two_mul_moves_le`) then follow. Straight insertion is stable (`isort_filter_key`).

Left out: the running time of the MIX program, the binary and list insertion variants, and Shellsort.
-/

open Finset

namespace TAOCP.S5_2_1

section Key

variable {α β : Type*} [LinearOrder β] (f : α → β)

/-- Insert `x` into a list, in front of the first record whose key is larger than the key of `x`. -/
def ins (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if f x < f y then x :: y :: ys else y :: ins x ys

/-- The number of records that move one place to the right when `x` is inserted. -/
def shifts (x : α) : List α → ℕ
  | [] => 0
  | y :: ys => if f x < f y then ys.length + 1 else shifts x ys

/-- The number of inversions of a list: pairs of places `i < j` with a smaller key at `j`. -/
def invs : List α → ℕ
  | [] => 0
  | a :: l => l.countP (fun b => decide (f b < f a)) + invs l

/-- The lists of increasing keys. -/
def KSorted (l : List α) : Prop := l.Pairwise fun a b => f a ≤ f b

/-- One step of the sort: insert the next record, and add the number of moves. -/
def step (p : List α × ℕ) (x : α) : List α × ℕ := (ins f x p.1, p.2 + shifts f x p.1)

/-- Straight insertion: the final list and the total number of moves. -/
def run (l : List α) : List α × ℕ := l.foldl (step f) ([], 0)

/-- The sorted list. -/
def isort (l : List α) : List α := (run f l).1

/-- The number of moves of straight insertion. -/
def moves (l : List α) : ℕ := (run f l).2

theorem run_snoc (l : List α) (x : α) : run f (l ++ [x]) = step f (run f l) x := by
  simp [run, List.foldl_append]

theorem isort_snoc (l : List α) (x : α) : isort f (l ++ [x]) = ins f x (isort f l) := by
  simp [isort, run_snoc, step]

theorem moves_snoc (l : List α) (x : α) :
    moves f (l ++ [x]) = moves f l + shifts f x (isort f l) := by
  simp [moves, isort, run_snoc, step]

theorem ins_perm (x : α) (s : List α) : (ins f x s).Perm (x :: s) := by
  induction s with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    by_cases h : f x < f y
    · simp [ins, h]
    · simp only [ins, h, ite_false]
      exact (ih.cons y).trans (List.Perm.swap x y ys)

theorem ins_sorted (x : α) {s : List α} (hs : KSorted f s) : KSorted f (ins f x s) := by
  induction s with
  | nil => simp [ins, KSorted]
  | cons y ys ih =>
    unfold KSorted at hs ⊢
    rw [List.pairwise_cons] at hs
    by_cases h : f x < f y
    · simp only [ins, h, ite_true]
      rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, hs⟩
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h.le
      · exact h.le.trans (hs.1 b hb)
    · simp only [ins, h, ite_false]
      rw [List.pairwise_cons]
      refine ⟨?_, ih hs.2⟩
      intro b hb
      rcases List.mem_cons.1 ((ins_perm f x ys).mem_iff.1 hb) with rfl | hb
      · exact not_lt.1 h
      · exact hs.1 b hb

theorem shifts_eq (x : α) {s : List α} (hs : KSorted f s) :
    shifts f x s = s.countP (fun y => decide (f x < f y)) := by
  induction s with
  | nil => simp [shifts]
  | cons y ys ih =>
    unfold KSorted at hs
    rw [List.pairwise_cons] at hs
    by_cases h : f x < f y
    · have hall : ys.countP (fun y => decide (f x < f y)) = ys.length := by
        rw [List.countP_eq_length]
        intro b hb
        simpa using h.trans_le (hs.1 b hb)
      simp [shifts, h, hall]
    · simp [shifts, h, ih hs.2]

theorem isort_sorted (l : List α) : KSorted f (isort f l) := by
  induction l using List.reverseRecOn with
  | nil => simp [isort, run, KSorted]
  | append_singleton l x ih => rw [isort_snoc]; exact ins_sorted f x ih

theorem isort_perm (l : List α) : (isort f l).Perm l := by
  induction l using List.reverseRecOn with
  | nil => simp [isort, run]
  | append_singleton l x ih =>
    rw [isort_snoc]
    exact ((ins_perm f x _).trans (ih.cons x)).trans (List.perm_append_singleton x l).symm

theorem invs_snoc (l : List α) (x : α) :
    invs f (l ++ [x]) = invs f l + l.countP (fun b => decide (f x < f b)) := by
  induction l with
  | nil => simp [invs]
  | cons a l ih =>
    simp only [List.cons_append, invs, ih, List.countP_append, List.countP_cons]
    simp
    omega

/-- The number of moves of straight insertion is the number of inversions. -/
theorem moves_eq_invs (l : List α) : moves f l = invs f l := by
  induction l using List.reverseRecOn with
  | nil => simp [moves, run, invs]
  | append_singleton l x ih =>
    rw [moves_snoc, invs_snoc, ih, shifts_eq f x (isort_sorted f l), (isort_perm f l).countP_eq]

/-! ### Stability -/

theorem ins_filter_key (x : α) {s : List α} (hs : KSorted f s) (k : β) :
    (ins f x s).filter (fun y => decide (f y = k)) =
      if f x = k then s.filter (fun y => decide (f y = k)) ++ [x]
      else s.filter (fun y => decide (f y = k)) := by
  induction s with
  | nil => by_cases h : f x = k <;> simp [ins, h]
  | cons y ys ih =>
    unfold KSorted at hs
    rw [List.pairwise_cons] at hs
    by_cases h : f x < f y
    · simp only [ins, h, ite_true]
      by_cases hk : f x = k
      · have hnil : (y :: ys).filter (fun b => decide (f b = k)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb
          have hxb : f x < f b := by
            rcases List.mem_cons.1 hb with rfl | hb
            · exact h
            · exact h.trans_le (hs.1 b hb)
          simp only [decide_eq_true_eq]
          intro hb'
          rw [hb', ← hk] at hxb
          exact lt_irrefl _ hxb
        simp [hk, hnil]
      · simp [List.filter_cons, hk]
    · simp only [ins, h, ite_false]
      have ih' := ih hs.2
      by_cases hk : f x = k <;> by_cases hy : f y = k <;>
        simp [hk, hy, ih'] at ih' ⊢

/-- Straight insertion is stable: the records with a given key keep their order. -/
theorem isort_filter_key (l : List α) (k : β) :
    (isort f l).filter (fun y => decide (f y = k)) = l.filter (fun y => decide (f y = k)) := by
  induction l using List.reverseRecOn with
  | nil => simp [isort, run]
  | append_singleton l x ih =>
    rw [isort_snoc, ins_filter_key f x (isort_sorted f l) k, ih, List.filter_append]
    by_cases hk : f x = k <;> simp [hk]

end Key

/-! ### Permutations of `Fin n` -/

theorem countP_ofFn {β : Type*} (p : β → Bool) :
    ∀ (m : ℕ) (g : Fin m → β), (List.ofFn g).countP p = ∑ i, if p (g i) then 1 else 0
  | 0, g => by simp
  | m + 1, g => by
    rw [List.ofFn_succ, List.countP_cons, Fin.sum_univ_succ, countP_ofFn p m]
    split_ifs <;> simp [add_comm]

theorem invs_ofFn {β : Type*} [LinearOrder β] :
    ∀ (m : ℕ) (g : Fin m → β),
      invs (fun b : β => b) (List.ofFn g) = ∑ i, ∑ j, if i < j ∧ g j < g i then 1 else 0
  | 0, g => by simp [invs]
  | m + 1, g => by
    rw [List.ofFn_succ, invs, countP_ofFn, invs_ofFn m]
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ, Fin.succ_lt_succ_iff, Fin.succ_pos, Fin.not_lt_zero,
      false_and, ite_false, zero_add, true_and, decide_eq_true_eq]

variable {n : ℕ}

theorem inv_eq_sum (σ : Equiv.Perm (Fin n)) :
    TAOCP.S5_1_1.inv σ = ∑ i, ∑ j, if i < j ∧ σ j < σ i then 1 else 0 := by
  unfold TAOCP.S5_1_1.inv TAOCP.S5_1_1.inversions
  rw [Finset.card_filter, Fintype.sum_prod_type]

/-- Sorting a permutation of `Fin n`, written as a list, takes as many moves as it has inversions. -/
theorem moves_ofFn (σ : Equiv.Perm (Fin n)) :
    moves (fun b : Fin n => b) (List.ofFn σ) = TAOCP.S5_1_1.inv σ := by
  rw [moves_eq_invs, invs_ofFn, inv_eq_sum]

/-- Sorting a permutation of `Fin n` gives the identity list `0, 1, ..., n - 1`. -/
theorem isort_ofFn (σ : Equiv.Perm (Fin n)) :
    isort (fun b : Fin n => b) (List.ofFn σ) = List.ofFn id := by
  have hp : (isort (fun b : Fin n => b) (List.ofFn σ)).Perm (List.ofFn id) :=
    (isort_perm _ _).trans (Equiv.Perm.ofFn_comp_perm σ id)
  have hs : (List.ofFn (id : Fin n → Fin n)).Pairwise (fun a b : Fin n => a ≤ b) := by
    rw [List.pairwise_ofFn]
    intro i j h
    exact h.le
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => le_antisymm h h')
    (isort_sorted _ _) hs hp

/-- The mean number of moves of straight insertion over all permutations is `n (n - 1) / 4`. -/
theorem mean_moves (n : ℕ) :
    (∑ σ : Equiv.Perm (Fin n), (moves (fun b : Fin n => b) (List.ofFn σ) : ℚ)) / n.factorial =
      n * (n - 1) / 4 := by
  simp only [moves_ofFn]
  exact TAOCP.S5_1_1.mean_inv n

/-- The number of moves is at most `n (n - 1) / 2`, in the form without division. -/
theorem two_mul_moves_le (σ : Equiv.Perm (Fin n)) :
    2 * moves (fun b : Fin n => b) (List.ofFn σ) ≤ n * (n - 1) := by
  rw [moves_ofFn, TAOCP.S5_1_1.inv_eq_sum_invTable]
  have h1 : ∑ j : Fin n, TAOCP.S5_1_1.invTable σ j ≤ ∑ j : Fin n, (n - 1 - (j : ℕ)) :=
    Finset.sum_le_sum fun j _ => TAOCP.S5_1_1.invTable_le σ j
  have h2 : ∑ j : Fin n, (n - 1 - (j : ℕ)) = ∑ j ∈ Finset.range n, j := by
    rw [Fin.sum_univ_eq_sum_range (fun j => n - 1 - j) n]
    exact Finset.sum_range_reflect (fun j => j) n
  have h3 := Finset.sum_range_id_mul_two n
  omega

end TAOCP.S5_2_1

