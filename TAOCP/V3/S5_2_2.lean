/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 5.2.2: sorting by exchanging

## Bubble sort

A list is compared through a key `f : α → κ` into a linear order. A pass carries one element along the list: the carried element `c` meets the next element `b`, and when `f b < f c` the two exchange places, so `c` stays in the hand; otherwise `c` is put down and `b` is picked up. This is `carry`. The number of exchanges of a pass is `carrySw`, and `pass` and `swaps` start the carry with the head of the list.

The number of inversions of a list is `invCount`. The main facts are as follows.

* `invCount_pass`: a pass lowers the inversion count by exactly its number of exchanges.
* `bubbleSort_perm`, `bubbleSort_sorted`: repeating passes until a pass makes no exchange gives a rearrangement of the input that is sorted by the key.
* `totalSwaps_eq_invCount`: the exchanges of all the passes together are as many as the inversions of the input.
* `bubbleSort_stable`: records with equal keys keep their relative order.

## Quicksort

`quicksort` splits a list at its head into the smaller and the remaining elements. It is proved to return a sorted rearrangement of its input (`quicksort_perm`, `quicksort_sorted`). The mean number of key comparisons is modelled by the recurrence `QuickRecurrence`, whose unique solution is `quickMean n = 2 (n + 1) H_n - 4 n` (`quickRecurrence_iff`).
-/

open Finset

namespace TAOCP.S5_2_2

section Bubble

variable {α κ : Type*} [LinearOrder κ] (f : α → κ)

/-- One sweep of the carried element `c` over a list. -/
def carry : α → List α → List α
  | c, [] => [c]
  | c, b :: t => if f b < f c then b :: carry c t else c :: carry b t

/-- The number of exchanges made by a sweep of the carried element `c` over a list. -/
def carrySw : α → List α → ℕ
  | _, [] => 0
  | c, b :: t => if f b < f c then carrySw c t + 1 else carrySw b t

/-- One pass of the bubble sort. -/
def pass : List α → List α
  | [] => []
  | a :: t => carry f a t

/-- The number of exchanges made by one pass of the bubble sort. -/
def swaps : List α → ℕ
  | [] => 0
  | a :: t => carrySw f a t

/-- The number of inversions of a list: pairs of places `i < j` with `f (l j) < f (l i)`. -/
def invCount : List α → ℕ
  | [] => 0
  | a :: t => t.countP (fun x => decide (f x < f a)) + invCount t

theorem carry_perm (c : α) (l : List α) : (carry f c l).Perm (c :: l) := by
  induction l generalizing c with
  | nil => simp [carry]
  | cons b t ih =>
    unfold carry
    split_ifs with h
    · exact ((ih c).cons b).trans (List.Perm.swap c b t)
    · exact (ih b).cons c

theorem carry_inv (c : α) (l : List α) :
    invCount f (carry f c l) + carrySw f c l = invCount f (c :: l) := by
  induction l generalizing c with
  | nil => simp [carry, carrySw, invCount]
  | cons b t ih =>
    have hp := (carry_perm f c t).countP_eq (fun x => decide (f x < f b))
    have hq := (carry_perm f b t).countP_eq (fun x => decide (f x < f c))
    have ih1 := ih c
    have ih2 := ih b
    have e2 : invCount f (c :: t) = t.countP (fun x => decide (f x < f c)) + invCount f t := rfl
    have e2' : invCount f (b :: t) = t.countP (fun x => decide (f x < f b)) + invCount f t := rfl
    unfold carry carrySw
    split_ifs with h
    · have hnot : ¬ f c < f b := not_lt_of_gt h
      have e1 : invCount f (c :: b :: t) =
          (t.countP (fun x => decide (f x < f c)) + 1) +
            (t.countP (fun x => decide (f x < f b)) + invCount f t) := by
        simp [invCount, h]
      have e3 : invCount f (b :: carry f c t) =
          (carry f c t).countP (fun x => decide (f x < f b)) + invCount f (carry f c t) := rfl
      have e4 : (carry f c t).countP (fun x => decide (f x < f b)) =
          t.countP (fun x => decide (f x < f b)) := by
        rw [hp]; simp [hnot]
      omega
    · have e1 : invCount f (c :: b :: t) =
          t.countP (fun x => decide (f x < f c)) +
            (t.countP (fun x => decide (f x < f b)) + invCount f t) := by
        simp [invCount, h]
      have e3 : invCount f (c :: carry f b t) =
          (carry f b t).countP (fun x => decide (f x < f c)) + invCount f (carry f b t) := rfl
      have e4 : (carry f b t).countP (fun x => decide (f x < f c)) =
          t.countP (fun x => decide (f x < f c)) := by
        rw [hq]; simp [h]
      omega

theorem invCount_pass (l : List α) : invCount f (pass f l) + swaps f l = invCount f l := by
  cases l with
  | nil => simp [pass, swaps, invCount]
  | cons a t => exact carry_inv f a t

theorem pass_perm (l : List α) : (pass f l).Perm l := by
  cases l with
  | nil => simp [pass]
  | cons a t => exact carry_perm f a t

theorem carrySw_eq_zero (c : α) (l : List α) (h : carrySw f c l = 0) :
    List.Pairwise (fun x y => f x ≤ f y) (c :: l) := by
  induction l generalizing c with
  | nil => simp
  | cons b t ih =>
    unfold carrySw at h
    split_ifs at h with hb
    have hih := ih b h
    have hle : f c ≤ f b := not_lt.mp hb
    have hih' := List.pairwise_cons.mp hih
    refine List.pairwise_cons.mpr ⟨?_, hih⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hle
    · exact hle.trans (hih'.1 y hy)

theorem swaps_eq_zero_sorted (l : List α) (h : swaps f l = 0) :
    List.Pairwise (fun x y => f x ≤ f y) l := by
  cases l with
  | nil => simp
  | cons a t => exact carrySw_eq_zero f a t h

theorem invCount_eq_zero_of_sorted (l : List α)
    (h : List.Pairwise (fun x y => f x ≤ f y) l) : invCount f l = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.pairwise_cons] at h
    simp only [invCount]
    have : t.countP (fun x => decide (f x < f a)) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      simpa using h.1 x hx
    rw [this, ih h.2]

/-- The bubble sort: repeat the pass until a pass makes no exchange. -/
def bubbleSort (l : List α) : List α :=
  if h : swaps f l = 0 then l else bubbleSort (pass f l)
termination_by invCount f l
decreasing_by
  have := invCount_pass f l
  omega

/-- The number of exchanges made by the whole bubble sort. -/
def totalSwaps (l : List α) : ℕ :=
  if h : swaps f l = 0 then 0 else swaps f l + totalSwaps (pass f l)
termination_by invCount f l
decreasing_by
  have := invCount_pass f l
  omega

/-- The number of passes of the bubble sort, counting the last pass that makes no exchange. -/
def passes (l : List α) : ℕ :=
  if h : swaps f l = 0 then 1 else passes (pass f l) + 1
termination_by invCount f l
decreasing_by
  have := invCount_pass f l
  omega

theorem bubbleSort_perm (l : List α) : (bubbleSort f l).Perm l := by
  induction' hn : invCount f l using Nat.strong_induction_on with n ih generalizing l
  unfold bubbleSort
  split_ifs with h
  · exact List.Perm.refl _
  · have := invCount_pass f l
    exact (ih _ (by omega) (pass f l) rfl).trans (pass_perm f l)

theorem bubbleSort_sorted (l : List α) :
    List.Pairwise (fun x y => f x ≤ f y) (bubbleSort f l) := by
  induction' hn : invCount f l using Nat.strong_induction_on with n ih generalizing l
  unfold bubbleSort
  split_ifs with h
  · exact swaps_eq_zero_sorted f l h
  · have := invCount_pass f l
    exact ih _ (by omega) (pass f l) rfl

/-- The exchanges of all the passes together are as many as the inversions of the input. -/
theorem totalSwaps_eq_invCount (l : List α) : totalSwaps f l = invCount f l := by
  induction' hn : invCount f l using Nat.strong_induction_on with n ih generalizing l
  unfold totalSwaps
  split_ifs with h
  · exact (invCount_eq_zero_of_sorted f l (swaps_eq_zero_sorted f l h)).symm.trans hn
  · have := invCount_pass f l
    have := ih _ (by omega) (pass f l) rfl
    omega

/-- The number of passes of the bubble sort of a list is at most one more than its inversions. -/
theorem passes_le (l : List α) : passes f l ≤ invCount f l + 1 := by
  induction' hn : invCount f l using Nat.strong_induction_on with n ih generalizing l
  unfold passes
  split_ifs with h
  · omega
  · have := invCount_pass f l
    have := ih _ (by omega) (pass f l) rfl
    omega

/-- A sweep leaves the records with a given key in their relative order. -/
theorem carry_filter (k : κ) (c : α) (l : List α) :
    (carry f c l).filter (fun x => decide (f x = k)) = (c :: l).filter (fun x => decide (f x = k)) := by
  induction l generalizing c with
  | nil => simp [carry]
  | cons b t ih =>
    unfold carry
    split_ifs with h
    · have hc := ih c
      simp only [List.filter_cons] at hc ⊢
      rw [hc]
      by_cases hbk : f b = k <;> by_cases hck : f c = k <;>
        first
          | exact absurd (hbk.trans hck.symm) (ne_of_lt h)
          | simp [hbk, hck]
    · have hc := ih b
      simp only [List.filter_cons] at hc ⊢
      rw [hc]

theorem pass_filter (k : κ) (l : List α) :
    (pass f l).filter (fun x => decide (f x = k)) = l.filter (fun x => decide (f x = k)) := by
  cases l with
  | nil => simp [pass]
  | cons a t => exact carry_filter f k a t

/-- The bubble sort is stable: records with equal keys keep their relative order. -/
theorem bubbleSort_stable (k : κ) (l : List α) :
    (bubbleSort f l).filter (fun x => decide (f x = k)) = l.filter (fun x => decide (f x = k)) := by
  induction' hn : invCount f l using Nat.strong_induction_on with n ih generalizing l
  unfold bubbleSort
  split_ifs with h
  · rfl
  · have := invCount_pass f l
    rw [ih _ (by omega) (pass f l) rfl, pass_filter]

end Bubble

section Quick

variable {β : Type*} [LinearOrder β]

/-- Quicksort on lists: split at the head into the smaller and the other elements, and sort both parts. -/
def quicksort : List β → List β
  | [] => []
  | p :: t =>
    quicksort (t.filter fun x => decide (x < p)) ++ p :: quicksort (t.filter fun x => decide (¬ x < p))
termination_by l => l.length
decreasing_by
  all_goals
    simp only [List.length_unattach, List.length_cons]
    exact Nat.lt_succ_of_le ((List.length_filter_le _ _).trans (by simp))

theorem quicksort_perm (l : List β) : (quicksort l).Perm l := by
  induction' hn : l.length using Nat.strong_induction_on with n ih generalizing l
  cases l with
  | nil => simp [quicksort]
  | cons p t =>
    rw [quicksort]
    have h1 := List.length_filter_le (fun x => decide (x < p)) t
    have h2 := List.length_filter_le (fun x => decide (¬ x < p)) t
    simp only [List.length_cons] at hn
    have e1 := ih _ (by omega) (t.filter fun x => decide (x < p)) rfl
    have e2 := ih _ (by omega) (t.filter fun x => decide (¬ x < p)) rfl
    have e3 : List.Perm ((t.filter fun x => decide (x < p)) ++ (t.filter fun x => decide (¬ x < p))) t := by
      have := List.filter_append_perm (fun x => decide (x < p)) t
      have e : (t.filter fun x => decide (¬ x < p)) = t.filter fun x => !decide (x < p) := by
        apply List.filter_congr
        intro x _
        by_cases h : x < p
        · simp [h]
        · simp [h]
      rw [e]
      exact this
    exact List.perm_middle.trans (((e1.append e2).trans e3).cons p)

theorem quicksort_sorted (l : List β) : List.Pairwise (· ≤ ·) (quicksort l) := by
  induction' hn : l.length using Nat.strong_induction_on with n ih generalizing l
  cases l with
  | nil => simp [quicksort]
  | cons p t =>
    rw [quicksort]
    have h1 := List.length_filter_le (fun x => decide (x < p)) t
    have h2 := List.length_filter_le (fun x => decide (¬ x < p)) t
    simp only [List.length_cons] at hn
    have s1 := ih _ (by omega) (t.filter fun x => decide (x < p)) rfl
    have s2 := ih _ (by omega) (t.filter fun x => decide (¬ x < p)) rfl
    have hlo : ∀ a ∈ quicksort (t.filter fun x => decide (x < p)), a < p := by
      intro a ha
      have := (quicksort_perm _).mem_iff.mp ha
      simpa using (List.mem_filter.mp this).2
    have hhi : ∀ b ∈ quicksort (t.filter fun x => decide (¬ x < p)), p ≤ b := by
      intro b hb
      have := (quicksort_perm _).mem_iff.mp hb
      simpa using (List.mem_filter.mp this).2
    rw [List.pairwise_append]
    refine ⟨s1, List.pairwise_cons.mpr ⟨hhi, s2⟩, ?_⟩
    intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (hlo a ha).le
    · exact (hlo a ha).le.trans (hhi b hb)

end Quick

section Mean

/-- The mean number of comparisons of quicksort is modelled by the recurrence `C 0 = 0` and
`C n = (n - 1) + (2 / n) * (C 0 + ... + C (n - 1))`: the pivot is compared with the other `n - 1`
elements, and its rank is uniform. -/
def QuickRecurrence (C : ℕ → ℚ) : Prop :=
  C 0 = 0 ∧ ∀ n : ℕ, 1 ≤ n → C n = (n - 1) + 2 / n * ∑ k ∈ range n, C k

/-- The closed form `2 (n + 1) H_n - 4 n`. -/
noncomputable def quickMean (n : ℕ) : ℚ := 2 * (n + 1) * harmonic n - 4 * n

theorem sum_quickMean (n : ℕ) :
    ∑ k ∈ range n, quickMean k = n * (n + 1) * harmonic n - (5 * n ^ 2 - n) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, quickMean, harmonic_succ]
    push_cast
    field_simp
    ring

theorem quickMean_recurrence : QuickRecurrence quickMean := by
  refine ⟨by simp [quickMean], fun n hn => ?_⟩
  rw [sum_quickMean, quickMean]
  have : (n : ℚ) ≠ 0 := by positivity
  field_simp
  ring

theorem quickRecurrence_unique (C : ℕ → ℚ) (h : QuickRecurrence C) (n : ℕ) :
    C n = quickMean n := by
  induction' n using Nat.strong_induction_on with n ih
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [h.1]; simp [quickMean]
  · rw [h.2 n hn, (quickMean_recurrence).2 n hn]
    congr 2
    exact sum_congr rfl fun k hk => ih k (mem_range.mp hk)

/-- The recurrence holds exactly for the closed form `2 (n + 1) H_n - 4 n`. -/
theorem quickRecurrence_iff (C : ℕ → ℚ) : QuickRecurrence C ↔ C = quickMean :=
  ⟨fun h => funext (quickRecurrence_unique C h), fun h => h ▸ quickMean_recurrence⟩

end Mean

end TAOCP.S5_2_2
