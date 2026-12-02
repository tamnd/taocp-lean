/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_2_1

/-!
# Section 5.2.4: Sorting by merging

Records are the elements of a type `α`, compared through a key `f : α → β` into a linear order `β`, as in Section 5.2.1. The two-way merge of two lists (`merge`) takes the record of the first list whenever the keys are equal, and `cmps` is the number of key comparisons it makes. The top-down merge sort (`msort`) cuts a list of length `n` into a front part of length `⌈n / 2⌉` and the rest, sorts both, and merges them. The bottom-up merge sort (`bsort`) starts from the one-record runs and merges neighbouring runs pair by pair in passes (`passRuns`, `bu`), leaving an odd last run alone, until one run is left.

The file proves that `merge` of two sorted lists is sorted (`merge_sorted`), is a permutation of the concatenation (`merge_perm`) and is stable (`merge_filter_key`). The comparison count satisfies `min m n ≤ cmps ≤ m + n - 1` (`min_le_cmps`, `cmps_succ_le`), and both bounds are reached (`exists_cmps_min`, `exists_cmps_max`). The top-down sort returns a sorted permutation of its input (`msort_sorted`, `msort_perm`), is stable (`msort_filter_key`), and makes at most `n ⌈lg n⌉ - 2^⌈lg n⌉ + 1` comparisons (`mcost_le_clog`). The bottom-up sort has the same three properties (`bsort_sorted`, `bsort_perm`, `bsort_filter_key`), and the number of passes is `⌈lg n⌉` (`bpasses_eq_clog`). The inversion count of a list is computed during the top-down sort by adding, for each record that overtakes the rest of the first list, the length of that rest (`msortInv_eq_invs`). The update merge of two lists of distinct increasing keys, which discards a record of the first list when the second list has the same key, is `mergeU`, and its output is described by `mem_mergeU` and `mergeU_sorted`.

Left out: the MIX programs and their running times, the list-merging Algorithm L and Algorithm N on linked records, the k-way merge, the mean and standard deviation of the number of comparisons, the exact maximum of the bottom-up variant of Algorithm L, and the proof that the worst-case bound of `msort` is reached.
-/

namespace TAOCP.S5_2_4

open TAOCP.S5_2_1 (KSorted invs)

section Merge

variable {α β : Type*} [LinearOrder β] (f : α → β)

/-- The two-way merge by key. When two keys are equal the record of the first list goes first. -/
def merge : List α → List α → List α
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys =>
    if f y < f x then y :: merge (x :: xs) ys else x :: merge xs (y :: ys)
termination_by xs ys => xs.length + ys.length

/-- The number of key comparisons made by `merge`: one for each record that is output while both lists are non-empty. -/
def cmps : List α → List α → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys =>
    1 + if f y < f x then cmps (x :: xs) ys else cmps xs (y :: ys)
termination_by xs ys => xs.length + ys.length

variable {f}

theorem merge_nil_left (ys : List α) : merge f [] ys = ys := by rw [merge]

theorem merge_nil_right (xs : List α) : merge f xs [] = xs := by
  cases xs <;> rw [merge]

theorem merge_lt {x y : α} {xs ys : List α} (h : f y < f x) :
    merge f (x :: xs) (y :: ys) = y :: merge f (x :: xs) ys := by
  rw [merge, if_pos h]

theorem merge_le {x y : α} {xs ys : List α} (h : ¬ f y < f x) :
    merge f (x :: xs) (y :: ys) = x :: merge f xs (y :: ys) := by
  rw [merge, if_neg h]

theorem cmps_nil_left (ys : List α) : cmps f [] ys = 0 := by rw [cmps]

theorem cmps_nil_right (xs : List α) : cmps f xs [] = 0 := by
  cases xs <;> rw [cmps]

theorem cmps_lt {x y : α} {xs ys : List α} (h : f y < f x) :
    cmps f (x :: xs) (y :: ys) = 1 + cmps f (x :: xs) ys := by
  rw [cmps, if_pos h]

theorem cmps_le {x y : α} {xs ys : List α} (h : ¬ f y < f x) :
    cmps f (x :: xs) (y :: ys) = 1 + cmps f xs (y :: ys) := by
  rw [cmps, if_neg h]

/-- The merge is a permutation of the concatenation of its inputs. -/
theorem merge_perm : ∀ xs ys : List α, (merge f xs ys).Perm (xs ++ ys)
  | [], ys => by rw [merge_nil_left]; exact List.Perm.refl _
  | x :: xs, [] => by rw [merge_nil_right]; simp
  | x :: xs, y :: ys => by
    by_cases h : f y < f x
    · rw [merge_lt h]
      exact ((merge_perm (x :: xs) ys).cons y).trans List.perm_middle.symm
    · rw [merge_le h]
      have := (merge_perm xs (y :: ys)).cons x
      simpa using this
termination_by xs ys => xs.length + ys.length

/-- The merge of two sorted lists is sorted. -/
theorem merge_sorted : ∀ xs ys : List α, KSorted f xs → KSorted f ys → KSorted f (merge f xs ys)
  | [], ys, _, hy => by rw [merge_nil_left]; exact hy
  | x :: xs, [], hx, _ => by rw [merge_nil_right]; exact hx
  | x :: xs, y :: ys, hx, hy => by
    have hx' := List.pairwise_cons.1 hx
    have hy' := List.pairwise_cons.1 hy
    by_cases h : f y < f x
    · rw [merge_lt h]
      unfold KSorted
      rw [List.pairwise_cons]
      refine ⟨?_, merge_sorted (x :: xs) ys hx hy'.2⟩
      intro b hb
      rw [(merge_perm _ _).mem_iff] at hb
      rcases List.mem_append.1 hb with hb | hb
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact h.le
        · exact h.le.trans (hx'.1 b hb)
      · exact hy'.1 b hb
    · rw [merge_le h]
      unfold KSorted
      rw [List.pairwise_cons]
      refine ⟨?_, merge_sorted xs (y :: ys) hx'.2 hy⟩
      intro b hb
      rw [(merge_perm _ _).mem_iff] at hb
      rcases List.mem_append.1 hb with hb | hb
      · exact hx'.1 b hb
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact not_lt.1 h
        · exact (not_lt.1 h).trans (hy'.1 b hb)
termination_by xs ys => xs.length + ys.length

/-- The merge is stable: when the first list is sorted, the records with a given key come out as those of the first list followed by those of the second list. -/
theorem merge_filter_key (k : β) :
    ∀ xs ys : List α, KSorted f xs →
      (merge f xs ys).filter (fun z => decide (f z = k)) =
        xs.filter (fun z => decide (f z = k)) ++ ys.filter (fun z => decide (f z = k))
  | [], ys, _ => by rw [merge_nil_left]; simp
  | x :: xs, [], _ => by rw [merge_nil_right]; simp
  | x :: xs, y :: ys, hx => by
    have hx' := List.pairwise_cons.1 hx
    by_cases h : f y < f x
    · rw [merge_lt h, List.filter_cons, merge_filter_key k (x :: xs) ys hx]
      by_cases hk : f y = k
      · have hnil : (x :: xs).filter (fun z => decide (f z = k)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro z hz
          have hz' : f x ≤ f z := by
            rcases List.mem_cons.1 hz with rfl | hz
            · exact le_rfl
            · exact hx'.1 z hz
          simp only [decide_eq_true_eq]
          intro hzk
          exact absurd (hk ▸ hzk ▸ (h.trans_le hz')) (lt_irrefl _)
        rw [hnil]
        simp [hk]
      · simp [hk]
    · rw [merge_le h, List.filter_cons, merge_filter_key k xs (y :: ys) hx'.2]
      by_cases hk : f x = k <;> simp [hk]
termination_by xs ys => xs.length + ys.length

/-- Number of comparisons, upper bound `m + n - 1`, written without subtraction. -/
theorem cmps_succ_le : ∀ xs ys : List α, xs ≠ [] ∨ ys ≠ [] →
    cmps f xs ys + 1 ≤ xs.length + ys.length
  | [], ys, h => by
    rw [cmps_nil_left]
    rcases h with h | h
    · exact absurd rfl h
    · have := List.length_pos_iff.2 h
      simp; omega
  | x :: xs, [], _ => by
    rw [cmps_nil_right]; simp
  | x :: xs, y :: ys, _ => by
    by_cases h : f y < f x
    · rw [cmps_lt h]
      have := cmps_succ_le (x :: xs) ys (Or.inl (List.cons_ne_nil _ _))
      simp only [List.length_cons] at this ⊢
      omega
    · rw [cmps_le h]
      have := cmps_succ_le xs (y :: ys) (Or.inr (List.cons_ne_nil _ _))
      simp only [List.length_cons] at this ⊢
      omega
termination_by xs ys => xs.length + ys.length

/-- The number of comparisons is at least the length of the shorter list. -/
theorem min_le_cmps : ∀ xs ys : List α, min xs.length ys.length ≤ cmps f xs ys
  | [], ys => by simp
  | x :: xs, [] => by simp
  | x :: xs, y :: ys => by
    by_cases h : f y < f x
    · rw [cmps_lt h]
      have := min_le_cmps (x :: xs) ys
      simp only [List.length_cons] at this ⊢
      omega
    · rw [cmps_le h]
      have := min_le_cmps xs (y :: ys)
      simp only [List.length_cons] at this ⊢
      omega
termination_by xs ys => xs.length + ys.length

theorem cmps_append_left (a b ys : List α) (hys : ys ≠ [])
    (h : ∀ x ∈ a, ∀ y ∈ ys, f x ≤ f y) :
    cmps f (a ++ b) ys = a.length + cmps f b ys := by
  induction a with
  | nil => simp
  | cons x a ih =>
    obtain ⟨y, ys', rfl⟩ := List.exists_cons_of_ne_nil hys
    have hxy : ¬ f y < f x :=
      not_lt.2 (h x (List.mem_cons_self) y (List.mem_cons_self))
    rw [List.cons_append, cmps_le hxy, ih (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y hy)]
    simp only [List.length_cons]
    omega

theorem cmps_single_right (z : α) (ys : List α) (h : ∀ y ∈ ys, f y < f z) :
    cmps f [z] ys = ys.length := by
  induction ys with
  | nil => simp [cmps_nil_right]
  | cons y ys ih =>
    rw [cmps_lt (h y List.mem_cons_self), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp
    omega

theorem cmps_all_lt (xs ys : List α) (hxs : xs ≠ []) (h : ∀ y ∈ ys, ∀ x ∈ xs, f y < f x) :
    cmps f xs ys = ys.length := by
  induction ys with
  | nil => simp [cmps_nil_right]
  | cons y ys ih =>
    obtain ⟨x, xs', rfl⟩ := List.exists_cons_of_ne_nil hxs
    rw [cmps_lt (h y List.mem_cons_self x List.mem_cons_self),
      ih (fun y hy x hx => h y (List.mem_cons_of_mem _ hy) x hx)]
    simp
    omega

end Merge

/-- The lower bound `min m n` of the number of comparisons is reached for all `m` and `n`. -/
theorem exists_cmps_min (m n : ℕ) :
    ∃ xs ys : List ℕ, xs.length = m ∧ ys.length = n ∧ cmps id xs ys = min m n := by
  rcases le_total m n with hmn | hmn
  · refine ⟨List.range m, (List.range n).map (· + m), by simp, by simp, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [cmps_nil_right]
    · have := cmps_append_left (f := id) (List.range m) [] ((List.range n).map (· + m))
        (by simpa [List.map_eq_nil_iff, List.range_eq_nil] using hn.ne')
        (by
          intro x hx y hy
          simp only [List.mem_range, List.mem_map] at hx hy
          obtain ⟨i, _, rfl⟩ := hy
          simp only [id]; omega)
      simp only [List.append_nil, cmps_nil_left, add_zero, List.length_range] at this
      rw [this]; simp [hmn]
  · refine ⟨(List.range m).map (· + n), List.range n, by simp, by simp, ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [cmps_nil_left]
    · have := cmps_all_lt (f := id) ((List.range m).map (· + n)) (List.range n)
        (by simpa [List.map_eq_nil_iff, List.range_eq_nil] using hm.ne')
        (by
          intro y hy x hx
          simp only [List.mem_range, List.mem_map] at hx hy
          obtain ⟨i, _, rfl⟩ := hx
          simp only [id]; omega)
      rw [this]; simp [hmn]

/-- The upper bound `m + n - 1` of the number of comparisons is reached for all positive `m` and `n`. -/
theorem exists_cmps_max (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∃ xs ys : List ℕ, xs.length = m ∧ ys.length = n ∧ cmps id xs ys + 1 = m + n := by
  refine ⟨List.range (m - 1) ++ [m + n], (List.range n).map (· + (m - 1)),
    by simp; omega, by simp, ?_⟩
  have h1 := cmps_append_left (f := id) (List.range (m - 1)) [m + n]
    ((List.range n).map (· + (m - 1)))
    (by simpa [List.map_eq_nil_iff, List.range_eq_nil] using hn.ne')
    (by
      intro x hx y hy
      simp only [List.mem_range, List.mem_map] at hx hy
      obtain ⟨i, _, rfl⟩ := hy
      simp only [id]; omega)
  have h2 := cmps_single_right (f := id) (m + n) ((List.range n).map (· + (m - 1)))
    (by
      intro y hy
      simp only [List.mem_range, List.mem_map] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      simp only [id]; omega)
  rw [h1, h2]
  simp
  omega

section TopDown

variable {α β : Type*} [LinearOrder β] (f : α → β)

/-- Top-down merge sort: cut off the first `⌈n / 2⌉` records, sort both parts, merge. -/
def msort (l : List α) : List α :=
  if h : l.length ≤ 1 then l
  else merge f (msort (l.take ((l.length + 1) / 2))) (msort (l.drop ((l.length + 1) / 2)))
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]
  all_goals omega

/-- The number of key comparisons made by `msort`. -/
def mcost (l : List α) : ℕ :=
  if h : l.length ≤ 1 then 0
  else mcost (l.take ((l.length + 1) / 2)) + mcost (l.drop ((l.length + 1) / 2)) +
    cmps f (msort f (l.take ((l.length + 1) / 2))) (msort f (l.drop ((l.length + 1) / 2)))
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]
  all_goals omega

variable {f}

theorem msort_small {l : List α} (h : l.length ≤ 1) : msort f l = l := by
  rw [msort, dif_pos h]

theorem msort_big {l : List α} (h : ¬ l.length ≤ 1) :
    msort f l = merge f (msort f (l.take ((l.length + 1) / 2)))
      (msort f (l.drop ((l.length + 1) / 2))) := by
  rw [msort, dif_neg h]

theorem mcost_small {l : List α} (h : l.length ≤ 1) : mcost f l = 0 := by
  rw [mcost, dif_pos h]

theorem mcost_big {l : List α} (h : ¬ l.length ≤ 1) :
    mcost f l = mcost f (l.take ((l.length + 1) / 2)) + mcost f (l.drop ((l.length + 1) / 2)) +
      cmps f (msort f (l.take ((l.length + 1) / 2))) (msort f (l.drop ((l.length + 1) / 2))) := by
  rw [mcost, dif_neg h]

/-- The top-down merge sort returns a permutation of its input. -/
theorem msort_perm (l : List α) : (msort f l).Perm l := by
  induction' hn : l.length using Nat.strong_induction_on with n ih generalizing l
  by_cases h : l.length ≤ 1
  · rw [msort_small h]
  · rw [msort_big h]
    have hA := ih _ (by simp only [List.length_take]; omega) (l.take ((l.length + 1) / 2)) rfl
    have hB := ih _ (by simp only [List.length_drop]; omega) (l.drop ((l.length + 1) / 2)) rfl
    exact (merge_perm _ _).trans ((hA.append hB).trans (by rw [List.take_append_drop]))

/-- The top-down merge sort returns a list of increasing keys. -/
theorem msort_sorted (l : List α) : KSorted f (msort f l) := by
  induction' hn : l.length using Nat.strong_induction_on with n ih generalizing l
  by_cases h : l.length ≤ 1
  · rw [msort_small h]
    unfold KSorted
    match l, h with
    | [], _ => simp
    | [a], _ => simp
  · rw [msort_big h]
    exact merge_sorted _ _ (ih _ (by simp only [List.length_take]; omega) _ rfl)
      (ih _ (by simp only [List.length_drop]; omega) _ rfl)

/-- The top-down merge sort is stable. -/
theorem msort_filter_key (l : List α) (k : β) :
    (msort f l).filter (fun y => decide (f y = k)) = l.filter (fun y => decide (f y = k)) := by
  induction' hn : l.length using Nat.strong_induction_on with n ih generalizing l
  by_cases h : l.length ≤ 1
  · rw [msort_small h]
  · rw [msort_big h]
    rw [merge_filter_key k _ _ (msort_sorted _),
      ih _ (by simp only [List.length_take]; omega) _ rfl,
      ih _ (by simp only [List.length_drop]; omega) _ rfl,
      ← List.filter_append, List.take_append_drop]

/-- Merging a list of length `a` with one of length `b` takes at most `a + b - 1` comparisons, so the cost of `msort` on `n` records is bounded by `n c - 2^c + 1` for every `c` with `n ≤ 2^c ≤ 2 n`. The statement is in `ℤ` because `n c - 2^c` can be negative for `n = 1`, `c = 0`. -/
theorem mcost_le_aux (c : ℕ) : ∀ (n : ℕ) (l : List α), l.length = n → n ≤ 2 ^ c → 2 ^ c ≤ 2 * n →
    (mcost f l : ℤ) ≤ n * c - 2 ^ c + 1 := by
  intro n
  induction n using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro l hl h1 h2
    by_cases h : l.length ≤ 1
    · rw [mcost_small h]
      have hc : c ≤ 1 := by
        by_contra hc
        have : 2 ^ 2 ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases c <;> simp <;> omega
    · rw [mcost_big h]
      obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := by
        rcases c with _ | d
        · simp at h1; omega
        · exact ⟨d, rfl⟩
      rw [pow_succ] at h1 h2
      have hev : 2 ^ d = 1 ∨ 2 ∣ 2 ^ d := by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · left; rfl
        · right; exact dvd_pow_self 2 hd.ne'
      have hA := ih ((n + 1) / 2) (by omega) d (l.take ((l.length + 1) / 2))
        (by simp only [List.length_take]; omega) (by omega) (by omega)
      have hB := ih (n / 2) (by omega) d (l.drop ((l.length + 1) / 2))
        (by simp only [List.length_drop]; omega) (by omega) (by omega)
      have hlenA : (msort f (l.take ((l.length + 1) / 2))).length = (n + 1) / 2 := by
        rw [(msort_perm _).length_eq]; simp only [List.length_take]; omega
      have hlenB : (msort f (l.drop ((l.length + 1) / 2))).length = n / 2 := by
        rw [(msort_perm _).length_eq]; simp only [List.length_drop]; omega
      have hc := cmps_succ_le (f := f) (msort f (l.take ((l.length + 1) / 2)))
        (msort f (l.drop ((l.length + 1) / 2)))
        (Or.inl (by
          intro h0
          have := congrArg List.length h0
          simp only [hlenA, List.length_nil] at this
          omega))
      rw [hlenA, hlenB] at hc
      have hsum : (((n + 1) / 2 : ℕ) : ℤ) + ((n / 2 : ℕ) : ℤ) = n := by omega
      have hmul : (n : ℤ) * d = ((n + 1) / 2 : ℕ) * d + ((n / 2 : ℕ) : ℤ) * d := by
        rw [← add_mul, hsum]
      push_cast [pow_succ] at hA hB hmul ⊢
      generalize cmps f (msort f (l.take ((l.length + 1) / 2)))
        (msort f (l.drop ((l.length + 1) / 2))) = cm at hc ⊢
      have hc' : (cm : ℤ) + 1 ≤ n := by omega
      push_cast at hA hB hmul ⊢
      nlinarith [hA, hB, hmul, hc']

/-- The worst-case bound of top-down merge sort: at most `n ⌈lg n⌉ - 2^⌈lg n⌉ + 1` comparisons for `n ≥ 1` records. The statement is in `ℤ`, so nothing truncates. -/
theorem mcost_le_clog (l : List α) (hl : l ≠ []) :
    (mcost f l : ℤ) ≤ l.length * Nat.clog 2 l.length - 2 ^ Nat.clog 2 l.length + 1 := by
  have hn : 0 < l.length := List.length_pos_iff.2 hl
  refine mcost_le_aux _ l.length l rfl (Nat.le_pow_clog (by norm_num) _) ?_
  rcases Nat.lt_or_ge 1 l.length with h | h
  · have := Nat.pow_pred_clog_lt_self 2 h
    have hc : 0 < Nat.clog 2 l.length := Nat.clog_pos (by norm_num) h
    have : 2 ^ (Nat.clog 2 l.length - 1 + 1) = 2 ^ Nat.clog 2 l.length := by
      congr 1; omega
    rw [pow_succ] at this
    simp only [Nat.pred_eq_sub_one] at *
    omega
  · have : l.length = 1 := by omega
    rw [this]; simp

end TopDown

section BottomUp

variable {α β : Type*} [LinearOrder β] (f : α → β)

/-- One pass of bottom-up merge sort: merge the runs in pairs, from the left. An odd last run is left alone. -/
def passRuns : List (List α) → List (List α)
  | a :: b :: rs => merge f a b :: passRuns rs
  | rs => rs

variable {f}

theorem passRuns_nil : passRuns f ([] : List (List α)) = [] := by simp [passRuns]
theorem passRuns_single (a : List α) : passRuns f [a] = [a] := by simp [passRuns]
theorem passRuns_cons (a b : List α) (rs : List (List α)) :
    passRuns f (a :: b :: rs) = merge f a b :: passRuns f rs := by rw [passRuns]

theorem passRuns_length : ∀ rs : List (List α), (passRuns f rs).length = (rs.length + 1) / 2
  | [] => by simp [passRuns]
  | [a] => by simp [passRuns]
  | a :: b :: rs => by
    rw [passRuns_cons]
    simp only [List.length_cons, passRuns_length rs]
    omega

theorem passRuns_flatten : ∀ rs : List (List α), (passRuns f rs).flatten.Perm rs.flatten
  | [] => by simp [passRuns]
  | [a] => by simp [passRuns]
  | a :: b :: rs => by
    rw [passRuns_cons]
    simp only [List.flatten_cons, ← List.append_assoc]
    exact ((merge_perm a b).append (passRuns_flatten rs)).trans (by simp)

theorem passRuns_sorted : ∀ rs : List (List α), (∀ r ∈ rs, KSorted f r) →
    ∀ r ∈ passRuns f rs, KSorted f r
  | [], _ => by simp [passRuns]
  | [a], h => by rw [passRuns_single]; exact h
  | a :: b :: rs, h => by
    rw [passRuns_cons]
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact merge_sorted _ _ (h a (by simp)) (h b (by simp))
    · exact passRuns_sorted rs (fun r hr => h r (by simp [hr])) r hr

theorem passRuns_filter (k : β) : ∀ rs : List (List α), (∀ r ∈ rs, KSorted f r) →
    ((passRuns f rs).map (List.filter (fun z => decide (f z = k)))).flatten =
      (rs.map (List.filter (fun z => decide (f z = k)))).flatten
  | [], _ => by simp [passRuns]
  | [a], _ => by simp [passRuns]
  | a :: b :: rs, h => by
    rw [passRuns_cons]
    simp only [List.map_cons, List.flatten_cons]
    rw [merge_filter_key k a b (h a (by simp)),
      passRuns_filter k rs (fun r hr => h r (by simp [hr])), List.append_assoc]

variable (f)

/-- Bottom-up merge sort on runs: repeat `passRuns` until at most one run is left. The result is the final runs and the number of passes. -/
def bu (rs : List (List α)) : List (List α) × ℕ :=
  if h : rs.length ≤ 1 then (rs, 0)
  else ((bu (passRuns f rs)).1, (bu (passRuns f rs)).2 + 1)
termination_by rs.length
decreasing_by
  all_goals simp only [passRuns_length]
  all_goals omega

/-- Bottom-up merge sort: start from the runs of one record and apply `bu`. -/
def bsort (l : List α) : List α := (bu f (l.map fun x => [x])).1.flatten

/-- The number of passes of the bottom-up merge sort. -/
def bpasses (l : List α) : ℕ := (bu f (l.map fun x => [x])).2

variable {f}

theorem bu_small {rs : List (List α)} (h : rs.length ≤ 1) : bu f rs = (rs, 0) := by
  rw [bu, dif_pos h]

theorem bu_big {rs : List (List α)} (h : ¬ rs.length ≤ 1) :
    bu f rs = ((bu f (passRuns f rs)).1, (bu f (passRuns f rs)).2 + 1) := by
  rw [bu, dif_neg h]

theorem bu_length : ∀ n (rs : List (List α)), rs.length = n → (bu f rs).1.length ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro rs hn
    by_cases h : rs.length ≤ 1
    · rw [bu_small h]; exact h
    · rw [bu_big h]
      exact ih _ (by rw [passRuns_length] at *; omega) _ rfl

theorem bu_sorted : ∀ n (rs : List (List α)), rs.length = n → (∀ r ∈ rs, KSorted f r) →
    ∀ r ∈ (bu f rs).1, KSorted f r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro rs hn hs
    by_cases h : rs.length ≤ 1
    · rw [bu_small h]; exact hs
    · rw [bu_big h]
      exact ih _ (by rw [passRuns_length] at *; omega) _ rfl (passRuns_sorted rs hs)

theorem bu_flatten : ∀ n (rs : List (List α)), rs.length = n →
    (∀ r ∈ rs, KSorted f r) → (bu f rs).1.flatten.Perm rs.flatten := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro rs hn hs
    by_cases h : rs.length ≤ 1
    · rw [bu_small h]
    · rw [bu_big h]
      exact (ih _ (by rw [passRuns_length] at *; omega) _ rfl (passRuns_sorted rs hs)).trans
        (passRuns_flatten rs)

theorem bu_filter (k : β) : ∀ n (rs : List (List α)), rs.length = n →
    (∀ r ∈ rs, KSorted f r) →
    ((bu f rs).1.map (List.filter (fun z => decide (f z = k)))).flatten =
      (rs.map (List.filter (fun z => decide (f z = k)))).flatten := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro rs hn hs
    by_cases h : rs.length ≤ 1
    · rw [bu_small h]
    · rw [bu_big h]
      rw [ih _ (by rw [passRuns_length] at *; omega) _ rfl (passRuns_sorted rs hs),
        passRuns_filter k rs hs]

theorem bu_passes : ∀ n (rs : List (List α)), rs.length = n →
    (bu f rs).2 = Nat.clog 2 rs.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro rs hn
    by_cases h : rs.length ≤ 1
    · rw [bu_small h, Nat.clog_of_right_le_one h]
    · rw [bu_big h]
      have h2 : 2 ≤ rs.length := by omega
      rw [Nat.clog_of_two_le (by norm_num) h2]
      have := ih _ (by rw [passRuns_length] at *; omega) (passRuns f rs) rfl
      simp only [] at this ⊢
      rw [this, passRuns_length]
      congr 2

theorem singletons_sorted (l : List α) : ∀ r ∈ l.map (fun x => [x]), KSorted f r := by
  intro r hr
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 hr
  simp [KSorted]

theorem singletons_flatten (l : List α) : (l.map fun x => [x]).flatten = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem singletons_filter (p : α → Bool) (l : List α) :
    ((l.map fun x => [x]).map (List.filter p)).flatten = l.filter p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_map] at ih ⊢
    simp only [Function.comp_def, List.filter_cons, List.filter_nil] at ih
    by_cases h : p a <;> simp [Function.comp_def, List.filter_cons, h, ih]

/-- The bottom-up merge sort returns a list of increasing keys. -/
theorem bsort_sorted (l : List α) : KSorted f (bsort f l) := by
  have h1 := bu_length (f := f) _ (l.map fun x => [x]) rfl
  have h2 := bu_sorted (f := f) _ (l.map fun x => [x]) rfl (singletons_sorted l)
  unfold bsort
  generalize (bu f (l.map fun x => [x])).1 = r at h1 h2
  match r, h1, h2 with
  | [], _, _ => simp [KSorted]
  | [a], _, h2 => simpa using h2 a (by simp)

/-- The bottom-up merge sort returns a permutation of its input. -/
theorem bsort_perm (l : List α) : (bsort f l).Perm l := by
  have := bu_flatten (f := f) _ (l.map fun x => [x]) rfl (singletons_sorted l)
  rw [singletons_flatten] at this
  exact this

/-- The bottom-up merge sort is stable. -/
theorem bsort_filter_key (l : List α) (k : β) :
    (bsort f l).filter (fun y => decide (f y = k)) = l.filter (fun y => decide (f y = k)) := by
  have := bu_filter (f := f) k _ (l.map fun x => [x]) rfl (singletons_sorted l)
  rw [singletons_filter] at this
  unfold bsort
  rw [List.filter_flatten, this]

/-- The bottom-up merge sort makes `⌈lg n⌉` passes over `n` records. -/
theorem bpasses_eq_clog (l : List α) : bpasses f l = Nat.clog 2 l.length := by
  unfold bpasses
  rw [bu_passes _ _ rfl]
  simp

end BottomUp

section Inversions

variable {α β : Type*} [LinearOrder β] (f : α → β)

/-- The number of pairs `(x, y)` of a record `x` of the first list and a record `y` of the second list with `f y < f x`. -/
def cross (xs ys : List α) : ℕ := (xs.map fun x => ys.countP fun y => decide (f y < f x)).sum

/-- The inversions added by merging: when a record of the second list is output before the rest of the first list, each record of that rest forms an inversion with it. -/
def mergeInv : List α → List α → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys =>
    if f y < f x then (x :: xs).length + mergeInv (x :: xs) ys else mergeInv xs (y :: ys)
termination_by xs ys => xs.length + ys.length

/-- Top-down merge sort that counts the inversions of the input. -/
def msortInv (l : List α) : ℕ :=
  if h : l.length ≤ 1 then 0
  else msortInv (l.take ((l.length + 1) / 2)) + msortInv (l.drop ((l.length + 1) / 2)) +
    mergeInv f (msort f (l.take ((l.length + 1) / 2))) (msort f (l.drop ((l.length + 1) / 2)))
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]
  all_goals omega

variable {f}

theorem mergeInv_nil_left (ys : List α) : mergeInv f [] ys = 0 := by rw [mergeInv]

theorem mergeInv_nil_right (xs : List α) : mergeInv f xs [] = 0 := by
  cases xs <;> rw [mergeInv]

theorem msortInv_small {l : List α} (h : l.length ≤ 1) : msortInv f l = 0 := by
  rw [msortInv, dif_pos h]

theorem msortInv_big {l : List α} (h : ¬ l.length ≤ 1) :
    msortInv f l = msortInv f (l.take ((l.length + 1) / 2)) +
      msortInv f (l.drop ((l.length + 1) / 2)) +
      mergeInv f (msort f (l.take ((l.length + 1) / 2))) (msort f (l.drop ((l.length + 1) / 2))) := by
  rw [msortInv, dif_neg h]

theorem cross_cons_right (x : α) (xs ys : List α) :
    cross f xs (x :: ys) = cross f xs ys + xs.countP (fun z => decide (f x < f z)) := by
  induction xs with
  | nil => simp [cross]
  | cons a xs ih =>
    simp only [cross, List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
    rw [ih]
    by_cases h : f x < f a <;> simp [h] <;> omega

theorem cross_perm {xs xs' ys ys' : List α} (hx : xs.Perm xs') (hy : ys.Perm ys') :
    cross f xs ys = cross f xs' ys' := by
  unfold cross
  have : (xs.map fun x => ys.countP fun y => decide (f y < f x)) =
      (xs.map fun x => ys'.countP fun y => decide (f y < f x)) :=
    List.map_congr_left (fun x _ => hy.countP_eq _)
  rw [this]
  exact (hx.map _).sum_eq

theorem invs_append (xs ys : List α) :
    invs f (xs ++ ys) = invs f xs + invs f ys + cross f xs ys := by
  induction xs with
  | nil => simp [invs, cross]
  | cons a xs ih =>
    simp only [List.cons_append, invs, List.countP_append, cross, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

theorem mergeInv_eq_cross : ∀ xs ys : List α, KSorted f xs → KSorted f ys →
    mergeInv f xs ys = cross f xs ys
  | [], ys, _, _ => by simp [mergeInv_nil_left, cross]
  | x :: xs, [], _, _ => by simp [mergeInv_nil_right, cross]
  | x :: xs, y :: ys, hx, hy => by
    have hx' := List.pairwise_cons.1 hx
    have hy' := List.pairwise_cons.1 hy
    by_cases h : f y < f x
    · rw [mergeInv, if_pos h, cross_cons_right, mergeInv_eq_cross (x :: xs) ys hx hy'.2]
      have : (x :: xs).countP (fun z => decide (f y < f z)) = (x :: xs).length := by
        rw [List.countP_eq_length]
        intro z hz
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.1 hz with rfl | hz
        · exact h
        · exact h.trans_le (hx'.1 z hz)
      rw [this]; omega
    · rw [mergeInv, if_neg h, mergeInv_eq_cross xs (y :: ys) hx'.2 hy]
      have : (y :: ys).countP (fun z => decide (f z < f x)) = 0 := by
        rw [List.countP_eq_zero]
        intro z hz
        simp only [decide_eq_true_eq, not_lt]
        rcases List.mem_cons.1 hz with rfl | hz
        · exact not_lt.1 h
        · exact (not_lt.1 h).trans (hy'.1 z hz)
      simp only [cross, List.map_cons, List.sum_cons, this]
      omega
termination_by xs ys _ _ => xs.length + ys.length

/-- The inversion count computed during top-down merge sort is the number of inversions of the input. -/
theorem msortInv_eq_invs (l : List α) : msortInv f l = invs f l := by
  induction' hn : l.length using Nat.strong_induction_on with n ih generalizing l
  by_cases h : l.length ≤ 1
  · rw [msortInv_small h]
    match l, h with
    | [], _ => simp [invs]
    | [a], _ => simp [invs]
  · rw [msortInv_big h]
    rw [ih _ (by simp only [List.length_take]; omega) _ rfl,
      ih _ (by simp only [List.length_drop]; omega) _ rfl,
      mergeInv_eq_cross _ _ (msort_sorted _) (msort_sorted _),
      cross_perm (msort_perm _) (msort_perm _)]
    conv_rhs => rw [← List.take_append_drop ((l.length + 1) / 2) l]
    rw [invs_append]

end Inversions

section Online

variable {α β : Type*} [LinearOrder β] (f : α → β)

/-- The size of the first part when Algorithm L-style bottom-up merge sort splits `n` records: the largest power of two below `n`. -/
def lhalf (n : ℕ) : ℕ := 2 ^ (Nat.clog 2 n - 1)

theorem lhalf_pos (n : ℕ) : 0 < lhalf n := by unfold lhalf; positivity

theorem lhalf_lt {n : ℕ} (h : 1 < n) : lhalf n < n := by
  have := Nat.pow_pred_clog_lt_self 2 h
  simpa [lhalf, Nat.pred_eq_sub_one] using this

/-- The merge sort with the recurrence of the bottom-up analysis of exercises 5.2.4-13 and 14: the first `2^k` records and the rest are sorted separately and merged, where `2^k < n ≤ 2^(k+1)`. -/
def lsort (l : List α) : List α :=
  if h : l.length ≤ 1 then l
  else merge f (lsort (l.take (lhalf l.length))) (lsort (l.drop (lhalf l.length)))
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]
  all_goals have := lhalf_lt (n := l.length) (by omega)
  all_goals have := lhalf_pos l.length
  all_goals omega

/-- The number of key comparisons made by `lsort`. -/
def lcost (l : List α) : ℕ :=
  if h : l.length ≤ 1 then 0
  else lcost (l.take (lhalf l.length)) + lcost (l.drop (lhalf l.length)) +
    cmps f (lsort f (l.take (lhalf l.length))) (lsort f (l.drop (lhalf l.length)))
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]
  all_goals have := lhalf_lt (n := l.length) (by omega)
  all_goals have := lhalf_pos l.length
  all_goals omega

/-- Online merge sort, one step: the state lists the sorted subfiles from the newest to the oldest. Equal-sized neighbours are merged, the older subfile first. -/
def carry : List (List α) → List (List α)
  | a :: b :: rs => if a.length = b.length then carry (merge f b a :: rs) else a :: b :: rs
  | rs => rs
termination_by rs => rs.length
decreasing_by simp

/-- Add one record to the state of the online merge sort. -/
def onlineAdd (st : List (List α)) (x : α) : List (List α) := carry f ([x] :: st)

/-- The state of the online merge sort after all records of a list have arrived. -/
def onlineState (l : List α) : List (List α) := l.foldl (onlineAdd f) []

end Online

section Update

variable {α β : Type*} [LinearOrder β] (f : α → β)

/-- Merge two lists of strictly increasing keys, and discard a record of the first list whose key also occurs in the second list. -/
def mergeU : List α → List α → List α
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys =>
    if f x < f y then x :: mergeU xs (y :: ys)
    else if f y < f x then y :: mergeU (x :: xs) ys
    else y :: mergeU xs ys
termination_by xs ys => xs.length + ys.length

variable {f}

theorem mergeU_nil_left (ys : List α) : mergeU f [] ys = ys := by rw [mergeU]

theorem mergeU_nil_right (xs : List α) : mergeU f xs [] = xs := by
  cases xs <;> rw [mergeU]

theorem mergeU_cons_lt {x y : α} {xs ys : List α} (h : f x < f y) :
    mergeU f (x :: xs) (y :: ys) = x :: mergeU f xs (y :: ys) := by
  rw [mergeU, if_pos h]

theorem mergeU_cons_gt {x y : α} {xs ys : List α} (h : f y < f x) :
    mergeU f (x :: xs) (y :: ys) = y :: mergeU f (x :: xs) ys := by
  rw [mergeU, if_neg (not_lt.2 h.le), if_pos h]

theorem mergeU_cons_eq {x y : α} {xs ys : List α} (h : f x = f y) :
    mergeU f (x :: xs) (y :: ys) = y :: mergeU f xs ys := by
  rw [mergeU, if_neg (by rw [h]; exact lt_irrefl _), if_neg (by rw [h]; exact lt_irrefl _)]

/-- The records of the update merge are the records of the second list and those records of the first list whose key is not a key of the second list, when both lists have strictly increasing keys. -/
theorem mem_mergeU : ∀ (xs ys : List α) (z : α),
    xs.Pairwise (fun a b => f a < f b) → ys.Pairwise (fun a b => f a < f b) →
    (z ∈ mergeU f xs ys ↔ z ∈ ys ∨ (z ∈ xs ∧ ∀ y ∈ ys, f y ≠ f z))
  | [], ys, z, _, _ => by simp [mergeU_nil_left]
  | x :: xs, [], z, _, _ => by simp [mergeU_nil_right]
  | x :: xs, y :: ys, z, hx, hy => by
    have hx' := List.pairwise_cons.1 hx
    have hy' := List.pairwise_cons.1 hy
    rcases lt_trichotomy (f x) (f y) with h | h | h
    · rw [mergeU_cons_lt h, List.mem_cons, mem_mergeU xs (y :: ys) z hx'.2 hy]
      have hxy : ∀ w ∈ y :: ys, f x < f w := by
        intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact h
        · exact h.trans (hy'.1 w hw)
      constructor
      · rintro (rfl | hz | ⟨hz, hz'⟩)
        · exact Or.inr ⟨List.mem_cons_self, fun w hw => (hxy w hw).ne'⟩
        · exact Or.inl hz
        · exact Or.inr ⟨List.mem_cons_of_mem _ hz, hz'⟩
      · rintro (hz | ⟨hz, hz'⟩)
        · exact Or.inr (Or.inl hz)
        · rcases List.mem_cons.1 hz with rfl | hz
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hz, hz'⟩)
    · rw [mergeU_cons_eq h, List.mem_cons, mem_mergeU xs ys z hx'.2 hy'.2]
      constructor
      · rintro (rfl | hz | ⟨hz, hz'⟩)
        · exact Or.inl List.mem_cons_self
        · exact Or.inl (List.mem_cons_of_mem _ hz)
        · refine Or.inr ⟨List.mem_cons_of_mem _ hz, ?_⟩
          intro w hw
          rcases List.mem_cons.1 hw with rfl | hw
          · rw [← h]; exact (hx'.1 z hz).ne
          · exact hz' w hw
      · rintro (hz | ⟨hz, hz'⟩)
        · rcases List.mem_cons.1 hz with rfl | hz
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hz)
        · rcases List.mem_cons.1 hz with rfl | hz
          · exact absurd h.symm (hz' y List.mem_cons_self)
          · exact Or.inr (Or.inr ⟨hz, fun w hw => hz' w (List.mem_cons_of_mem _ hw)⟩)
    · rw [mergeU_cons_gt h, List.mem_cons, mem_mergeU (x :: xs) ys z hx hy'.2]
      have hxy : ∀ w ∈ x :: xs, f y < f w := by
        intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact h
        · exact h.trans (hx'.1 w hw)
      constructor
      · rintro (rfl | hz | ⟨hz, hz'⟩)
        · exact Or.inl List.mem_cons_self
        · exact Or.inl (List.mem_cons_of_mem _ hz)
        · refine Or.inr ⟨hz, ?_⟩
          intro w hw
          rcases List.mem_cons.1 hw with rfl | hw
          · exact (hxy z hz).ne
          · exact hz' w hw
      · rintro (hz | ⟨hz, hz'⟩)
        · rcases List.mem_cons.1 hz with rfl | hz
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hz)
        · exact Or.inr (Or.inr ⟨hz, fun w hw => hz' w (List.mem_cons_of_mem _ hw)⟩)
termination_by xs ys _ _ _ => xs.length + ys.length

/-- The update merge of two lists of strictly increasing keys has strictly increasing keys. -/
theorem mergeU_sorted : ∀ xs ys : List α,
    xs.Pairwise (fun a b => f a < f b) → ys.Pairwise (fun a b => f a < f b) →
    (mergeU f xs ys).Pairwise (fun a b => f a < f b)
  | [], ys, _, hy => by rw [mergeU_nil_left]; exact hy
  | x :: xs, [], hx, _ => by rw [mergeU_nil_right]; exact hx
  | x :: xs, y :: ys, hx, hy => by
    have hx' := List.pairwise_cons.1 hx
    have hy' := List.pairwise_cons.1 hy
    rcases lt_trichotomy (f x) (f y) with h | h | h
    · rw [mergeU_cons_lt h, List.pairwise_cons]
      refine ⟨?_, mergeU_sorted xs (y :: ys) hx'.2 hy⟩
      intro b hb
      rcases (mem_mergeU xs (y :: ys) b hx'.2 hy).1 hb with hb | ⟨hb, _⟩
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact h
        · exact h.trans (hy'.1 b hb)
      · exact hx'.1 b hb
    · rw [mergeU_cons_eq h, List.pairwise_cons]
      refine ⟨?_, mergeU_sorted xs ys hx'.2 hy'.2⟩
      intro b hb
      rcases (mem_mergeU xs ys b hx'.2 hy'.2).1 hb with hb | ⟨hb, _⟩
      · exact hy'.1 b hb
      · rw [← h]; exact hx'.1 b hb
    · rw [mergeU_cons_gt h, List.pairwise_cons]
      refine ⟨?_, mergeU_sorted (x :: xs) ys hx hy'.2⟩
      intro b hb
      rcases (mem_mergeU (x :: xs) ys b hx hy'.2).1 hb with hb | ⟨hb, _⟩
      · exact hy'.1 b hb
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact h
        · exact h.trans (hx'.1 b hb)
termination_by xs ys _ _ => xs.length + ys.length

end Update

end TAOCP.S5_2_4
