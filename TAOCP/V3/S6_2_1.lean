/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 6.2.1: Searching an ordered table

Binary search looks for a key `k` among the keys `K (a + 1) < ... < K u` of an ordered table. The keys are given by a function `K : ℕ → β` into a linear order, and only the values in the current range are read. The state `(a, u)` stands for the range of the book with `l = a + 1`, so that the range is empty when `u ≤ a`, and the middle is `i = ⌊(l + u) / 2⌋ = (a + u + 1) / 2`. A comparison with `K i` has three outcomes: less (continue with `u := i - 1`), greater (continue with `l := i + 1`, that is `a := i`), or equal. The function `search` returns a record with the place found, the number of comparisons, and the final state.

The file proves that the search finds `k` exactly when it is in the table (`search_found_iff`), that a failing search ends with `u = l - 1` and `K u < k < K l` (`search_fail`, exercise 1), and that the number of comparisons is at most `⌊lg N⌋ + 1` for a table of `N` keys (`count_le`, `count_le_log`). The form for a strictly increasing `a : Fin n → β` is `finSearch` (`finSearch_eq_some_iff`). A binary tree type `BT` with the internal and external depths holds the tree of the search (`bsTree`). The sum of the numbers of comparisons over the keys equals the internal path length plus `N` (`sum_count_eq`), and the external path length is the internal one plus `2N` (`epl_eq`). The levels of a tree satisfy `B(z) = 1 + (2z - 1) A(z)` (`B_eq`), and the means and variances of the successful and unsuccessful searches are tied together (`var_relation`). The file also has the sum of the increments of the uniform search (`sum_delta`), the leaf counts of the Thue trees (`leaves_thue`) and their composition law (`thue_comp`), and the base of the logarithm in the model `C(N) = 1 + p C(pN) + q C(qN)` (`logb_recurrence`).

Left out: the MIX programs and their timings, Algorithm C and the Fibonaccian search as programs, interpolation search, and the multiprocessor bound.
-/

open Finset

namespace TAOCP.S6_2_1

section Binary

variable {β : Type*} [LinearOrder β]

/-- The outcome of a binary search: the place found, the number of comparisons, and the final state. -/
structure Result where
  /-- The place of the key, when it is found. -/
  found : Option ℕ
  /-- The number of comparisons made. -/
  count : ℕ
  /-- The final value of `a`, which is `l - 1`. -/
  lo : ℕ
  /-- The final value of `u`. -/
  hi : ℕ

/-- Binary search for `k` among the keys `K (a + 1), ..., K u`. The subtraction `(a + u + 1) / 2 - 1`
does not truncate, because the middle is at least `a + 1`. -/
def search (K : ℕ → β) (k : β) (a u : ℕ) : Result :=
  if h : a < u then
    if k < K ((a + u + 1) / 2) then
      let r := search K k a ((a + u + 1) / 2 - 1)
      { r with count := r.count + 1 }
    else if K ((a + u + 1) / 2) < k then
      let r := search K k ((a + u + 1) / 2) u
      { r with count := r.count + 1 }
    else ⟨some ((a + u + 1) / 2), 1, a, u⟩
  else ⟨none, 0, a, u⟩
termination_by u - a
decreasing_by all_goals omega

/-- The keys of the range `(a, u]` increase strictly. -/
def Ordered (K : ℕ → β) (a u : ℕ) : Prop := ∀ i j, a < i → i < j → j ≤ u → K i < K j

theorem Ordered.mono {K : ℕ → β} {a u a' u' : ℕ} (h : Ordered K a u) (ha : a ≤ a') (hu : u' ≤ u) :
    Ordered K a' u' := fun i j h1 h2 h3 => h i j (by omega) h2 (by omega)

theorem search_of_not_lt (K : ℕ → β) (k : β) {a u : ℕ} (h : ¬ a < u) :
    search K k a u = ⟨none, 0, a, u⟩ := by
  rw [search, dif_neg h]

theorem search_of_lt_left (K : ℕ → β) (k : β) {a u : ℕ} (h : a < u)
    (hk : k < K ((a + u + 1) / 2)) :
    search K k a u = { search K k a ((a + u + 1) / 2 - 1) with
      count := (search K k a ((a + u + 1) / 2 - 1)).count + 1 } := by
  rw [search, dif_pos h, if_pos hk]

theorem search_of_lt_right (K : ℕ → β) (k : β) {a u : ℕ} (h : a < u)
    (hk : K ((a + u + 1) / 2) < k) :
    search K k a u = { search K k ((a + u + 1) / 2) u with
      count := (search K k ((a + u + 1) / 2) u).count + 1 } := by
  rw [search, dif_pos h, if_neg (not_lt.2 hk.le), if_pos hk]

theorem search_of_lt_eq (K : ℕ → β) (k : β) {a u : ℕ} (h : a < u)
    (hk : K ((a + u + 1) / 2) = k) :
    search K k a u = ⟨some ((a + u + 1) / 2), 1, a, u⟩ := by
  rw [search, dif_pos h, if_neg (by rw [hk]; exact lt_irrefl _), if_neg (by rw [hk]; exact lt_irrefl _)]

/-- The search finds `k` exactly at a place of the range that holds `k`. -/
theorem search_found_iff (K : ℕ → β) (k : β) : ∀ (n a u : ℕ), u - a = n → Ordered K a u →
    ∀ i, (search K k a u).found = some i ↔ a < i ∧ i ≤ u ∧ K i = k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a u hn hK i
    by_cases h : a < u
    · have hm1 : a < (a + u + 1) / 2 := by omega
      have hm2 : (a + u + 1) / 2 ≤ u := by omega
      rcases lt_trichotomy k (K ((a + u + 1) / 2)) with hk | hk | hk
      · rw [search_of_lt_left K k h hk]
        have ih' := ih ((a + u + 1) / 2 - 1 - a) (by omega) a ((a + u + 1) / 2 - 1) rfl
          (hK.mono le_rfl (by omega)) i
        simp only
        rw [ih']
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, ?_, h3⟩
          by_contra hc
          rcases eq_or_lt_of_le (not_lt.1 (by omega : ¬ i < (a + u + 1) / 2) : (a + u + 1) / 2 ≤ i)
            with he | hl
          · rw [← he] at h3; exact absurd h3 (ne_of_gt hk)
          · have := hK _ _ hm1 hl h2
            rw [h3] at this; exact absurd hk (not_lt.2 this.le)
      · rw [search_of_lt_eq K k h hk.symm]
        simp only [Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨hm1, hm2, hk.symm⟩
        · rintro ⟨h1, h2, h3⟩
          rcases lt_trichotomy i ((a + u + 1) / 2) with hl | he | hl
          · have := hK _ _ h1 hl hm2
            rw [h3, ← hk] at this; exact absurd this (lt_irrefl _)
          · exact he.symm
          · have := hK _ _ hm1 hl h2
            rw [h3, ← hk] at this; exact absurd this (lt_irrefl _)
      · rw [search_of_lt_right K k h hk]
        have ih' := ih (u - (a + u + 1) / 2) (by omega) ((a + u + 1) / 2) u rfl
          (hK.mono (by omega) le_rfl) i
        simp only
        rw [ih']
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨?_, h2, h3⟩
          by_contra hc
          rcases eq_or_lt_of_le (not_lt.1 hc : i ≤ (a + u + 1) / 2) with he | hl
          · rw [he] at h3; exact absurd h3 (ne_of_lt hk)
          · have := hK _ _ h1 hl hm2
            rw [h3] at this; exact absurd hk (not_lt.2 this.le)
    · rw [search_of_not_lt K k h]
      simp only [reduceCtorEq, false_iff]
      omega

/-- The search fails exactly when the key is not in the range. -/
theorem search_found_none_iff (K : ℕ → β) (k : β) {a u : ℕ} (hK : Ordered K a u) :
    (search K k a u).found = none ↔ ¬ ∃ i, a < i ∧ i ≤ u ∧ K i = k := by
  constructor
  · rintro h ⟨i, hi⟩
    have := (search_found_iff K k _ a u rfl hK i).2 hi
    rw [h] at this; exact absurd this (by simp)
  · intro h
    cases hf : (search K k a u).found with
    | none => rfl
    | some i => exact absurd ⟨i, (search_found_iff K k _ a u rfl hK i).1 hf⟩ h

/-- Exercise 6.2.1-1: when the search fails, the final range is empty with `u = l - 1`, and
the keys on both sides of the gap compare as `K u < k < K l`, where the end of the table gives `l = N + 1` or
`u = 0`. For a table that starts at `a` and ends at `u`, the statement is on the end values. -/
theorem search_fail (K : ℕ → β) (k : β) : ∀ (n a u : ℕ), u - a = n → a ≤ u →
    (search K k a u).found = none →
      (search K k a u).lo = (search K k a u).hi ∧
      ((search K k a u).lo = a ∨ K (search K k a u).lo < k) ∧
      ((search K k a u).hi = u ∨ k < K ((search K k a u).hi + 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a u hn hau hf
    by_cases h : a < u
    · rcases lt_trichotomy k (K ((a + u + 1) / 2)) with hk | hk | hk
      · rw [search_of_lt_left K k h hk] at hf ⊢
        have := ih ((a + u + 1) / 2 - 1 - a) (by omega) a ((a + u + 1) / 2 - 1) rfl (by omega) hf
        obtain ⟨h1, h2, h3⟩ := this
        simp only at h1 h2 h3 ⊢
        refine ⟨h1, h2, Or.inr ?_⟩
        have : (search K k a ((a + u + 1) / 2 - 1)).hi + 1 = (a + u + 1) / 2 ∨
            k < K ((search K k a ((a + u + 1) / 2 - 1)).hi + 1) := by
          rcases h3 with h3 | h3
          · left; omega
          · right; exact h3
        rcases this with he | hl
        · rw [he]; exact hk
        · exact hl
      · rw [search_of_lt_eq K k h hk.symm] at hf
        simp at hf
      · rw [search_of_lt_right K k h hk] at hf ⊢
        have := ih (u - (a + u + 1) / 2) (by omega) ((a + u + 1) / 2) u rfl (by omega) hf
        obtain ⟨h1, h2, h3⟩ := this
        simp only at h1 h2 h3 ⊢
        refine ⟨h1, Or.inr ?_, h3⟩
        rcases h2 with h2 | h2
        · rw [h2]; exact hk
        · exact h2
    · rw [search_of_not_lt K k h]
      have hau' : a = u := by omega
      subst hau'
      simp

/-- The number of comparisons of a search of `n` keys is at most `g n`, where `g 0 = 0` and
`g n = ⌊lg n⌋ + 1` otherwise. -/
def bound (n : ℕ) : ℕ := if n = 0 then 0 else Nat.log 2 n + 1

theorem bound_mono {m n : ℕ} (h : m ≤ n) : bound m ≤ bound n := by
  unfold bound
  by_cases hm : m = 0
  · simp [hm]
  · have hn : n ≠ 0 := by omega
    simp only [hm, hn, if_false]
    have := Nat.log_mono_right (b := 2) h
    omega

theorem bound_half {n : ℕ} (hn : 0 < n) : bound (n / 2) + 1 ≤ bound n := by
  unfold bound
  by_cases h1 : n = 1
  · subst h1; simp
  · have h2 : 2 ≤ n := by omega
    have h3 : n / 2 ≠ 0 := by omega
    have h4 : Nat.log 2 (n / 2) = Nat.log 2 n - 1 := Nat.log_div_base 2 n
    have h5 : 0 < Nat.log 2 n := Nat.log_pos (by norm_num) h2
    simp only [h3, show n ≠ 0 by omega, if_false]
    omega

/-- The count of a binary search of a range of `n` keys is at most `bound n`. -/
theorem count_le_bound (K : ℕ → β) (k : β) : ∀ (n a u : ℕ), u - a = n →
    (search K k a u).count ≤ bound n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a u hn
    by_cases h : a < u
    · have hn0 : 0 < n := by omega
      rcases lt_trichotomy k (K ((a + u + 1) / 2)) with hk | hk | hk
      · rw [search_of_lt_left K k h hk]
        have := ih ((a + u + 1) / 2 - 1 - a) (by omega) a ((a + u + 1) / 2 - 1) (by omega)
        have h2 := bound_mono (show (a + u + 1) / 2 - 1 - a ≤ n / 2 by omega)
        have h3 := bound_half hn0
        simp only; omega
      · rw [search_of_lt_eq K k h hk.symm]
        simp only
        unfold bound
        have : 1 ≤ Nat.log 2 n + 1 := by omega
        rw [if_neg (by omega)]; exact this
      · rw [search_of_lt_right K k h hk]
        have := ih (u - (a + u + 1) / 2) (by omega) ((a + u + 1) / 2) u rfl
        have h2 := bound_mono (show u - (a + u + 1) / 2 ≤ n / 2 by omega)
        have h3 := bound_half hn0
        simp only; omega
    · rw [search_of_not_lt K k h]; simp

/-- A binary search of a table of `N` keys makes at most `⌊lg N⌋ + 1` comparisons. -/
theorem count_le_log (K : ℕ → β) (k : β) (N : ℕ) : (search K k 0 N).count ≤ Nat.log 2 N + 1 := by
  have := count_le_bound K k N 0 N (by omega)
  unfold bound at this
  split_ifs at this <;> omega

end Binary


section FinForm

variable {β : Type*} [LinearOrder β]

/-- The keys `a 0, ..., a (n - 1)` as the function `K` that `search` reads on `(0, n]`. A value outside the
table is never read, and `k` is used as filler. -/
def keyFun {n : ℕ} (a : Fin n → β) (k : β) (i : ℕ) : β :=
  if h : i - 1 < n then a ⟨i - 1, h⟩ else k

/-- Binary search of a strictly increasing `a : Fin n → β`. -/
def finSearch {n : ℕ} (a : Fin n → β) (k : β) : Option (Fin n) :=
  (search (keyFun a k) k 0 n).found.bind fun i => if h : i - 1 < n then some ⟨i - 1, h⟩ else none

/-- On a strictly increasing table, the search finds exactly the place that holds `k`. -/
theorem finSearch_eq_some_iff {n : ℕ} {a : Fin n → β} (ha : StrictMono a) (k : β) (j : Fin n) :
    finSearch a k = some j ↔ a j = k := by
  have hK : Ordered (keyFun a k) 0 n := by
    intro i j hi hij hj
    unfold keyFun
    rw [dif_pos (by omega), dif_pos (by omega)]
    exact ha (by simp only [Fin.mk_lt_mk]; omega)
  have key := search_found_iff (keyFun a k) k n 0 n (by omega) hK
  unfold finSearch
  constructor
  · intro h
    cases hf : (search (keyFun a k) k 0 n).found with
    | none => rw [hf] at h; simp at h
    | some i =>
      rw [hf] at h
      have h1 := (key i).1 hf
      simp only [Option.bind_some] at h
      rw [dif_pos (by omega)] at h
      have : (⟨i - 1, by omega⟩ : Fin n) = j := Option.some.inj h
      have h2 := h1.2.2
      unfold keyFun at h2
      rw [dif_pos (by omega)] at h2
      rw [← this]; exact h2
  · intro h
    have h1 := (key (j + 1)).2 ⟨by omega, by have := j.2; omega, by
      unfold keyFun
      rw [dif_pos (by simp)]
      simpa using h⟩
    rw [h1]
    simp only [Option.bind_some]
    rw [dif_pos (by simp)]
    simp

/-- The number of comparisons of `finSearch` is at most `⌊lg n⌋ + 1`. -/
theorem finSearch_count_le {n : ℕ} (a : Fin n → β) (k : β) :
    (search (keyFun a k) k 0 n).count ≤ Nat.log 2 n + 1 := count_le_log _ _ _

end FinForm

/-! ### Binary trees and path lengths -/

/-- A binary tree: internal nodes (each a comparison) with two subtrees, and the external nodes. -/
inductive BT
  | leaf : BT
  | node (l r : BT) : BT

namespace BT

/-- The depths of the internal nodes, the root being at depth `0`. -/
def intDepths : BT → List ℕ
  | leaf => []
  | node l r => 0 :: ((intDepths l ++ intDepths r).map (· + 1))

/-- The depths of the external nodes. -/
def extDepths : BT → List ℕ
  | leaf => [0]
  | node l r => (extDepths l ++ extDepths r).map (· + 1)

/-- The number of internal nodes. -/
def size (t : BT) : ℕ := (intDepths t).length

/-- The internal path length. -/
def ipl (t : BT) : ℕ := (intDepths t).sum

/-- The external path length. -/
def epl (t : BT) : ℕ := (extDepths t).sum

theorem sum_map_succ (l : List ℕ) : (l.map (· + 1)).sum = l.sum + l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

theorem size_node (l r : BT) : (node l r).size = l.size + r.size + 1 := by
  simp [size, intDepths]

theorem ipl_node (l r : BT) : (node l r).ipl = l.ipl + r.ipl + l.size + r.size := by
  simp [ipl, intDepths, sum_map_succ, size]; ring

/-- A tree with `N` internal nodes has `N + 1` external nodes. -/
theorem length_extDepths (t : BT) : (extDepths t).length = t.size + 1 := by
  induction t with
  | leaf => simp [extDepths, size, intDepths]
  | node l r ihl ihr => simp [extDepths, size_node, ihl, ihr]; ring

/-- The external path length is the internal path length plus twice the number of internal nodes. -/
theorem epl_eq (t : BT) : t.epl = t.ipl + 2 * t.size := by
  induction t with
  | leaf => simp [epl, ipl, size, extDepths, intDepths]
  | node l r ihl ihr =>
    have h1 := length_extDepths l
    have h2 := length_extDepths r
    simp only [epl, extDepths, sum_map_succ, List.sum_append, List.length_append, h1, h2] at *
    rw [ipl_node, size_node]
    omega

end BT

/-- The tree of binary search on `n` keys: the middle key at the root, the smaller half on the left. -/
def bsTree (n : ℕ) : BT :=
  if h : n = 0 then BT.leaf else BT.node (bsTree ((n - 1) / 2)) (bsTree (n / 2))
termination_by n
decreasing_by all_goals omega

theorem size_bsTree : ∀ n, (bsTree n).size = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [bsTree]
    split_ifs with h
    · subst h; simp [BT.size, BT.intDepths]
    · rw [BT.size_node, ih _ (by omega), ih _ (by omega)]; omega

section Path

variable {β : Type*} [LinearOrder β]

/-- The sum, over the keys of a table of `N` ordered keys, of the number of comparisons of the search for
that key is the internal path length of the tree plus `N`. -/
theorem sum_count_eq (K : ℕ → β) : ∀ (n a u : ℕ), u - a = n → Ordered K a u →
    ∑ j ∈ Ioc a u, (search K (K j) a u).count = (bsTree n).ipl + n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a u hn hK
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have : Ioc a u = ∅ := by ext x; simp; omega
      rw [this]; simp [bsTree, BT.ipl, BT.intDepths]
    · have h : a < u := by omega
      set m := (a + u + 1) / 2 with hm
      have hm1 : a < m := by omega
      have hm2 : m ≤ u := by omega
      have hsplit : ∑ j ∈ Ioc a u, (search K (K j) a u).count =
          ∑ j ∈ Ioc a (m - 1), (search K (K j) a u).count + (search K (K m) a u).count +
            ∑ j ∈ Ioc m u, (search K (K j) a u).count := by
        have s1 := Finset.sum_Ioc_consecutive (fun j => (search K (K j) a u).count)
          (show a ≤ m - 1 by omega) (show m - 1 ≤ u by omega)
        have s2 := Finset.sum_Ioc_consecutive (fun j => (search K (K j) a u).count)
          (show m - 1 ≤ m by omega) (show m ≤ u by omega)
        have : Ioc (m - 1) m = {m} := by ext x; simp; omega
        rw [this, Finset.sum_singleton] at s2
        beta_reduce at s1 s2
        omega
      have hL : ∑ j ∈ Ioc a (m - 1), (search K (K j) a u).count =
          ∑ j ∈ Ioc a (m - 1), ((search K (K j) a (m - 1)).count + 1) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Ioc] at hj
        rw [search_of_lt_left K _ h (hK j m hj.1 (by omega) hm2)]
      have hR : ∑ j ∈ Ioc m u, (search K (K j) a u).count =
          ∑ j ∈ Ioc m u, ((search K (K j) m u).count + 1) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Ioc] at hj
        rw [search_of_lt_right K _ h (hK m j hm1 hj.1 hj.2)]
      have hM : (search K (K m) a u).count = 1 := by
        rw [search_of_lt_eq K _ h rfl]
      have iL := ih (m - 1 - a) (by omega) a (m - 1) rfl (hK.mono le_rfl (by omega))
      have iR := ih (u - m) (by omega) m u rfl (hK.mono (by omega) le_rfl)
      rw [hsplit, hL, hR, hM, Finset.sum_add_distrib, Finset.sum_add_distrib, iL, iR]
      simp only [Finset.sum_const, Nat.card_Ioc, smul_eq_mul, mul_one]
      have e1 : (n - 1) / 2 = m - 1 - a := by omega
      have e2 : n / 2 = u - m := by omega
      have hb : bsTree n = BT.node (bsTree ((n - 1) / 2)) (bsTree (n / 2)) := by
        rw [bsTree, dif_neg (by omega)]
      rw [hb, BT.ipl_node, size_bsTree, size_bsTree, e1, e2]
      omega

end Path


/-! ### Levels of a tree: exercise 25 -/

namespace BT

open Polynomial

/-- The generating function `A(z)` of the numbers of internal nodes on each level. -/
noncomputable def A (t : BT) : ℤ[X] := ((intDepths t).map fun d => (X : ℤ[X]) ^ d).sum

/-- The generating function `B(z)` of the numbers of external nodes on each level. -/
noncomputable def B (t : BT) : ℤ[X] := ((extDepths t).map fun d => (X : ℤ[X]) ^ d).sum

theorem sum_map_pow_succ (l : List ℕ) :
    ((l.map (· + 1)).map fun d => (X : ℤ[X]) ^ d).sum = X * (l.map fun d => (X : ℤ[X]) ^ d).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, pow_succ]
    ring

theorem A_node (l r : BT) : (node l r).A = 1 + X * (l.A + r.A) := by
  simp only [A, intDepths, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    sum_map_pow_succ, pow_zero]
  ring

theorem B_node (l r : BT) : (node l r).B = X * (l.B + r.B) := by
  simp only [B, extDepths, List.map_append, List.sum_append, sum_map_pow_succ]
  ring

/-- Exercise 6.2.1-25(a): `B(z) = 1 + (2z - 1) A(z)`. -/
theorem B_eq (t : BT) : t.B = 1 + (2 * X - 1) * t.A := by
  induction t with
  | leaf => simp [A, B, intDepths, extDepths]
  | node l r ihl ihr =>
    rw [B_node, A_node, ihl, ihr]
    ring

/-- The sum of the squares of a list of naturals. -/
def sq (l : List ℕ) : ℕ := (l.map fun d => d ^ 2).sum

theorem sq_map_succ (l : List ℕ) : sq (l.map (· + 1)) = sq l + 2 * l.sum + l.length := by
  induction l with
  | nil => simp [sq]
  | cons a l ih =>
    simp only [sq] at ih
    simp only [sq, List.map_cons, List.sum_cons, List.length_cons]
    rw [ih]
    ring

theorem sq_append (l r : List ℕ) : sq (l ++ r) = sq l + sq r := by
  simp [sq]

theorem sq_cons_zero (l : List ℕ) : sq (0 :: l) = sq l := by
  simp [sq]

/-- The sum of the squares of the depths of the external nodes. -/
theorem sq_ext (t : BT) : sq (extDepths t) = sq (intDepths t) + 4 * t.ipl + 2 * t.size := by
  induction t with
  | leaf => simp [sq, extDepths, intDepths, ipl, size]
  | node l r ihl ihr =>
    have e1 := epl_eq l
    have e2 := epl_eq r
    have l1 := length_extDepths l
    have l2 := length_extDepths r
    have h1 : sq (extDepths (node l r)) =
        sq (extDepths l) + sq (extDepths r) + 2 * (l.epl + r.epl) +
          ((extDepths l).length + (extDepths r).length) := by
      rw [extDepths, sq_map_succ, sq_append, List.sum_append, List.length_append]
      simp only [epl]
    have h2 : sq (intDepths (node l r)) =
        sq (intDepths l) + sq (intDepths r) + 2 * (l.ipl + r.ipl) + (l.size + r.size) := by
      rw [intDepths, sq_cons_zero, sq_map_succ, sq_append, List.sum_append, List.length_append]
      simp only [ipl, size]
    rw [h1, h2, ipl_node, size_node]
    omega

end BT

/-- The mean of a list of depths. -/
def mean (l : List ℕ) : ℚ := (l.sum : ℚ) / l.length

/-- The variance of a list of depths. -/
def var (l : List ℕ) : ℚ := (BT.sq l : ℚ) / l.length - mean l ^ 2

/-- The depths of the successful searches: the level of the node counted from `1`. -/
def succDepths (t : BT) : List ℕ := (BT.intDepths t).map (· + 1)

/-- Exercise 6.2.1-25(b): the variance of the number of comparisons of a successful search of a tree with
`N` internal nodes, in terms of the mean and variance of the unsuccessful search. -/
theorem var_relation (t : BT) (hN : 0 < t.size) :
    var (succDepths t) = ((t.size : ℚ) + 1) / t.size * var (BT.extDepths t) -
      ((t.size : ℚ) + 1) / (t.size : ℚ) ^ 2 * mean (BT.extDepths t) ^ 2 + 2 := by
  have h1 : (BT.extDepths t).sum = t.ipl + 2 * t.size := BT.epl_eq t
  have h2 := BT.sq_ext t
  have h3 := BT.length_extDepths t
  have s1 : (succDepths t).sum = t.ipl + t.size := by
    simp [succDepths, BT.sum_map_succ, BT.ipl, BT.size]
  have s2 : BT.sq (succDepths t) = BT.sq (BT.intDepths t) + 2 * t.ipl + t.size := by
    simp only [succDepths, BT.sq_map_succ, BT.ipl, BT.size]
  have s3 : (succDepths t).length = t.size := by simp [succDepths, BT.size]
  have hN' : (t.size : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold var mean
  rw [s3, h3, s1, s2, h1, h2]
  push_cast
  field_simp
  ring

/-- The means: `C_N + 1 = (N + 1) / N * C'_N`. -/
theorem mean_relation (t : BT) (hN : 0 < t.size) :
    mean (succDepths t) = ((t.size : ℚ) + 1) / t.size * mean (BT.extDepths t) - 1 := by
  have h1 : (BT.extDepths t).sum = t.ipl + 2 * t.size := BT.epl_eq t
  have h3 := BT.length_extDepths t
  have s1 : (succDepths t).sum = t.ipl + t.size := by
    simp [succDepths, BT.sum_map_succ, BT.ipl, BT.size]
  have s3 : (succDepths t).length = t.size := by simp [succDepths, BT.size]
  have hN' : (t.size : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold mean
  rw [s3, h3, s1, h1]
  push_cast
  field_simp
  ring

/-! ### The chain tree of exercise 3 -/

/-- The tree of sequential search on three keys: each right child is the next comparison. -/
def chain3 : BT := BT.node BT.leaf (BT.node BT.leaf (BT.node BT.leaf BT.leaf))

theorem chain3_values :
    (chain3.size = 3 ∧ chain3.ipl = 3 ∧ chain3.epl = 9) := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-! ### The increments of the uniform search: exercise 8 -/

/-- The increment `δ_j = ⌊(N + 2^(j-1)) / 2^j⌋`. The exponent `j - 1` does not truncate, since `j ≥ 1`
in the sums below. -/
def delta (N j : ℕ) : ℕ := (N + 2 ^ (j - 1)) / 2 ^ j

theorem sum_delta_aux (N : ℕ) : ∀ J, (∑ j ∈ Icc 1 J, delta N j) + N / 2 ^ J = N := by
  intro J
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h2 : 0 < 2 ^ J := by positivity
    have e1 : delta N (J + 1) = (N / 2 ^ J + 1) / 2 := by
      unfold delta
      rw [Nat.add_sub_cancel, pow_succ, ← Nat.div_div_eq_div_mul, Nat.add_div_right _ h2]
    have e2 : N / 2 ^ (J + 1) = N / 2 ^ J / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [e1, e2]
    omega

/-- Exercise 6.2.1-8(a): the increments `δ₁, ..., δ_{⌊lg N⌋+2}` add up to `N`. -/
theorem sum_delta (N : ℕ) : ∑ j ∈ Icc 1 (Nat.log 2 N + 2), delta N j = N := by
  have h := sum_delta_aux N (Nat.log 2 N + 2)
  have : N / 2 ^ (Nat.log 2 N + 2) = 0 := by
    apply Nat.div_eq_of_lt
    calc N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
      _ ≤ 2 ^ (Nat.log 2 N + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-! ### Thue trees: exercise 28 -/

/-- The leaf count of the tree `T_n`, the number of occurrences of `x` in `T_n(x)`: the trees are the
expressions with `T₀ = x ∗ x`, `T₁ = x`, `T_{n+2} = T_{n+1} ∗ T_n`. -/
def thue : ℕ → BT
  | 0 => BT.node BT.leaf BT.leaf
  | 1 => BT.leaf
  | n + 2 => BT.node (thue (n + 1)) (thue n)

/-- The number of leaves of a tree. -/
def BT.leaves : BT → ℕ
  | BT.leaf => 1
  | BT.node l r => l.leaves + r.leaves

theorem leaves_thue_pair (n : ℕ) :
    (thue (n + 1)).leaves = Nat.fib (n + 2) + Nat.fib n ∧
      (thue (n + 2)).leaves = Nat.fib (n + 3) + Nat.fib (n + 1) := by
  induction n with
  | zero => simp [thue, BT.leaves, Nat.fib_add_two]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have : (thue (n + 3)).leaves = (thue (n + 2)).leaves + (thue (n + 1)).leaves := by
      simp [thue, BT.leaves]
    rw [this, ih.1, ih.2]
    simp only [Nat.fib_add_two]
    omega

/-- Exercise 6.2.1-28(a): the number of leaves of `T_n` is `F_{n+1} + F_{n-1}` for `n ≥ 1`
(written with `n + 1` in place of `n`, to avoid subtraction), and `2` for `T₀`. -/
theorem leaves_thue (n : ℕ) :
    (thue 0).leaves = 2 ∧ (thue (n + 1)).leaves = Nat.fib (n + 2) + Nat.fib n :=
  ⟨rfl, (leaves_thue_pair n).1⟩

section Magma

variable {M : Type*} (op : M → M → M)

/-- The Thue trees as functions: `T_n(x)` in a set with a binary operation. -/
def thueFn : ℕ → M → M
  | 0, x => op x x
  | 1, x => x
  | n + 2, x => op (thueFn (n + 1) x) (thueFn n x)

theorem thueFn_two (x : M) : thueFn op 2 x = op x (op x x) := rfl

/-- Step 1: `T_m(T₂(x)) = T_{m+1}(x)` when `T₀(T₂(x)) = x`. -/
theorem thueFn_two_comp (h : ∀ x, op (op x (op x x)) (op x (op x x)) = x) :
    ∀ m x, thueFn op m (thueFn op 2 x) = thueFn op (m + 1) x := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x
    match m with
    | 0 => exact h x
    | 1 => rfl
    | m + 2 =>
      show op (thueFn op (m + 1) (thueFn op 2 x)) (thueFn op m (thueFn op 2 x)) =
        op (thueFn op (m + 2) x) (thueFn op (m + 1) x)
      rw [ih (m + 1) (by omega) x, ih m (by omega) x]

/-- Step 2: `T₀(T_{n+1}(x)) = T_n(x)`. -/
theorem thueFn_zero_comp (h : ∀ x, op (op x (op x x)) (op x (op x x)) = x) :
    ∀ n x, thueFn op 0 (thueFn op (n + 1) x) = thueFn op n x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x
    match n with
    | 0 => rfl
    | 1 => exact h x
    | n + 2 =>
      have e : thueFn op (n + 3) x = thueFn op (n + 2) (thueFn op 2 x) :=
        (thueFn_two_comp op h (n + 2) x).symm
      rw [e, ih (n + 1) (by omega), thueFn_two_comp op h (n + 1) x]

/-- Exercise 6.2.1-28(b): if `(x ∗ (x ∗ x)) ∗ (x ∗ (x ∗ x)) = x` for all `x`, then
`T_m(T_n(x)) = T_{m+n-1}(x)`, written with `n + 1` in place of `n` so that the index is `m + n`. -/
theorem thue_comp (h : ∀ x, op (op x (op x x)) (op x (op x x)) = x) :
    ∀ m n x, thueFn op m (thueFn op (n + 1) x) = thueFn op (m + n) x := by
  intro m n x
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simpa using thueFn_zero_comp op h n x
    | 1 => simp [thueFn]; rw [add_comm]
    | m + 2 =>
      show op (thueFn op (m + 1) (thueFn op (n + 1) x)) (thueFn op m (thueFn op (n + 1) x)) =
        thueFn op (m + 2 + n) x
      rw [ih (m + 1) (by omega), ih m (by omega)]
      have : m + 2 + n = (m + n) + 2 := by omega
      rw [this]
      show _ = op (thueFn op (m + n + 1) x) (thueFn op (m + n) x)
      rw [show m + 1 + n = m + n + 1 by omega]

end Magma

/-! ### The model `C(N) = 1 + p C(pN) + q C(qN)`: exercise 20 -/

/-- Exercise 6.2.1-20(a): with `b = p^(-p) q^(-q)` the function `log_b N` satisfies the relations exactly. -/
theorem logb_recurrence (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    let b := Real.exp (-(p * Real.log p + q * Real.log q))
    1 < b ∧ Real.logb b 1 = 0 ∧ ∀ N : ℝ, 0 < N →
      Real.logb b N = 1 + p * Real.logb b (p * N) + q * Real.logb b (q * N) := by
  intro b
  have hp1 : p < 1 := by linarith
  have hq1 : q < 1 := by linarith
  have lp : Real.log p < 0 := Real.log_neg hp hp1
  have lq : Real.log q < 0 := Real.log_neg hq hq1
  have hc : 0 < -(p * Real.log p + q * Real.log q) := by
    nlinarith [mul_neg_of_pos_of_neg hp lp, mul_neg_of_pos_of_neg hq lq]
  have hlb : Real.log b = -(p * Real.log p + q * Real.log q) := Real.log_exp _
  refine ⟨?_, by simp [Real.logb], fun N hN => ?_⟩
  · rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 hc
  · unfold Real.logb
    rw [hlb, Real.log_mul hp.ne' hN.ne', Real.log_mul hq.ne' hN.ne']
    have hne : -(p * Real.log p + q * Real.log q) ≠ 0 := hc.ne'
    have hS : (-(p * Real.log p + q * Real.log q)) * (-(p * Real.log p + q * Real.log q))⁻¹ = 1 :=
      mul_inv_cancel₀ hne
    simp only [div_eq_mul_inv]
    linear_combination (-((-(p * Real.log p + q * Real.log q))⁻¹ * Real.log N)) * hpq + hS

end TAOCP.S6_2_1
