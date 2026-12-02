/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 6.1: Sequential searching

Sequential search runs through a list of records from the front and stops at the first record with the wanted key (`seqSearch`). The number of key comparisons is `seqCost`: the place of the record when the search succeeds, and the length of the list when it fails.

The file proves that `seqSearch` returns the first match (`seqSearch_eq_some_iff`) and `none` exactly for an absent key (`seqSearch_eq_none_iff`), that a successful search for the record at place `i` (counted from `0`) makes `i + 1` comparisons (`seqCost_of_search`), and that on a list without repetitions the mean over equally likely keys is `(N + 1) / 2` (`mean_seqCost`). The expected cost under probabilities `p 0, ..., p (N - 1)` is `expCost p = ∑ (i + 1) p i`, and it is linked to the search on a list (`expCost_eq_sum_seqCost`). The rearrangement theorem says that decreasing probabilities minimize it (`expCost_le_comp_perm`, `exists_antitone_optimal`). Reversing an arrangement sends the cost `C` to `N + 1 - C` (`expCost_comp_rev`), which gives the worst arrangement. The section also has the moments of the uniform case (`variance_uniform`), the mean for the binary distribution (`expCost_binary`), and the exchange argument for ordering tests by the ratio `T / (1 - p)` (`testCost_le_of_perm`).

Left out: the MIX programs and their running times, the self-organizing file with move-to-front, the asymptotic series, and the catenated search of the later exercises.
-/

open Finset

namespace TAOCP.S6_1

section Sequential

variable {α : Type*} [DecidableEq α]

/-- Sequential search for the key `k`: the place, counted from `0`, of the first record equal to `k`. -/
def seqSearch (k : α) : List α → Option ℕ
  | [] => none
  | a :: l => if a = k then some 0 else (seqSearch k l).map (· + 1)

/-- The number of key comparisons of the sequential search: one for each record looked at. -/
def seqCost (k : α) : List α → ℕ
  | [] => 0
  | a :: l => if a = k then 1 else seqCost k l + 1

/-- The search returns the place of the first match: the record there has the key and no earlier one has. -/
theorem seqSearch_eq_some_iff (k : α) (l : List α) (i : ℕ) :
    seqSearch k l = some i ↔ l[i]? = some k ∧ ∀ j < i, l[j]? ≠ some k := by
  induction l generalizing i with
  | nil => simp [seqSearch]
  | cons a l ih =>
    cases i with
    | zero => by_cases h : a = k <;> simp [seqSearch, h]
    | succ i =>
      by_cases h : a = k
      · simp only [seqSearch, h, ite_true]
        constructor
        · intro h'; simp at h'
        · rintro ⟨-, h2⟩
          exact absurd (by simp [h]) (h2 0 (by omega))
      · rw [seqSearch, if_neg h, Option.map_eq_some_iff, List.getElem?_cons_succ]
        constructor
        · rintro ⟨j, hj, hji⟩
          obtain rfl : j = i := by omega
          obtain ⟨h1, h2⟩ := (ih j).1 hj
          refine ⟨h1, fun m hm => ?_⟩
          cases m with
          | zero => simp [h]
          | succ m => simpa using h2 m (by omega)
        · rintro ⟨h1, h2⟩
          refine ⟨i, (ih i).2 ⟨h1, fun m hm => ?_⟩, rfl⟩
          simpa using h2 (m + 1) (by omega)

/-- The search fails exactly when the key is absent. -/
theorem seqSearch_eq_none_iff (k : α) (l : List α) : seqSearch k l = none ↔ k ∉ l := by
  induction l with
  | nil => simp [seqSearch]
  | cons a l ih =>
    by_cases h : a = k
    · simp [seqSearch, h]
    · have : ¬ k = a := fun e => h e.symm
      simp [seqSearch, h, ih, this]

/-- A successful search for the record at place `i` makes `i + 1` comparisons; a failing search makes
`N` comparisons. -/
theorem seqCost_of_search (k : α) (l : List α) :
    (∀ i, seqSearch k l = some i → seqCost k l = i + 1) ∧
      (seqSearch k l = none → seqCost k l = l.length) := by
  induction l with
  | nil => simp [seqSearch, seqCost]
  | cons a l ih =>
    by_cases h : a = k
    · simp [seqSearch, seqCost, h]
    · refine ⟨fun i hi => ?_, fun hn => ?_⟩
      · simp only [seqSearch, h, ite_false, Option.map_eq_some_iff] at hi
        obtain ⟨j, hj, rfl⟩ := hi
        simp [seqCost, h, ih.1 j hj]
      · simp only [seqSearch, h, ite_false, Option.map_eq_none_iff] at hn
        simp [seqCost, h, ih.2 hn]

/-- On a list without repetitions, the search for the record at place `i` makes `i + 1` comparisons. -/
theorem seqCost_get (l : List α) (hl : l.Nodup) (i : Fin l.length) :
    seqCost (l.get i) l = i + 1 := by
  refine (seqCost_of_search _ l).1 i ?_
  rw [seqSearch_eq_some_iff]
  refine ⟨by simp, fun j hj h => ?_⟩
  have hjl : j < l.length := by omega
  have := (hl.getElem_inj_iff (hi := hjl) (hj := i.2)).1 (by
    simpa [List.getElem?_eq_getElem hjl] using h)
  omega

/-- The mean number of comparisons of a successful search of a list of `N` distinct keys, all equally
likely, is `(N + 1) / 2`. -/
theorem mean_seqCost (l : List α) (hl : l.Nodup) (hN : 0 < l.length) :
    (∑ i : Fin l.length, (seqCost (l.get i) l : ℚ)) / l.length = (l.length + 1) / 2 := by
  have : ∀ i : Fin l.length, (seqCost (l.get i) l : ℚ) = (i : ℕ) + 1 := fun i => by
    rw [seqCost_get l hl i]; push_cast; rfl
  simp only [this]
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℚ) + 1) l.length]
  have hN' : (l.length : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [div_eq_iff hN']
  have key : ∀ n : ℕ, ∑ i ∈ range n, ((i : ℚ) + 1) = n * (n + 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [key]; ring

end Sequential

/-! ### Expected cost and the rearrangement -/

/-- The expected number of comparisons when the record at place `i` (counted from `0`) is wanted with
probability `p i`. -/
def expCost {N : ℕ} (p : Fin N → ℚ) : ℚ := ∑ i : Fin N, (((i : ℕ) : ℚ) + 1) * p i

/-- The expected cost of a successful search of a list of distinct keys under the probabilities `q`
equals `expCost` of the probabilities in the order of the list. -/
theorem expCost_eq_sum_seqCost {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup) (q : α → ℚ) :
    ∑ i : Fin l.length, q (l.get i) * (seqCost (l.get i) l : ℚ) =
      expCost (fun i : Fin l.length => q (l.get i)) := by
  unfold expCost
  refine sum_congr rfl fun i _ => ?_
  rw [seqCost_get l hl i]; push_cast; ring

/-- With equal probabilities `1 / N` the expected cost is `(N + 1) / 2`. -/
theorem expCost_uniform (N : ℕ) (hN : 0 < N) :
    expCost (fun _ : Fin N => (1 : ℚ) / N) = (N + 1) / 2 := by
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold expCost
  rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun i => (i : ℚ) + 1) N]
  have key : ∀ n : ℕ, ∑ i ∈ range n, ((i : ℚ) + 1) = n * (n + 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [key]; field_simp

/-- Rearrangement: when the probabilities decrease, no other arrangement has a smaller expected cost. -/
theorem expCost_le_comp_perm {N : ℕ} {p : Fin N → ℚ} (hp : Antitone p) (σ : Equiv.Perm (Fin N)) :
    expCost p ≤ expCost (p ∘ σ) := by
  have hav : Antivary (fun i : Fin N => ((i : ℕ) + 1 : ℚ)) p := by
    intro i j hij
    have : j < i := by
      by_contra h
      exact absurd (hp (not_lt.1 h)) (not_le.2 hij)
    have : (j : ℕ) < i := this
    show ((j : ℕ) : ℚ) + 1 ≤ ((i : ℕ) : ℚ) + 1
    have h3 : ((j : ℕ) : ℚ) ≤ (i : ℕ) := by exact_mod_cast this.le
    linarith
  have := hav.sum_smul_le_sum_smul_comp_perm (σ := σ)
  simpa [expCost] using this

/-- Whatever the probabilities are, sorting them into decreasing order gives an arrangement of least
expected cost among all arrangements. -/
theorem exists_antitone_optimal {N : ℕ} (p : Fin N → ℚ) :
    ∃ τ : Equiv.Perm (Fin N), Antitone (p ∘ τ) ∧ ∀ σ : Equiv.Perm (Fin N),
      expCost (p ∘ τ) ≤ expCost (p ∘ σ) := by
  refine ⟨Tuple.sort (fun i => -p i), ?_, fun σ => ?_⟩
  · intro i j hij
    have := Tuple.monotone_sort (fun i => -p i) hij
    simpa using this
  · have hanti : Antitone (p ∘ Tuple.sort (fun i => -p i)) := by
      intro i j hij
      have := Tuple.monotone_sort (fun i => -p i) hij
      simpa using this
    have := expCost_le_comp_perm hanti (σ.trans (Tuple.sort (fun i => -p i)).symm)
    convert this using 2
    ext i
    simp

/-- Reversing the arrangement turns the expected cost `C` into `N + 1 - C`, when the probabilities
add up to `1`. -/
theorem expCost_comp_rev {N : ℕ} (p : Fin N → ℚ) (hp : ∑ i, p i = 1) :
    expCost p + expCost (p ∘ Fin.rev) = N + 1 := by
  unfold expCost
  have h2 : ∑ i : Fin N, ((i : ℕ) + 1 : ℚ) * p (Fin.rev i) =
      ∑ i : Fin N, ((N - i : ℕ) : ℚ) * p i := by
    rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin N => ((N - (i : ℕ) : ℕ) : ℚ) * p i)]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have hi := i.2
    have e : ((N - (N - ((i : ℕ) + 1)) : ℕ) : ℚ) = ((i : ℕ) : ℚ) + 1 := by
      have : N - (N - ((i : ℕ) + 1)) = (i : ℕ) + 1 := by omega
      rw [this]; push_cast; ring
    rw [e]
  simp only [Function.comp]
  rw [h2, ← sum_add_distrib]
  have : ∀ i : Fin N, ((i : ℕ) + 1 : ℚ) * p i + ((N - i : ℕ) : ℚ) * p i = (N + 1) * p i := by
    intro i
    have : ((N - i : ℕ) : ℚ) = N - i := by
      rw [Nat.cast_sub i.2.le]
    rw [this]; ring
  simp only [this]
  rw [← mul_sum, hp]; ring

/-- The reversed arrangement of decreasing probabilities is the worst one: every arrangement costs at
most `N + 1 - C`, where `C` is the least cost. -/
theorem expCost_le_rev {N : ℕ} {p : Fin N → ℚ} (hp : Antitone p) (hs : ∑ i, p i = 1)
    (σ : Equiv.Perm (Fin N)) : expCost (p ∘ σ) ≤ expCost (p ∘ Fin.rev) := by
  have h1 := expCost_comp_rev (p ∘ σ) (by simpa [Function.comp_def] using (Equiv.sum_comp σ p).trans hs)
  have h2 := expCost_comp_rev p hs
  have h3 := expCost_le_comp_perm hp (Fin.revPerm.trans σ)
  have h4 : (p ∘ ⇑(Fin.revPerm.trans σ)) = (p ∘ σ) ∘ Fin.rev := by
    ext i; simp [Fin.revPerm_apply]
  rw [h4] at h3
  linarith

/-! ### Moments in the uniform case -/

/-- The variance of the number of comparisons of a successful search of `N` records, all equally
likely, is `(N² - 1) / 12`. -/
theorem variance_uniform {K : Type*} [Field K] [CharZero K] (N : ℕ) (hN : 0 < N) :
    (∑ i ∈ range N, ((i : K) + 1) ^ 2) / N - ((∑ i ∈ range N, ((i : K) + 1)) / N) ^ 2 =
      ((N : K) ^ 2 - 1) / 12 := by
  have hN' : (N : K) ≠ 0 := by exact_mod_cast hN.ne'
  have k1 : ∀ n : ℕ, ∑ i ∈ range n, ((i : K) + 1) = (n : K) * ((n : K) + 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have k2 : ∀ n : ℕ, ∑ i ∈ range n, ((i : K) + 1) ^ 2 =
      (n : K) * ((n : K) + 1) * (2 * (n : K) + 1) / 6 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [k1, k2]; field_simp; ring

/-- Some arrangement pairs the numbers `x i` with the numbers `y (a i)` in the same order. -/
theorem exists_monovary_perm {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (x : Fin n → α) (y : Fin n → β) : ∃ a : Equiv.Perm (Fin n), Monovary x (y ∘ a) := by
  refine ⟨(Tuple.sort x).symm.trans (Tuple.sort y), fun i j hij => ?_⟩
  simp only [Function.comp, Equiv.trans_apply] at hij ⊢
  have hk : (Tuple.sort x).symm i ≤ (Tuple.sort x).symm j := by
    by_contra h
    have := Tuple.monotone_sort y (le_of_lt (not_le.1 h))
    exact absurd hij (not_lt.2 this)
  have := Tuple.monotone_sort x hk
  simpa using this

/-- Some arrangement pairs the numbers `x i` with the numbers `y (a i)` in opposite order. -/
theorem exists_antivary_perm {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (x : Fin n → α) (y : Fin n → β) : ∃ a : Equiv.Perm (Fin n), Antivary x (y ∘ a) := by
  obtain ⟨a, ha⟩ := exists_monovary_perm x (fun i => OrderDual.toDual (y i))
  exact ⟨a, by simpa [Function.comp_def] using (monovary_toDual_right.1 ha)⟩

/-- A monovarying pairing gives the largest sum of products. -/
theorem sum_mul_comp_perm_le {n : ℕ} (x y : Fin n → ℝ) (a : Equiv.Perm (Fin n))
    (h : Monovary x (y ∘ a)) (σ : Equiv.Perm (Fin n)) :
    ∑ i, x i * y (σ i) ≤ ∑ i, x i * y (a i) := by
  have := h.sum_smul_comp_perm_le_sum_smul (σ := σ.trans a.symm)
  simpa [Function.comp_def] using this

/-- An antivarying pairing gives the smallest sum of products. -/
theorem sum_mul_le_comp_perm {n : ℕ} (x y : Fin n → ℝ) (a : Equiv.Perm (Fin n))
    (h : Antivary x (y ∘ a)) (σ : Equiv.Perm (Fin n)) :
    ∑ i, x i * y (a i) ≤ ∑ i, x i * y (σ i) := by
  have := h.sum_smul_le_sum_smul_comp_perm (σ := σ.trans a.symm)
  simpa [Function.comp_def] using this

/-! ### The binary distribution -/

/-- The mean number of comparisons for the probabilities `1/2, 1/4, ..., 2^(-n), 2^(-n)` of `n + 1`
records is `2 - 2^(-n)`. -/
theorem expCost_binary (n : ℕ) :
    expCost (fun i : Fin (n + 1) => if (i : ℕ) < n then (1 / 2 : ℚ) ^ ((i : ℕ) + 1) else (1 / 2) ^ n) =
      2 - (1 / 2) ^ n := by
  unfold expCost
  rw [Fin.sum_univ_eq_sum_range
    (fun i => ((i : ℚ) + 1) * (if i < n then (1 / 2 : ℚ) ^ (i + 1) else (1 / 2) ^ n)) (n + 1)]
  rw [sum_range_succ]
  have h1 : ∑ i ∈ range n, ((i : ℚ) + 1) * (if i < n then (1 / 2 : ℚ) ^ (i + 1) else (1 / 2) ^ n) =
      2 - ((n : ℚ) + 2) * (1 / 2) ^ n := by
    have : ∀ m ≤ n, ∑ i ∈ range m,
        ((i : ℚ) + 1) * (if i < n then (1 / 2 : ℚ) ^ (i + 1) else (1 / 2) ^ n) =
        2 - ((m : ℚ) + 2) * (1 / 2) ^ m := by
      intro m
      induction m with
      | zero => intro _; norm_num
      | succ m ih =>
        intro hm
        rw [sum_range_succ, ih (by omega)]
        simp only [show m < n from by omega, ↓reduceIte]
        push_cast
        rw [pow_succ]; ring
    exact this n le_rfl
  rw [h1]
  simp
  ring

/-! ### Ordering the tests -/

/-- The expected cost of testing conditions in the order of the list, stopping at the first failure.
Each condition is a pair `(T, p)`: the cost of testing it and the probability that it holds. -/
def testCost : List (ℚ × ℚ) → ℚ
  | [] => 0
  | x :: t => x.1 + x.2 * testCost t

/-- The ratio `T / (1 - p)` that orders the tests. -/
noncomputable def ratio (x : ℚ × ℚ) : ℚ := x.1 / (1 - x.2)

/-- Exchange of two neighbours: the test with the smaller ratio goes first. -/
theorem testCost_swap {a x : ℚ × ℚ} (ha : a.2 < 1) (hx : x.2 < 1) (hr : ratio a ≤ ratio x)
    (w : List (ℚ × ℚ)) : testCost (a :: x :: w) ≤ testCost (x :: a :: w) := by
  unfold ratio at hr
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at hr
  simp only [testCost]
  nlinarith [hr]

/-- Moving a test with the least ratio to the front does not raise the cost. -/
theorem testCost_front {a : ℚ × ℚ} (ha : a.2 < 1) (u v : List (ℚ × ℚ))
    (hu : ∀ x ∈ u, 0 ≤ x.2 ∧ x.2 < 1 ∧ ratio a ≤ ratio x) :
    testCost (a :: (u ++ v)) ≤ testCost (u ++ a :: v) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    obtain ⟨h0, h1, h2⟩ := hu x (by simp)
    have ih' := ih fun y hy => hu y (by simp [hy])
    have s := testCost_swap ha h1 h2 (u ++ v)
    have : testCost (x :: a :: (u ++ v)) ≤ testCost (x :: (u ++ a :: v)) := by
      have := mul_le_mul_of_nonneg_left ih' h0
      show x.1 + x.2 * testCost (a :: (u ++ v)) ≤ x.1 + x.2 * testCost (u ++ a :: v)
      linarith
    simp only [List.cons_append] at *
    exact s.trans this

/-- A list of tests sorted by the ratio `T / (1 - p)` costs no more than any rearrangement of it. -/
theorem testCost_le_of_perm : ∀ (l : List (ℚ × ℚ)),
    (∀ x ∈ l, 0 ≤ x.2 ∧ x.2 < 1) → l.Pairwise (fun x y => ratio x ≤ ratio y) →
      ∀ l' : List (ℚ × ℚ), l'.Perm l → testCost l ≤ testCost l'
  | [], _, _, l', h => by
    have := h.eq_nil; simp [this]
  | a :: t, hv, hs, l', h => by
    rw [List.pairwise_cons] at hs
    have hmem : a ∈ l' := h.mem_iff.2 (by simp)
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hmem
    have hperm : (u ++ v).Perm t := by
      have := (List.perm_middle.symm.trans h)
      exact (List.perm_cons a).1 this
    have ht : ∀ x ∈ t, 0 ≤ x.2 ∧ x.2 < 1 := fun x hx => hv x (by simp [hx])
    have ih := testCost_le_of_perm t ht hs.2 (u ++ v) hperm
    have hu : ∀ x ∈ u, 0 ≤ x.2 ∧ x.2 < 1 ∧ ratio a ≤ ratio x := fun x hx => by
      have hxt : x ∈ t := hperm.mem_iff.1 (by simp [hx])
      exact ⟨(ht x hxt).1, (ht x hxt).2, hs.1 x hxt⟩
    have ha := (hv a (by simp)).1
    have hlt := testCost_front (hv a (by simp)).2 u v hu
    calc testCost (a :: t) = a.1 + a.2 * testCost t := rfl
      _ ≤ a.1 + a.2 * testCost (u ++ v) := by nlinarith [mul_le_mul_of_nonneg_left ih ha]
      _ = testCost (a :: (u ++ v)) := rfl
      _ ≤ _ := hlt

/-- Some rearrangement of the tests is sorted by the ratio. -/
theorem exists_ratio_sorted (l : List (ℚ × ℚ)) :
    ∃ l' : List (ℚ × ℚ), l'.Perm l ∧ l'.Pairwise (fun x y => ratio x ≤ ratio y) := by
  have : Std.Total (fun x y : ℚ × ℚ => ratio x ≤ ratio y) := ⟨fun a b => le_total _ _⟩
  have : IsTrans (ℚ × ℚ) (fun x y => ratio x ≤ ratio y) := ⟨fun a b c => le_trans⟩
  exact ⟨l.insertionSort _, List.perm_insertionSort _ l, List.pairwise_insertionSort _ l⟩

end TAOCP.S6_1
