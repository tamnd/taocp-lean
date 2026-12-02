/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 5.2.3: Sorting by selection

Two methods are modelled.

Straight selection (Algorithm S) is run on a list. The records are the elements of a type `α`, compared through a key `f : α → β` into a linear order `β`. Each pass scans the unsorted part from the right and finds the largest key, the rightmost one among equal keys (`maxScan`), and exchanges that record with the last record of the part (`sel`). The count of comparisons is carried along by the scan, and `ssort` returns the sorted list together with the total count. The file proves that `ssort` returns an increasing permutation of the input (`ssort_sorted`, `ssort_perm`) and that it makes exactly `n (n - 1) / 2` comparisons, written `n.choose 2` (`ssort_cmp`). The exchange makes the method unstable (`ssort_not_stable`).

Heapsort (Algorithm H) is run on an array, which is a function `ℕ → β` read at the places `1` to `n`. The heap property of the book is `IsHeap`, and `HeapFrom a l r` is the book's condition on the places below `l`, used by the heap creation. The siftdown loop (`siftdown`, steps H3 to H8 of the book) is proved to extend a heap condition from `l + 1` to `l` while it rearranges the places `1` to `r` (`siftdown_spec`). Heap creation (`heapify`) gives a heap (`heapify_heap`), and `heapsort` returns an increasing rearrangement of the array (`heapsort_sorted`, `heapsort_perm`). The number of comparisons of one siftdown is at most `2 (⌊lg r⌋ + 1 - ⌊lg l⌋)` (`siftdown_cmp_le`), and the whole of heapsort needs at most `3 n (⌊lg n⌋ + 1)` comparisons (`heapsort_cmp_le`). Insertion into a heap (`heapInsert`) keeps the heap property (`heapInsert_heap`).

A rearrangement of the places `1` to `r` is expressed by `IsPermOn r`: the new array is the old array composed with a permutation of `ℕ` that fixes every place outside `1` to `r`.

Left out: the MIX programs and their running times, the average case analysis of heap creation and of the selection phase, tree selection, and leftist trees.
-/

open Function

namespace TAOCP.S5_2_3

/-! ### Straight selection on a list -/

section Selection

variable {α β : Type*} [LinearOrder β] (f : α → β)

/-- The scan of step S2 on a nonempty list: the place of the largest key (the rightmost one among
equal keys) and the number of comparisons. The scan runs from the right, and a record replaces the
current best only when its key is strictly larger. -/
def maxScan : List α → ℕ × ℕ
  | [] => (0, 0)
  | x :: xs =>
    if xs.isEmpty then (0, 0)
    else if f (xs.getD (maxScan xs).1 x) < f x then (0, (maxScan xs).2 + 1)
    else ((maxScan xs).1 + 1, (maxScan xs).2 + 1)

/-- The exchange of step S3. The list `x₀ ... x_{m-1}` is followed by the record `z`. The record at
place `i` (or `z` if `i = m`) is taken out, and `z` takes its place. The result is the new list of
length `m` and the record taken out. -/
def sel (z : α) : ℕ → List α → List α × α
  | _, [] => ([], z)
  | 0, x :: xs => (z :: xs, x)
  | i + 1, x :: xs => ((x :: (sel z i xs).1), (sel z i xs).2)

/-- The passes of Algorithm S. The first argument bounds the number of passes, the second is the
unsorted part, the third the sorted tail, the fourth the number of comparisons so far. -/
def ssortAux : ℕ → List α → List α → ℕ → List α × ℕ
  | 0, u, s, c => (u ++ s, c)
  | k + 1, u, s, c =>
    match u.getLast? with
    | none => (s, c)
    | some z =>
      ssortAux k (sel z (maxScan f u).1 u.dropLast).1 ((sel z (maxScan f u).1 u.dropLast).2 :: s)
        (c + (maxScan f u).2)

/-- Straight selection sort: the sorted list and the number of comparisons. -/
def ssort (l : List α) : List α × ℕ := ssortAux f l.length l [] 0

theorem getD_irrel {l : List α} {k : ℕ} (h : k < l.length) (d d' : α) :
    l.getD k d = l.getD k d' := by
  rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]

theorem maxScan_snd : ∀ l : List α, l ≠ [] → (maxScan f l).2 + 1 = l.length
  | [], h => absurd rfl h
  | x :: xs, _ => by
    by_cases hxs : xs = []
    · subst hxs; simp [maxScan]
    · have ih := maxScan_snd xs hxs
      simp only [maxScan, List.isEmpty_iff, hxs, ite_false]
      split_ifs <;> simp <;> omega

theorem maxScan_lt : ∀ l : List α, l ≠ [] → (maxScan f l).1 < l.length
  | [], h => absurd rfl h
  | x :: xs, _ => by
    by_cases hxs : xs = []
    · subst hxs; simp [maxScan]
    · have ih := maxScan_lt xs hxs
      simp only [maxScan, List.isEmpty_iff, hxs, ite_false]
      split_ifs <;> simp <;> omega

/-- The place found by the scan holds a record of largest key. -/
theorem maxScan_max : ∀ (l : List α), l ≠ [] → ∀ (d : α), ∀ y ∈ l,
    f y ≤ f (l.getD (maxScan f l).1 d)
  | [], h, _ => absurd rfl h
  | x :: xs, _, d => by
    by_cases hxs : xs = []
    · subst hxs; intro y hy; simp [maxScan] at hy ⊢; simp [hy]
    · have ih := maxScan_max xs hxs x
      have hlt := maxScan_lt f xs hxs
      by_cases h : f (xs.getD (maxScan f xs).1 x) < f x
      · simp only [maxScan, List.isEmpty_iff, hxs, ite_false, h, ite_true, List.getD_cons_zero]
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact le_rfl
        · exact (ih y hy).trans h.le
      · simp only [maxScan, List.isEmpty_iff, hxs, ite_false, h, List.getD_cons_succ]
        intro y hy
        rw [getD_irrel hlt d x]
        rcases List.mem_cons.1 hy with rfl | hy
        · exact not_lt.1 h
        · exact ih y hy

theorem sel_perm (z : α) : ∀ (xs : List α) (i : ℕ),
    ((sel z i xs).2 :: (sel z i xs).1).Perm (xs ++ [z])
  | [], i => by simp [sel]
  | x :: xs, 0 => by
    simp only [sel, List.cons_append]
    exact ((List.perm_append_singleton z xs).cons x).symm
  | x :: xs, i + 1 => by
    simp only [sel, List.cons_append]
    exact (List.Perm.swap x _ _).trans ((sel_perm z xs i).cons x)

theorem sel_length (z : α) : ∀ (xs : List α) (i : ℕ), (sel z i xs).1.length = xs.length
  | [], i => by simp [sel]
  | x :: xs, 0 => by simp [sel]
  | x :: xs, i + 1 => by simp [sel, sel_length z xs i]

theorem sel_snd (z : α) : ∀ (xs : List α) (i : ℕ), i < xs.length + 1 →
    (sel z i xs).2 = (xs ++ [z]).getD i z
  | [], i, h => by
    have : i = 0 := by simpa using h
    subst this; simp [sel]
  | x :: xs, 0, _ => by simp [sel]
  | x :: xs, i + 1, h => by
    simp only [sel, List.cons_append, List.getD_cons_succ]
    exact sel_snd z xs i (by simpa using h)

/-- The invariant of the passes. -/
theorem ssortAux_spec : ∀ (k : ℕ) (u s : List α) (c : ℕ), u.length = k →
    s.Pairwise (fun a b => f a ≤ f b) → (∀ x ∈ u, ∀ y ∈ s, f x ≤ f y) →
    (ssortAux f k u s c).1.Pairwise (fun a b => f a ≤ f b) ∧
    (ssortAux f k u s c).1.Perm (u ++ s) ∧
    (ssortAux f k u s c).2 = c + k.choose 2
  | 0, u, s, c, hk, hs, _ => by
    have : u = [] := List.length_eq_zero_iff.1 hk
    subst this
    simp [ssortAux, hs]
  | k + 1, u, s, c, hk, hs, hus => by
    obtain ⟨ys, z, rfl⟩ : ∃ ys z, u = ys ++ [z] := by
      cases u using List.reverseRecOn with
      | nil => simp at hk
      | append_singleton ys z _ => exact ⟨ys, z, rfl⟩
    have hne : ys ++ [z] ≠ [] := by simp
    have hlen : ys.length = k := by simpa using hk
    have hi := maxScan_lt f _ hne
    have hc := maxScan_snd f _ hne
    simp only [List.length_append, List.length_singleton] at hi hc
    have hperm := sel_perm z ys (maxScan f (ys ++ [z])).1
    have hsnd := sel_snd z ys (maxScan f (ys ++ [z])).1 (by omega)
    have hmax := maxScan_max f (ys ++ [z]) hne z
    have hlen' := sel_length z ys (maxScan f (ys ++ [z])).1
    have hrec : ssortAux f (k + 1) (ys ++ [z]) s c =
        ssortAux f k (sel z (maxScan f (ys ++ [z])).1 ys).1
          ((sel z (maxScan f (ys ++ [z])).1 ys).2 :: s) (c + (maxScan f (ys ++ [z])).2) := by
      simp [ssortAux]
    rw [hrec]
    generalize sel z (maxScan f (ys ++ [z])).1 ys = p at hperm hsnd hlen' ⊢
    have hmax' : ∀ y ∈ ys ++ [z], f y ≤ f p.2 := by
      intro y hy
      rw [hsnd]
      exact hmax y hy
    have hmem : p.2 ∈ ys ++ [z] := hperm.subset (by simp)
    have h1 : (p.2 :: s).Pairwise (fun a b => f a ≤ f b) := by
      rw [List.pairwise_cons]
      exact ⟨fun y hy => hus p.2 hmem y hy, hs⟩
    have h2 : ∀ x ∈ p.1, ∀ y ∈ p.2 :: s, f x ≤ f y := by
      intro x hx y hy
      have hx' : x ∈ ys ++ [z] := hperm.subset (List.mem_cons_of_mem _ hx)
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hmax' x hx'
      · exact hus x hx' y hy
    obtain ⟨r1, r2, r3⟩ := ssortAux_spec k p.1 (p.2 :: s) _ (by omega) h1 h2
    refine ⟨r1, ?_, ?_⟩
    · refine r2.trans ?_
      have : (p.1 ++ p.2 :: s).Perm (p.2 :: p.1 ++ s) := by
        simpa using (List.perm_middle (l₁ := p.1) (a := p.2) (l₂ := s))
      exact this.trans (hperm.append_right s)
    · rw [r3]
      have : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ', Nat.choose_one_right]
        ring
      omega

/-- Straight selection returns an increasing list. -/
theorem ssort_sorted (l : List α) : (ssort f l).1.Pairwise (fun a b => f a ≤ f b) :=
  (ssortAux_spec f l.length l [] 0 rfl (by simp) (by simp)).1

/-- Straight selection returns a rearrangement of the input. -/
theorem ssort_perm (l : List α) : (ssort f l).1.Perm l := by
  have h := (ssortAux_spec f l.length l [] 0 rfl (by simp) (by simp)).2.1
  simpa [ssort] using h

/-- Straight selection makes exactly `n (n - 1) / 2 = n.choose 2` comparisons, whatever the keys. -/
theorem ssort_cmp (l : List α) : (ssort f l).2 = l.length.choose 2 := by
  have h := (ssortAux_spec f l.length l [] 0 rfl (by simp) (by simp)).2.2
  simpa [ssort] using h

/-- The number of comparisons in the form of the book, `2 C = n (n - 1)`. The subtraction in `n - 1`
cannot truncate in a way that matters: for `n = 0` both sides are `0`. -/
theorem two_mul_ssort_cmp (l : List α) : 2 * (ssort f l).2 = l.length * (l.length - 1) := by
  rw [ssort_cmp, Nat.choose_two_right]
  have := Nat.div_mul_cancel (Nat.even_mul_pred_self l.length).two_dvd
  rw [Nat.mul_comm] at this
  omega

end Selection

/-- Straight selection is not stable: with keys `3, 1, 1` the two records with key `1` change
places. -/
theorem ssort_not_stable :
    ¬ ∀ (l : List (ℕ × ℕ)) (k : ℕ),
      (ssort Prod.fst l).1.filter (fun y => decide (y.1 = k)) =
        l.filter (fun y => decide (y.1 = k)) := by
  intro h
  have := h [(3, 0), (1, 1), (1, 2)] 1
  revert this
  decide

/-! ### Rearranging the places `1` to `r` -/

section Perm

variable {γ : Type*}

/-- `IsPermOn r a b` says that the array `b` is the array `a` with the places `1` to `r`
rearranged: `b = a ∘ σ` for a permutation `σ` of `ℕ` that fixes every place outside `1` to `r`. -/
def IsPermOn (r : ℕ) (a b : ℕ → γ) : Prop :=
  ∃ σ : Equiv.Perm ℕ, (∀ x, (x < 1 ∨ r < x) → σ x = x) ∧ ∀ x, b x = a (σ x)

theorem IsPermOn.refl (r : ℕ) (a : ℕ → γ) : IsPermOn r a a := ⟨1, fun _ _ => rfl, fun _ => rfl⟩

theorem IsPermOn.trans {r : ℕ} {a b c : ℕ → γ} (h1 : IsPermOn r a b) (h2 : IsPermOn r b c) :
    IsPermOn r a c := by
  obtain ⟨σ, hσ, hb⟩ := h1
  obtain ⟨τ, hτ, hc⟩ := h2
  refine ⟨σ * τ, fun x hx => ?_, fun x => ?_⟩
  · simp [Equiv.Perm.mul_apply, hτ x hx, hσ x hx]
  · rw [hc, hb]; rfl

theorem IsPermOn.mono {r r' : ℕ} {a b : ℕ → γ} (h : IsPermOn r a b) (hr : r ≤ r') :
    IsPermOn r' a b := by
  obtain ⟨σ, hσ, hb⟩ := h
  exact ⟨σ, fun x hx => hσ x (by omega), hb⟩

/-- Exchanging two places among `1` to `r` is a rearrangement of those places. -/
theorem IsPermOn.swap {r i j : ℕ} (a : ℕ → γ) (hi1 : 1 ≤ i) (hi2 : i ≤ r) (hj1 : 1 ≤ j)
    (hj2 : j ≤ r) : IsPermOn r a (fun x => a (Equiv.swap i j x)) :=
  ⟨Equiv.swap i j, fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), fun _ => rfl⟩

theorem IsPermOn.out {r : ℕ} {a b : ℕ → γ} (h : IsPermOn r a b) {x : ℕ} (hx : x < 1 ∨ r < x) :
    b x = a x := by
  obtain ⟨σ, hσ, hb⟩ := h
  rw [hb, hσ x hx]

/-- Each entry of a place in `1` to `r` of the new array is an entry of a place in `1` to `r` of
the old one. -/
theorem IsPermOn.exists {r : ℕ} {a b : ℕ → γ} (h : IsPermOn r a b) {x : ℕ} (hx1 : 1 ≤ x)
    (hx2 : x ≤ r) : ∃ y, 1 ≤ y ∧ y ≤ r ∧ b x = a y := by
  obtain ⟨σ, hσ, hb⟩ := h
  refine ⟨σ x, ?_, ?_, hb x⟩
  · by_contra hcon
    have h1 := hσ (σ x) (Or.inl (by omega))
    have := σ.injective h1
    omega
  · by_contra hcon
    have h1 := hσ (σ x) (Or.inr (by omega))
    have := σ.injective h1
    omega

end Perm

/-! ### Heaps and siftdown -/

section Heap

variable {β : Type*} [LinearOrder β]

/-- The heap property: `K_{⌊j/2⌋} ≥ K_j` for `1 ≤ ⌊j/2⌋ < j ≤ n`, with the array read at the places
`1` to `n`. -/
def IsHeap (a : ℕ → β) (n : ℕ) : Prop := ∀ j, 2 ≤ j → j ≤ n → a j ≤ a (j / 2)

/-- The condition of the book on the places below `l`: `K_{⌊j/2⌋} ≥ K_j` for `l ≤ ⌊j/2⌋` and
`j ≤ r`. For `l = 1` it is the heap property. -/
def HeapFrom (a : ℕ → β) (l r : ℕ) : Prop := ∀ j, l ≤ j / 2 → j ≤ r → a j ≤ a (j / 2)

theorem isHeap_iff (a : ℕ → β) (n : ℕ) : IsHeap a n ↔ HeapFrom a 1 n := by
  constructor
  · intro h j hj hjn; exact h j (by omega) hjn
  · intro h j hj hjn; exact h j (by omega) hjn

/-- The larger child of the place `i` in a heap of `r` places (the left child when there is no
right child or the two keys compare so, step H5). -/
def child (a : ℕ → β) (i r : ℕ) : ℕ :=
  if 2 * i < r ∧ a (2 * i) < a (2 * i + 1) then 2 * i + 1 else 2 * i

/-- The number of comparisons of one round of the loop: two when the place has two children, and
one when it has a single child. -/
def cost (i r : ℕ) : ℕ := if 2 * i < r then 2 else 1

/-- The loop of steps H4 to H8 with the key `K` to be stored, started at the place `i`, with
fuel `k`. The place `i` is a hole. The result is the new array and the number of comparisons. -/
def siftF (K : β) (r : ℕ) : ℕ → (ℕ → β) → ℕ → (ℕ → β) × ℕ
  | 0, a, i => (update a i K, 0)
  | k + 1, a, i =>
    if 0 < i ∧ 2 * i ≤ r then
      if a (child a i r) ≤ K then (update a i K, cost i r)
      else ((siftF K r k (update a i (a (child a i r))) (child a i r)).1,
            (siftF K r k (update a i (a (child a i r))) (child a i r)).2 + cost i r)
    else (update a i K, 0)

/-- Siftdown of the key at the place `l` in the places `l` to `r` (steps H3 to H8). The fuel `r` is
more than enough, since the place at least doubles in each round. -/
def siftdown (a : ℕ → β) (l r : ℕ) : (ℕ → β) × ℕ := siftF (a l) r r a l

theorem le_child (a : ℕ → β) (i r : ℕ) : 2 * i ≤ child a i r := by
  unfold child; split_ifs <;> omega

theorem child_le_succ (a : ℕ → β) (i r : ℕ) : child a i r ≤ 2 * i + 1 := by
  unfold child; split_ifs <;> omega

theorem child_le (a : ℕ → β) {i r : ℕ} (h : 2 * i ≤ r) : child a i r ≤ r := by
  unfold child; split_ifs with h1 <;> omega

theorem child_div (a : ℕ → β) (i r : ℕ) : child a i r / 2 = i := by
  have := le_child a i r
  have := child_le_succ a i r
  omega

/-- The child chosen is at least as large as the other child. -/
theorem le_child_of (a : ℕ → β) {i r j : ℕ} (hi : 0 < i) (hj : j / 2 = i) (hjr : j ≤ r) :
    a j ≤ a (child a i r) := by
  have h2 : j = 2 * i ∨ j = 2 * i + 1 := by omega
  unfold child
  rcases h2 with rfl | rfl
  · split_ifs with h
    · exact h.2.le
    · exact le_rfl
  · split_ifs with h
    · exact le_rfl
    · have : 2 * i < r := by omega
      exact not_lt.1 (fun h' => h ⟨this, h'⟩)

/-- Storing the key `K` at the place `i` gives the heap condition from `l` provided that the
neighbours fit. -/
theorem store_heap {a : ℕ → β} {K : β} {l r i : ℕ} (hi : 1 ≤ i)
    (H1 : ∀ j, j ≤ r → l ≤ j / 2 → j / 2 ≠ i → a j ≤ a (j / 2))
    (H2 : l ≤ i / 2 → K ≤ a (i / 2))
    (H4 : ∀ j, j ≤ r → j / 2 = i → a j ≤ K) : HeapFrom (update a i K) l r := by
  intro j hlj hjr
  by_cases hji : j = i
  · rw [hji] at hlj ⊢
    have hne : i / 2 ≠ i := by omega
    rw [update_self, update_of_ne hne]
    exact H2 hlj
  · rw [update_of_ne hji]
    by_cases hp : j / 2 = i
    · rw [hp, update_self]
      exact H4 j hjr hp
    · rw [update_of_ne hp]
      exact H1 j hjr hlj hp

theorem siftF_spec {l r : ℕ} (hl : 1 ≤ l) (K : β) (a0 : ℕ → β) :
    ∀ (k : ℕ) (a : ℕ → β) (i : ℕ), r - i ≤ k → l ≤ i → i ≤ r →
    (∀ j, j ≤ r → l ≤ j / 2 → j / 2 ≠ i → a j ≤ a (j / 2)) →
    (l ≤ i / 2 → K ≤ a (i / 2)) →
    (∀ c, c / 2 = i → c ≤ r → l ≤ i / 2 → a c ≤ a (i / 2)) →
    IsPermOn r a0 (update a i K) →
    HeapFrom (siftF K r k a i).1 l r ∧ IsPermOn r a0 (siftF K r k a i).1
  | 0, a, i, hk, hli, hir, H1, H2, H3, hp => by
    refine ⟨?_, hp⟩
    exact store_heap (by omega) H1 H2 (fun j hj hji => by omega)
  | k + 1, a, i, hk, hli, hir, H1, H2, H3, hp => by
    by_cases hc : 0 < i ∧ 2 * i ≤ r
    · have hcr : child a i r ≤ r := child_le a hc.2
      have hcd : child a i r / 2 = i := child_div a i r
      have hge : 2 * i ≤ child a i r := le_child a i r
      have hmx : ∀ j, j / 2 = i → j ≤ r → a j ≤ a (child a i r) := fun j hj1 hj2 =>
        le_child_of a hc.1 hj1 hj2
      by_cases hK : a (child a i r) ≤ K
      · simp only [siftF, hc, hK, and_self, ite_true]
        refine ⟨store_heap hc.1 H1 H2 (fun j hj hji => ?_), hp⟩
        exact (hmx j hji hj).trans hK
      · simp only [siftF, hc, hK, and_self, ite_true, ite_false]
        generalize child a i r = c at hcr hcd hge hmx hK ⊢
        have hci : i < c := by omega
        have hfun : update (update a i (a c)) c K =
            fun x => update a i K (Equiv.swap i c x) := by
          funext x
          by_cases hx1 : x = i
          · rw [hx1, update_of_ne hci.ne, update_self, Equiv.swap_apply_left,
              update_of_ne hci.ne']
          · by_cases hx2 : x = c
            · rw [hx2, update_self, Equiv.swap_apply_right, update_self]
            · rw [update_of_ne hx2, update_of_ne hx1, Equiv.swap_apply_of_ne_of_ne hx1 hx2,
                update_of_ne hx1]
        have hp' : IsPermOn r a0 (update (update a i (a c)) c K) := by
          rw [hfun]
          exact hp.trans (IsPermOn.swap _ (by omega) (by omega) (by omega) (by omega))
        refine siftF_spec hl K a0 k (update a i (a c)) c (by omega) (by omega) hcr ?_ ?_ ?_ hp'
        · intro j hjr hlj hjc
          by_cases hji : j = i
          · rw [hji] at hlj ⊢
            have hne : i / 2 ≠ i := by omega
            rw [update_self, update_of_ne hne]
            exact H3 c hcd hcr hlj
          · rw [update_of_ne hji]
            by_cases hp2 : j / 2 = i
            · rw [hp2, update_self]; exact hmx j hp2 hjr
            · rw [update_of_ne hp2]; exact H1 j hjr hlj hp2
        · intro _
          rw [hcd, update_self]
          exact (not_le.1 hK).le
        · intro g hg hgr _
          have hgi : g ≠ i := by omega
          rw [hcd, update_of_ne hgi, update_self]
          have := H1 g hgr (by omega) (by omega)
          rwa [hg] at this
    · simp only [siftF, hc, ite_false]
      refine ⟨store_heap (by omega) H1 H2 (fun j hj hji => by omega), hp⟩

/-- One siftdown extends the heap condition from `l + 1` to `l` and rearranges the places `1` to
`r` (steps H3 to H8). -/
theorem siftdown_spec {a : ℕ → β} {l r : ℕ} (hl : 1 ≤ l) (h : HeapFrom a (l + 1) r) :
    HeapFrom (siftdown a l r).1 l r ∧ IsPermOn r a (siftdown a l r).1 := by
  by_cases hlr : l ≤ r
  · refine siftF_spec hl (a l) a r a l (by omega) le_rfl hlr ?_ ?_ ?_ ?_
    · intro j hjr hlj hji
      exact h j (by omega) hjr
    · intro h1; omega
    · intro c hc _ h1; omega
    · simpa using IsPermOn.refl r a
  · have hs : (siftdown a l r).1 = a := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp [siftdown, siftF]
      · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
        have : ¬ (0 < l ∧ 2 * l ≤ k + 1) := by omega
        simp [siftdown, siftF, this]
    rw [hs]
    exact ⟨fun j hj hjr => by omega, IsPermOn.refl r a⟩

theorem siftF_cmp_le {r : ℕ} (K : β) :
    ∀ (k : ℕ) (a : ℕ → β) (i : ℕ), r - i ≤ k → 1 ≤ i →
    (siftF K r k a i).2 ≤ 2 * (Nat.log 2 r + 1 - Nat.log 2 i)
  | 0, a, i, _, _ => by simp [siftF]
  | k + 1, a, i, hk, hi => by
    by_cases hc : 0 < i ∧ 2 * i ≤ r
    · have hcost : cost i r ≤ 2 := by unfold cost; split_ifs <;> omega
      have hlog : Nat.log 2 i + 1 ≤ Nat.log 2 r := by
        have h1 : Nat.log 2 (i * 2) = Nat.log 2 i + 1 := Nat.log_mul_base (by norm_num) (by omega)
        have h2 : Nat.log 2 (i * 2) ≤ Nat.log 2 r :=
          Nat.log_mono_right (by omega)
        omega
      by_cases hK : a (child a i r) ≤ K
      · simp only [siftF, hc, hK, and_self, ite_true]
        omega
      · simp only [siftF, hc, hK, and_self, ite_true, ite_false]
        have hge := le_child a i r
        have hcr := child_le a hc.2
        have ih := siftF_cmp_le (r := r) K k (update a i (a (child a i r))) (child a i r) (by omega)
          (by omega)
        have h1 : Nat.log 2 i + 1 ≤ Nat.log 2 (child a i r) := by
          have h1 : Nat.log 2 (i * 2) = Nat.log 2 i + 1 :=
            Nat.log_mul_base (by norm_num) (by omega)
          have h2 : Nat.log 2 (i * 2) ≤ Nat.log 2 (child a i r) :=
            Nat.log_mono_right (by omega)
          omega
        have h2 : Nat.log 2 (child a i r) ≤ Nat.log 2 r := Nat.log_mono_right hcr
        omega
    · simp only [siftF, hc, ite_false]
      exact Nat.zero_le _

/-- One siftdown at the place `l` among `r` places makes at most `2 (⌊lg r⌋ + 1 - ⌊lg l⌋)`
comparisons. The subtraction does not truncate when `l ≤ r`. -/
theorem siftdown_cmp_le (a : ℕ → β) {l r : ℕ} (hl : 1 ≤ l) :
    (siftdown a l r).2 ≤ 2 * (Nat.log 2 r + 1 - Nat.log 2 l) :=
  siftF_cmp_le (a l) r a l (by omega) hl

/-! ### Heap creation and the selection phase -/

/-- Heap creation: siftdown at the places `l, l - 1, ..., 1`, with the number of comparisons. -/
def heapifyAux (n : ℕ) : ℕ → (ℕ → β) → (ℕ → β) × ℕ
  | 0, a => (a, 0)
  | l + 1, a =>
    ((heapifyAux n l (siftdown a (l + 1) n).1).1,
      (heapifyAux n l (siftdown a (l + 1) n).1).2 + (siftdown a (l + 1) n).2)

/-- The heap creation phase of Algorithm H on the places `1` to `n`. -/
def heapify (a : ℕ → β) (n : ℕ) : (ℕ → β) × ℕ := heapifyAux n (n / 2) a

theorem heapifyAux_spec (n : ℕ) : ∀ (l : ℕ) (a : ℕ → β), HeapFrom a (l + 1) n →
    HeapFrom (heapifyAux n l a).1 1 n ∧ IsPermOn n a (heapifyAux n l a).1
  | 0, a, h => by simpa [heapifyAux] using ⟨h, IsPermOn.refl n a⟩
  | l + 1, a, h => by
    obtain ⟨h1, h2⟩ := siftdown_spec (l := l + 1) (by omega) h
    obtain ⟨g1, g2⟩ := heapifyAux_spec n l _ h1
    exact ⟨g1, h2.trans g2⟩

/-- Heap creation produces a heap, by a rearrangement of the places `1` to `n`. -/
theorem heapify_heap (a : ℕ → β) (n : ℕ) :
    IsHeap (heapify a n).1 n ∧ IsPermOn n a (heapify a n).1 := by
  have := heapifyAux_spec n (n / 2) a (fun j hj hjn => by omega)
  exact ⟨(isHeap_iff _ _).2 this.1, this.2⟩

theorem heapifyAux_cmp_le (n : ℕ) : ∀ (l : ℕ) (a : ℕ → β),
    (heapifyAux n l a).2 ≤ l * (2 * (Nat.log 2 n + 1))
  | 0, a => by simp [heapifyAux]
  | l + 1, a => by
    have h1 := siftdown_cmp_le a (r := n) (l := l + 1) (by omega)
    have h2 := heapifyAux_cmp_le n l (siftdown a (l + 1) n).1
    simp only [heapifyAux]
    nlinarith [Nat.sub_le (Nat.log 2 n + 1) (Nat.log 2 (l + 1))]

/-- The exchange of the places `1` and `r` (step H2 of the selection phase). -/
def swapTop (a : ℕ → β) (r : ℕ) : ℕ → β := fun x => a (Equiv.swap 1 r x)

/-- The selection phase: for `r, r - 1, ..., 1` put the top of the heap at the place `r`, and sift
the key now at the top down in the places `1` to `r - 1`. -/
def selAux : ℕ → (ℕ → β) → (ℕ → β) × ℕ
  | 0, a => (a, 0)
  | r + 1, a =>
    ((selAux r (siftdown (swapTop a (r + 1)) 1 r).1).1,
      (selAux r (siftdown (swapTop a (r + 1)) 1 r).1).2 + (siftdown (swapTop a (r + 1)) 1 r).2)

/-- Heapsort: heap creation and then the selection phase, with the number of comparisons. -/
def heapsort (a : ℕ → β) (n : ℕ) : (ℕ → β) × ℕ :=
  ((selAux n (heapify a n).1).1, (selAux n (heapify a n).1).2 + (heapify a n).2)

/-- In a heap the top is the largest key, as in the book. -/
theorem heap_max {a : ℕ → β} {r : ℕ} (h : HeapFrom a 1 r) :
    ∀ x, 1 ≤ x → x ≤ r → a x ≤ a 1 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro h1 h2
    by_cases hx : x = 1
    · rw [hx]
    · exact (h x (by omega) h2).trans (ih (x / 2) (by omega) (by omega) (by omega))

/-- The invariant of the selection phase. The places `1` to `r` hold a heap, the places above `r`
are in increasing order, and they are at least as large as the keys of the heap. -/
def SelInv (n r : ℕ) (a : ℕ → β) : Prop :=
  HeapFrom a 1 r ∧ (∀ i j, r < i → i ≤ j → j ≤ n → a i ≤ a j) ∧
    (∀ i j, 1 ≤ i → i ≤ r → r < j → j ≤ n → a i ≤ a j)

theorem selAux_spec (n : ℕ) : ∀ (r : ℕ) (a : ℕ → β), r ≤ n → SelInv n r a →
    (∀ i j, 1 ≤ i → i ≤ j → j ≤ n → (selAux r a).1 i ≤ (selAux r a).1 j) ∧
    IsPermOn n a (selAux r a).1
  | 0, a, _, h => by
    refine ⟨?_, ?_⟩
    · intro i j hi hij hjn
      simpa [selAux] using h.2.1 i j (by omega) hij hjn
    · simpa [selAux] using IsPermOn.refl n a
  | r + 1, a, hr, h => by
    obtain ⟨hH, hA, hB⟩ := h
    have hA' : HeapFrom (swapTop a (r + 1)) (1 + 1) r := by
      intro j hj hjr
      have e1 : swapTop a (r + 1) j = a j :=
        congrArg a (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
      have e2 : swapTop a (r + 1) (j / 2) = a (j / 2) :=
        congrArg a (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
      rw [e1, e2]
      exact hH j (by omega) (by omega)
    obtain ⟨hs1, hs2⟩ := siftdown_spec (l := 1) le_rfl hA'
    set s := (siftdown (swapTop a (r + 1)) 1 r).1 with hs
    have hout : ∀ x, r < x → s x = swapTop a (r + 1) x := fun x hx => hs2.out (Or.inr hx)
    have htop : swapTop a (r + 1) (r + 1) = a 1 :=
      congrArg a (Equiv.swap_apply_right _ _)
    have hhigh : ∀ x, r + 1 < x → swapTop a (r + 1) x = a x := fun x hx =>
      congrArg a (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
    have hmax := heap_max hH
    have hInv : SelInv n r s := by
      refine ⟨hs1, ?_, ?_⟩
      · intro i j hi hij hj
        rw [hout i hi, hout j (by omega)]
        by_cases hi1 : i = r + 1
        · by_cases hj1 : j = r + 1
          · rw [hi1, hj1]
          · rw [hi1, htop, hhigh j (by omega)]
            exact hB 1 j le_rfl (by omega) (by omega) hj
        · rw [hhigh i (by omega), hhigh j (by omega)]
          exact hA i j (by omega) hij hj
      · intro i j hi1 hi2 hj1 hj2
        obtain ⟨y, hy1, hy2, hsy⟩ := hs2.exists hi1 hi2
        rw [hsy, hout j hj1]
        have hw : 1 ≤ Equiv.swap 1 (r + 1) y ∧ Equiv.swap 1 (r + 1) y ≤ r + 1 := by
          simp only [Equiv.swap_apply_def]
          split_ifs <;> omega
        have hy : swapTop a (r + 1) y = a (Equiv.swap 1 (r + 1) y) := rfl
        rw [hy]
        by_cases hj : j = r + 1
        · rw [hj, htop]
          exact hmax _ hw.1 hw.2
        · rw [hhigh j (by omega)]
          exact hB _ j hw.1 hw.2 (by omega) hj2
    obtain ⟨r1, r2⟩ := selAux_spec n r s (by omega) hInv
    refine ⟨r1, ?_⟩
    have hp1 : IsPermOn (r + 1) a (swapTop a (r + 1)) :=
      IsPermOn.swap a le_rfl (by omega) (by omega) le_rfl |>.mono le_rfl
    exact ((hp1.mono hr).trans (hs2.mono (by omega))).trans r2

theorem selAux_cmp_le (n : ℕ) : ∀ (r : ℕ) (a : ℕ → β), r ≤ n →
    (selAux r a).2 ≤ r * (2 * (Nat.log 2 n + 1))
  | 0, a, _ => by simp [selAux]
  | r + 1, a, hr => by
    have h1 := siftdown_cmp_le (swapTop a (r + 1)) (r := r) (l := 1) le_rfl
    have h2 := selAux_cmp_le n r (siftdown (swapTop a (r + 1)) 1 r).1 (by omega)
    have h3 : Nat.log 2 r ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
    simp only [selAux]
    simp only [Nat.log_one_right, Nat.sub_zero] at h1
    nlinarith

/-- The selection phase and heap creation sort the places `1` to `n`: the result is in increasing
order. -/
theorem heapsort_sorted (a : ℕ → β) (n : ℕ) :
    ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → (heapsort a n).1 i ≤ (heapsort a n).1 j := by
  obtain ⟨h1, h2⟩ := heapify_heap a n
  exact (selAux_spec n n (heapify a n).1 le_rfl
    ⟨(isHeap_iff _ _).1 h1, fun i j hi hij hj => by omega, fun i j _ _ hj1 hj2 => by omega⟩).1

/-- Heapsort returns a rearrangement of the places `1` to `n`. -/
theorem heapsort_perm (a : ℕ → β) (n : ℕ) : IsPermOn n a (heapsort a n).1 := by
  obtain ⟨h1, h2⟩ := heapify_heap a n
  exact h2.trans (selAux_spec n n (heapify a n).1 le_rfl
    ⟨(isHeap_iff _ _).1 h1, fun i j hi hij hj => by omega, fun i j _ _ hj1 hj2 => by omega⟩).2

/-- Heapsort makes at most `3 n (⌊lg n⌋ + 1)` comparisons. -/
theorem heapsort_cmp_le (a : ℕ → β) (n : ℕ) :
    (heapsort a n).2 ≤ 3 * n * (Nat.log 2 n + 1) := by
  have h1 := selAux_cmp_le n n (heapify a n).1 le_rfl
  have h2 := heapifyAux_cmp_le n (n / 2) a
  have h3 : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
  simp only [heapsort, heapify] at *
  nlinarith

/-! ### Insertion into a heap -/

/-- The loop of insertion into a heap: the new key `x` climbs from the place `j` while the key of
the parent is smaller, and the parent keys move down. -/
def siftUpF (x : β) : ℕ → (ℕ → β) → ℕ → (ℕ → β)
  | 0, a, j => update a j x
  | k + 1, a, j =>
    if 1 < j ∧ a (j / 2) < x then siftUpF x k (update a j (a (j / 2))) (j / 2)
    else update a j x

/-- Insert the key `x` into the heap at the places `1` to `n`, giving a heap at the places `1` to
`n + 1`. -/
def heapInsert (a : ℕ → β) (n : ℕ) (x : β) : ℕ → β := siftUpF x (n + 1) a (n + 1)

theorem siftUp_store {m : ℕ} {x : β} {b a : ℕ → β} {j : ℕ}
    (I1 : ∀ q, 2 ≤ q → q ≤ m → q ≠ j → q / 2 ≠ j → a q ≤ a (q / 2))
    (I3 : ∀ c, c ≤ m → c / 2 = j → a c ≤ x) (hp : IsPermOn m b (update a j x))
    (hn : ¬ (1 < j ∧ a (j / 2) < x)) : IsHeap (update a j x) m ∧ IsPermOn m b (update a j x) := by
  refine ⟨?_, hp⟩
  intro q hq2 hqm
  by_cases hqj : q = j
  · rw [hqj] at hq2 ⊢
    have hne : j / 2 ≠ j := by omega
    rw [update_self, update_of_ne hne]
    by_contra hcon
    exact hn ⟨by omega, not_le.1 hcon⟩
  · rw [update_of_ne hqj]
    by_cases hq : q / 2 = j
    · rw [hq, update_self]
      exact I3 q hqm hq
    · rw [update_of_ne hq]
      exact I1 q hq2 hqm hqj hq

theorem siftUpF_spec {m : ℕ} (x : β) (b : ℕ → β) :
    ∀ (k : ℕ) (a : ℕ → β) (j : ℕ), j ≤ k + 1 → 1 ≤ j → j ≤ m →
    (∀ q, 2 ≤ q → q ≤ m → q ≠ j → q / 2 ≠ j → a q ≤ a (q / 2)) →
    (∀ c, c ≤ m → c / 2 = j → a c ≤ x) →
    (∀ c, c ≤ m → 2 ≤ j → c / 2 = j → a c ≤ a (j / 2)) →
    IsPermOn m b (update a j x) →
    IsHeap (siftUpF x k a j) m ∧ IsPermOn m b (siftUpF x k a j)
  | 0, a, j, hk, hj1, hjm, I1, I3, I2, hp => by
    have : ¬ (1 < j ∧ a (j / 2) < x) := fun h => absurd h.1 (by omega)
    simpa [siftUpF] using siftUp_store I1 I3 hp this
  | k + 1, a, j, hk, hj1, hjm, I1, I3, I2, hp => by
      by_cases hc : 1 < j ∧ a (j / 2) < x
      · simp only [siftUpF, hc, and_self, ite_true]
        have hpj : j / 2 < j := by omega
        have hfun : update (update a j (a (j / 2))) (j / 2) x =
            fun y => update a j x (Equiv.swap j (j / 2) y) := by
          funext y
          by_cases hy1 : y = j
          · rw [hy1, update_of_ne hpj.ne', update_self, Equiv.swap_apply_left,
              update_of_ne hpj.ne]
          · by_cases hy2 : y = j / 2
            · rw [hy2, update_self, Equiv.swap_apply_right, update_self]
            · rw [update_of_ne hy2, update_of_ne hy1, Equiv.swap_apply_of_ne_of_ne hy1 hy2,
                update_of_ne hy1]
        have hp' : IsPermOn m b (update (update a j (a (j / 2))) (j / 2) x) := by
          rw [hfun]
          exact hp.trans (IsPermOn.swap _ (by omega) (by omega) (by omega) (by omega))
        have sib : ∀ c, c ≤ m → c / 2 = j / 2 → c ≠ j → a c ≤ a (j / 2) := by
          intro c hcm hc2 hcj
          have := I1 c (by omega) hcm hcj (by omega)
          rwa [hc2] at this
        refine siftUpF_spec x b k _ (j / 2) (by omega) (by omega) (by omega) ?_ ?_ ?_ hp'
        · intro q hq2 hqm hqp hqp2
          have hqj : q ≠ j := by omega
          rw [update_of_ne hqj]
          by_cases hq : q / 2 = j
          · rw [hq, update_self]
            exact I2 q hqm (by omega) hq
          · rw [update_of_ne hq]
            exact I1 q hq2 hqm hqj hq
        · intro c hcm hc2
          by_cases hcj : c = j
          · rw [hcj, update_self]; exact hc.2.le
          · rw [update_of_ne hcj]; exact (sib c hcm hc2 hcj).trans hc.2.le
        · intro c hcm hp2 hc2
          have hq : j / 2 / 2 ≠ j := by omega
          rw [update_of_ne hq]
          have hpp : a (j / 2) ≤ a (j / 2 / 2) :=
            I1 (j / 2) hp2 (by omega) (by omega) (by omega)
          by_cases hcj : c = j
          · rw [hcj, update_self]; exact hpp
          · rw [update_of_ne hcj]; exact (sib c hcm hc2 hcj).trans hpp
      · simp only [siftUpF, hc, ite_false]
        exact siftUp_store I1 I3 hp hc

/-- The number of levels that the new key climbs. -/
def siftUpMoves (x : β) : ℕ → (ℕ → β) → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, j =>
    if 1 < j ∧ a (j / 2) < x then siftUpMoves x k (update a j (a (j / 2))) (j / 2) + 1 else 0

/-- The number of levels that the new key climbs in `heapInsert`. -/
def heapInsertMoves (a : ℕ → β) (n : ℕ) (x : β) : ℕ := siftUpMoves x (n + 1) a (n + 1)

theorem siftUpMoves_le (x : β) :
    ∀ (k : ℕ) (a : ℕ → β) (j : ℕ), 1 ≤ j → siftUpMoves x k a j ≤ Nat.log 2 j
  | 0, a, j, _ => by simp [siftUpMoves]
  | k + 1, a, j, hj => by
    by_cases hc : 1 < j ∧ a (j / 2) < x
    · simp only [siftUpMoves, hc, and_self, ite_true]
      have ih := siftUpMoves_le x k (update a j (a (j / 2))) (j / 2) (by omega)
      have h1 : Nat.log 2 (j / 2) = Nat.log 2 j - 1 := Nat.log_div_base 2 j
      have h2 : 0 < Nat.log 2 j := Nat.log_pos (by norm_num) (by omega)
      omega
    · simp [siftUpMoves, hc]

/-- The new key climbs at most `⌊lg (n + 1)⌋` levels. -/
theorem heapInsertMoves_le (a : ℕ → β) (n : ℕ) (x : β) :
    heapInsertMoves a n x ≤ Nat.log 2 (n + 1) :=
  siftUpMoves_le x (n + 1) a (n + 1) (by omega)

/-- Insertion into a heap gives a heap of one more key, holding the old keys and the new one. -/
theorem heapInsert_heap {a : ℕ → β} {n : ℕ} (h : IsHeap a n) (x : β) :
    IsHeap (heapInsert a n x) (n + 1) ∧
      IsPermOn (n + 1) (update a (n + 1) x) (heapInsert a n x) := by
  refine siftUpF_spec x (update a (n + 1) x) (n + 1) a (n + 1) (by omega) (by omega) le_rfl ?_ ?_ ?_
    (IsPermOn.refl _ _)
  · intro q hq2 hqm hqj hq2'
    exact h q hq2 (by omega)
  · intro c hc hc2; omega
  · intro c hc _ hc2; omega

/-! ### Arrays and lists -/

/-- The array that holds the list `l` at the places `1, 2, ...`, and `d` elsewhere. The `i - 1` is
only read at places `i ≥ 1`. -/
def ofList (d : β) (l : List β) : ℕ → β := fun i => l.getD (i - 1) d

/-- The places `1` to `n` of an array, as a list. -/
def toList (a : ℕ → β) (n : ℕ) : List β := (List.range n).map fun i => a (i + 1)

/-- Heap creation by repeated insertion: the keys of `l` are inserted one at a time into an
initially empty heap. The array is `d` outside the heap. -/
def buildByInsertion (d : β) (l : List β) : ℕ → β :=
  (l.foldl (fun (p : (ℕ → β) × ℕ) x => (heapInsert p.1 p.2 x, p.2 + 1)) (fun _ => d, 0)).1

end Heap

end TAOCP.S5_2_3
