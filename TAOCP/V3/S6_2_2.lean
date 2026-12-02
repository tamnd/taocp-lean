/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_2_2

/-!
# Section 6.2.2: binary tree searching

## Trees, search and insertion

`BTree α` is a binary tree with a key at each internal node. `BTree.insert` is Algorithm T as a pure
function: it compares the new key with the keys on one path and hangs a new leaf where the path
ends, and it leaves the tree alone when the key is already there. `BTree.search` is the search of
the same algorithm, and `BTree.cost` is the number of comparisons that it makes. `BTree.IsBST` is the
search-tree invariant.

* `isBST_insert`: insertion keeps the invariant.
* `search_ofList`: a tree built by inserting a list of keys finds exactly the keys of the list.
* `search_eq_true_iff`: in a search tree, search succeeds exactly for the keys of the tree.
* `sorted_keys`: the keys of a search tree, in symmetric order, increase strictly.

## Path length

`ipl` is the internal path length and `epl` the external path length of a tree, as sums of levels
with the root on level `0`. `epl_eq` is `E = I + 2 n`. The total cost of the successful searches
for all the keys of a tree is `I + n` (`sum_cost`).

## The cost theorem

A random tree is the tree `ofList σ` built by inserting the keys `0, ..., n - 1` in the order `σ`,
where `σ` runs over all `n!` orders (`orders n`). The sum of the internal path lengths over all the
orders is `n! * (2 (n + 1) H_n - 4 n)` (`sum_ipl_orders`), so the mean internal path length is the
closed form `quickMean n` of Section 5.2.2, which solves the recurrence over the choice of the root
(`meanIpl_recurrence`). The mean number of comparisons of a successful search is
`C_n = 2 (1 + 1/n) H_n - 3` (`meanSuccessful_eq`). The proof inserts the last key: removing it
leaves an order of `n` keys, and the `n + 1` places where it can fall are the `n + 1` external nodes
of the tree, whose path lengths add up to the external path length `E = I + 2 n`.

## Deletion

`deleteRoot` is Algorithm D on a node, `deleteRoot'` is Algorithm D with the extra step D1.5, and
`delete` and `delete'` find a key first. Deletion keeps the search-tree invariant and removes
exactly the key (`isBST_delete`, `mem_keys_delete`). Step D1.5 never makes the internal path length
larger (`ipl_delete'_le`).

Left out: the optimum trees and the entropy bounds of the later part of the section, the threaded
trees, and the exercises about frequencies.
-/

open Finset
open scoped Nat

namespace TAOCP.S6_2_2

/-- A binary tree with a key at each internal node. The external nodes are the `nil` leaves. -/
inductive BTree (α : Type*) where
  | nil : BTree α
  | node (l : BTree α) (k : α) (r : BTree α) : BTree α
  deriving DecidableEq, Repr

namespace BTree

section Basic

variable {α β : Type*}

/-- The number of internal nodes. -/
def size : BTree α → ℕ
  | nil => 0
  | node l _ r => l.size + 1 + r.size

/-- The keys in symmetric order. -/
def keys : BTree α → List α
  | nil => []
  | node l k r => l.keys ++ k :: r.keys

/-- Apply a function to every key. -/
def map (f : α → β) : BTree α → BTree β
  | nil => nil
  | node l k r => node (l.map f) (f k) (r.map f)

@[simp] theorem size_nil : (nil : BTree α).size = 0 := rfl
@[simp] theorem size_node (l : BTree α) (k : α) (r : BTree α) :
    (node l k r).size = l.size + 1 + r.size := rfl
@[simp] theorem keys_nil : (nil : BTree α).keys = [] := rfl
@[simp] theorem keys_node (l : BTree α) (k : α) (r : BTree α) :
    (node l k r).keys = l.keys ++ k :: r.keys := rfl

/-- The number of keys is the length of the list of keys. -/
theorem length_keys (t : BTree α) : t.keys.length = t.size := by
  induction t with
  | nil => rfl
  | node l k r ihl ihr => simp [ihl, ihr]; omega

@[simp] theorem size_map (f : α → β) (t : BTree α) : (t.map f).size = t.size := by
  induction t with
  | nil => rfl
  | node l k r ihl ihr => simp [map, ihl, ihr]

@[simp] theorem keys_map (f : α → β) (t : BTree α) : (t.map f).keys = t.keys.map f := by
  induction t with
  | nil => rfl
  | node l k r ihl ihr => simp [map, ihl, ihr]

end Basic

section Search

variable {α : Type*} [LinearOrder α]

/-- Algorithm T, insertion: follow the path of the key, and put a new leaf at the external node that
ends the path. When the key is found, the tree is unchanged. -/
def insert : BTree α → α → BTree α
  | nil, x => node nil x nil
  | node l k r, x =>
    if x < k then node (l.insert x) k r
    else if k < x then node l k (r.insert x)
    else node l k r

/-- Algorithm T, search: whether the key is in the tree. -/
def search : BTree α → α → Bool
  | nil, _ => false
  | node l k r, x =>
    if x < k then l.search x
    else if k < x then r.search x
    else true

/-- The number of comparisons of a search for `x`: one for each node on the path, up to the node
that holds `x` or the external node where the path ends. -/
def cost : BTree α → α → ℕ
  | nil, _ => 0
  | node l k r, x =>
    1 + (if x < k then l.cost x else if k < x then r.cost x else 0)

/-- The search-tree invariant: the keys of the left subtree are smaller than the key of the node and
the keys of the right subtree are larger, at every node. -/
def IsBST : BTree α → Prop
  | nil => True
  | node l k r => l.IsBST ∧ r.IsBST ∧ (∀ x ∈ l.keys, x < k) ∧ (∀ x ∈ r.keys, k < x)

/-- The tree built by inserting the keys of a list one after the other into the empty tree. -/
def ofList (l : List α) : BTree α := l.foldl insert nil

theorem mem_keys_insert (t : BTree α) (a x : α) :
    x ∈ (t.insert a).keys ↔ x = a ∨ x ∈ t.keys := by
  induction t with
  | nil => simp [insert]
  | node l k r ihl ihr =>
    unfold insert
    split_ifs with h1 h2
    · simp [ihl]; tauto
    · simp [ihr]; tauto
    · have : a = k := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
      subst this
      simp
      tauto

/-- Insertion keeps the search-tree invariant. -/
theorem isBST_insert {t : BTree α} (h : t.IsBST) (a : α) : (t.insert a).IsBST := by
  induction t with
  | nil => simp [insert, IsBST]
  | node l k r ihl ihr =>
    obtain ⟨hl, hr, hlk, hkr⟩ := h
    unfold insert
    split_ifs with h1 h2
    · refine ⟨ihl hl, hr, ?_, hkr⟩
      intro x hx
      rcases (mem_keys_insert l a x).1 hx with rfl | hx
      · exact h1
      · exact hlk x hx
    · refine ⟨hl, ihr hr, hlk, ?_⟩
      intro x hx
      rcases (mem_keys_insert r a x).1 hx with rfl | hx
      · exact h2
      · exact hkr x hx
    · exact ⟨hl, hr, hlk, hkr⟩

/-- Search finds exactly the keys of a search tree. -/
theorem search_eq_true_iff {t : BTree α} (h : t.IsBST) (x : α) :
    t.search x = true ↔ x ∈ t.keys := by
  induction t with
  | nil => simp [search]
  | node l k r ihl ihr =>
    obtain ⟨hl, hr, hlk, hkr⟩ := h
    unfold search
    split_ifs with h1 h2
    · rw [ihl hl]
      constructor
      · intro hx; simp [hx]
      · intro hx
        simp only [keys_node, List.mem_append, List.mem_cons] at hx
        rcases hx with hx | rfl | hx
        · exact hx
        · exact absurd h1 (lt_irrefl _)
        · exact absurd (hkr x hx) (not_lt.2 h1.le)
    · rw [ihr hr]
      constructor
      · intro hx; simp [hx]
      · intro hx
        simp only [keys_node, List.mem_append, List.mem_cons] at hx
        rcases hx with hx | rfl | hx
        · exact absurd (hlk x hx) (not_lt.2 h2.le)
        · exact absurd h2 (lt_irrefl _)
        · exact hx
    · have : x = k := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
      simp [this]

/-- The tree built from a list has the keys of the list. -/
theorem mem_keys_ofList (l : List α) (x : α) : x ∈ (ofList l).keys ↔ x ∈ l := by
  suffices ∀ t : BTree α, x ∈ (l.foldl insert t).keys ↔ x ∈ l ∨ x ∈ t.keys by
    simpa [ofList] using this nil
  induction l with
  | nil => simp
  | cons a l ih =>
    intro t
    rw [List.foldl_cons, ih, mem_keys_insert]
    simp; tauto

theorem isBST_foldl_insert (l : List α) (t : BTree α) (h : t.IsBST) :
    (l.foldl insert t).IsBST := by
  induction l generalizing t with
  | nil => exact h
  | cons a l ih => exact ih _ (isBST_insert h a)

/-- A tree built by repeated insertion is a search tree. -/
theorem isBST_ofList (l : List α) : (ofList l).IsBST :=
  isBST_foldl_insert l nil trivial

/-- A tree that was built by inserting a list of keys finds exactly the keys of the list. -/
theorem search_ofList (l : List α) (x : α) : (ofList l).search x = true ↔ x ∈ l := by
  rw [search_eq_true_iff (isBST_ofList l), mem_keys_ofList]

/-- The keys of a search tree, in symmetric order, increase strictly. -/
theorem sorted_keys {t : BTree α} (h : t.IsBST) : t.keys.Pairwise (· < ·) := by
  induction t with
  | nil => simp
  | node l k r ihl ihr =>
    obtain ⟨hl, hr, hlk, hkr⟩ := h
    simp only [keys_node]
    rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨ihl hl, ⟨hkr, ihr hr⟩, ?_⟩
    intro a ha b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hlk a ha
    · exact (hlk a ha).trans (hkr b hb)

/-- A key that was just inserted is found. -/
theorem search_insert_self (t : BTree α) (a : α) : (t.insert a).search a = true := by
  induction t with
  | nil => simp [insert, search]
  | node l k r ihl ihr =>
    unfold insert
    split_ifs with h1 h2
    · simp [search, h1, ihl]
    · simp [search, h1, h2, ihr]
    · simp [search, h1, h2]

end Search

section Path

variable {α β : Type*}

/-- The sum of the levels of the internal nodes, when the root is on level `d`. -/
def ipl' : ℕ → BTree α → ℕ
  | _, nil => 0
  | d, node l _ r => d + ipl' (d + 1) l + ipl' (d + 1) r

/-- The sum of the levels of the external nodes, when the root is on level `d`. -/
def epl' : ℕ → BTree α → ℕ
  | d, nil => d
  | d, node l _ r => epl' (d + 1) l + epl' (d + 1) r

/-- The internal path length: the sum of the levels of the internal nodes, the root on level `0`. -/
def ipl (t : BTree α) : ℕ := ipl' 0 t

/-- The external path length: the sum of the levels of the external nodes, the root on level `0`. -/
def epl (t : BTree α) : ℕ := epl' 0 t

theorem ipl'_eq (d : ℕ) (t : BTree α) : ipl' d t = t.ipl + d * t.size := by
  induction t generalizing d with
  | nil => simp [ipl', ipl]
  | node l k r ihl ihr =>
    show d + ipl' (d + 1) l + ipl' (d + 1) r =
      (0 + ipl' (0 + 1) l + ipl' (0 + 1) r) + d * (l.size + 1 + r.size)
    rw [ihl (d + 1), ihr (d + 1), ihl (0 + 1), ihr (0 + 1)]
    ring

/-- The internal path length of a tree from the ones of its subtrees. -/
theorem ipl_node (l : BTree α) (k : α) (r : BTree α) :
    (node l k r).ipl = l.ipl + r.ipl + l.size + r.size := by
  show 0 + ipl' (0 + 1) l + ipl' (0 + 1) r = _
  rw [ipl'_eq, ipl'_eq]
  ring

@[simp] theorem ipl_nil : (nil : BTree α).ipl = 0 := rfl

theorem epl'_eq (d : ℕ) (t : BTree α) : epl' d t = ipl' d t + 2 * t.size + d := by
  induction t generalizing d with
  | nil => simp [epl', ipl']
  | node l k r ihl ihr =>
    simp only [epl', ipl', size_node]
    rw [ihl, ihr]
    ring

/-- The external path length is the internal path length plus
`2 n`, where `n` is the number of internal nodes. -/
theorem epl_eq (t : BTree α) : t.epl = t.ipl + 2 * t.size := by
  have := epl'_eq 0 t
  simpa [epl, ipl] using this

theorem epl_node (l : BTree α) (k : α) (r : BTree α) :
    (node l k r).epl = l.epl + r.epl + (l.size + 1) + (r.size + 1) := by
  rw [epl_eq, epl_eq, epl_eq, ipl_node]
  simp only [size_node]
  ring

theorem ipl'_map (f : α → β) (d : ℕ) (t : BTree α) : ipl' d (t.map f) = ipl' d t := by
  induction t generalizing d with
  | nil => rfl
  | node l k r ihl ihr => simp [map, ipl', ihl, ihr]

@[simp] theorem ipl_map (f : α → β) (t : BTree α) : (t.map f).ipl = t.ipl :=
  ipl'_map f 0 t

end Path

section Sums

/-- If the keys of a tree are `lo, lo + 1, ...` in order, the keys of the two subtrees are the
two runs on either side of the key of the root. -/
theorem keys_node_range' {l r : BTree ℕ} {k lo : ℕ}
    (h : (node l k r).keys = List.range' lo (node l k r).size) :
    l.keys = List.range' lo l.size ∧ k = lo + l.size ∧
      r.keys = List.range' (lo + l.size + 1) r.size := by
  simp only [keys_node, size_node] at h
  have h1 : l.keys = List.range' lo l.size := by
    have := congrArg (List.take l.size) h
    rwa [List.take_left' (length_keys l),
      List.take_range'_of_length_ge (by omega)] at this
  have h2 : k :: r.keys = List.range' (lo + l.size) (r.size + 1) := by
    have := congrArg (List.drop l.size) h
    rw [List.drop_left' (length_keys l), List.drop_range'] at this
    have e : l.size + 1 + r.size - l.size = r.size + 1 := by omega
    rw [e] at this
    simpa using this
  rw [List.range'_succ] at h2
  obtain ⟨h3, h4⟩ := List.cons.inj h2
  exact ⟨h1, h3, h4⟩

/-- The total of the numbers of comparisons of the successful searches for all the keys of a tree
whose keys are the naturals from `lo` on is `I + n`: each key costs its level plus one. -/
theorem sum_cost (t : BTree ℕ) (lo : ℕ) (h : t.keys = List.range' lo t.size) :
    ∑ x ∈ Ico lo (lo + t.size), t.cost x = t.ipl + t.size := by
  induction t generalizing lo with
  | nil => simp
  | node l k r ihl ihr =>
    obtain ⟨hl, hk, hr⟩ := keys_node_range' h
    have e1 : ∑ x ∈ Ico lo (lo + (node l k r).size), (node l k r).cost x =
        ∑ x ∈ Ico lo (lo + l.size), (node l k r).cost x + (node l k r).cost k +
          ∑ x ∈ Ico (lo + l.size + 1) (lo + l.size + 1 + r.size), (node l k r).cost x := by
      have a1 := Finset.sum_Ico_consecutive (fun x => (node l k r).cost x)
        (show lo ≤ lo + l.size + 1 by omega)
        (show lo + l.size + 1 ≤ lo + (node l k r).size by simp; omega)
      have a2 := Finset.sum_Ico_succ_top (show lo ≤ lo + l.size by omega)
        (fun x => (node l k r).cost x)
      have a3 : lo + (node l k r).size = lo + l.size + 1 + r.size := by simp; omega
      rw [a3] at a1 ⊢
      rw [← a1, a2, hk]
    have e2 : ∑ x ∈ Ico lo (lo + l.size), (node l k r).cost x =
        ∑ x ∈ Ico lo (lo + l.size), (1 + l.cost x) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have : x < k := by rw [hk]; exact (Finset.mem_Ico.1 hx).2
      simp [cost, this]
    have e3 : ∑ x ∈ Ico (lo + l.size + 1) (lo + l.size + 1 + r.size), (node l k r).cost x =
        ∑ x ∈ Ico (lo + l.size + 1) (lo + l.size + 1 + r.size), (1 + r.cost x) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have : k < x := by rw [hk]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.mem_Ico.1 hx).1
      simp [cost, this, not_lt.2 this.le]
    have e4 : (node l k r).cost k = 1 := by simp [cost]
    rw [e1, e2, e3, e4, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ihl lo hl, ihr (lo + l.size + 1) hr, ipl_node]
    simp only [size_node, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    simp
    omega

/-- The places where a new key can fall: `gcost t j` is the number of comparisons of a search for a
key just below `j`, a key that is smaller than `j` and larger than every key below `j`. -/
def gcost : BTree ℕ → ℕ → ℕ
  | nil, _ => 0
  | node l k r, j => 1 + (if j ≤ k then l.gcost j else r.gcost j)

/-- The external nodes of a tree whose keys are `lo, lo + 1, ...` are the places just below
`lo, ..., lo + n`, and the sum of their levels is the external path length. -/
theorem sum_gcost (t : BTree ℕ) (lo : ℕ) (h : t.keys = List.range' lo t.size) :
    ∑ j ∈ Ico lo (lo + t.size + 1), t.gcost j = t.epl := by
  induction t generalizing lo with
  | nil => simp [gcost, epl, epl']
  | node l k r ihl ihr =>
    obtain ⟨hl, hk, hr⟩ := keys_node_range' h
    have a3 : lo + (node l k r).size + 1 = lo + l.size + 1 + r.size + 1 := by simp; omega
    have e1 : ∑ j ∈ Ico lo (lo + (node l k r).size + 1), (node l k r).gcost j =
        ∑ j ∈ Ico lo (lo + l.size + 1), (node l k r).gcost j +
          ∑ j ∈ Ico (lo + l.size + 1) (lo + l.size + 1 + r.size + 1), (node l k r).gcost j := by
      rw [a3]
      exact (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
    have e2 : ∑ j ∈ Ico lo (lo + l.size + 1), (node l k r).gcost j =
        ∑ j ∈ Ico lo (lo + l.size + 1), (1 + l.gcost j) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have : x ≤ k := by rw [hk]; have := (Finset.mem_Ico.1 hx).2; omega
      simp [gcost, this]
    have e3 : ∑ j ∈ Ico (lo + l.size + 1) (lo + l.size + 1 + r.size + 1), (node l k r).gcost j =
        ∑ j ∈ Ico (lo + l.size + 1) (lo + l.size + 1 + r.size + 1), (1 + r.gcost j) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have : ¬ x ≤ k := by rw [hk]; have := (Finset.mem_Ico.1 hx).1; omega
      simp [gcost, this]
    rw [e1, e2, e3, Finset.sum_add_distrib, Finset.sum_add_distrib, ihl lo hl,
      ihr (lo + l.size + 1) hr, epl_node]
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    simp
    omega

end Sums

section Random

/-- Make room for the key `a`: the keys below `a` stay, the others move up by one. -/
def skip (a x : ℕ) : ℕ := if x < a then x else x + 1

/-- The inverse of `skip a` on the keys other than `a`. The subtraction is harmless: it is used
only for `y ≥ a`, and for `y ≠ a`, so `y ≥ 1` there. -/
def unskip (a y : ℕ) : ℕ := if y < a then y else y - 1

theorem skip_strictMono (a : ℕ) : StrictMono (skip a) := by
  intro x y h
  unfold skip
  split_ifs <;> omega

theorem skip_injective (a : ℕ) : Function.Injective (skip a) := (skip_strictMono a).injective

theorem skip_ne (a x : ℕ) : skip a x ≠ a := by
  unfold skip
  split_ifs <;> omega

theorem unskip_skip (a x : ℕ) : unskip a (skip a x) = x := by
  unfold skip unskip
  split_ifs <;> omega

theorem skip_unskip (a y : ℕ) (h : y ≠ a) : skip a (unskip a y) = y := by
  unfold skip unskip
  split_ifs <;> omega

theorem insert_map {f : ℕ → ℕ} (hf : StrictMono f) (t : BTree ℕ) (x : ℕ) :
    (t.map f).insert (f x) = (t.insert x).map f := by
  induction t with
  | nil => simp [insert, map]
  | node l k r ihl ihr =>
    simp only [map, insert, hf.lt_iff_lt]
    split_ifs <;> simp [map, ihl, ihr]

theorem foldl_insert_map {f : ℕ → ℕ} (hf : StrictMono f) (l : List ℕ) (t : BTree ℕ) :
    (l.map f).foldl insert (t.map f) = (l.foldl insert t).map f := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih => simp [ih, insert_map hf]

theorem ofList_map {f : ℕ → ℕ} (hf : StrictMono f) (l : List ℕ) :
    ofList (l.map f) = (ofList l).map f := by
  simpa [ofList, map] using foldl_insert_map hf l nil

theorem ofList_append_singleton (l : List ℕ) (a : ℕ) :
    ofList (l ++ [a]) = (ofList l).insert a := by
  simp [ofList]

theorem cost_map_skip (a : ℕ) (t : BTree ℕ) : (t.map (skip a)).cost a = t.gcost a := by
  induction t with
  | nil => simp [map, cost, gcost]
  | node l k r ihl ihr =>
    simp only [map, cost, gcost]
    by_cases h : k < a
    · have h1 : skip a k = k := by simp [skip, h]
      rw [h1]
      simp [h, not_lt.2 h.le, not_le.2 h, ihr]
    · replace h := not_lt.1 h
      have h1 : skip a k = k + 1 := by simp [skip, not_lt.2 h]
      rw [h1]
      simp [ihl, h, Nat.lt_succ_of_le h]

/-- Inserting a key that is not in the tree adds its level, the number of comparisons made, to the
internal path length. -/
theorem ipl'_insert (t : BTree ℕ) (x : ℕ) (hx : x ∉ t.keys) (d : ℕ) :
    ipl' d (t.insert x) = ipl' d t + d + t.cost x := by
  induction t generalizing d with
  | nil => simp [insert, ipl', cost]
  | node l k r ihl ihr =>
    have hk : x ≠ k := fun h => hx (by simp [h])
    have hl : x ∉ l.keys := fun h => hx (by simp [h])
    have hr : x ∉ r.keys := fun h => hx (by simp [h])
    unfold insert cost
    split_ifs with h1 h2
    · simp only [ipl', ihl hl]
      omega
    · simp only [ipl', ihr hr]
      omega
    · exact absurd (le_antisymm (not_lt.1 h2) (not_lt.1 h1)) hk

theorem ipl_insert (t : BTree ℕ) (x : ℕ) (hx : x ∉ t.keys) :
    (t.insert x).ipl = t.ipl + t.cost x := by
  have := ipl'_insert t x hx 0
  simpa [ipl] using this

/-- All the orders in which the keys `0, ..., n - 1` can be inserted: the `n!` rearrangements of
the list `[0, ..., n - 1]`. -/
def orders (n : ℕ) : Finset (List ℕ) := (List.range n).permutations.toFinset

theorem mem_orders {n : ℕ} {σ : List ℕ} : σ ∈ orders n ↔ σ.Nodup ∧ ∀ x, x ∈ σ ↔ x < n := by
  unfold orders
  rw [List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.2 (List.nodup_range), fun x => by simp [h.mem_iff]⟩
  · rintro ⟨h1, h2⟩
    exact (List.perm_ext_iff_of_nodup h1 List.nodup_range).2 fun x => by simp [h2]

theorem card_orders (n : ℕ) : (orders n).card = n ! := by
  unfold orders
  rw [List.toFinset_card_of_nodup (List.nodup_permutations _ List.nodup_range),
    List.length_permutations, List.length_range]

theorem keys_ofList_orders {n : ℕ} {σ : List ℕ} (h : σ ∈ orders n) :
    (ofList σ).keys = List.range n := by
  obtain ⟨hnd, hmem⟩ := mem_orders.1 h
  have hs := sorted_keys (isBST_ofList σ)
  have hr : (List.range n).Pairwise (· < ·) := List.pairwise_lt_range
  have hp : (ofList σ).keys.Perm (List.range n) := by
    rw [List.perm_ext_iff_of_nodup (hs.imp (fun h => h.ne)) List.nodup_range]
    intro x
    rw [mem_keys_ofList, hmem]
    simp
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd h1 (not_lt.2 h2.le)) hs hr hp

theorem size_ofList_orders {n : ℕ} {σ : List ℕ} (h : σ ∈ orders n) : (ofList σ).size = n := by
  rw [← length_keys, keys_ofList_orders h, List.length_range]

/-- The sum over the orders of `n + 1` keys is the sum over the last key `a` and the order of the
other keys, which are the keys `0, ..., n - 1` with the place `a` left free. -/
theorem sum_orders_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (F : List ℕ → M) :
    ∑ σ ∈ orders (n + 1), F σ =
      ∑ a ∈ range (n + 1), ∑ τ ∈ orders n, F (τ.map (skip a) ++ [a]) := by
  rw [← Finset.sum_product (f := fun p : ℕ × List ℕ => F (p.2.map (skip p.1) ++ [p.1]))]
  symm
  refine Finset.sum_bij (fun p _ => p.2.map (skip p.1) ++ [p.1]) ?_ ?_ ?_ (fun p _ => rfl)
  · rintro ⟨a, τ⟩ hp
    obtain ⟨ha, hτ⟩ := Finset.mem_product.1 hp
    have ha' : a < n + 1 := Finset.mem_range.1 ha
    obtain ⟨hnd, hmem⟩ := mem_orders.1 hτ
    simp only at *
    refine mem_orders.2 ⟨?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnd.map (skip_injective a), by simp, ?_⟩
      intro x hx y hy
      simp only [List.mem_map, List.mem_singleton] at hx hy
      obtain ⟨z, _, rfl⟩ := hx
      subst hy
      exact skip_ne _ _
    · intro x
      simp only [List.mem_append, List.mem_map, List.mem_singleton, hmem]
      constructor
      · rintro (⟨z, hz, rfl⟩ | rfl)
        · unfold skip; split_ifs <;> omega
        · exact ha'
      · intro hx
        by_cases hxa : x = a
        · exact Or.inr hxa
        · refine Or.inl ⟨unskip a x, ?_, skip_unskip a x hxa⟩
          unfold unskip; split_ifs <;> omega
  · rintro ⟨a, τ⟩ hp ⟨b, υ⟩ hq h
    simp only at h
    have h1 := congrArg List.getLast? h
    simp at h1
    subst h1
    have h2 := List.append_cancel_right h
    rw [List.map_inj_right (skip_injective a)] at h2
    simp [h2]
  · intro σ hσ
    obtain ⟨hnd, hmem⟩ := mem_orders.1 hσ
    have hne : σ ≠ [] := by
      intro h
      have := (hmem 0).2 (Nat.succ_pos n)
      simp [h] at this
    obtain ⟨init, a, rfl⟩ := List.eq_nil_or_concat σ |>.resolve_left hne
    simp only [List.concat_eq_append] at hnd hmem ⊢
    rw [List.nodup_append] at hnd
    obtain ⟨hnd1, -, hdis⟩ := hnd
    have hna : ∀ z ∈ init, z ≠ a := fun z hz => hdis z hz a (by simp)
    have ha' : a < n + 1 := (hmem a).1 (by simp)
    have hinit : ∀ z, z ∈ init → z < n + 1 := fun z hz => (hmem z).1 (by simp [hz])
    refine ⟨(a, init.map (unskip a)), ?_, ?_⟩
    · refine Finset.mem_product.2 ⟨Finset.mem_range.2 ha', mem_orders.2 ⟨?_, ?_⟩⟩
      · refine hnd1.map_on ?_
        intro x hx y hy hxy
        have := congrArg (skip a) hxy
        rwa [skip_unskip a x (hna x hx), skip_unskip a y (hna y hy)] at this
      · intro y
        simp only [List.mem_map]
        constructor
        · rintro ⟨z, hz, rfl⟩
          have := hinit z hz
          have := hna z hz
          unfold unskip; split_ifs <;> omega
        · intro hy
          refine ⟨skip a y, ?_, unskip_skip a y⟩
          have h1 := (hmem (skip a y)).2 (by unfold skip; split_ifs <;> omega)
          simpa [skip_ne] using h1
    · simp only
      congr 1
      rw [List.map_map]
      conv_rhs => rw [← List.map_id init]
      refine List.map_congr_left fun z hz => ?_
      simp [skip_unskip a z (hna z hz)]

/-- The sum of the internal path lengths of the trees built by all the orders of `n` keys. -/
def sumIpl (n : ℕ) : ℕ := ∑ σ ∈ orders n, (ofList σ).ipl

theorem sumIpl_zero : sumIpl 0 = 0 := by
  unfold sumIpl orders
  simp [ofList]

/-- The recurrence of the sum: insert the last key. -/
theorem sumIpl_succ (n : ℕ) : sumIpl (n + 1) = (n + 2) * sumIpl n + 2 * n * n ! := by
  have key : ∀ a ∈ range (n + 1), ∀ τ ∈ orders n,
      (ofList (τ.map (skip a) ++ [a])).ipl = (ofList τ).ipl + (ofList τ).gcost a := by
    intro a _ τ _
    rw [ofList_append_singleton, ofList_map (skip_strictMono a), ipl_insert, ipl_map,
      cost_map_skip]
    simp [skip_ne]
  have hsum : ∀ τ ∈ orders n, ∑ a ∈ range (n + 1), (ofList τ).gcost a =
      (ofList τ).ipl + 2 * n := by
    intro τ hτ
    have h1 := keys_ofList_orders hτ
    have h2 := size_ofList_orders hτ
    have := sum_gcost (ofList τ) 0 (by rw [h1, h2, List.range_eq_range'])
    rw [h2, epl_eq, h2] at this
    rw [← this, Finset.range_eq_Ico]
    simp
  unfold sumIpl
  rw [sum_orders_succ]
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl (key a ha)]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a τ => (ofList τ).gcost a),
    Finset.sum_congr rfl hsum]
  simp only [Finset.sum_const, Finset.card_range, card_orders, smul_eq_mul, Finset.sum_add_distrib]
  ring

theorem quickMean_succ (n : ℕ) :
    ((n : ℚ) + 1) * TAOCP.S5_2_2.quickMean (n + 1) =
      ((n : ℚ) + 2) * TAOCP.S5_2_2.quickMean n + 2 * n := by
  unfold TAOCP.S5_2_2.quickMean
  rw [harmonic_succ]
  push_cast
  have h : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- The sum of the internal path lengths over all the `n!` orders is `n! (2 (n + 1) H_n - 4 n)`. -/
theorem sum_ipl_orders (n : ℕ) :
    (sumIpl n : ℚ) = n ! * TAOCP.S5_2_2.quickMean n := by
  induction n with
  | zero => simp [sumIpl_zero, TAOCP.S5_2_2.quickMean]
  | succ n ih =>
    rw [sumIpl_succ]
    push_cast
    rw [ih, Nat.factorial_succ]
    push_cast
    have := quickMean_succ n
    linear_combination (-(n ! : ℚ)) * this

/-- The mean internal path length of a tree built by a random order of `n` keys. -/
def meanIpl (n : ℕ) : ℚ := (sumIpl n : ℚ) / (n ! : ℚ)

/-- The mean internal path length is `2 (n + 1) H_n - 4 n`, the closed form of Section 5.2.2. -/
theorem meanIpl_eq (n : ℕ) : meanIpl n = TAOCP.S5_2_2.quickMean n := by
  unfold meanIpl
  rw [sum_ipl_orders]
  have : (n ! : ℚ) ≠ 0 := by positivity
  field_simp

/-- The mean internal path length obeys the recurrence over the choice of the root,
`I_n = (n - 1) + (2 / n) (I_0 + ... + I_{n-1})`. -/
theorem meanIpl_recurrence : TAOCP.S5_2_2.QuickRecurrence meanIpl := by
  have : meanIpl = TAOCP.S5_2_2.quickMean := funext meanIpl_eq
  rw [this]
  exact TAOCP.S5_2_2.quickMean_recurrence

/-- The total number of comparisons of the successful searches for every key, over every order of
insertion. -/
def sumSuccessful (n : ℕ) : ℕ := ∑ σ ∈ orders n, ∑ x ∈ range n, (ofList σ).cost x

theorem sumSuccessful_eq (n : ℕ) : sumSuccessful n = sumIpl n + n ! * n := by
  have h : ∀ σ ∈ orders n, ∑ x ∈ range n, (ofList σ).cost x = (ofList σ).ipl + n := by
    intro σ hσ
    have h1 := keys_ofList_orders hσ
    have h2 := size_ofList_orders hσ
    have := sum_cost (ofList σ) 0 (by rw [h1, h2, List.range_eq_range'])
    rw [h2, zero_add] at this
    rw [Finset.range_eq_Ico]; exact this
  unfold sumSuccessful sumIpl
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  simp [card_orders]

/-- The mean number of comparisons `C_n` of a successful search, for a random key of a tree built
by a random order of `n` keys. -/
def meanSuccessful (n : ℕ) : ℚ := (sumSuccessful n : ℚ) / ((n ! : ℚ) * n)

/-- The cost theorem: for `n ≥ 1` the mean number of comparisons of a successful search in a tree
built by random insertion is `C_n = 2 (1 + 1/n) H_n - 3`. -/
theorem meanSuccessful_eq (n : ℕ) (hn : 1 ≤ n) :
    meanSuccessful n = 2 * (1 + 1 / (n : ℚ)) * harmonic n - 3 := by
  unfold meanSuccessful
  rw [sumSuccessful_eq]
  push_cast
  rw [sum_ipl_orders]
  unfold TAOCP.S5_2_2.quickMean
  have h1 : (n : ℚ) ≠ 0 := by positivity
  have h2 : (n ! : ℚ) ≠ 0 := by positivity
  field_simp
  ring

end Random

section Delete

variable {α : Type*} [LinearOrder α]

/-- Remove the leftmost node of a tree. The result is its key and the rest, where the right subtree
of the removed node takes its place. It is `none` for the empty tree. -/
def popMin : BTree α → Option (α × BTree α)
  | nil => none
  | node l k r =>
    match popMin l with
    | none => some (k, r)
    | some (m, l') => some (m, node l' k r)

/-- Algorithm D on a node: if the right subtree is empty, the left subtree takes the place. Else the
node with the next larger key, the leftmost node of the right subtree, takes the place. -/
def deleteRoot : BTree α → BTree α
  | nil => nil
  | node l _ r =>
    match popMin r with
    | none => l
    | some (s, r') => node l s r'

/-- Algorithm D with step D1.5: when the left subtree is empty, the right subtree takes the place. -/
def deleteRoot' : BTree α → BTree α
  | nil => nil
  | node l k r =>
    match l with
    | nil => r
    | node a b c => deleteRoot (node (node a b c) k r)

/-- Find the key `x` and delete its node by Algorithm D. -/
def delete : BTree α → α → BTree α
  | nil, _ => nil
  | node l k r, x =>
    if x < k then node (l.delete x) k r
    else if k < x then node l k (r.delete x)
    else deleteRoot (node l k r)

/-- Find the key `x` and delete its node by Algorithm D with step D1.5. -/
def delete' : BTree α → α → BTree α
  | nil, _ => nil
  | node l k r, x =>
    if x < k then node (l.delete' x) k r
    else if k < x then node l k (r.delete' x)
    else deleteRoot' (node l k r)

omit [LinearOrder α] in
/-- Only the empty tree has no leftmost node. -/
theorem popMin_eq_none {t : BTree α} : popMin t = none ↔ t = nil := by
  cases t with
  | nil => simp [popMin]
  | node l k r =>
    simp only [popMin]
    cases popMin l <;> simp

omit [LinearOrder α] in
/-- What `popMin` does to the keys, the size and the internal path length. -/
theorem popMin_spec {t t' : BTree α} {m : α} (h : popMin t = some (m, t')) :
    t.keys = m :: t'.keys ∧ t.size = t'.size + 1 ∧ t.ipl ≤ t'.ipl + t'.size := by
  induction t generalizing t' m with
  | nil => simp [popMin] at h
  | node l k r ihl ihr =>
    simp only [popMin] at h
    rcases hl : popMin l with _ | ⟨m', l'⟩
    · rw [hl] at h
      have hnil : l = nil := popMin_eq_none.1 hl
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      subst hnil
      refine ⟨by simp, by simp; omega, by simp [ipl_node]⟩
    · rw [hl] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := ihl hl
      refine ⟨by simp [h1], by simp [h2]; omega, ?_⟩
      rw [ipl_node, ipl_node]
      simp only [size_node]
      omega

/-- `popMin` of a search tree leaves a search tree whose keys are larger than the removed key. -/
theorem popMin_bst {t t' : BTree α} {m : α} (h : popMin t = some (m, t')) (hb : t.IsBST) :
    t'.IsBST ∧ ∀ x ∈ t'.keys, m < x := by
  induction t generalizing t' m with
  | nil => simp [popMin] at h
  | node l k r ihl ihr =>
    obtain ⟨hl, hr, hlk, hkr⟩ := hb
    simp only [popMin] at h
    rcases hp : popMin l with _ | ⟨m', l'⟩
    · rw [hp] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hr, hkr⟩
    · rw [hp] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hk' := (popMin_spec hp).1
      obtain ⟨ih1, ih2⟩ := ihl hp hl
      have hmk : m' < k := hlk m' (by simp [hk'])
      refine ⟨⟨ih1, hr, fun x hx => hlk x (by simp [hk', hx]), hkr⟩, ?_⟩
      intro x hx
      simp only [keys_node, List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact ih2 x hx
      · exact hmk
      · exact hmk.trans (hkr x hx)

omit [LinearOrder α] in
/-- Algorithm D on a node, unfolded. -/
theorem deleteRoot_node (l : BTree α) (k : α) (r : BTree α) :
    deleteRoot (node l k r) = (match popMin r with
      | none => l
      | some (s, r') => node l s r') := rfl

omit [LinearOrder α] in
theorem keys_deleteRoot (l : BTree α) (k : α) (r : BTree α) :
    (deleteRoot (node l k r)).keys = l.keys ++ r.keys := by
  rw [deleteRoot_node]
  rcases hp : popMin r with _ | ⟨s, r'⟩
  · simp [popMin_eq_none.1 hp]
  · simp [(popMin_spec hp).1]

theorem size_deleteRoot (l : BTree α) (k : α) (r : BTree α) :
    (deleteRoot (node l k r)).size = l.size + r.size := by
  rw [← length_keys, keys_deleteRoot, List.length_append, length_keys, length_keys]

theorem size_deleteRoot' (l : BTree α) (k : α) (r : BTree α) :
    (deleteRoot' (node l k r)).size = l.size + r.size := by
  cases l with
  | nil => simp [deleteRoot']
  | node a b c => simpa [deleteRoot'] using size_deleteRoot (node a b c) k r

theorem isBST_deleteRoot {l r : BTree α} {k : α} (h : (node l k r).IsBST) :
    (deleteRoot (node l k r)).IsBST := by
  obtain ⟨hl, hr, hlk, hkr⟩ := h
  rw [deleteRoot_node]
  rcases hp : popMin r with _ | ⟨s, r'⟩
  · exact hl
  · obtain ⟨h1, h2⟩ := popMin_bst hp hr
    have hs : k < s := hkr s (by simp [(popMin_spec hp).1])
    exact ⟨hl, h1, fun x hx => (hlk x hx).trans hs, h2⟩

/-- A key of the tree after a deletion was a key of the tree before. -/
theorem mem_keys_delete_of_mem {t : BTree α} {x : α} (a : α) (h : x ∈ (t.delete a).keys) :
    x ∈ t.keys := by
  induction t with
  | nil => simp [delete] at h
  | node l k r ihl ihr =>
    unfold delete at h
    split_ifs at h with h1 h2
    · simp only [keys_node, List.mem_append, List.mem_cons] at h ⊢
      rcases h with h | h | h
      · exact Or.inl (ihl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · simp only [keys_node, List.mem_append, List.mem_cons] at h ⊢
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (ihr h))
    · rw [keys_deleteRoot] at h
      simp only [keys_node, List.mem_append, List.mem_cons] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

/-- Algorithm D keeps the search-tree invariant. -/
theorem isBST_delete {t : BTree α} (h : t.IsBST) (a : α) : (t.delete a).IsBST := by
  induction t with
  | nil => simp [delete, IsBST]
  | node l k r ihl ihr =>
    obtain ⟨hl, hr, hlk, hkr⟩ := h
    unfold delete
    split_ifs with h1 h2
    · exact ⟨ihl hl, hr, fun x hx => hlk x (mem_keys_delete_of_mem a hx), hkr⟩
    · exact ⟨hl, ihr hr, hlk, fun x hx => hkr x (mem_keys_delete_of_mem a hx)⟩
    · exact isBST_deleteRoot ⟨hl, hr, hlk, hkr⟩

/-- Algorithm D removes exactly the key that was asked for. -/
theorem mem_keys_delete {t : BTree α} (h : t.IsBST) (a x : α) :
    x ∈ (t.delete a).keys ↔ x ∈ t.keys ∧ x ≠ a := by
  induction t with
  | nil => simp [delete]
  | node l k r ihl ihr =>
    obtain ⟨hl, hr, hlk, hkr⟩ := h
    unfold delete
    split_ifs with h1 h2
    · simp only [keys_node, List.mem_append, List.mem_cons, ihl hl]
      constructor
      · rintro (⟨hx, hxa⟩ | hx | hx)
        · exact ⟨Or.inl hx, hxa⟩
        · exact ⟨Or.inr (Or.inl hx), by rw [hx]; exact h1.ne'⟩
        · exact ⟨Or.inr (Or.inr hx), by rintro rfl; exact absurd (hkr _ hx) (not_lt.2 h1.le)⟩
      · rintro ⟨hx | hx | hx, hxa⟩
        · exact Or.inl ⟨hx, hxa⟩
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr hx)
    · simp only [keys_node, List.mem_append, List.mem_cons, ihr hr]
      constructor
      · rintro (hx | hx | ⟨hx, hxa⟩)
        · exact ⟨Or.inl hx, by rintro rfl; exact absurd (hlk _ hx) (not_lt.2 h2.le)⟩
        · exact ⟨Or.inr (Or.inl hx), by rw [hx]; exact h2.ne⟩
        · exact ⟨Or.inr (Or.inr hx), hxa⟩
      · rintro ⟨hx | hx | hx, hxa⟩
        · exact Or.inl hx
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr ⟨hx, hxa⟩)
    · have hka : a = k := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
      subst hka
      rw [keys_deleteRoot]
      simp only [keys_node, List.mem_append, List.mem_cons]
      constructor
      · rintro (hx | hx)
        · exact ⟨Or.inl hx, (hlk x hx).ne⟩
        · exact ⟨Or.inr (Or.inr hx), (hkr x hx).ne'⟩
      · rintro ⟨hx | hx | hx, hxa⟩
        · exact Or.inl hx
        · exact absurd hx hxa
        · exact Or.inr hx

/-- Step D1.5 does not change the number of nodes. -/
theorem size_delete'_eq (t : BTree α) (a : α) : (t.delete' a).size = (t.delete a).size := by
  induction t with
  | nil => rfl
  | node l k r ihl ihr =>
    unfold delete delete'
    split_ifs with h1 h2
    · simp [ihl]
    · simp [ihr]
    · rw [size_deleteRoot', size_deleteRoot]

omit [LinearOrder α] in
theorem ipl_deleteRoot'_le (l : BTree α) (k : α) (r : BTree α) :
    (deleteRoot' (node l k r)).ipl ≤ (deleteRoot (node l k r)).ipl := by
  cases l with
  | nil =>
    simp only [deleteRoot', deleteRoot]
    rcases hp : popMin r with _ | ⟨s, r'⟩
    · simp [popMin_eq_none.1 hp]
    · have := (popMin_spec hp).2.2
      simp only [ipl_node, ipl_nil, size_nil]
      omega
  | node a b c => exact le_rfl

/-- Step D1.5 never makes the internal path length larger (Exercise 14 of the section). -/
theorem ipl_delete'_le (t : BTree α) (a : α) : (t.delete' a).ipl ≤ (t.delete a).ipl := by
  induction t with
  | nil => simp [delete, delete']
  | node l k r ihl ihr =>
    unfold delete delete'
    split_ifs with h1 h2
    · rw [ipl_node, ipl_node, size_delete'_eq]
      omega
    · rw [ipl_node, ipl_node, size_delete'_eq]
      omega
    · exact ipl_deleteRoot'_le l k r

end Delete

section Shapes

/-- The shape of a tree: the tree with its keys forgotten. -/
def shape {α : Type*} (t : BTree α) : BTree Unit := t.map fun _ => ()

/-- Tree I of Eq. (13): the left chain, with the largest key at the root. -/
def shapeI : BTree Unit := node (node (node nil () nil) () nil) () nil

/-- Tree II of Eq. (13): the largest key at the root, the smallest key below it on the left, and the
middle key to the right of the smallest. -/
def shapeII : BTree Unit := node (node nil () (node nil () nil)) () nil

/-- Tree III of Eq. (13): the balanced tree. -/
def shapeIII : BTree Unit := node (node nil () nil) () (node nil () nil)

/-- Tree IV of Eq. (13): the smallest key at the root, the largest below it on the right, and the
middle key to the left of the largest. -/
def shapeIV : BTree Unit := node nil () (node (node nil () nil) () nil)

/-- Tree V of Eq. (13): the right chain. -/
def shapeV : BTree Unit := node nil () (node nil () (node nil () nil))

/-- The tree of Exercise 15. The list `p` is a permutation `a₁ a₂ a₃ a₄` of `1, 2, 3, 4`. Insert
`a₁, a₂, a₃` by Algorithm T, delete the key at place `i` of the list (`i = 0, 1, 2` stands for
`j = 1, 2, 3`) by Algorithm D, and insert `a₄` by Algorithm T. -/
def knottTree (p : List ℕ) (i : ℕ) : BTree ℕ :=
  (((ofList (p.take 3)).delete (p.getD i 0)).insert (p.getD 3 0))

/-- The cases of Exercise 15: the `4! * 3` pairs of a permutation and a place `i`. -/
def knottCases : List (List ℕ × ℕ) :=
  ((List.range' 1 4).flatMap fun a => (List.range' 1 4).flatMap fun b =>
    (List.range' 1 4).flatMap fun c => (List.range' 1 4).flatMap fun d =>
      if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then [[a, b, c, d]] else []).flatMap
    fun p => (List.range 3).map fun i => (p, i)

/-- The number of cases of Exercise 15 that give the shape `s`. -/
def knottCount (s : BTree Unit) : ℕ :=
  knottCases.countP fun q => decide (shape (knottTree q.1 q.2) = s)

end Shapes


end BTree

end TAOCP.S6_2_2
