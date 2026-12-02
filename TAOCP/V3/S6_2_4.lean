/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 6.2.4: Multiway trees

A multiway search tree of height `h` is the type `BT α h`, defined by recursion on `h`, so that
all the leaves lie on one level by construction. The type `BT α 0` has one element, the empty
leaf. A tree of `BT α (h + 1)` is one page: a chain `(c₁, k₁), (c₂, k₂), ..., (c_r, k_r)` of a
subtree and a key, followed by a last subtree. It has `r` keys and `r + 1` children. The number
`h` counts the levels of pages, so the `N + 1` empty leaves hang below level `h`. This `h` is the
number `l` of the book's bound (5), which the book reads off Figure 30 (three levels of pages, the
empty leaves below them).

The file defines the invariants of a B-tree of order `m`. A page other than the root has between
`⌈m / 2⌉` and `m` children (`Wf`), and the root has between `2` and `m` children (`WfRoot`). The
keys are listed in symmetric order by `keys`.

Proved about the shape:

* the number of leaves is one more than the number of keys (`keys_length_succ`);
* a B-tree of order `m` with `h + 1` levels of pages has at least `2 ⌈m / 2⌉ ^ h` leaves
  (`two_mul_pow_le_succ`, the bound (5)), so its number of levels is at most
  `1 + log_{⌈m / 2⌉} ((N + 1) / 2)` (`levels_le_logb`, the bound (6), and `levels_le_natLog`);
* at most `m ^ h` leaves (`leaves_le_pow`), so the height is at least `log_m (N + 1)`;
* the number of pages `P` satisfies `N + P ≤ m P` and `⌈m / 2⌉ P + 2 ≤ N + P + ⌈m / 2⌉`, that is
  `N ≤ (m - 1) P` and `N ≥ 1 + (⌈m / 2⌉ - 1)(P - 1)` (`keys_pages_le`, `keys_pages_ge`).

Searching (`search`) is proved correct on a tree with increasing keys (`search_iff`). Insertion
(`insert`) is the splitting algorithm without the overflow technique: a page that receives an
`m`-th key splits, and the middle key moves up to the parent. It is proved to keep the tree a
B-tree of order `m`, to keep the keys increasing, and to add exactly the new key
(`insert_valid`, `mem_keys_insert`). A tree built by repeated insertion is valid and holds exactly
the inserted keys (`build_valid`, `search_build`).

Left out: the overflow technique with two-way and three-way splitting, deletion and
concatenation, the storage utilization of random insertions, and the stored form of the nodes on
a disk. The exercises about the overflow technique and the page layout are not modelled.
-/

namespace TAOCP.S6_2_4

universe u

/-- A multiway tree of height `h` over keys of type `α`. The empty leaf has height `0`. A tree of
height `h + 1` is one page: a list of (subtree, key) pairs and a last subtree. All the subtrees of
a page have height `h`, so all the leaves are on one level. -/
abbrev BT (α : Type u) : ℕ → Type u
  | 0 => PUnit
  | h + 1 => List (BT α h × α) × BT α h

variable {α : Type u}

/-- The page with children `cs ++ [l]` and keys `ks`, where `cs` and `ks` are paired up. -/
def node {h : ℕ} (cs : List (BT α h)) (ks : List α) (l : BT α h) : BT α (h + 1) :=
  (cs.zip ks, l)

/-- A sum over the subtrees of a page. -/
def sumAux {β : Type u} (g : β → ℕ) : List (β × α) → β → ℕ
  | [], l => g l
  | (c, _) :: ps, l => g c + sumAux g ps l

/-- The keys of a page in symmetric order, given the keys of each subtree. -/
def keysAux {β : Type u} (g : β → List α) : List (β × α) → β → List α
  | [], l => g l
  | (c, k) :: ps, l => g c ++ k :: keysAux g ps l

/-- The keys of a tree in symmetric order. -/
def keys : (h : ℕ) → BT α h → List α
  | 0, _ => []
  | h + 1, (ps, l) => keysAux (keys h) ps l

/-- The number of empty leaves. -/
def leaves : (h : ℕ) → BT α h → ℕ
  | 0, _ => 1
  | h + 1, (ps, l) => sumAux (leaves h) ps l

/-- The number of pages. -/
def pages : (h : ℕ) → BT α h → ℕ
  | 0, _ => 0
  | h + 1, (ps, l) => 1 + sumAux (pages h) ps l

/-- The number of children of the top page (zero for a leaf). -/
def childCount : (h : ℕ) → BT α h → ℕ
  | 0, _ => 0
  | h + 1, (ps, _) => ps.length + 1

/-- A property holds for all subtrees of a page. -/
def AllC {β : Type u} (P : β → Prop) (ps : List (β × α)) (l : β) : Prop :=
  (∀ p ∈ ps, P p.1) ∧ P l

/-- A page with at most `m` children whose subtrees satisfy `P`. -/
def NodeOk {β : Type u} (m : ℕ) (P : β → Prop) (ps : List (β × α)) (l : β) : Prop :=
  ps.length + 1 ≤ m ∧ AllC P ps l

/-- A nonroot node of a B-tree of order `m`: every page has between `⌈m / 2⌉` and `m` children.
The ceiling `⌈m / 2⌉` is `(m + 1) / 2` in natural number division, which is exact. -/
def Wf (m : ℕ) : (h : ℕ) → BT α h → Prop
  | 0, _ => True
  | h + 1, (ps, l) => (m + 1) / 2 ≤ ps.length + 1 ∧ NodeOk m (Wf m h) ps l

/-- The page at the top has at most `m` children and all its subtrees are nonroot nodes. -/
def Ok (m : ℕ) : (h : ℕ) → BT α h → Prop
  | 0, _ => True
  | h + 1, (ps, l) => NodeOk m (Wf m h) ps l

/-- A root of a B-tree of order `m`: it has between `2` and `m` children, and the other pages
satisfy `Wf`. -/
def WfRoot (m : ℕ) : (h : ℕ) → BT α h → Prop
  | 0, _ => True
  | h + 1, (ps, l) => 2 ≤ ps.length + 1 ∧ NodeOk m (Wf m h) ps l

/-- A tree with increasing keys. -/
def Inc (l : List α) [LT α] : Prop := l.Pairwise (· < ·)

theorem wf_ok {m : ℕ} : ∀ (h : ℕ) (t : BT α h), Wf m h t → Ok m h t
  | 0, _, _ => trivial
  | _ + 1, (_, _), h => h.2

/-! ### Counting -/

theorem keysAux_length {β : Type u} (g : β → List α) (n : β → ℕ)
    (hn : ∀ c, (g c).length + 1 = n c) :
    ∀ (ps : List (β × α)) (l : β), (keysAux g ps l).length + 1 = sumAux n ps l
  | [], l => hn l
  | (c, k) :: ps, l => by
    have := keysAux_length g n hn ps l
    have := hn c
    simp only [keysAux, sumAux, List.length_append, List.length_cons]
    omega

theorem keysAux_length' {β : Type u} (g : β → List α) :
    ∀ (ps : List (β × α)) (l : β),
      (keysAux g ps l).length = ps.length + sumAux (fun c => (g c).length) ps l
  | [], l => by simp [keysAux, sumAux]
  | (c, k) :: ps, l => by
    have := keysAux_length' g ps l
    simp only [keysAux, sumAux, List.length_append, List.length_cons]
    omega

/-- The number of leaves is one more than the number of keys. -/
theorem keys_length_succ : ∀ (h : ℕ) (t : BT α h), (keys h t).length + 1 = leaves h t
  | 0, _ => by simp [keys, leaves]
  | h + 1, (ps, l) => keysAux_length (keys h) (leaves h) (keys_length_succ h) ps l

theorem sumAux_ge {β : Type u} (g : β → ℕ) (b : ℕ) :
    ∀ (ps : List (β × α)) (l : β), (∀ p ∈ ps, b ≤ g p.1) → b ≤ g l →
      (ps.length + 1) * b ≤ sumAux g ps l
  | [], l, _, hl => by simpa [sumAux] using hl
  | (c, k) :: ps, l, hp, hl => by
    have h1 := sumAux_ge g b ps l (fun p hp' => hp p (List.mem_cons_of_mem _ hp')) hl
    have h2 := hp (c, k) (List.mem_cons_self ..)
    simp only [sumAux, List.length_cons] at *
    nlinarith

theorem sumAux_le {β : Type u} (g : β → ℕ) (b : ℕ) :
    ∀ (ps : List (β × α)) (l : β), (∀ p ∈ ps, g p.1 ≤ b) → g l ≤ b →
      sumAux g ps l ≤ (ps.length + 1) * b
  | [], l, _, hl => by simpa [sumAux] using hl
  | (c, k) :: ps, l, hp, hl => by
    have h1 := sumAux_le g b ps l (fun p hp' => hp p (List.mem_cons_of_mem _ hp')) hl
    have h2 := hp (c, k) (List.mem_cons_self ..)
    simp only [sumAux, List.length_cons] at *
    nlinarith

/-- A nonroot node of height `h` has at least `⌈m / 2⌉ ^ h` leaves. -/
theorem pow_le_leaves {m : ℕ} :
    ∀ (h : ℕ) (t : BT α h), Wf m h t → ((m + 1) / 2) ^ h ≤ leaves h t
  | 0, _, _ => by simp [leaves]
  | h + 1, (ps, l), ⟨hd, _, hc, hl⟩ => by
    have := sumAux_ge (leaves h) (((m + 1) / 2) ^ h) ps l
      (fun p hp => pow_le_leaves h p.1 (hc p hp)) (pow_le_leaves h l hl)
    calc ((m + 1) / 2) ^ (h + 1) = ((m + 1) / 2) * ((m + 1) / 2) ^ h := by ring
      _ ≤ (ps.length + 1) * ((m + 1) / 2) ^ h := Nat.mul_le_mul_right _ hd
      _ ≤ _ := this

/-- A root of height `h + 1` has at least `2 ⌈m / 2⌉ ^ h` leaves. -/
theorem two_mul_pow_le_leaves {m : ℕ} (h : ℕ) (t : BT α (h + 1)) (ht : WfRoot m (h + 1) t) :
    2 * ((m + 1) / 2) ^ h ≤ leaves (h + 1) t := by
  obtain ⟨ps, l⟩ := t
  obtain ⟨h2, _, hc, hl⟩ := ht
  have := sumAux_ge (leaves h) (((m + 1) / 2) ^ h) ps l
    (fun p hp => pow_le_leaves h p.1 (hc p hp)) (pow_le_leaves h l hl)
  calc 2 * ((m + 1) / 2) ^ h ≤ (ps.length + 1) * ((m + 1) / 2) ^ h := Nat.mul_le_mul_right _ h2
    _ ≤ _ := this

/-- The bound (5): a B-tree of order `m` with `N` keys and `l = h + 1` levels of pages satisfies
`N + 1 ≥ 2 ⌈m / 2⌉ ^ (l - 1)`. -/
theorem two_mul_pow_le_succ {m : ℕ} (h : ℕ) (t : BT α (h + 1)) (ht : WfRoot m (h + 1) t) :
    2 * ((m + 1) / 2) ^ h ≤ (keys (h + 1) t).length + 1 := by
  rw [keys_length_succ]
  exact two_mul_pow_le_leaves h t ht

/-- The bound (6) with the natural logarithm: the number of levels `l = h + 1` of a B-tree of
order `m ≥ 3` with `N` keys satisfies `l ≤ 1 + ⌊log_{⌈m / 2⌉} ⌊(N + 1) / 2⌋⌋`. -/
theorem levels_le_natLog {m : ℕ} (hm : 3 ≤ m) (h : ℕ) (t : BT α (h + 1))
    (ht : WfRoot m (h + 1) t) :
    h + 1 ≤ 1 + Nat.log ((m + 1) / 2) (((keys (h + 1) t).length + 1) / 2) := by
  have h1 := two_mul_pow_le_succ h t ht
  have h2 : ((m + 1) / 2) ^ h ≤ ((keys (h + 1) t).length + 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    omega
  have := Nat.le_log_of_pow_le (by omega : 1 < (m + 1) / 2) h2
  omega

/-- The bound (6): the number of levels `l = h + 1` of a B-tree of order `m ≥ 3` with `N` keys
satisfies `l ≤ 1 + log_{⌈m / 2⌉} ((N + 1) / 2)`. -/
theorem levels_le_logb {m : ℕ} (hm : 3 ≤ m) (h : ℕ) (t : BT α (h + 1))
    (ht : WfRoot m (h + 1) t) :
    ((h + 1 : ℕ) : ℝ) ≤
      1 + Real.logb (((m + 1) / 2 : ℕ) : ℝ) ((((keys (h + 1) t).length + 1 : ℕ) : ℝ) / 2) := by
  have h1 := two_mul_pow_le_succ h t ht
  have hd : (1 : ℝ) < (((m + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 < (m + 1) / 2)
  have h2 : (((m + 1) / 2 : ℕ) : ℝ) ^ h ≤ (((keys (h + 1) t).length + 1 : ℕ) : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (by omega : ((m + 1) / 2) ^ h * 2 ≤ (keys (h + 1) t).length + 1)
  have hpos : (0 : ℝ) < (((keys (h + 1) t).length + 1 : ℕ) : ℝ) / 2 := by positivity
  have h3 : (h : ℝ) ≤ Real.logb (((m + 1) / 2 : ℕ) : ℝ)
      ((((keys (h + 1) t).length + 1 : ℕ) : ℝ) / 2) := by
    rw [Real.le_logb_iff_rpow_le hd hpos, Real.rpow_natCast]
    exact h2
  push_cast at h3 ⊢
  linarith

/-- The number of leaves of a tree with `h` levels of pages and at most `m` children per page is
at most `m ^ h`. -/
theorem leaves_le_pow {m : ℕ} :
    ∀ (h : ℕ) (t : BT α h), Ok m h t → leaves h t ≤ m ^ h
  | 0, _, _ => by simp [leaves]
  | h + 1, (ps, l), ⟨hle, hc, hl⟩ => by
    have := sumAux_le (leaves h) (m ^ h) ps l
      (fun p hp => leaves_le_pow h p.1 (wf_ok h _ (hc p hp))) (leaves_le_pow h l (wf_ok h _ hl))
    calc sumAux (leaves h) ps l ≤ (ps.length + 1) * m ^ h := this
      _ ≤ m * m ^ h := Nat.mul_le_mul_right _ hle
      _ = m ^ (h + 1) := by ring

/-- The pages hold at most `m - 1` keys each: `N ≤ (m - 1) P`, written without subtraction. -/
theorem keys_pages_le {m : ℕ} :
    ∀ (h : ℕ) (t : BT α h), Ok m h t → (keys h t).length + pages h t ≤ m * pages h t
  | 0, _, _ => by simp [keys, pages]
  | h + 1, (ps, l), ⟨hle, hc, hl⟩ => by
    have key : (keysAux (keys h) ps l).length = ps.length +
        sumAux (fun c => (keys h c).length) ps l := keysAux_length' _ ps l
    have : ∀ (ps : List (BT α h × α)) (l : BT α h), (∀ p ∈ ps, Ok m h p.1) → Ok m h l →
        sumAux (fun c => (keys h c).length) ps l + sumAux (pages h) ps l ≤
          m * sumAux (pages h) ps l := by
      intro ps
      induction ps with
      | nil =>
        intro l _ hl
        simpa [sumAux] using keys_pages_le h l hl
      | cons p ps ih =>
        intro l hp hl
        have h1 := ih l (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hl
        have h2 := keys_pages_le h p.1 (hp p (List.mem_cons_self ..))
        simp only [sumAux]
        nlinarith
    have h3 := this ps l (fun p hp => wf_ok h _ (hc p hp)) (wf_ok h _ hl)
    simp only [keys, pages, key]
    nlinarith

/-- Every nonroot node of a B-tree holds at least `⌈m / 2⌉ - 1` keys per page:
`(⌈m / 2⌉ - 1) P ≤ N`, written without subtraction. -/
theorem keys_pages_ge_wf {m : ℕ} :
    ∀ (h : ℕ) (t : BT α h), Wf m h t →
      ((m + 1) / 2) * pages h t ≤ (keys h t).length + pages h t
  | 0, _, _ => by simp [keys, pages]
  | h + 1, (ps, l), ⟨hd, hle, hc, hl⟩ => by
    have key : (keysAux (keys h) ps l).length = ps.length +
        sumAux (fun c => (keys h c).length) ps l := keysAux_length' _ ps l
    have : ∀ (ps : List (BT α h × α)) (l : BT α h), (∀ p ∈ ps, Wf m h p.1) → Wf m h l →
        ((m + 1) / 2) * sumAux (pages h) ps l ≤
          sumAux (fun c => (keys h c).length) ps l + sumAux (pages h) ps l := by
      intro ps
      induction ps with
      | nil =>
        intro l _ hl
        simpa [sumAux] using keys_pages_ge_wf h l hl
      | cons p ps ih =>
        intro l hp hl
        have h1 := ih l (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hl
        have h2 := keys_pages_ge_wf h p.1 (hp p (List.mem_cons_self ..))
        simp only [sumAux]
        nlinarith
    have h3 := this ps l hc hl
    simp only [keys, pages, key]
    nlinarith

/-- A B-tree of order `m` with `h + 1` levels of pages and `P` pages has `N` keys with
`N ≥ 1 + (⌈m / 2⌉ - 1)(P - 1)`. The statement `⌈m / 2⌉ P + 2 ≤ N + P + ⌈m / 2⌉` has no
subtraction. -/
theorem keys_pages_ge {m : ℕ} (h : ℕ) (t : BT α (h + 1)) (ht : WfRoot m (h + 1) t) :
    ((m + 1) / 2) * pages (h + 1) t + 2 ≤
      (keys (h + 1) t).length + pages (h + 1) t + (m + 1) / 2 := by
  obtain ⟨ps, l⟩ := t
  obtain ⟨h2, hle, hc, hl⟩ := ht
  have key : (keysAux (keys h) ps l).length = ps.length +
      sumAux (fun c => (keys h c).length) ps l := keysAux_length' _ ps l
  have : ∀ (ps : List (BT α h × α)) (l : BT α h), (∀ p ∈ ps, Wf m h p.1) → Wf m h l →
      ((m + 1) / 2) * sumAux (pages h) ps l ≤
        sumAux (fun c => (keys h c).length) ps l + sumAux (pages h) ps l := by
    intro ps
    induction ps with
    | nil =>
      intro l _ hl
      simpa [sumAux] using keys_pages_ge_wf h l hl
    | cons p ps ih =>
      intro l hp hl
      have h1 := ih l (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hl
      have h3 := keys_pages_ge_wf h p.1 (hp p (List.mem_cons_self ..))
      simp only [sumAux]
      nlinarith
  have h3 := this ps l hc hl
  simp only [keys, pages, key]
  nlinarith

/-! ### Searching -/

/-- Search among the subtrees of a page: `f` searches one subtree. -/
def searchAux [LinearOrder α] {β : Type u} (k : α) (f : β → Bool) : List (β × α) → β → Bool
  | [], l => f l
  | (c, key) :: ps, l => if k < key then f c else if k = key then true else searchAux k f ps l

/-- Search for `k`: at each page, go down the subtree between the two keys that surround `k`. -/
def search [LinearOrder α] (k : α) : (h : ℕ) → BT α h → Bool
  | 0, _ => false
  | h + 1, (ps, l) => searchAux k (search k h) ps l

theorem inc_cons_iff [LT α] {A R : List α} {key : α} :
    Inc (A ++ key :: R) ↔ Inc A ∧ Inc R ∧ (∀ a ∈ A, a < key) ∧ (∀ b ∈ R, key < b) ∧
      (∀ a ∈ A, ∀ b ∈ R, a < b) := by
  simp only [Inc, List.pairwise_append, List.pairwise_cons, List.mem_cons]
  constructor
  · rintro ⟨hA, ⟨hkR, hR⟩, hAR⟩
    exact ⟨hA, hR, fun a ha => hAR a ha key (Or.inl rfl), hkR,
      fun a ha b hb => hAR a ha b (Or.inr hb)⟩
  · rintro ⟨hA, hR, hAk, hkR, hAR⟩
    refine ⟨hA, ⟨hkR, hR⟩, ?_⟩
    rintro a ha b (rfl | hb)
    · exact hAk a ha
    · exact hAR a ha b hb

theorem searchAux_iff [LinearOrder α] {β : Type u} (k : α) (g : β → List α) (f : β → Bool)
    (hf : ∀ c, Inc (g c) → (f c = true ↔ k ∈ g c)) :
    ∀ (ps : List (β × α)) (l : β), Inc (keysAux g ps l) →
      (searchAux k f ps l = true ↔ k ∈ keysAux g ps l)
  | [], l, h => hf l h
  | (c, key) :: ps, l, h => by
    simp only [keysAux] at h ⊢
    obtain ⟨hA, hR, hAk, hkR, hAR⟩ := inc_cons_iff.1 h
    have ih := searchAux_iff k g f hf ps l hR
    simp only [searchAux, List.mem_append, List.mem_cons]
    by_cases h1 : k < key
    · rw [if_pos h1]
      rw [hf c hA]
      constructor
      · exact fun h => Or.inl h
      · rintro (h | rfl | h)
        · exact h
        · exact absurd h1 (lt_irrefl _)
        · exact absurd (hkR k (by simpa [keysAux] using h)) (not_lt.2 h1.le)
    · rw [if_neg h1]
      by_cases h2 : k = key
      · subst h2; simp
      · rw [if_neg h2, ih]
        constructor
        · exact fun h => Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact absurd (hAk k h) h1
          · exact absurd h h2
          · exact h

/-- Search is correct on a tree with increasing keys: it finds `k` exactly when `k` is one of the
keys. -/
theorem search_iff [LinearOrder α] (k : α) :
    ∀ (h : ℕ) (t : BT α h), Inc (keys h t) → (search k h t = true ↔ k ∈ keys h t)
  | 0, _, _ => by simp [search, keys]
  | h + 1, (ps, l), hi => searchAux_iff k (keys h) (search k h) (fun c hc => search_iff k h c hc)
      ps l hi

/-! ### Insertion with splitting -/

/-- The result of inserting into a tree of height `h`: either a tree of the same height, or two
trees with a key between them, when the top page had to split. -/
inductive Ins (α : Type u) (h : ℕ) : Type u where
  /-- The tree after the insertion, still of height `h`. -/
  | ok : BT α h → Ins α h
  /-- The top page split: left tree, the key that moves up, right tree. -/
  | split : BT α h → α → BT α h → Ins α h

/-- The keys of the result in symmetric order. -/
def Ins.flat {h : ℕ} : Ins α h → List α
  | .ok t => keys h t
  | .split a k b => keys h a ++ k :: keys h b

/-- The result consists of valid nonroot nodes. -/
def Ins.Wf (m : ℕ) {h : ℕ} : Ins α h → Prop
  | .ok t => TAOCP.S6_2_4.Wf m h t
  | .split a _ b => TAOCP.S6_2_4.Wf m h a ∧ TAOCP.S6_2_4.Wf m h b

variable [LinearOrder α]

/-- Insert `x` into the chain of a page: `f` inserts into a subtree. The result is the page
before splitting, which may have `m + 1` children. -/
def insAux (x : α) {h : ℕ} (f : BT α h → Ins α h) :
    List (BT α h × α) → BT α h → BT α (h + 1)
  | [], l =>
    match f l with
    | .ok l' => ([], l')
    | .split a k b => ([(a, k)], b)
  | (c, key) :: ps, l =>
    if x < key then
      match f c with
      | .ok c' => ((c', key) :: ps, l)
      | .split a k b => ((a, k) :: (b, key) :: ps, l)
    else if x = key then ((c, key) :: ps, l)
    else ((c, key) :: (insAux x f ps l).1, (insAux x f ps l).2)

/-- Split a page that has too many children: if it has at most `m` children it stays as it is.
Otherwise the key number `⌈m / 2⌉` moves up. The index `⌈m / 2⌉ - 1` is the length of the left
chain, and `⌈m / 2⌉ ≥ 1` as soon as `m ≥ 1`, so the subtraction does not truncate. -/
def fix (m : ℕ) {h : ℕ} : BT α (h + 1) → Ins α (h + 1)
  | (ps, l) =>
    if ps.length + 1 ≤ m then .ok (ps, l) else
      match ps.drop ((m + 1) / 2 - 1) with
      | [] => .ok (ps, l)
      | (c, k) :: R => .split (ps.take ((m + 1) / 2 - 1), c) k (R, l)

/-- Insertion of `x` into a tree of height `h` (Algorithm of the text, written as a pure
function). A leaf turns into a page with the single key `x`, which is returned as a split. -/
def ins (m : ℕ) (x : α) : (h : ℕ) → BT α h → Ins α h
  | 0, _ => .split PUnit.unit x PUnit.unit
  | h + 1, (ps, l) => fix m (insAux x (ins m x h) ps l)

/-- The tree after the insertion: the height grows by one when the root splits. -/
def Ins.toTree {h : ℕ} : Ins α h → (Σ h : ℕ, BT α h)
  | .ok t' => ⟨h, t'⟩
  | .split a k b => ⟨h + 1, ([(a, k)], b)⟩

/-- Insertion into a tree of any height: the height grows by one when the root splits. -/
def insert (m : ℕ) (x : α) : (Σ h : ℕ, BT α h) → (Σ h : ℕ, BT α h)
  | ⟨h, t⟩ => (ins m x h t).toTree

/-- The empty tree. -/
def empty : Σ h : ℕ, BT α h := ⟨0, PUnit.unit⟩

/-- The keys of a tree of any height. -/
def Tree.keys (T : Σ h : ℕ, BT α h) : List α := TAOCP.S6_2_4.keys T.1 T.2

/-- A B-tree of order `m` with increasing keys. -/
def Valid (m : ℕ) (T : Σ h : ℕ, BT α h) : Prop :=
  2 ≤ m ∧ WfRoot m T.1 T.2 ∧ Inc (Tree.keys T)

/-- The result of the insertion into a subtree leaves the page structure valid. -/
def InsOk (m : ℕ) {h : ℕ} (t : BT α h) : Ins α h → Prop
  | .ok t' => Ok m h t' ∧ childCount h t ≤ childCount h t'
  | .split a _ b => Wf m h a ∧ Wf m h b

theorem InsOk.wf {m h : ℕ} {t : BT α h} {r : Ins α h} (hw : Wf m h t) (hr : InsOk m t r) :
    r.Wf m := by
  cases h with
  | zero => cases r <;> simp [Ins.Wf, Wf]
  | succ h =>
    obtain ⟨ps, l⟩ := t
    cases r with
    | ok t' =>
      obtain ⟨hok, hcc⟩ := hr
      obtain ⟨ps', l'⟩ := t'
      exact ⟨le_trans hw.1 hcc, hok⟩
    | split a k b => exact hr

theorem inc_splice {A A' R : List α} {key x : α} (hx : x < key) (h : Inc (A ++ key :: R))
    (hA' : Inc A') (hmem : ∀ y ∈ A', y = x ∨ y ∈ A) : Inc (A' ++ key :: R) := by
  obtain ⟨hA, hR, hAk, hkR, hAR⟩ := inc_cons_iff.1 h
  refine inc_cons_iff.2 ⟨hA', hR, ?_, hkR, ?_⟩
  · intro a ha
    rcases hmem a ha with rfl | h1
    · exact hx
    · exact hAk a h1
  · intro a ha b hb
    rcases hmem a ha with rfl | h1
    · exact lt_trans hx (hkR b hb)
    · exact hAR a h1 b hb

theorem inc_step {A R R' : List α} {key x : α} (hx : key < x) (h : Inc (A ++ key :: R))
    (hR' : Inc R') (hmem : ∀ y ∈ R', y = x ∨ y ∈ R) : Inc (A ++ key :: R') := by
  obtain ⟨hA, hR, hAk, hkR, hAR⟩ := inc_cons_iff.1 h
  refine inc_cons_iff.2 ⟨hA, hR', hAk, ?_, ?_⟩
  · intro b hb
    rcases hmem b hb with rfl | h1
    · exact hx
    · exact hkR b h1
  · intro a ha b hb
    rcases hmem b hb with rfl | h1
    · exact lt_trans (hAk a ha) hx
    · exact hAR a ha b h1

theorem keysAux_append_cons {β : Type u} (g : β → List α) :
    ∀ (L : List (β × α)) (c : β) (k : α) (R : List (β × α)) (l : β),
      keysAux g (L ++ (c, k) :: R) l = keysAux g L c ++ k :: keysAux g R l
  | [], c, k, R, l => by simp [keysAux]
  | (c', k') :: L, c, k, R, l => by
    simp only [List.cons_append, keysAux]
    rw [keysAux_append_cons g L c k R l]
    simp

theorem allC_wf_snoc {β : Type u} {P : β → Prop} (ps : List (β × α)) (l : β) :
    AllC P ps l → ∀ p ∈ ps, P p.1 := fun h => h.1

/-- What `insAux` achieves: the new page has valid subtrees, increasing keys, exactly the old keys
and `x`, and one more child at most. -/
def AuxGood (m : ℕ) (x : α) {h : ℕ} (ps : List (BT α h × α)) (l : BT α h)
    (r : BT α (h + 1)) : Prop :=
  AllC (Wf m h) r.1 r.2 ∧ Inc (keysAux (keys h) r.1 r.2) ∧
    (∀ y, y ∈ keysAux (keys h) r.1 r.2 ↔ y = x ∨ y ∈ keysAux (keys h) ps l) ∧
    ps.length ≤ r.1.length ∧ r.1.length ≤ ps.length + 1

/-- The specification of `insAux`. -/
theorem insAux_spec (m : ℕ) (x : α) {h : ℕ} (f : BT α h → Ins α h)
    (hf : ∀ c, Wf m h c → Inc (keys h c) →
      (f c).Wf m ∧ Inc (f c).flat ∧ ∀ y, y ∈ (f c).flat ↔ y = x ∨ y ∈ keys h c) :
    ∀ (ps : List (BT α h × α)) (l : BT α h), AllC (Wf m h) ps l → Inc (keysAux (keys h) ps l) →
      AuxGood m x ps l (insAux x f ps l)
  | [], l, hw, hi => by
    obtain ⟨hwf, hinc, hmem⟩ := hf l hw.2 (by simpa [keysAux] using hi)
    cases hfl : f l with
    | ok l' =>
      rw [hfl] at hwf hinc hmem
      simp only [AuxGood, insAux, hfl, keysAux, AllC, Ins.flat, Ins.Wf] at *
      exact ⟨⟨by simp, hwf⟩, hinc, hmem, by simp, by simp⟩
    | split a k b =>
      rw [hfl] at hwf hinc hmem
      simp only [AuxGood, insAux, hfl, keysAux, AllC, Ins.flat, Ins.Wf] at *
      refine ⟨⟨by simpa using hwf.1, hwf.2⟩, hinc, hmem, by simp, by simp⟩
  | (c, key) :: ps, l, hw, hi => by
    have hwc : Wf m h c := hw.1 (c, key) (List.mem_cons_self ..)
    have hwps : AllC (Wf m h) ps l :=
      ⟨fun p hp => hw.1 p (List.mem_cons_of_mem _ hp), hw.2⟩
    simp only [keysAux] at hi
    obtain ⟨hA, hR, hAk, hkR, hAR⟩ := inc_cons_iff.1 hi
    by_cases h1 : x < key
    · obtain ⟨hwf, hinc, hmem⟩ := hf c hwc hA
      cases hfc : f c with
      | ok c' =>
        rw [hfc] at hwf hinc hmem
        simp only [Ins.flat, Ins.Wf] at hwf hinc hmem
        simp only [AuxGood, insAux, if_pos h1, hfc, keysAux, AllC, List.mem_cons]
        refine ⟨⟨?_, hw.2⟩, inc_splice h1 hi hinc (fun y hy => (hmem y).1 hy), ?_, by simp, by simp⟩
        · rintro p (rfl | hp)
          · exact hwf
          · exact hw.1 p (List.mem_cons_of_mem _ hp)
        · intro y
          simp only [List.mem_append, List.mem_cons, hmem y]
          tauto
      | split a k b =>
        rw [hfc] at hwf hinc hmem
        simp only [Ins.flat, Ins.Wf] at hwf hinc hmem
        have e : keys h a ++ k :: (keys h b ++ key :: keysAux (keys h) ps l) =
            (keys h a ++ k :: keys h b) ++ key :: keysAux (keys h) ps l := by simp
        simp only [AuxGood, insAux, if_pos h1, hfc, keysAux, AllC, List.mem_cons, e]
        refine ⟨⟨?_, hw.2⟩, inc_splice h1 hi hinc (fun y hy => (hmem y).1 hy), ?_, by simp, by simp⟩
        · rintro p (rfl | rfl | hp)
          · exact hwf.1
          · exact hwf.2
          · exact hw.1 p (List.mem_cons_of_mem _ hp)
        · intro y
          simp only [List.mem_append, List.mem_cons] at hmem ⊢
          have := hmem y
          tauto
    · by_cases h2 : x = key
      · subst h2
        simp only [AuxGood, insAux, if_neg h1, if_pos rfl, keysAux, AllC]
        refine ⟨hw, hi, ?_, by simp, by simp⟩
        intro y
        constructor
        · exact Or.inr
        · rintro (rfl | h)
          · exact List.mem_append_right _ (List.mem_cons_self ..)
          · exact h
      · have h3 : key < x := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)
        have hg := insAux_spec m x f hf ps l hwps hR
        have hAll := hg.1
        have hinc := hg.2.1
        have hmem := hg.2.2.1
        have hl1 := hg.2.2.2.1
        have hl2 := hg.2.2.2.2
        simp only [AuxGood, insAux, if_neg h1, if_neg h2, keysAux, AllC, List.length_cons]
        refine ⟨⟨?_, hAll.2⟩, inc_step h3 hi hinc (fun y hy => (hmem y).1 hy), ?_, by omega,
          by omega⟩
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact hwc
          · exact hAll.1 p hp
        · intro y
          simp only [List.mem_append, List.mem_cons]
          have := hmem y
          tauto
termination_by ps => ps.length

/-- What `fix` does to a page with at most `m + 1` children whose subtrees are valid. -/
theorem fix_spec (m : ℕ) (hm : 2 ≤ m) {h : ℕ} (ps : List (BT α h × α)) (l : BT α h)
    (hw : AllC (Wf m h) ps l) (hle : ps.length + 1 ≤ m + 1) :
    (fix m (ps, l)).flat = keysAux (keys h) ps l ∧
    (∀ t', fix m (ps, l) = .ok t' → t' = (ps, l) ∧ ps.length + 1 ≤ m) ∧
    (∀ a k b, fix m (ps, l) = .split a k b → Wf m (h + 1) a ∧ Wf m (h + 1) b) := by
  by_cases hc : ps.length + 1 ≤ m
  · simp only [fix, hc, if_true, Ins.flat]
    refine ⟨rfl, ?_, by simp⟩
    intro t' ht'
    cases ht'
    simp [hc]
  · have hlen : ps.length = m := by omega
    rcases hd : ps.drop ((m + 1) / 2 - 1) with _ | ⟨⟨c, k⟩, R⟩
    · exfalso
      have := List.drop_eq_nil_iff.1 hd
      omega
    · have hps : ps.take ((m + 1) / 2 - 1) ++ (c, k) :: R = ps := by
        rw [← hd]; exact List.take_append_drop _ ps
      have htl : (ps.take ((m + 1) / 2 - 1)).length = (m + 1) / 2 - 1 := by
        rw [List.length_take]; omega
      have hRl : R.length + 1 = ps.length - ((m + 1) / 2 - 1) := by
        have := congrArg List.length hd
        rw [List.length_drop] at this
        simpa using this.symm
      have hck : (c, k) ∈ ps := List.mem_of_mem_drop (by rw [hd]; exact List.mem_cons_self ..)
      simp only [fix, hc, if_false, hd, Ins.flat]
      refine ⟨?_, by simp, ?_⟩
      · conv_rhs => rw [← hps]
        rw [keysAux_append_cons]
        rfl
      · intro a k' b hab
        cases hab
        refine ⟨⟨by omega, by omega, ?_, hw.1 _ hck⟩, ⟨by omega, by omega, ?_, hw.2⟩⟩
        · intro p hp
          exact hw.1 p (List.mem_of_mem_take hp)
        · intro p hp
          refine hw.1 p (List.mem_of_mem_drop (i := (m + 1) / 2 - 1) ?_)
          rw [hd]
          exact List.mem_cons_of_mem _ hp

/-- The specification of `ins`. -/
theorem ins_spec {m : ℕ} (hm : 2 ≤ m) (x : α) :
    ∀ (h : ℕ) (t : BT α h), Ok m h t → Inc (keys h t) →
      InsOk m t (ins m x h t) ∧ Inc (ins m x h t).flat ∧
        ∀ y, y ∈ (ins m x h t).flat ↔ y = x ∨ y ∈ keys h t
  | 0, _, _, _ => by
    simp [ins, InsOk, Ins.flat, keys, Wf, Inc]
  | h + 1, (ps, l), ⟨hle, hall⟩, hi => by
    have hf : ∀ c, Wf m h c → Inc (keys h c) →
        (ins m x h c).Wf m ∧ Inc (ins m x h c).flat ∧
          ∀ y, y ∈ (ins m x h c).flat ↔ y = x ∨ y ∈ keys h c := fun c hc hic => by
      obtain ⟨h1, h2, h3⟩ := ins_spec hm x h c (wf_ok h c hc) hic
      exact ⟨h1.wf hc, h2, h3⟩
    have hA := insAux_spec m x (ins m x h) hf ps l hall hi
    have hdef : ins m x (h + 1) (ps, l) = fix m (insAux x (ins m x h) ps l) := rfl
    rw [hdef]
    generalize insAux x (ins m x h) ps l = raw at hA
    obtain ⟨ps', l'⟩ := raw
    obtain ⟨hAll, hinc, hmem, hl1, hl2⟩ := hA
    have hl2' : ps'.length ≤ ps.length + 1 := hl2
    obtain ⟨hflat, hok, hsplit⟩ := fix_spec m hm ps' l' hAll (by omega)
    refine ⟨?_, ?_, ?_⟩
    · cases hr : fix m (ps', l') with
      | ok t' =>
        obtain ⟨rfl, hle'⟩ := hok t' hr
        exact ⟨⟨hle', hAll⟩, by simpa [childCount] using hl1⟩
      | split a k b => exact hsplit a k b hr
    · rw [hflat]; exact hinc
    · intro y
      rw [hflat]
      exact hmem y

theorem wfRoot_ok {m : ℕ} : ∀ (h : ℕ) (t : BT α h), WfRoot m h t → Ok m h t
  | 0, _, _ => trivial
  | _ + 1, (_, _), h => h.2

/-- Insertion keeps a B-tree of order `m` a B-tree of order `m` with increasing keys, and adds
exactly the new key. -/
theorem insert_valid {m : ℕ} (x : α) (T : Σ h : ℕ, BT α h) (hv : Valid m T) :
    Valid m (insert m x T) ∧ ∀ y, y ∈ Tree.keys (insert m x T) ↔ y = x ∨ y ∈ Tree.keys T := by
  obtain ⟨h, t⟩ := T
  obtain ⟨hm, hroot, hinc⟩ := hv
  obtain ⟨hio, hincf, hmem⟩ := ins_spec hm x h t (wfRoot_ok h t hroot) hinc
  have e : insert m x ⟨h, t⟩ = (ins m x h t).toTree := rfl
  rw [e]
  cases hr : ins m x h t with
  | ok t' =>
    rw [hr] at hio hincf hmem
    simp only [InsOk, Ins.flat] at hio hincf hmem
    simp only [Ins.toTree, Valid, Tree.keys]
    refine ⟨⟨hm, ?_, hincf⟩, hmem⟩
    cases h with
    | zero => trivial
    | succ h =>
      obtain ⟨ps, l⟩ := t
      obtain ⟨ps', l'⟩ := t'
      exact ⟨le_trans hroot.1 hio.2, hio.1⟩
  | split a k b =>
    rw [hr] at hio hincf hmem
    simp only [InsOk, Ins.flat] at hio hincf hmem
    simp only [Ins.toTree, Valid, Tree.keys, keys, keysAux]
    refine ⟨⟨hm, ⟨le_refl _, by simpa using hm, ?_, hio.2⟩, by simpa using hincf⟩, ?_⟩
    · rintro p hp
      simp at hp
      subst hp
      exact hio.1
    · intro y
      simpa [Tree.keys] using hmem y

/-- Insertion adds exactly the new key. -/
theorem mem_keys_insert {m : ℕ} (x : α) (T : Σ h : ℕ, BT α h) (hv : Valid m T) (y : α) :
    y ∈ Tree.keys (insert m x T) ↔ y = x ∨ y ∈ Tree.keys T :=
  (insert_valid x T hv).2 y

/-- The empty tree is a B-tree of order `m` for `m ≥ 2`. -/
theorem valid_empty {m : ℕ} (hm : 2 ≤ m) : Valid m (empty : Σ h : ℕ, BT α h) :=
  ⟨hm, trivial, by simp [Tree.keys, empty, keys, Inc]⟩

/-- The tree obtained by inserting the keys of a list one after another into the empty tree. -/
def build (m : ℕ) (l : List α) : Σ h : ℕ, BT α h :=
  l.foldl (fun T x => insert m x T) empty

/-- A B-tree built by insertions is a B-tree of order `m`, and its keys are those of the list. -/
theorem build_valid {m : ℕ} (hm : 2 ≤ m) :
    ∀ l : List α, Valid m (build m l) ∧ ∀ y, y ∈ Tree.keys (build m l) ↔ y ∈ l := by
  intro l
  induction l using List.reverseRecOn with
  | nil => exact ⟨valid_empty hm, by simp [build, Tree.keys, empty, keys]⟩
  | append_singleton l x ih =>
    have e : build m (l ++ [x]) = insert m x (build m l) := by simp [build]
    rw [e]
    refine ⟨(insert_valid x _ ih.1).1, fun y => ?_⟩
    rw [mem_keys_insert x _ ih.1, ih.2]
    simp [or_comm]

/-- A search in a tree built by insertions finds exactly the inserted keys. -/
theorem search_build {m : ℕ} (hm : 2 ≤ m) (l : List α) (k : α) :
    search k (build m l).1 (build m l).2 = true ↔ k ∈ l := by
  obtain ⟨hv, hmem⟩ := build_valid hm l
  rw [search_iff k _ _ hv.2.2]
  exact hmem k

end TAOCP.S6_2_4
