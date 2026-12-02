/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 6.3: Digital searching

Keys are lists of digits over an alphabet `α` (bits when `α = Bool`). Two structures are built.

A trie (`Trie`, Algorithm T) has null links, leaves that hold a whole key, and nodes with one link for each digit. A search for the key `k` uses the digits of `k` from the left (`Trie.search`). Insertion (`Trie.ins`) puts the new key in the first null link on its path, and when it meets a leaf it pushes the two keys down until their digits differ (`Trie.split`). The trie stays well formed (`Trie.WF`: every key below the path `p` begins with `p`, and every node has a key below it). The file proves that a search finds exactly the keys of the trie (`Trie.search_iff`), that insertion adds exactly the new key (`Trie.keys_ins`, `Trie.wf_ins`) when no key of the file is a prefix of another (`PrefixFree`), that a trie built from a prefix-free list of keys finds exactly those keys (`Trie.search_ofList`), and that the depth of the trie is at most the longest key length (`Trie.depth_le`).

A digital search tree (`Dst`, Algorithm D) keeps a key in every node, and the bits of the search argument choose the branch (`Dst.search`, `Dst.ins`). It is proved correct in the same way (`Dst.search_iff`, `Dst.keys_ins`, `Dst.wf_ins`, `Dst.search_ofList`). A search for `k` inspects at most `k.length + 1` nodes (`Dst.cost_le`), and a tree whose keys have at most `n` bits has at most `n + 1` levels (`Dst.height_le`). The variant of exercise 6.3-8, where the argument itself is shifted and nodes store the unused bits, is proved correct for keys of equal length (`Dst.searchS_ofList`).

Left out: the mean costs of the section, Patricia, and the memory layouts of the programs.
-/

namespace TAOCP.S6_3

/-- The keys of a set have the property that no key is a proper prefix of another key. -/
def PrefixFree {α : Type*} (S : Set (List α)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x <+: y → x = y

section Aux

variable {α : Type*}

theorem not_prefix_nil_snoc (p : List α) (c : α) : ¬ (p ++ [c]) <+: p := fun h => by
  have := h.length_le
  simp at this

theorem snoc_prefix_cons {p r : List α} {c d : α} (h : (p ++ [c]) <+: p ++ d :: r) : c = d := by
  have := (List.prefix_append_right_inj p).1 h
  exact (List.cons_prefix_cons.1 this).1

theorem pf_hyp {S : Set (List α)} (h : PrefixFree S) {x y : List α} (hx : x ∈ S) (hy : y ∈ S)
    (hne : y ≠ x) : ¬ y <+: x ∧ ¬ x <+: y :=
  ⟨fun hp => hne (h y hy x hx hp), fun hp => hne (h x hx y hy hp).symm⟩

end Aux

/-! ### Tries (Algorithm T) -/

/-- A trie over an alphabet `α`: a null link, a leaf with a whole key, or a node with a link for each digit. -/
inductive Trie (α : Type*) where
  | null : Trie α
  | leaf : List α → Trie α
  | node : (α → Trie α) → Trie α

namespace Trie

variable {α : Type*}

/-- The set of keys stored in a trie. -/
def keys : Trie α → Set (List α)
  | null => ∅
  | leaf x => {x}
  | node f => {x | ∃ a, x ∈ keys (f a)}

/-- A trie is well formed at the path `p`: each leaf under `p` holds a key that begins with `p`, and each node has at least one key below it. -/
def WF : Trie α → List α → Prop
  | null, _ => True
  | leaf x, p => p <+: x
  | node f, p => (∀ a, WF (f a) (p ++ [a])) ∧ ∃ a, ∃ x, x ∈ keys (f a)

/-- Search for the key `k`, when the digits `r` of `k` are still unused. A node whose digits are used up fails. -/
def search [DecidableEq α] : Trie α → List α → List α → Bool
  | null, _, _ => false
  | leaf x, k, _ => decide (x = k)
  | node _, _, [] => false
  | node f, k, a :: r => search (f a) k r

/-- Two different keys `x` and `k`, whose unused digits are `xs` and `ks`, are pushed down until their digits differ. -/
def split [DecidableEq α] (x k : List α) : List α → List α → Trie α
  | a :: xs, b :: ks =>
    if a = b then node (Function.update (fun _ => null) a (split x k xs ks))
    else node (Function.update (Function.update (fun _ => null) a (leaf x)) b (leaf k))
  | _, _ => leaf x

/-- Insert the key `k` at the path `p`, when the digits `r` of `k` are still unused. -/
def ins [DecidableEq α] (k : List α) : Trie α → List α → List α → Trie α
  | null, _, _ => leaf k
  | leaf x, p, r => if x = k then leaf x else split x k (x.drop p.length) r
  | node f, _, [] => node f
  | node f, p, a :: r => node (Function.update f a (ins k (f a) (p ++ [a]) r))

/-- Search for a key from the root. -/
def find [DecidableEq α] (t : Trie α) (k : List α) : Bool := search t k k

/-- Insert a key at the root. -/
def insert [DecidableEq α] (t : Trie α) (k : List α) : Trie α := ins k t [] k

/-- The trie built by inserting the keys of a list from the left. -/
def ofList [DecidableEq α] (l : List (List α)) : Trie α := l.foldl insert null

/-- The number of levels of nodes of a trie. -/
def depth [Fintype α] : Trie α → ℕ
  | null => 0
  | leaf _ => 0
  | node f => 1 + Finset.univ.sup (fun a => depth (f a))

theorem keys_prefix : ∀ (t : Trie α) (p : List α), WF t p → ∀ x ∈ keys t, p <+: x
  | null, _, _, x, hx => by simp [keys] at hx
  | leaf y, _, h, x, hx => by simp [keys] at hx; subst hx; exact h
  | node f, p, h, x, hx => by
    obtain ⟨a, ha⟩ := hx
    exact (List.prefix_append p [a]).trans (keys_prefix (f a) _ (h.1 a) x ha)

theorem search_iff [DecidableEq α] : ∀ (t : Trie α) (p r k : List α), WF t p → k = p ++ r →
    (search t k r = true ↔ k ∈ keys t)
  | null, _, _, _, _, _ => by simp [search, keys]
  | leaf x, _, _, k, _, _ => by simp [search, keys, eq_comm]
  | node f, p, [], k, h, hk => by
    subst hk
    simp only [search, Bool.false_eq_true, false_iff]
    rintro ⟨a, ha⟩
    exact not_prefix_nil_snoc p a (by simpa using keys_prefix _ _ (h.1 a) _ ha)
  | node f, p, a :: r, k, h, hk => by
    have ih := search_iff (f a) (p ++ [a]) r k (h.1 a) (by simp [hk])
    simp only [search]
    rw [ih]
    constructor
    · intro hh; exact ⟨a, hh⟩
    · rintro ⟨b, hb⟩
      have hb' := keys_prefix _ _ (h.1 b) _ hb
      have : b = a := by subst hk; exact snoc_prefix_cons hb'
      subst this; exact hb

theorem keys_nonempty_of_wf [DecidableEq α] : ∀ (t : Trie α) (p : List α), WF t p →
    t ≠ null → ∃ x, x ∈ keys t
  | null, _, _, h => absurd rfl h
  | leaf x, _, _, _ => ⟨x, by simp [keys]⟩
  | node f, _, h, _ => by
    obtain ⟨a, x, hx⟩ := h.2
    exact ⟨x, a, hx⟩

theorem split_spec [DecidableEq α] : ∀ (xs ks p : List α) (x k : List α), p ++ xs = x → p ++ ks = k →
    x ≠ k → ¬ x <+: k → ¬ k <+: x →
    WF (split x k xs ks) p ∧ keys (split x k xs ks) = {x, k}
  | [], ks, p, x, k, hx, hk, _, hxk, _ => by
    exact absurd ⟨ks, by simp [hk, hx.symm]⟩ hxk
  | a :: xs, [], p, x, k, hx, hk, _, _, hkx => by
    exact absurd ⟨a :: xs, by simp [hk.symm, hx.symm]⟩ hkx
  | a :: xs, b :: ks, p, x, k, hx, hk, hne, hxk, hkx => by
    by_cases hab : a = b
    · subst hab
      obtain ⟨ih1, ih2⟩ := split_spec xs ks (p ++ [a]) x k (by simpa using hx) (by simpa using hk)
        hne hxk hkx
      simp only [split, ite_true]
      refine ⟨⟨fun c => ?_, a, x, ?_⟩, ?_⟩
      · by_cases hc : c = a
        · subst hc; simpa using ih1
        · simp [Function.update_apply, hc, WF]
      · simp [ih2]
      · ext y
        constructor
        · rintro ⟨c, hc⟩
          by_cases hca : c = a
          · subst hca; simpa [ih2] using hc
          · simp [Function.update_apply, hca, keys] at hc
        · intro hy
          exact ⟨a, by simpa [ih2] using hy⟩
    · simp only [split, hab, ite_false]
      have hxa : (p ++ [a]) <+: x := ⟨xs, by simp [hx.symm]⟩
      have hkb : (p ++ [b]) <+: k := ⟨ks, by simp [hk.symm]⟩
      refine ⟨⟨fun c => ?_, a, x, ?_⟩, ?_⟩
      · by_cases hc : c = b
        · subst hc; simp [Function.update_apply, WF, hkb, hab]
        · by_cases hc' : c = a
          · subst hc'; simp [Function.update_apply, WF, hxa, hc]
          · simp [Function.update_apply, hc, hc', WF]
      · simp [Function.update_apply, hab, keys]
      · ext y
        constructor
        · rintro ⟨c, hc⟩
          by_cases hcb : c = b
          · subst hcb; simp [Function.update_apply, keys] at hc; simp [hc]
          · by_cases hca : c = a
            · subst hca; simp [Function.update_apply, hcb, keys] at hc; simp [hc]
            · simp [Function.update_apply, hca, hcb, keys] at hc
        · intro hy
          rcases hy with rfl | rfl
          · exact ⟨a, by simp [Function.update_apply, hab, keys]⟩
          · exact ⟨b, by simp [Function.update_apply, keys]⟩

theorem ins_spec [DecidableEq α] : ∀ (t : Trie α) (p r k : List α), WF t p → k = p ++ r →
    (∀ x ∈ keys t, x ≠ k → ¬ x <+: k ∧ ¬ k <+: x) →
    WF (ins k t p r) p ∧ keys (ins k t p r) = keys t ∪ {k}
  | null, p, r, k, _, hk, _ => by
    refine ⟨?_, by simp [ins, keys]⟩
    simp only [ins, WF]
    exact ⟨r, hk.symm⟩
  | leaf x, p, r, k, h, hk, hyp => by
    by_cases hxk : x = k
    · subst hxk; simp [ins, WF, keys, h]
    · have hx : p ++ x.drop p.length = x := List.prefix_iff_eq_append.1 h
      obtain ⟨hp1, hp2⟩ := hyp x (by simp [keys]) hxk
      have := split_spec (x.drop p.length) r p x k hx hk.symm hxk hp1 hp2
      simp only [ins, hxk, ite_false]
      refine ⟨this.1, ?_⟩
      rw [this.2]; ext y; simp [keys]; tauto
  | node f, p, [], k, h, hk, hyp => by
    exfalso
    obtain ⟨a, x, hx⟩ := h.2
    have hpx : p <+: x := (List.prefix_append p [a]).trans (keys_prefix _ _ (h.1 a) x hx)
    have hxk : x ≠ k := by
      rintro rfl
      exact not_prefix_nil_snoc p a (by simpa [hk] using keys_prefix _ _ (h.1 a) _ hx)
    exact (hyp x ⟨a, hx⟩ hxk).2 (by simpa [hk] using hpx)
  | node f, p, a :: r, k, h, hk, hyp => by
    have hsub : ∀ x ∈ keys (f a), x ≠ k → ¬ x <+: k ∧ ¬ k <+: x :=
      fun x hx => hyp x ⟨a, hx⟩
    obtain ⟨ih1, ih2⟩ := ins_spec (f a) (p ++ [a]) r k (h.1 a) (by simp [hk]) hsub
    simp only [ins]
    refine ⟨⟨fun c => ?_, a, k, ?_⟩, ?_⟩
    · by_cases hc : c = a
      · subst hc; simpa using ih1
      · simpa [Function.update_apply, hc] using h.1 c
    · simp [ih2]
    · ext y
      constructor
      · rintro ⟨c, hc⟩
        by_cases hca : c = a
        · subst hca
          simp only [Function.update_self, ih2] at hc
          rcases hc with hc | hc
          · exact Or.inl ⟨c, hc⟩
          · exact Or.inr hc
        · simp only [Function.update_of_ne hca] at hc
          exact Or.inl ⟨c, hc⟩
      · rintro (⟨c, hc⟩ | hy)
        · by_cases hca : c = a
          · subst hca; exact ⟨c, by simp [ih2, hc]⟩
          · exact ⟨c, by simpa [Function.update_of_ne hca] using hc⟩
        · have hy' : y = k := hy
          exact ⟨a, by simp [ih2, hy']⟩

theorem search_find_iff [DecidableEq α] (t : Trie α) (h : WF t []) (k : List α) :
    find t k = true ↔ k ∈ keys t :=
  search_iff t [] k k h (by simp)

theorem wf_ins [DecidableEq α] (t : Trie α) (h : WF t []) (k : List α)
    (hp : PrefixFree (keys t ∪ {k})) : WF (insert t k) [] :=
  (ins_spec t [] k k h (by simp) fun x hx hne =>
    pf_hyp hp (Or.inr rfl) (Or.inl hx) hne).1

theorem keys_ins [DecidableEq α] (t : Trie α) (h : WF t []) (k : List α)
    (hp : PrefixFree (keys t ∪ {k})) : keys (insert t k) = keys t ∪ {k} :=
  (ins_spec t [] k k h (by simp) fun x hx hne =>
    pf_hyp hp (Or.inr rfl) (Or.inl hx) hne).2

theorem ofList_spec [DecidableEq α] : ∀ (l : List (List α)) (t : Trie α), WF t [] →
    PrefixFree (keys t ∪ {x | x ∈ l}) →
    WF (l.foldl insert t) [] ∧ keys (l.foldl insert t) = keys t ∪ {x | x ∈ l}
  | [], t, h, _ => by simp [h]
  | k :: l, t, h, hp => by
    have hp1 : PrefixFree (keys t ∪ {k}) := fun x hx y hy =>
      hp x (by rcases hx with hx | hx <;> simp_all) y (by rcases hy with hy | hy <;> simp_all)
    have e : keys (insert t k) ∪ {x | x ∈ l} = keys t ∪ {x | x ∈ k :: l} := by
      rw [keys_ins t h k hp1]; ext y; simp; tauto
    obtain ⟨h1, h2⟩ := ofList_spec l (insert t k) (wf_ins t h k hp1) (by rw [e]; exact hp)
    simp only [List.foldl_cons]
    exact ⟨h1, by rw [h2, e]⟩

/-- A trie built from a list of keys, no one a prefix of another, is well formed. -/
theorem wf_ofList [DecidableEq α] (l : List (List α)) (hp : PrefixFree {x | x ∈ l}) :
    WF (ofList l) [] := by
  have := (ofList_spec l null trivial (by simpa [keys] using hp)).1
  exact this

/-- The keys of a trie built from a list of keys, no one a prefix of another, are the keys of the list. -/
theorem keys_ofList [DecidableEq α] (l : List (List α)) (hp : PrefixFree {x | x ∈ l}) :
    keys (ofList l) = {x | x ∈ l} := by
  have := (ofList_spec l null trivial (by simpa [keys] using hp)).2
  simpa [keys, ofList] using this

/-- Search in a trie built from a prefix-free list of keys finds exactly the keys of the list. -/
theorem search_ofList [DecidableEq α] (l : List (List α)) (hp : PrefixFree {x | x ∈ l})
    (k : List α) : find (ofList l) k = true ↔ k ∈ l := by
  rw [search_find_iff _ (wf_ofList l hp), keys_ofList l hp]; rfl

theorem depth_zero_of_no_keys [DecidableEq α] [Fintype α] :
    ∀ (t : Trie α) (p : List α), WF t p → (¬ ∃ x, x ∈ keys t) → depth t = 0
  | null, _, _, _ => rfl
  | leaf x, _, _, h => absurd ⟨x, by simp [keys]⟩ h
  | node f, _, h, hn => absurd (by obtain ⟨a, x, hx⟩ := h.2; exact ⟨x, a, hx⟩) hn

/-- The depth of a trie is at most the longest key length `n`, counting from a node at the path `p`. -/
theorem depth_le_aux [DecidableEq α] [Fintype α] (n : ℕ) :
    ∀ (t : Trie α) (p : List α), WF t p → (∀ x ∈ keys t, x.length ≤ n) → (∃ x, x ∈ keys t) →
      depth t + p.length ≤ n
  | null, _, _, _, ⟨x, hx⟩ => by simp [keys] at hx
  | leaf x, p, h, hn, _ => by
    have := h.length_le
    have := hn x (by simp [keys])
    simp [depth]; omega
  | node f, p, h, hn, _ => by
    obtain ⟨a0, x0, hx0⟩ := h.2
    have h0 := (keys_prefix _ _ (h.1 a0) x0 hx0).length_le
    have h1 := hn x0 ⟨a0, hx0⟩
    simp only [List.length_append, List.length_singleton] at h0
    have hb : ∀ b, depth (f b) + (p.length + 1) ≤ n := by
      intro b
      by_cases hex : ∃ x, x ∈ keys (f b)
      · have := depth_le_aux n (f b) (p ++ [b]) (h.1 b) (fun x hx => hn x ⟨b, hx⟩) hex
        simpa using this
      · rw [depth_zero_of_no_keys _ _ (h.1 b) hex]; omega
    have : Finset.univ.sup (fun b => depth (f b)) ≤ n - (p.length + 1) :=
      Finset.sup_le fun b _ => by have := hb b; omega
    simp only [depth]
    omega

/-- The depth of a trie is at most the length of the longest key. -/
theorem depth_le [DecidableEq α] [Fintype α] (n : ℕ) (t : Trie α) (h : WF t [])
    (hn : ∀ x ∈ keys t, x.length ≤ n) : depth t ≤ n := by
  by_cases hex : ∃ x, x ∈ keys t
  · simpa using depth_le_aux n t [] h hn hex
  · rw [depth_zero_of_no_keys t [] h hex]; exact Nat.zero_le _

end Trie

/-! ### Digital search trees (Algorithm D) -/

/-- A binary digital search tree: every node holds a key, and the bits of a key choose the branch. -/
inductive Dst where
  | nil : Dst
  | node : List Bool → Dst → Dst → Dst
  deriving DecidableEq

namespace Dst

/-- The set of keys of a tree. -/
def keys : Dst → Set (List Bool)
  | nil => ∅
  | node x l r => {x} ∪ keys l ∪ keys r

/-- A tree is well formed at the path `p`: the key of a node at the path `p` begins with `p`. -/
def WF : Dst → List Bool → Prop
  | nil, _ => True
  | node x l r, p => p <+: x ∧ WF l (p ++ [false]) ∧ WF r (p ++ [true])

/-- The branch for the bit `b`: left for `0` and right for `1`. -/
def child (b : Bool) (l r : Dst) : Dst := if b then r else l

/-- Search for `k`, when the bits `r` of `k` are still unused (steps D2 to D4). -/
def search (k : List Bool) : Dst → List Bool → Bool
  | nil, _ => false
  | node x l rr, r =>
    if x = k then true else
      match r with
      | [] => false
      | b :: r' => search k (child b l rr) r'

/-- The number of nodes inspected by the search. -/
def cost (k : List Bool) : Dst → List Bool → ℕ
  | nil, _ => 0
  | node x l rr, r =>
    if x = k then 1 else
      match r with
      | [] => 1
      | b :: r' => 1 + cost k (child b l rr) r'

/-- Insert `k`, when the bits `r` of `k` are still unused (step D5). Nothing is inserted if `k` is present. -/
def ins (k : List Bool) : Dst → List Bool → Dst
  | nil, _ => node k nil nil
  | node x l rr, r =>
    if x = k then node x l rr else
      match r with
      | [] => node x l rr
      | b :: r' => if b then node x l (ins k rr r') else node x (ins k l r') rr

/-- The number of levels of a tree. -/
def height : Dst → ℕ
  | nil => 0
  | node _ l r => 1 + max (height l) (height r)

/-- The number of nodes of a tree. -/
def size : Dst → ℕ
  | nil => 0
  | node _ l r => 1 + size l + size r

/-- The internal path length: the sum of the depths of the nodes, with the root at depth `0`. -/
def ipl : Dst → ℕ
  | nil => 0
  | node _ l r => size l + size r + ipl l + ipl r

/-- The tree built by inserting the keys of a list from the left. -/
def ofList (l : List (List Bool)) : Dst := l.foldl (fun t k => ins k t k) nil

theorem keys_prefix : ∀ (t : Dst) (p : List Bool), WF t p → ∀ x ∈ keys t, p <+: x
  | nil, _, _, x, hx => by simp [keys] at hx
  | node y l r, p, h, x, hx => by
    simp only [keys, Set.mem_union, Set.mem_singleton_iff] at hx
    rcases hx with (hx | hx) | hx
    · subst hx; exact h.1
    · exact (List.prefix_append p [false]).trans (keys_prefix l _ h.2.1 x hx)
    · exact (List.prefix_append p [true]).trans (keys_prefix r _ h.2.2 x hx)

theorem search_iff : ∀ (t : Dst) (p r k : List Bool), WF t p → k = p ++ r →
    (search k t r = true ↔ k ∈ keys t)
  | nil, _, _, _, _, _ => by simp [search, keys]
  | node x l rr, p, r, k, h, hk => by
    by_cases hx : x = k
    · have e : search k (node x l rr) r = true := by
        simp [search.eq_def, hx]
      rw [e]; simp [keys, hx]
    · cases r with
      | nil =>
        subst hk
        simp only [search, hx, ite_false, Bool.false_eq_true, false_iff, keys, Set.mem_union,
          Set.mem_singleton_iff, not_or]
        refine ⟨⟨fun e => hx e.symm, fun hh => ?_⟩, fun hh => ?_⟩
        · exact not_prefix_nil_snoc p false (by simpa using keys_prefix _ _ h.2.1 _ hh)
        · exact not_prefix_nil_snoc p true (by simpa using keys_prefix _ _ h.2.2 _ hh)
      | cons b r' =>
        cases b
        · have ih := search_iff l (p ++ [false]) r' k h.2.1 (by simp [hk])
          have hr : k ∉ keys rr := fun hh => by
            have := snoc_prefix_cons (hk ▸ keys_prefix _ _ h.2.2 _ hh)
            simp at this
          simp only [search, hx, ite_false, child, Bool.false_eq_true, ih, keys,
            Set.mem_union, Set.mem_singleton_iff]
          tauto
        · have ih := search_iff rr (p ++ [true]) r' k h.2.2 (by simp [hk])
          have hl : k ∉ keys l := fun hh => by
            have := snoc_prefix_cons (hk ▸ keys_prefix _ _ h.2.1 _ hh)
            simp at this
          simp only [search, hx, ite_false, child, ite_true, ih, keys,
            Set.mem_union, Set.mem_singleton_iff]
          tauto

/-- A search for `k` inspects at most `k.length + 1` nodes (the bits of `k` are used one at a time). -/
theorem cost_le (k : List Bool) : ∀ (t : Dst) (r : List Bool), cost k t r ≤ r.length + 1
  | nil, _ => by simp [cost]
  | node x l rr, r => by
    by_cases hx : x = k
    · have e : cost k (node x l rr) r = 1 := by
        simp [cost.eq_def, hx]
      rw [e]; omega
    · cases r with
      | nil => simp [cost, hx]
      | cons b r' =>
        have := cost_le k (child b l rr) r'
        simp only [cost, hx, ite_false, List.length_cons]
        omega

theorem ins_spec : ∀ (t : Dst) (p r k : List Bool), WF t p → k = p ++ r →
    (∀ x ∈ keys t, x ≠ k → ¬ x <+: k ∧ ¬ k <+: x) →
    WF (ins k t r) p ∧ keys (ins k t r) = keys t ∪ {k}
  | nil, p, r, k, _, hk, _ => by
    refine ⟨?_, by simp [ins, keys]⟩
    simp only [ins, WF]
    exact ⟨⟨r, hk.symm⟩, trivial, trivial⟩
  | node x l rr, p, r, k, h, hk, hyp => by
    by_cases hx : x = k
    · subst hx
      simp only [ins, ite_true]
      refine ⟨h, ?_⟩
      ext y; simp [keys] <;> tauto
    · cases r with
      | nil =>
        exfalso
        have hxk := (hyp x (by simp [keys]) hx).2
        exact hxk (by simpa [hk] using h.1)
      | cons b r' =>
        cases b
        · obtain ⟨ih1, ih2⟩ := ins_spec l (p ++ [false]) r' k h.2.1 (by simp [hk])
            (fun y hy => hyp y (by simp [keys, hy]))
          simp only [ins, hx, ite_false, Bool.false_eq_true]
          refine ⟨⟨h.1, ih1, h.2.2⟩, ?_⟩
          ext y; simp [keys, ih2] <;> tauto
        · obtain ⟨ih1, ih2⟩ := ins_spec rr (p ++ [true]) r' k h.2.2 (by simp [hk])
            (fun y hy => hyp y (by simp [keys, hy]))
          simp only [ins, hx, ite_false, ite_true]
          refine ⟨⟨h.1, h.2.1, ih1⟩, ?_⟩
          ext y; simp [keys, ih2] <;> tauto

theorem wf_ins (t : Dst) (h : WF t []) (k : List Bool) (hp : PrefixFree (keys t ∪ {k})) :
    WF (ins k t k) [] :=
  (ins_spec t [] k k h (by simp) fun x hx hne =>
    pf_hyp hp (Or.inr rfl) (Or.inl hx) hne).1

theorem keys_ins (t : Dst) (h : WF t []) (k : List Bool) (hp : PrefixFree (keys t ∪ {k})) :
    keys (ins k t k) = keys t ∪ {k} :=
  (ins_spec t [] k k h (by simp) fun x hx hne =>
    pf_hyp hp (Or.inr rfl) (Or.inl hx) hne).2

theorem ofList_spec : ∀ (l : List (List Bool)) (t : Dst), WF t [] →
    PrefixFree (keys t ∪ {x | x ∈ l}) →
    WF (l.foldl (fun t k => ins k t k) t) [] ∧
      keys (l.foldl (fun t k => ins k t k) t) = keys t ∪ {x | x ∈ l}
  | [], t, h, _ => by simp [h]
  | k :: l, t, h, hp => by
    have hp1 : PrefixFree (keys t ∪ {k}) := fun x hx y hy =>
      hp x (by rcases hx with hx | hx <;> simp_all) y (by rcases hy with hy | hy <;> simp_all)
    have e : keys (ins k t k) ∪ {x | x ∈ l} = keys t ∪ {x | x ∈ k :: l} := by
      rw [keys_ins t h k hp1]; ext y; simp; tauto
    obtain ⟨h1, h2⟩ := ofList_spec l (ins k t k) (wf_ins t h k hp1) (by rw [e]; exact hp)
    simp only [List.foldl_cons]
    exact ⟨h1, by rw [h2, e]⟩

/-- A tree built from a list of keys, no one a prefix of another, is well formed. -/
theorem wf_ofList (l : List (List Bool)) (hp : PrefixFree {x | x ∈ l}) : WF (ofList l) [] :=
  (ofList_spec l nil trivial (by simpa [keys] using hp)).1

/-- The keys of a tree built from a list of keys, no one a prefix of another, are the keys of the list. -/
theorem keys_ofList (l : List (List Bool)) (hp : PrefixFree {x | x ∈ l}) :
    keys (ofList l) = {x | x ∈ l} := by
  have := (ofList_spec l nil trivial (by simpa [keys] using hp)).2
  simpa [keys, ofList] using this

/-- Search in a tree built from a prefix-free list of keys finds exactly the keys of the list. -/
theorem search_ofList (l : List (List Bool)) (hp : PrefixFree {x | x ∈ l}) (k : List Bool) :
    search k (ofList l) k = true ↔ k ∈ l := by
  rw [search_iff _ [] k k (wf_ofList l hp) (by simp), keys_ofList l hp]; rfl

/-- A tree whose keys have at most `n` bits has at most `n + 1` levels, counting from a node at the path `p`. -/
theorem height_le_aux (n : ℕ) :
    ∀ (t : Dst) (p : List Bool), WF t p → (∀ x ∈ keys t, x.length ≤ n) →
      t = nil ∨ height t + p.length ≤ n + 1
  | nil, _, _, _ => Or.inl rfl
  | node x l rr, p, h, hn => by
    right
    have h0 := h.1.length_le
    have h1 := hn x (by simp [keys])
    have hl : height l + (p.length + 1) ≤ n + 1 := by
      rcases height_le_aux n l (p ++ [false]) h.2.1 (fun y hy => hn y (by simp [keys, hy])) with
        hh | hh
      · subst hh; simp [height]; omega
      · simpa using hh
    have hr : height rr + (p.length + 1) ≤ n + 1 := by
      rcases height_le_aux n rr (p ++ [true]) h.2.2 (fun y hy => hn y (by simp [keys, hy])) with
        hh | hh
      · subst hh; simp [height]; omega
      · simpa using hh
    simp only [height]
    omega

/-- A tree whose keys have at most `n` bits has at most `n + 1` levels. -/
theorem height_le (n : ℕ) (t : Dst) (h : WF t []) (hn : ∀ x ∈ keys t, x.length ≤ n) :
    height t ≤ n + 1 := by
  rcases height_le_aux n t [] h hn with hh | hh
  · subst hh; simp [height]
  · simpa using hh

/-! ### Algorithm D without the copy `K'` (exercise 6.3-8)

The argument itself is shifted at each level, and a node stores the shifted argument at the moment of its creation, that is, the unused bits of its key. -/

/-- Search for the unused bits `r` of the argument, comparing with the stored unused bits. -/
def searchS : Dst → List Bool → Bool
  | nil, _ => false
  | node x l rr, r =>
    if x = r then true else
      match r with
      | [] => false
      | b :: r' => searchS (child b l rr) r'

/-- Insert the unused bits `r` of the argument; the node created stores `r`. -/
def insS : Dst → List Bool → Dst
  | nil, r => node r nil nil
  | node x l rr, r =>
    if x = r then node x l rr else
      match r with
      | [] => node x l rr
      | b :: r' => if b then node x l (insS rr r') else node x (insS l r') rr

/-- The full keys of a tree of stored suffixes, whose root is at the path `p`. -/
def keysS : Dst → List Bool → Set (List Bool)
  | nil, _ => ∅
  | node x l r, p => {p ++ x} ∪ keysS l (p ++ [false]) ∪ keysS r (p ++ [true])

/-- Every full key of the tree, at the path `p`, has `n` bits. -/
def LenS (n : ℕ) : Dst → List Bool → Prop
  | nil, _ => True
  | node x l r, p => p.length + x.length = n ∧ LenS n l (p ++ [false]) ∧ LenS n r (p ++ [true])

theorem keysS_prefix : ∀ (t : Dst) (p : List Bool), ∀ y ∈ keysS t p, p <+: y
  | nil, _, y, hy => by simp [keysS] at hy
  | node x l r, p, y, hy => by
    simp only [keysS, Set.mem_union, Set.mem_singleton_iff] at hy
    rcases hy with (hy | hy) | hy
    · subst hy; exact List.prefix_append _ _
    · exact (List.prefix_append p [false]).trans (keysS_prefix l _ y hy)
    · exact (List.prefix_append p [true]).trans (keysS_prefix r _ y hy)

theorem searchS_iff (n : ℕ) : ∀ (t : Dst) (p r : List Bool), LenS n t p → p.length + r.length = n →
    (searchS t r = true ↔ p ++ r ∈ keysS t p)
  | nil, _, _, _, _ => by simp [searchS, keysS]
  | node x l rr, p, r, h, hr => by
    by_cases hx : x = r
    · subst hx
      have e : searchS (node x l rr) x = true := by simp [searchS.eq_def]
      rw [e]; simp [keysS]
    · have hne : p ++ r ≠ p ++ x := fun e => hx (List.append_cancel_left e).symm
      cases r with
      | nil =>
        have : x = [] := by have := h.1; simp at hr; exact List.length_eq_zero_iff.1 (by omega)
        exact absurd this hx
      | cons b r' =>
        cases b
        · have ih := searchS_iff n l (p ++ [false]) r' h.2.1 (by simp at hr ⊢; omega)
          have hr2 : p ++ false :: r' ∉ keysS rr (p ++ [true]) := fun hh => by
            have := snoc_prefix_cons (keysS_prefix _ _ _ hh)
            simp at this
          simp only [searchS, hx, ite_false, child, Bool.false_eq_true, keysS, Set.mem_union,
            Set.mem_singleton_iff]
          simp only [List.append_assoc, List.singleton_append] at ih
          rw [ih]
          tauto
        · have ih := searchS_iff n rr (p ++ [true]) r' h.2.2 (by simp at hr ⊢; omega)
          have hl2 : p ++ true :: r' ∉ keysS l (p ++ [false]) := fun hh => by
            have := snoc_prefix_cons (keysS_prefix _ _ _ hh)
            simp at this
          simp only [searchS, hx, ite_false, child, ite_true, keysS, Set.mem_union,
            Set.mem_singleton_iff]
          simp only [List.append_assoc, List.singleton_append] at ih
          rw [ih]
          tauto

theorem insS_spec (n : ℕ) : ∀ (t : Dst) (p r : List Bool), LenS n t p → p.length + r.length = n →
    LenS n (insS t r) p ∧ keysS (insS t r) p = keysS t p ∪ {p ++ r}
  | nil, p, r, _, hr => by
    refine ⟨?_, by simp [insS, keysS]⟩
    simp only [insS, LenS]
    exact ⟨hr, trivial, trivial⟩
  | node x l rr, p, r, h, hr => by
    by_cases hx : x = r
    · subst hx
      simp only [insS, ite_true]
      refine ⟨h, ?_⟩
      ext y; simp [keysS] <;> tauto
    · cases r with
      | nil =>
        exfalso
        have : x = [] := by have := h.1; simp at hr; exact List.length_eq_zero_iff.1 (by omega)
        exact hx this
      | cons b r' =>
        cases b
        · obtain ⟨ih1, ih2⟩ := insS_spec n l (p ++ [false]) r' h.2.1 (by simp at hr ⊢; omega)
          simp only [insS, hx, ite_false, Bool.false_eq_true]
          refine ⟨⟨h.1, ih1, h.2.2⟩, ?_⟩
          ext y; simp [keysS, ih2] <;> tauto
        · obtain ⟨ih1, ih2⟩ := insS_spec n rr (p ++ [true]) r' h.2.2 (by simp at hr ⊢; omega)
          simp only [insS, hx, ite_false, ite_true]
          refine ⟨⟨h.1, h.2.1, ih1⟩, ?_⟩
          ext y; simp [keysS, ih2] <;> tauto

/-- Building with the changed algorithm from keys of `n` bits gives a tree that finds exactly the keys. -/
theorem ofListS_spec (n : ℕ) : ∀ (l : List (List Bool)) (t : Dst), LenS n t [] →
    (∀ k ∈ l, k.length = n) →
    LenS n (l.foldl insS t) [] ∧ keysS (l.foldl insS t) [] = keysS t [] ∪ {k | k ∈ l}
  | [], t, h, _ => by simp [h]
  | k :: l, t, h, hl => by
    obtain ⟨h1, h2⟩ := insS_spec n t [] k h (by simpa using hl k (by simp))
    obtain ⟨h3, h4⟩ := ofListS_spec n l (insS t k) h1 (fun k' hk' => hl k' (by simp [hk']))
    simp only [List.foldl_cons]
    refine ⟨h3, ?_⟩
    rw [h4, h2]; ext y; simp; tauto

/-- Exercise 6.3-8: the changed algorithm is valid for keys of equal length `n`. -/
theorem searchS_ofList (n : ℕ) (l : List (List Bool)) (hl : ∀ k ∈ l, k.length = n)
    (k : List Bool) (hk : k.length = n) :
    searchS (l.foldl insS nil) k = true ↔ k ∈ l := by
  obtain ⟨h1, h2⟩ := ofListS_spec n l nil trivial hl
  rw [searchS_iff n _ [] k h1 (by simpa using hk)]
  simpa [h2, keysS] using Iff.rfl

end Dst

end TAOCP.S6_3
