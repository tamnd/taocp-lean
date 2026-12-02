/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_3_1

/-!
# Section 5.3.2: Minimum-comparison merging

Merging `A₁ < ⋯ < A_m` with `B₁ < ⋯ < B_n` by comparisons of the form `A_i : B_j`.

The input is the merged order, written as a word of booleans: `true` for an `A` and `false` for a
`B` (`words m n`, the words with `m` letters `true` and `n` letters `false`). The comparison of
`A_i` with `B_j` (`cmp`) is decided by the word: the first letter of a word is smaller than every
later record of the other kind. Indices start at `0` here, so `A_i` is the `(i + 1)`-st `A`.
A merging method is a binary tree (`MTree m n α`) whose internal nodes compare `A_i : B_j` and whose
leaves carry a label. It merges (`MTree.Merges`) when the leaf reached by each input carries that
input itself. `M m n` is the least height of a merging tree, the worst-case number of comparisons.

What is proved:

* `MTree.Merges.choose_le_two_pow_height` and `le_M_clog`: the information-theoretic bound
  `⌈lg C(m + n, m)⌉ ≤ M(m, n)`.
* `smerge`, `M_add_one_le`: straight merging is a merging tree of height `m + n - 1`, so
  `M(m, n) + 1 ≤ m + n`.
* `M_self`, `M_succ`: Theorem M, `M(m, m) = 2 m - 1` (written `M m m + 1 = 2 m`), and
  `M(m, m + 1) = 2 m`, by the adversary argument of the book.
* `ofShape`, `exists_merges_shape`: for `m = 1`, every extended binary tree with `n + 1` external
  nodes is the shape of a merging tree (exercise 2), and `M_one`: `M(1, n) = ⌈lg (n + 1)⌉`, (15).

* `hlLe`, `hl`: the comparison count (19) of the binary merging method of Hwang and Lin, with
  relation (18) (`hl_two_mul_add`) and the bound `hl_add_one_le`, `H(m, n) ≤ m + n - 1`.

What is left out: the adversaries of the book with constraints, the computed table of `M(m, n)`,
the exact values for `m = 2` and `m = 3`, and Christen's method.
-/

open Finset

namespace TAOCP.S5_3_2

/-! ### The model -/

/-- The comparison of `A_i` with `B_j` on the merged order given by a word: `true` when
`A_i < B_j`. A leading `A` is smaller than every later `B`, a leading `B` is smaller than every
later `A`, and the indices of the other kind move down. -/
def cmp : List Bool → ℕ → ℕ → Bool
  | [], _, _ => false
  | true :: _, 0, _ => true
  | true :: w, i + 1, j => cmp w i j
  | false :: _, _, 0 => false
  | false :: w, i, j + 1 => cmp w i j

/-- The words of length `N` with `k` letters `true`, built letter by letter. -/
def wordsAux : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | N + 1, 0 => (wordsAux N 0).image (List.cons false)
  | N + 1, k + 1 =>
    (wordsAux N k).image (List.cons true) ∪ (wordsAux N (k + 1)).image (List.cons false)

/-- The merged orders of `m` records `A` and `n` records `B`: the words with `m` letters `true`
and `n` letters `false`. -/
def words (m n : ℕ) : Finset (List Bool) := wordsAux (m + n) m

theorem count_add_count (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => simp
  | cons a w ih => cases a <;> simp [List.count_cons] <;> omega

theorem eq_replicate_false (n : ℕ) (w : List Bool) :
    w = List.replicate n false ↔ w.count true = 0 ∧ w.count false = n := by
  induction w generalizing n with
  | nil => cases n <;> simp
  | cons a w ih =>
    cases a
    · cases n with
      | zero => simp [List.count_cons]
      | succ n => simp [List.count_cons, List.replicate_succ, ih]
    · cases n <;> simp [List.count_cons, List.replicate_succ]

theorem eq_replicate_true (n : ℕ) (w : List Bool) :
    w = List.replicate n true ↔ w.count true = n ∧ w.count false = 0 := by
  induction w generalizing n with
  | nil => cases n <;> simp
  | cons a w ih =>
    cases a
    · cases n <;> simp [List.count_cons, List.replicate_succ]
    · cases n with
      | zero => simp [List.count_cons]
      | succ n => simp [List.count_cons, List.replicate_succ, ih]

theorem mem_wordsAux : ∀ (N k : ℕ) (w : List Bool),
    w ∈ wordsAux N k ↔ w.length = N ∧ w.count true = k
  | 0, 0, w => by cases w <;> simp [wordsAux]
  | 0, k + 1, w => by
    cases w with
    | nil => simp [wordsAux]
    | cons a w => simp [wordsAux]
  | N + 1, 0, w => by
    rw [wordsAux, mem_image]
    cases w with
    | nil => simp
    | cons a w =>
      cases a <;> simp [mem_wordsAux N 0 w, List.count_cons]
  | N + 1, k + 1, w => by
    rw [wordsAux, mem_union, mem_image, mem_image]
    cases w with
    | nil => simp
    | cons a w =>
      cases a
      · simp [mem_wordsAux N (k + 1) w, List.count_cons]
      · simp [mem_wordsAux N k w, List.count_cons]

/-- A word is a merged order exactly when it has `m` letters `true` and `n` letters `false`. -/
theorem mem_words (m n : ℕ) (w : List Bool) :
    w ∈ words m n ↔ w.count true = m ∧ w.count false = n := by
  rw [words, mem_wordsAux]
  have := count_add_count w
  constructor <;> intro h <;> omega

theorem card_wordsAux : ∀ N k : ℕ, (wordsAux N k).card = N.choose k
  | 0, 0 => by simp [wordsAux]
  | 0, k + 1 => by simp [wordsAux]
  | N + 1, 0 => by
    rw [wordsAux, card_image_of_injective _ List.cons_injective, card_wordsAux N 0]
    simp
  | N + 1, k + 1 => by
    rw [wordsAux, card_union_of_disjoint, card_image_of_injective _ List.cons_injective,
      card_image_of_injective _ List.cons_injective, card_wordsAux N k, card_wordsAux N (k + 1),
      Nat.choose_succ_succ]
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [mem_image] at ha hb
    obtain ⟨x, _, rfl⟩ := ha
    obtain ⟨y, _, hy⟩ := hb
    simp at hy

/-- There are `C(m + n, m)` merged orders. -/
theorem card_words (m n : ℕ) : (words m n).card = (m + n).choose m := card_wordsAux _ _

/-- A comparison tree for merging `m` records with `n` records. An internal node `A_i : B_j` goes
left when `A_i < B_j` and right otherwise. -/
inductive MTree (m n : ℕ) (α : Type*) where
  | leaf (a : α) : MTree m n α
  | node (i : Fin m) (j : Fin n) (l r : MTree m n α) : MTree m n α

namespace MTree

variable {m n : ℕ} {α : Type*}

/-- The largest number of comparisons on a path. -/
def height : MTree m n α → ℕ
  | leaf _ => 0
  | node _ _ l r => max l.height r.height + 1

/-- The leaf label reached by the input `w`. -/
def eval (w : List Bool) : MTree m n α → α
  | leaf a => a
  | node i j l r => if cmp w i j then l.eval w else r.eval w

/-- The pairs `(i, j)` compared on the path of the input `w`. -/
def pairs (w : List Bool) : MTree m n α → List (ℕ × ℕ)
  | leaf _ => []
  | node i j l r => (i, j) :: if cmp w i j then l.pairs w else r.pairs w

/-- The tree merges when the leaf reached by each input is labelled with that input. -/
def Merges (t : MTree m n (List Bool)) : Prop := ∀ w ∈ words m n, t.eval w = w

/-- The shape of a tree, forgetting the comparisons. -/
def shape : MTree m n α → TAOCP.S5_3_1.BTree
  | leaf _ => .leaf
  | node _ _ l r => .node l.shape r.shape

theorem length_pairs_le_height (t : MTree m n α) (w : List Bool) :
    (t.pairs w).length ≤ t.height := by
  induction t with
  | leaf a => simp [pairs, height]
  | node i j l r ihl ihr =>
    simp only [pairs, height, List.length_cons]
    split_ifs
    · have := le_max_left l.height r.height
      have := ihl
      omega
    · have := le_max_right l.height r.height
      have := ihr
      omega

/-- At most `2 ^ height` inputs can be told apart by the leaves of a tree. -/
theorem card_le_two_pow_height (t : MTree m n α) :
    ∀ X : Finset (List Bool), Set.InjOn t.eval X → X.card ≤ 2 ^ t.height := by
  induction t with
  | leaf a =>
    intro X h
    simp only [height, pow_zero]
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact h hx hy (by simp [eval])
  | node i j l r ihl ihr =>
    intro X h
    have h1 : (X.filter fun w => cmp w i j = true).card ≤ 2 ^ l.height := by
      apply ihl
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      apply h hx.1 hy.1
      simpa [eval, hx.2, hy.2] using hxy
    have h2 : (X.filter fun w => ¬ cmp w i j = true).card ≤ 2 ^ r.height := by
      apply ihr
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      apply h hx.1 hy.1
      simpa [eval, hx.2, hy.2] using hxy
    have h3 : 2 ^ l.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h4 : 2 ^ r.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    have h5 := Finset.card_filter_add_card_filter_not (s := X) (fun w => cmp w i j = true)
    simp only [height, pow_succ]
    omega

/-- A merging tree has at least `C(m + n, m)` leaves, so `C(m + n, m) ≤ 2 ^ height`. -/
theorem Merges.choose_le_two_pow_height {t : MTree m n (List Bool)} (ht : t.Merges) :
    (m + n).choose m ≤ 2 ^ t.height := by
  rw [← card_words]
  apply card_le_two_pow_height
  intro x hx y hy hxy
  rw [Finset.mem_coe] at hx hy
  rw [← ht x hx, ← ht y hy]
  exact hxy

/-- The information-theoretic bound `⌈lg C(m + n, m)⌉ ≤ height`. -/
theorem Merges.clog_choose_le_height {t : MTree m n (List Bool)} (ht : t.Merges) :
    Nat.clog 2 ((m + n).choose m) ≤ t.height :=
  Nat.clog_le_of_le_pow ht.choose_le_two_pow_height

/-- If the comparisons on the path of `w` have the same answers on `w'`, then `w'` reaches the
same leaf. -/
theorem eval_congr (t : MTree m n α) (w w' : List Bool)
    (h : ∀ q ∈ t.pairs w, cmp w' q.1 q.2 = cmp w q.1 q.2) : t.eval w' = t.eval w := by
  induction t with
  | leaf a => simp [eval]
  | node i j l r ihl ihr =>
    simp only [pairs, List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨h0, h1⟩ := h
    simp only [eval, h0]
    split_ifs with hc
    · exact ihl (by simpa [hc] using h1)
    · exact ihr (by simpa [hc] using h1)

/-- Two different inputs that agree on every comparison except `P` force the comparison `P` onto
the path of either of them. -/
theorem Merges.mem_pairs {t : MTree m n (List Bool)} (ht : t.Merges) {w w' : List Bool}
    (hw : w ∈ words m n) (hw' : w' ∈ words m n) (hne : w ≠ w') (P : ℕ × ℕ)
    (h : ∀ i j, (i, j) ≠ P → cmp w' i j = cmp w i j) : P ∈ t.pairs w := by
  by_contra hP
  have := eval_congr t w w' (fun q hq => h q.1 q.2 (fun hq' => hP (hq' ▸ hq)))
  rw [ht w' hw', ht w hw] at this
  exact hne this.symm

end MTree

open MTree

/-- The least number of comparisons that always suffice to merge `m` records with `n` records:
the least height of a merging tree. -/
noncomputable def M (m n : ℕ) : ℕ :=
  sInf {h | ∃ t : MTree m n (List Bool), t.Merges ∧ t.height = h}

theorem M_le_height {m n : ℕ} (t : MTree m n (List Bool)) (ht : t.Merges) : M m n ≤ t.height :=
  Nat.sInf_le ⟨t, ht, rfl⟩

/-- A prefix with `a` letters `true` and `b` letters `false` shifts the indices of a comparison by
`a` and `b`. -/
theorem cmp_append (u w : List Bool) (i j : ℕ) :
    cmp (u ++ w) (u.count true + i) (u.count false + j) = cmp w i j := by
  induction u generalizing i j with
  | nil => simp
  | cons a u ih =>
    cases a
    · have h1 : u.count false + 1 + j = (u.count false + j) + 1 := by omega
      simp only [List.cons_append, List.count_cons]
      simp [h1, cmp, ih]
    · have h1 : u.count true + 1 + i = (u.count true + i) + 1 := by omega
      simp only [List.cons_append, List.count_cons]
      simp [h1, cmp, ih]

/-- The tree of straight merging. The state is the prefix `u` of the output so far, and the numbers
`p` and `q` of records `A` and `B` that are left. -/
def smerge (m n : ℕ) : (u : List Bool) → (p q : ℕ) → u.count true + p = m →
    u.count false + q = n → MTree m n (List Bool)
  | u, p, q, hp, hq =>
    if h1 : p = 0 then .leaf (u ++ List.replicate q false)
    else if h2 : q = 0 then .leaf (u ++ List.replicate p true)
    else .node ⟨u.count true, by omega⟩ ⟨u.count false, by omega⟩
      (smerge m n (u ++ [true]) (p - 1) q (by simp [List.count_append]; omega)
        (by simp [List.count_append]; omega))
      (smerge m n (u ++ [false]) p (q - 1) (by simp [List.count_append]; omega)
        (by simp [List.count_append]; omega))
termination_by u p q => p + q

theorem smerge_eval (m n : ℕ) : ∀ (k p q : ℕ), p + q = k → ∀ (u : List Bool)
    (hp : u.count true + p = m) (hq : u.count false + q = n) (w : List Bool), w ∈ words p q →
    (smerge m n u p q hp hq).eval (u ++ w) = u ++ w := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p q hk u hp hq w hw
    rw [smerge]
    by_cases h1 : p = 0
    · subst h1
      rw [mem_words] at hw
      have := (eq_replicate_false q w).mpr hw
      simp [MTree.eval, this]
    · by_cases h2 : q = 0
      · subst h2
        rw [mem_words] at hw
        have := (eq_replicate_true p w).mpr hw
        simp [MTree.eval, this, h1]
      · rw [mem_words] at hw
        simp only [h1, h2, dite_false, MTree.eval]
        have hc := cmp_append u w 0 0
        rw [add_zero, add_zero] at hc
        cases w with
        | nil => simp [List.count_nil] at hw; omega
        | cons a w =>
          cases a
          · have hw' : w ∈ words p (q - 1) := by
              rw [mem_words]
              simp [List.count_cons] at hw
              omega
            simp only [cmp] at hc
            simp only [hc]
            have := ih (p + (q - 1)) (by omega) p (q - 1) rfl (u ++ [false])
              (by simp [List.count_append]; omega) (by simp [List.count_append]; omega) w hw'
            simpa using this
          · have hw' : w ∈ words (p - 1) q := by
              rw [mem_words]
              simp [List.count_cons] at hw
              omega
            simp only [cmp] at hc
            simp only [hc]
            have := ih ((p - 1) + q) (by omega) (p - 1) q rfl (u ++ [true])
              (by simp [List.count_append]; omega) (by simp [List.count_append]; omega) w hw'
            simpa using this

theorem smerge_height (m n : ℕ) : ∀ (k p q : ℕ), p + q = k → ∀ (u : List Bool)
    (hp : u.count true + p = m) (hq : u.count false + q = n),
    (smerge m n u p q hp hq).height ≤ p + q - 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p q hk u hp hq
    rw [smerge]
    by_cases h1 : p = 0
    · simp [h1, MTree.height]
    · by_cases h2 : q = 0
      · simp [h1, h2, MTree.height]
      · simp only [h1, h2, dite_false, MTree.height]
        have a1 := ih (p - 1 + q) (by omega) (p - 1) q rfl (u ++ [true])
          (by simp [List.count_append]; omega) (by simp [List.count_append]; omega)
        have a2 := ih (p + (q - 1)) (by omega) p (q - 1) rfl (u ++ [false])
          (by simp [List.count_append]; omega) (by simp [List.count_append]; omega)
        omega

/-- Straight merging as a tree from the empty prefix. -/
def straight (m n : ℕ) : MTree m n (List Bool) := smerge m n [] m n (by simp) (by simp)

/-- Straight merging merges. -/
theorem straight_merges (m n : ℕ) : (straight m n).Merges := by
  intro w hw
  unfold straight
  exact smerge_eval m n (m + n) m n rfl [] (by simp) (by simp) w hw

/-- Straight merging takes at most `m + n - 1` comparisons. -/
theorem straight_height (m n : ℕ) : (straight m n).height ≤ m + n - 1 :=
  smerge_height m n (m + n) m n rfl [] (by simp) (by simp)

theorem set_nonempty (m n : ℕ) :
    {h | ∃ t : MTree m n (List Bool), t.Merges ∧ t.height = h}.Nonempty :=
  ⟨_, straight m n, straight_merges m n, rfl⟩

/-- A lower bound on every merging tree is a lower bound on `M`. -/
theorem le_M {m n k : ℕ} (h : ∀ t : MTree m n (List Bool), t.Merges → k ≤ t.height) : k ≤ M m n := by
  obtain ⟨t, ht, he⟩ := Nat.sInf_mem (set_nonempty m n)
  show k ≤ sInf _
  rw [← he]
  exact h t ht

/-- `M(m, n) ≤ m + n - 1`, written without subtraction, for `m, n ≥ 1`. -/
theorem M_add_one_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : M m n + 1 ≤ m + n := by
  have := (M_le_height _ (straight_merges m n)).trans (straight_height m n)
  omega

/-- The information-theoretic lower bound `⌈lg C(m + n, m)⌉ ≤ M(m, n)`. -/
theorem le_M_clog (m n : ℕ) : Nat.clog 2 ((m + n).choose m) ≤ M m n :=
  le_M fun _ ht => ht.clog_choose_le_height

/-! ### Theorem M -/

/-- Swapping two adjacent letters changes only one comparison. -/
theorem cmp_swap (v : List Bool) : ∀ (u : List Bool) (i j : ℕ),
    (i, j) ≠ (u.count true, u.count false) →
    cmp (u ++ true :: false :: v) i j = cmp (u ++ false :: true :: v) i j
  | [], i, j, h => by
    cases i with
    | zero =>
      cases j with
      | zero => simp at h
      | succ j => simp [cmp]
    | succ i =>
      cases j with
      | zero => simp [cmp]
      | succ j => simp [cmp]
  | a :: u, i, j, h => by
    cases a
    · cases j with
      | zero => simp [cmp]
      | succ j =>
        simp only [List.cons_append, cmp]
        apply cmp_swap v u i j
        intro h'
        apply h
        simp only [Prod.mk.injEq] at h' ⊢
        simp [List.count_cons]
        omega
    · cases i with
      | zero => simp [cmp]
      | succ i =>
        simp only [List.cons_append, cmp]
        apply cmp_swap v u i j
        intro h'
        apply h
        simp only [Prod.mk.injEq] at h' ⊢
        simp [List.count_cons]
        omega

/-- The alternating word `B A B A ⋯` of length `N`. -/
def alt (N : ℕ) : List Bool := (List.range N).map fun p => decide (p % 2 = 1)

theorem alt_succ (N : ℕ) : alt (N + 1) = alt N ++ [decide (N % 2 = 1)] := by
  simp [alt, List.range_succ]

theorem count_alt (N : ℕ) : (alt N).count true = N / 2 ∧ (alt N).count false = (N + 1) / 2 := by
  induction N with
  | zero => simp [alt]
  | succ N ih =>
    rw [alt_succ, List.count_append, List.count_append]
    obtain ⟨h1, h2⟩ := ih
    rw [h1, h2]
    by_cases h : N % 2 = 1 <;> simp [h] <;> omega

theorem alt_mem_words (N : ℕ) : alt N ∈ words (N / 2) ((N + 1) / 2) := by
  rw [mem_words]
  exact count_alt N

/-- The lower bound of Theorem M for an input that alternates: the comparisons of adjacent
records must all be made. -/
theorem MTree.Merges.pred_le_height {m n : ℕ} (hmn : n = m ∨ n = m + 1) {t : MTree m n (List Bool)}
    (ht : t.Merges) : m + n - 1 ≤ t.height := by
  have hm : (m + n) / 2 = m := by omega
  have hn : (m + n + 1) / 2 = n := by omega
  have hw : alt (m + n) ∈ words m n := by
    have := alt_mem_words (m + n)
    rwa [hm, hn] at this
  let P : ℕ → ℕ × ℕ := fun p => (p / 2, (p + 1) / 2)
  have hP : ∀ p ∈ Finset.range (m + n - 1), P p ∈ t.pairs (alt (m + n)) := by
    intro p hp
    rw [Finset.mem_range] at hp
    have hsplit : alt (m + n) = alt p ++ [decide (p % 2 = 1), decide ((p + 1) % 2 = 1)] ++
        (alt (m + n)).drop (p + 2) := by
      have h1 : alt (p + 2) = alt p ++ [decide (p % 2 = 1), decide ((p + 1) % 2 = 1)] := by
        rw [show p + 2 = (p + 1) + 1 from rfl, alt_succ, alt_succ]
        simp
      rw [← h1]
      have h2 : alt (p + 2) = (alt (m + n)).take (p + 2) := by
        unfold alt
        rw [← List.map_take, List.take_range, min_eq_left (by omega)]
      rw [h2, List.take_append_drop]
    set v := (alt (m + n)).drop (p + 2)
    have hcount := count_alt p
    by_cases hp2 : p % 2 = 1
    · have e1 : decide (p % 2 = 1) = true := by simp [hp2]
      have e2 : decide ((p + 1) % 2 = 1) = false := by simp; omega
      rw [e1, e2] at hsplit
      have hw' : alt p ++ false :: true :: v ∈ words m n := by
        rw [mem_words]
        rw [mem_words] at hw
        rw [hsplit] at hw
        simp [List.count_append, List.count_cons] at hw ⊢
        omega
      have hne : alt (m + n) ≠ alt p ++ false :: true :: v := by
        rw [hsplit]
        simp
      refine ht.mem_pairs hw hw' hne (P p) ?_
      intro i j hij
      rw [hsplit]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      symm
      apply cmp_swap v (alt p) i j
      intro h
      apply hij
      simp only [P, Prod.mk.injEq] at h ⊢
      rw [(count_alt p).1, (count_alt p).2] at h
      exact h
    · have e1 : decide (p % 2 = 1) = false := by simp [hp2]
      have e2 : decide ((p + 1) % 2 = 1) = true := by simp; omega
      rw [e1, e2] at hsplit
      have hw' : alt p ++ true :: false :: v ∈ words m n := by
        rw [mem_words]
        rw [mem_words] at hw
        rw [hsplit] at hw
        simp [List.count_append, List.count_cons] at hw ⊢
        omega
      have hne : alt (m + n) ≠ alt p ++ true :: false :: v := by
        rw [hsplit]
        simp
      refine ht.mem_pairs hw hw' hne (P p) ?_
      intro i j hij
      rw [hsplit]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      apply cmp_swap v (alt p) i j
      intro h
      apply hij
      simp only [P, Prod.mk.injEq] at h ⊢
      rw [(count_alt p).1, (count_alt p).2] at h
      exact h
  have hinj : Function.Injective P := by
    intro a b h
    simp only [P, Prod.mk.injEq] at h
    omega
  have hsub : (Finset.range (m + n - 1)).image P ⊆ (t.pairs (alt (m + n))).toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact List.mem_toFinset.mpr (hP p hp)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at h1
  have h2 := List.toFinset_card_le (t.pairs (alt (m + n)))
  have h3 := MTree.length_pairs_le_height t (alt (m + n))
  omega

/-- Theorem M: `M(m, m) = 2 m - 1`, written as `M(m, m) + 1 = 2 m`, for `m ≥ 1`. -/
theorem M_self {m : ℕ} (hm : 1 ≤ m) : M m m + 1 = 2 * m := by
  have h1 := M_add_one_le hm hm
  have h2 : m + m - 1 ≤ M m m := le_M fun t ht => MTree.Merges.pred_le_height (Or.inl rfl) ht
  omega

/-- The companion formula `M(m, m + 1) = 2 m`. -/
theorem M_succ (m : ℕ) : M m (m + 1) = 2 * m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h := (M_le_height _ (straight_merges 0 1)).trans (straight_height 0 1)
    simpa using h
  · have h1 := M_add_one_le hm (by omega : 1 ≤ m + 1)
    have h2 : m + (m + 1) - 1 ≤ M m (m + 1) :=
      le_M fun t ht => MTree.Merges.pred_le_height (Or.inr rfl) ht
    omega

/-! ### Merging one record -/

/-- The merged order of one `A` and `n` records `B` with the `A` after `pos` of the `B`. -/
def word1 (n pos : ℕ) : List Bool := List.replicate pos false ++ true :: List.replicate (n - pos) false

theorem cmp_word (v : List Bool) : ∀ (pos j : ℕ),
    cmp (List.replicate pos false ++ true :: v) 0 j = decide (pos ≤ j)
  | 0, j => by simp [cmp]
  | pos + 1, 0 => by simp [List.replicate_succ, cmp]
  | pos + 1, j + 1 => by simp [List.replicate_succ, cmp, cmp_word v pos j]

theorem exists_word1 : ∀ (n : ℕ) (w : List Bool), w ∈ words 1 n → ∃ pos ≤ n, w = word1 n pos
  | n, [], hw => by simp [mem_words] at hw
  | n, true :: w, hw => by
    rw [mem_words] at hw
    simp [List.count_cons] at hw
    refine ⟨0, Nat.zero_le _, ?_⟩
    have := (eq_replicate_false n w).mpr hw
    simp [word1, this]
  | n, false :: w, hw => by
    rw [mem_words] at hw
    simp [List.count_cons] at hw
    obtain ⟨hw1, hw2⟩ := hw
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hw' : w ∈ words 1 k := by
      rw [mem_words]
      exact ⟨hw1, by omega⟩
    obtain ⟨pos, hpos, rfl⟩ := exists_word1 k w hw'
    refine ⟨pos + 1, by omega, ?_⟩
    simp [word1, List.replicate_succ]

open TAOCP.S5_3_1 in
/-- The merging tree of a shape `b` for one record `A` and `n` records `B`. The record `A` is known
to fall among the `b.leaves` gaps from the gap number `lo` on, and the node that is `k`-th in
symmetric order compares `A` with a record `B`. -/
def ofShape (n : ℕ) : (b : BTree) → (lo : ℕ) → lo + b.leaves ≤ n + 1 → MTree 1 n (List Bool)
  | .leaf, lo, _ => .leaf (word1 n lo)
  | .node l r, lo, h => .node ⟨0, by omega⟩
      ⟨lo + l.leaves - 1, by
        have h' : lo + (l.leaves + r.leaves) ≤ n + 1 := h
        have := l.leaves_pos
        have := r.leaves_pos
        omega⟩
      (ofShape n l lo (by
        have h' : lo + (l.leaves + r.leaves) ≤ n + 1 := h
        have := r.leaves_pos
        omega))
      (ofShape n r (lo + l.leaves) (by
        have h' : lo + (l.leaves + r.leaves) ≤ n + 1 := h
        omega))

open TAOCP.S5_3_1 in
theorem ofShape_eval (n : ℕ) : ∀ (b : BTree) (lo : ℕ) (h : lo + b.leaves ≤ n + 1) (pos : ℕ),
    lo ≤ pos → pos < lo + b.leaves →
    (ofShape n b lo h).eval (word1 n pos) = word1 n pos := by
  intro b
  induction b with
  | leaf =>
    intro lo h pos h1 h2
    have : pos = lo := by simp [BTree.leaves] at h2; omega
    subst this
    simp [ofShape, MTree.eval]
  | node l r ihl ihr =>
    intro lo h pos h1 h2
    have h2' : pos < lo + (l.leaves + r.leaves) := h2
    have hc : cmp (word1 n pos) 0 (lo + l.leaves - 1) = decide (pos ≤ lo + l.leaves - 1) :=
      cmp_word _ _ _
    have := l.leaves_pos
    simp only [ofShape, MTree.eval, Fin.val_mk]
    rw [hc]
    by_cases hp : pos ≤ lo + l.leaves - 1
    · simp only [hp, decide_true, if_true]
      exact ihl lo _ pos h1 (by omega)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false]
      exact ihr (lo + l.leaves) _ pos (by omega) (by omega)

open TAOCP.S5_3_1 in
theorem ofShape_height (n : ℕ) : ∀ (b : BTree) (lo : ℕ) (h : lo + b.leaves ≤ n + 1),
    (ofShape n b lo h).height = b.height := by
  intro b
  induction b with
  | leaf => intro lo h; simp [ofShape, MTree.height, BTree.height]
  | node l r ihl ihr =>
    intro lo h
    simp only [ofShape, MTree.height, BTree.height, ihl, ihr]

open TAOCP.S5_3_1 in
theorem ofShape_shape (n : ℕ) : ∀ (b : BTree) (lo : ℕ) (h : lo + b.leaves ≤ n + 1),
    (ofShape n b lo h).shape = b := by
  intro b
  induction b with
  | leaf => intro lo h; simp [ofShape, MTree.shape]
  | node l r ihl ihr =>
    intro lo h
    simp only [ofShape, MTree.shape, ihl, ihr]

open TAOCP.S5_3_1 in
theorem ofShape_merges (n : ℕ) (b : BTree) (hb : b.leaves = n + 1) :
    (ofShape n b 0 (by omega)).Merges := by
  intro w hw
  obtain ⟨pos, hpos, rfl⟩ := exists_word1 n w hw
  exact ofShape_eval n b 0 _ pos (Nat.zero_le _) (by omega)

open TAOCP.S5_3_1 in
/-- Exercise 5.3.2-2: every extended binary tree with `n + 1` external nodes is the shape of a
method that merges one record with `n` records. -/
theorem exists_merges_shape (n : ℕ) (b : BTree) (hb : b.leaves = n + 1) :
    ∃ t : MTree 1 n (List Bool), t.Merges ∧ t.shape = b :=
  ⟨ofShape n b 0 (by omega), ofShape_merges n b hb, ofShape_shape n b 0 _⟩

open TAOCP.S5_3_1 in
/-- The balanced tree has height `⌈lg N⌉`, at most. -/
theorem height_bal (N : ℕ) (hN : 1 ≤ N) : (BTree.bal N).height ≤ Nat.clog 2 N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    match N, ih, hN with
    | 1, _, _ => simp [BTree.bal, BTree.height]
    | (K + 2), ih, _ =>
      have h1 := ih ((K + 3) / 2) (by omega) (by omega)
      have h2 := ih ((K + 2) / 2) (by omega) (by omega)
      have h3 : Nat.clog 2 ((K + 2) / 2) ≤ Nat.clog 2 ((K + 3) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      have h4 : Nat.clog 2 (K + 2) = Nat.clog 2 ((K + 3) / 2) + 1 := by
        rw [Nat.clog_of_two_le (by norm_num) (by omega : 2 ≤ K + 2)]
        congr 2
      rw [BTree.bal, BTree.height, h4]
      omega

/-! ### The first comparison -/

namespace MTree

variable {m n m' n' : ℕ} {α β : Type*}

/-- Re-index the comparisons of a tree and relabel its leaves. -/
def map (f : Fin m → Fin m') (g : Fin n → Fin n') (h : α → β) : MTree m n α → MTree m' n' β
  | leaf a => leaf (h a)
  | node i j l r => node (f i) (g j) (l.map f g h) (r.map f g h)

theorem height_map (f : Fin m → Fin m') (g : Fin n → Fin n') (h : α → β) (t : MTree m n α) :
    (t.map f g h).height = t.height := by
  induction t with
  | leaf a => simp [map, height]
  | node i j l r ihl ihr => simp [map, height, ihl, ihr]

theorem eval_map (f : Fin m → Fin m') (g : Fin n → Fin n') (h : α → β) (w w' : List Bool)
    (hc : ∀ i j, cmp w (f i) (g j) = cmp w' i j) (t : MTree m n α) :
    (t.map f g h).eval w = h (t.eval w') := by
  induction t with
  | leaf a => simp [map, eval]
  | node i j l r ihl ihr =>
    by_cases hb : cmp w' i j = true <;> simp [map, eval, hc, hb, ihl, ihr]

end MTree

/-- There is a merging tree of height `M m n`. -/
theorem exists_opt (m n : ℕ) :
    ∃ t : MTree m n (List Bool), t.Merges ∧ t.height = M m n :=
  Nat.sInf_mem (set_nonempty m n)

/-- Nothing is left to merge when there are no records `A`. -/
theorem M_zero_left (n : ℕ) : M 0 n = 0 := by
  have h : (MTree.leaf (List.replicate n false) : MTree 0 n (List Bool)).Merges := by
    intro w hw
    rw [mem_words] at hw
    simp [MTree.eval, (eq_replicate_false n w).mpr hw]
  exact Nat.le_zero.mp (M_le_height _ h)

/-- Relation (12): compare `A₁ : B₁` first. -/
theorem M_succ_succ_le (m n : ℕ) :
    M (m + 1) (n + 1) ≤ max (M m (n + 1)) (M (m + 1) n) + 1 := by
  obtain ⟨t1, h1, e1⟩ := exists_opt m (n + 1)
  obtain ⟨t2, h2, e2⟩ := exists_opt (m + 1) n
  let T : MTree (m + 1) (n + 1) (List Bool) :=
    .node 0 0 (t1.map Fin.succ id (List.cons true)) (t2.map id Fin.succ (List.cons false))
  have hT : T.Merges := by
    intro w hw
    rw [mem_words] at hw
    cases w with
    | nil => simp at hw
    | cons a w =>
      cases a
      · have hw' : w ∈ words (m + 1) n := by
          rw [mem_words]
          simp [List.count_cons] at hw
          exact hw
        have := MTree.eval_map id Fin.succ (List.cons false) (false :: w) w
          (fun i j => by simp [cmp]) t2
        simp only [T, MTree.eval, Fin.val_zero, cmp, Bool.false_eq_true, if_false, this, h2 w hw']
      · have hw' : w ∈ words m (n + 1) := by
          rw [mem_words]
          simp [List.count_cons] at hw
          omega
        have := MTree.eval_map Fin.succ id (List.cons true) (true :: w) w
          (fun i j => by simp [cmp]) t1
        simp only [T, MTree.eval, Fin.val_zero, cmp, if_true, this, h1 w hw']
  have := M_le_height T hT
  simp only [T, MTree.height, MTree.height_map, e1, e2] at this
  exact this

/-- Equation (15): `M(1, n) = ⌈lg (n + 1)⌉`. -/
theorem M_one (n : ℕ) : M 1 n = Nat.clog 2 (n + 1) := by
  apply le_antisymm
  · have hb := TAOCP.S5_3_1.BTree.leaves_bal (n + 1) (by omega)
    refine (M_le_height (ofShape n (TAOCP.S5_3_1.BTree.bal (n + 1)) 0 (by omega))
      (ofShape_merges n _ hb)).trans ?_
    rw [ofShape_height]
    exact height_bal (n + 1) (by omega)
  · have := le_M_clog 1 n
    rwa [Nat.choose_one_right, add_comm] at this


/-! ### Binary merging -/

/-- The worst-case number of comparisons of the binary merging algorithm of Hwang and Lin for
`m ≤ n`, from formula (19): `m + ⌊n / 2 ^ t⌋ - 1 + t m` with `t = ⌊lg (n / m)⌋`. The subtraction
cannot truncate when `m ≥ 1`, because then the sum before the subtraction is at least `m ≥ 1`. -/
def hlLe (m n : ℕ) : ℕ := m + n / 2 ^ Nat.log 2 (n / m) + Nat.log 2 (n / m) * m - 1

/-- The number `H(m, n)` of comparisons of binary merging in the worst case, for any `m` and `n`:
the algorithm is symmetric in `m` and `n`, and merging with nothing takes no comparison. -/
def hl (m n : ℕ) : ℕ := if min m n = 0 then 0 else hlLe (min m n) (max m n)

theorem hl_comm (m n : ℕ) : hl m n = hl n m := by
  simp [hl, min_comm, max_comm]

theorem hl_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : hl m n = hlLe m n := by
  simp [hl, min_eq_left hmn, max_eq_right hmn, show m ≠ 0 by omega]

theorem log_facts {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    2 ^ Nat.log 2 (n / m) * m ≤ n ∧ n < 2 ^ (Nat.log 2 (n / m) + 1) * m := by
  have hx : n / m ≠ 0 := by
    have : 1 ≤ n / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  exact ⟨(Nat.le_div_iff_mul_le (by omega)).mp (Nat.pow_log_le_self 2 hx),
    (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_pow_succ_log_self (by norm_num) _)⟩

theorem log_div_eq {m n t : ℕ} (hm : 1 ≤ m) (h1 : 2 ^ t * m ≤ n) (h2 : n < 2 ^ (t + 1) * m) :
    Nat.log 2 (n / m) = t :=
  Nat.log_eq_of_pow_le_of_lt_pow ((Nat.le_div_iff_mul_le (by omega)).mpr h1)
    ((Nat.div_lt_iff_lt_mul (by omega)).mpr h2)

/-- For `m ≤ n < 2 m`, the count is `m + n - 1`, as for straight merging. -/
theorem hl_lt_two_mul {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (h : n < 2 * m) :
    hl m n + 1 = m + n := by
  have h1 : n / m = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hl_of_le hm hmn]
  simp only [hlLe, h1]
  simp
  omega

/-- Equation (18): `H(m, 2 n + ε) = H(m, n) + m` for `m ≤ n` and `ε = 0` or `1`. -/
theorem hl_two_mul_add {m n ε : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hε : ε ≤ 1) :
    hl m (2 * n + ε) = hl m n + m := by
  rw [hl_of_le hm hmn, hl_of_le hm (by omega)]
  obtain ⟨h1, h2⟩ := log_facts hm hmn
  set t := Nat.log 2 (n / m) with ht
  have h3 : 2 ^ (t + 1) * m = 2 * (2 ^ t * m) := by ring
  have h4 : 2 ^ (t + 1 + 1) * m = 2 * (2 ^ (t + 1) * m) := by ring
  have h5 : Nat.log 2 ((2 * n + ε) / m) = t + 1 :=
    log_div_eq hm (by omega) (by omega)
  have h6 : (2 * n + ε) / 2 ^ (t + 1) = n / 2 ^ t := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have : (2 * n + ε) / 2 = n := by omega
    rw [this]
  unfold hlLe
  rw [h5, h6, ← ht]
  have : 0 < 2 ^ t := by positivity
  have h7 : (t + 1) * m = t * m + m := by ring
  rw [h7]
  generalize n / 2 ^ t = q
  generalize t * m = a
  omega

/-- Binary merging never takes more comparisons than straight merging: `H(m, n) ≤ m + n - 1`,
written without subtraction. -/
theorem hl_add_one_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : hl m n + 1 ≤ m + n := by
  suffices h : ∀ m n : ℕ, 1 ≤ m → m ≤ n → hl m n + 1 ≤ m + n by
    rcases le_total m n with h1 | h1
    · exact h m n hm h1
    · rw [hl_comm]; have := h n m hn h1; omega
  intro m n hm hmn
  rw [hl_of_le hm hmn]
  obtain ⟨h1, h2⟩ := log_facts hm hmn
  set t := Nat.log 2 (n / m) with ht
  have hq : m ≤ n / 2 ^ t := (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
  have h3 : n / 2 ^ t * 2 ^ t ≤ n := Nat.div_mul_le_self n (2 ^ t)
  have h4 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have h5 : (t + 1) * (n / 2 ^ t) ≤ 2 ^ t * (n / 2 ^ t) := Nat.mul_le_mul_right _ h4
  have h6 : t * m ≤ t * (n / 2 ^ t) := Nat.mul_le_mul_left t hq
  have h7 : (t + 1) * (n / 2 ^ t) = t * (n / 2 ^ t) + n / 2 ^ t := by ring
  have h8 : 2 ^ t * (n / 2 ^ t) = n / 2 ^ t * 2 ^ t := mul_comm _ _
  unfold hlLe
  rw [← ht]
  omega

end TAOCP.S5_3_2
