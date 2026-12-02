/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 5.4.1: Multiway merging and replacement selection

The records are the elements of a type `α`, compared through a key `f : α → β` into a linear order `β`, so that records with equal keys can be told apart. A run is a list of increasing keys (`KSorted`).

Part one is `P`-way merging. A selection tree is a binary tree whose leaves hold the `P` input runs (`Tourn`). The champion of a tree is the smaller of the champions of its two subtrees, and ties go to the left subtree (`Tourn.head?`). Taking the champion off its run (`Tourn.pop`) replays one match at each node of the path from the leaf to the root, and `pop` returns the number of matches played. The tree of `P` leaves is balanced (`build`), so its height is at most `⌈lg P⌉` (`height_build_le`). The merge (`pmerge`) takes the champion until all runs are empty. It is proved to return an increasing permutation of the concatenation of the runs (`pmerge_sorted`, `pmerge_perm`), with at most `⌈lg P⌉` matches per output record (`pmerge_cost_le`).

Part two is replacement selection with memory for `P` records. The records in memory are kept in two lists: those that can still join the current run (`cur`), and those that were read after a larger key had been output and wait for the next run (`nxt`). Each step outputs the smallest record of `cur` and reads the next input record, which goes to `nxt` when its key is smaller than the key just output (`St.step`). This is the same as the book's Algorithm R with the run numbers `RC` and `RC + 1`, except that the selection tree is replaced by a plain choice of the smallest key. The function `runs` returns the list of runs. The file proves that every run is increasing (`runs_sorted`), that the concatenation of the runs is a permutation of the input (`runs_perm`), and that every run except the last has at least `P` records (`runs_length_ge`). The input is empty exactly when there is no run (`runs_nil`), and the memory never holds more than `P` records (`Inv.mem`).

Left out: the loser tree with its LOSER pointers and the run numbers of Algorithm R, natural selection with a reservoir, the snowplow analysis of the mean run length, and variable-length records.
-/

namespace TAOCP.S5_4_1

/-- The lists of increasing keys. -/
def KSorted {α β : Type*} [LinearOrder β] (f : α → β) (l : List α) : Prop :=
  l.Pairwise fun a b => f a ≤ f b

section Merge

variable {α β : Type*} [LinearOrder β] (f : α → β)

/-- A selection tree: the leaves hold the input runs. -/
inductive Tourn (α : Type*)
  | leaf : List α → Tourn α
  | node : Tourn α → Tourn α → Tourn α

namespace Tourn

/-- The runs at the leaves, from left to right. -/
def leaves : Tourn α → List (List α)
  | leaf l => [l]
  | node a b => a.leaves ++ b.leaves

/-- All records of the tree, run by run. -/
def flatten (t : Tourn α) : List α := t.leaves.flatten

/-- The height of the tree: the number of matches on the longest path from a leaf to the root. -/
def height : Tourn α → ℕ
  | leaf _ => 0
  | node a b => max a.height b.height + 1

/-- The left champion wins when the right subtree is empty, or when its key is not larger. -/
def leftWins : Option α → Option α → Bool
  | _, none => true
  | none, some _ => false
  | some a, some b => !decide (f b < f a)

/-- The champion of the tree: the first record of the winning run, or `none` when all runs are
empty. -/
def head? : Tourn α → Option α
  | leaf l => l.head?
  | node a b => if leftWins f (head? a) (head? b) then head? a else head? b

/-- Take the champion off its run and replay the matches on its path. The second component is the
number of matches played, one at each node of the path. -/
def pop : Tourn α → Tourn α × ℕ
  | leaf l => (leaf l.tail, 0)
  | node a b =>
    if leftWins f (a.head? f) (b.head? f) then ((node (pop a).1 b), (pop a).2 + 1)
    else ((node a (pop b).1), (pop b).2 + 1)

/-- Every run at a leaf is increasing. -/
def AllSorted (t : Tourn α) : Prop := ∀ l ∈ t.leaves, KSorted f l

theorem flatten_node (a b : Tourn α) : (node a b).flatten = a.flatten ++ b.flatten := by
  simp [flatten, leaves, List.flatten_append]

theorem head?_eq_none_iff (t : Tourn α) : t.head? f = none ↔ t.flatten = [] := by
  induction t with
  | leaf l => cases l <;> simp [head?, flatten, leaves]
  | node a b iha ihb =>
    rw [flatten_node, List.append_eq_nil_iff, ← iha, ← ihb]
    simp only [head?]
    split_ifs with h
    · constructor
      · intro h1
        refine ⟨h1, ?_⟩
        cases hb : b.head? f with
        | none => rfl
        | some c => simp [hb, h1, leftWins] at h
      · exact fun h1 => h1.1
    · constructor
      · intro h1
        refine ⟨?_, h1⟩
        cases ha : a.head? f with
        | none => rfl
        | some c =>
          cases hb : b.head? f with
          | none => simp [hb, leftWins] at h
          | some d => simp [hb] at h1
      · exact fun h1 => h1.2

/-- The champion is the smallest record, taking it off keeps the multiset of the other records, and
all runs stay increasing. -/
theorem head_pop (t : Tourn α) (hs : t.AllSorted f) (x : α) (hx : t.head? f = some x) :
    (∀ y ∈ t.flatten, f x ≤ f y) ∧ t.flatten.Perm (x :: (t.pop f).1.flatten) ∧
      (t.pop f).1.AllSorted f := by
  induction t generalizing x with
  | leaf l =>
    cases l with
    | nil => simp [head?] at hx
    | cons a l =>
      simp only [head?, List.head?_cons, Option.some.injEq] at hx
      subst hx
      have h1 : KSorted f (a :: l) := hs _ (by simp [leaves])
      unfold KSorted at h1
      rw [List.pairwise_cons] at h1
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        simp only [flatten, leaves, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact le_rfl
        · exact h1.1 y hy
      · simp [flatten, leaves, pop]
      · intro l' hl'
        simp only [pop, leaves, List.mem_singleton] at hl'
        subst hl'
        exact h1.2
  | node a b iha ihb =>
    have hsa : a.AllSorted f := fun l hl => hs l (by simp [leaves, hl])
    have hsb : b.AllSorted f := fun l hl => hs l (by simp [leaves, hl])
    unfold head? at hx
    by_cases h : leftWins f (a.head? f) (b.head? f) = true
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hx
      obtain ⟨m1, p1, s1⟩ := iha hsa x hx
      have hb : ∀ y ∈ b.flatten, f x ≤ f y := by
        intro y hy
        cases hbh : b.head? f with
        | none => simp [(head?_eq_none_iff f b).1 hbh] at hy
        | some c =>
          obtain ⟨m2, _, _⟩ := ihb hsb c hbh
          rw [hx, hbh] at h
          have : f x ≤ f c := by simpa [leftWins] using h
          exact this.trans (m2 y hy)
      simp only [pop, h, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · rw [flatten_node]
        intro y hy
        rcases List.mem_append.1 hy with hy | hy
        · exact m1 y hy
        · exact hb y hy
      · rw [flatten_node, flatten_node]
        simpa using p1.append_right b.flatten
      · intro l hl
        simp only [leaves, List.mem_append] at hl
        rcases hl with hl | hl
        · exact s1 l hl
        · exact hsb l hl
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hx
      obtain ⟨m2, p2, s2⟩ := ihb hsb x hx
      have ha : ∀ y ∈ a.flatten, f x ≤ f y := by
        intro y hy
        cases hah : a.head? f with
        | none => simp [(head?_eq_none_iff f a).1 hah] at hy
        | some c =>
          obtain ⟨m1, _, _⟩ := iha hsa c hah
          rw [hx, hah] at h
          have : f x ≤ f c := (by simpa [leftWins] using h : f x < f c).le
          exact this.trans (m1 y hy)
      simp only [pop, h, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · rw [flatten_node]
        intro y hy
        rcases List.mem_append.1 hy with hy | hy
        · exact ha y hy
        · exact m2 y hy
      · rw [flatten_node, flatten_node]
        exact (List.Perm.append_left a.flatten p2).trans List.perm_middle
      · intro l hl
        simp only [leaves, List.mem_append] at hl
        rcases hl with hl | hl
        · exact hsa l hl
        · exact s2 l hl

theorem pop_height (t : Tourn α) : (t.pop f).1.height = t.height ∧ (t.pop f).2 ≤ t.height := by
  induction t with
  | leaf l => simp [pop, height]
  | node a b iha ihb =>
    by_cases h : leftWins f (a.head? f) (b.head? f) = true
    · simp only [pop, h, Bool.false_eq_true, ↓reduceIte, height]
      have := le_max_left a.height b.height
      constructor <;> omega
    · simp only [pop, h, Bool.false_eq_true, ↓reduceIte, height]
      have := le_max_right a.height b.height
      constructor <;> omega

end Tourn

open Tourn

/-- The merge loop with a supply of `n` steps: the output and the total number of matches played. -/
def mergeAux : ℕ → Tourn α → List α × ℕ
  | 0, _ => ([], 0)
  | n + 1, t =>
    match t.head? f with
    | none => ([], 0)
    | some x =>
      (x :: (mergeAux n (t.pop f).1).1, (t.pop f).2 + (mergeAux n (t.pop f).1).2)

theorem mergeAux_spec (n : ℕ) (t : Tourn α) (hs : t.AllSorted f) (hn : t.flatten.length ≤ n) :
    KSorted f (mergeAux f n t).1 ∧ (mergeAux f n t).1.Perm t.flatten ∧
      (mergeAux f n t).2 ≤ (mergeAux f n t).1.length * t.height := by
  induction n generalizing t with
  | zero =>
    have : t.flatten = [] := List.length_eq_zero_iff.1 (by omega)
    simp [mergeAux, this, KSorted]
  | succ n ih =>
    unfold mergeAux
    cases hh : t.head? f with
    | none =>
      have : t.flatten = [] := (head?_eq_none_iff f t).1 hh
      simp [this, KSorted]
    | some x =>
      obtain ⟨m, p, s⟩ := head_pop f t hs x hh
      have hlen : (t.pop f).1.flatten.length ≤ n := by
        have := p.length_eq
        simp only [List.length_cons] at this
        omega
      obtain ⟨i1, i2, i3⟩ := ih _ s hlen
      obtain ⟨h1, h2⟩ := pop_height f t
      refine ⟨?_, ?_, ?_⟩
      · unfold KSorted at i1 ⊢
        rw [List.pairwise_cons]
        refine ⟨fun y hy => m y (p.symm.subset (List.mem_cons_of_mem _ (i2.subset hy))), i1⟩
      · exact (i2.cons x).trans p.symm
      · rw [h1] at i3
        simp only [List.length_cons]
        nlinarith

/-- The balanced selection tree of a list of runs. -/
def build : List (List α) → Tourn α
  | [] => .leaf []
  | [l] => .leaf l
  | l₁ :: l₂ :: ls =>
    .node (build ((l₁ :: l₂ :: ls).take ((ls.length + 2) / 2)))
      (build ((l₁ :: l₂ :: ls).drop ((ls.length + 2) / 2)))
termination_by L => L.length
decreasing_by
  all_goals (try simp_wf)
  all_goals (try simp [List.length_take, List.length_drop])
  all_goals omega

theorem build_flatten (L : List (List α)) : (build L).flatten = L.flatten := by
  induction L using build.induct with
  | case1 => simp [build, flatten, leaves]
  | case2 l => simp [build, flatten, leaves]
  | case3 l₁ l₂ ls ih1 ih2 =>
    rw [build, flatten_node, ih1, ih2, ← List.flatten_append, List.take_append_drop]

theorem build_sorted (L : List (List α)) (h : ∀ l ∈ L, KSorted f l) :
    (build L).AllSorted f := by
  induction L using build.induct with
  | case1 => intro l hl; simp [build, leaves] at hl; subst hl; simp [KSorted]
  | case2 l => intro l' hl'; simp [build, leaves] at hl'; subst hl'; exact h _ (by simp)
  | case3 l₁ l₂ ls ih1 ih2 =>
    rw [build]
    intro l hl
    simp only [leaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact ih1 (fun l' hl' => h l' (List.mem_of_mem_take hl')) l hl
    · exact ih2 (fun l' hl' => h l' (List.mem_of_mem_drop hl')) l hl

theorem height_build_le (L : List (List α)) : (build L).height ≤ Nat.clog 2 L.length := by
  induction L using build.induct with
  | case1 => simp [build, height]
  | case2 l => simp [build, height]
  | case3 l₁ l₂ ls ih1 ih2 =>
    rw [build]
    set n := (l₁ :: l₂ :: ls).length with hn
    have hn2 : 2 ≤ n := by simp [hn]
    have hc : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) hn2
    have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
    have hk : (ls.length + 2) / 2 = n / 2 := by simp [hn]; omega
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      have h1 : Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 := by omega
      conv_lhs => rw [h1]
      rw [pow_succ]; ring
    have e1 : Nat.clog 2 (((l₁ :: l₂ :: ls).take ((ls.length + 2) / 2)).length) ≤
        Nat.clog 2 n - 1 := by
      rw [Nat.clog_le_iff_le_pow (by norm_num)]
      simp only [List.length_take]
      rw [← hn]
      omega
    have e2 : Nat.clog 2 (((l₁ :: l₂ :: ls).drop ((ls.length + 2) / 2)).length) ≤
        Nat.clog 2 n - 1 := by
      rw [Nat.clog_le_iff_le_pow (by norm_num)]
      simp only [List.length_drop]
      rw [← hn]
      omega
    simp only [height]
    have := ih1.trans e1
    have := ih2.trans e2
    omega

/-- `P`-way merging of a list of runs through a balanced selection tree: the output and the total
number of matches played. -/
def pmerge (L : List (List α)) : List α × ℕ := mergeAux f L.flatten.length (build L)

/-- The merge of increasing runs is increasing. -/
theorem pmerge_sorted (L : List (List α)) (h : ∀ l ∈ L, KSorted f l) :
    KSorted f (pmerge f L).1 :=
  (mergeAux_spec f _ _ (build_sorted f L h) (by rw [build_flatten])).1

/-- The merge of increasing runs is a permutation of their concatenation. -/
theorem pmerge_perm (L : List (List α)) (h : ∀ l ∈ L, KSorted f l) :
    (pmerge f L).1.Perm L.flatten := by
  have := (mergeAux_spec f _ _ (build_sorted f L h) (by rw [build_flatten])).2.1
  rwa [build_flatten] at this

/-- At most `⌈lg P⌉` matches per output record, for `P` runs. -/
theorem pmerge_cost_le (L : List (List α)) (h : ∀ l ∈ L, KSorted f l) :
    (pmerge f L).2 ≤ L.flatten.length * Nat.clog 2 L.length := by
  have h3 := (mergeAux_spec f _ _ (build_sorted f L h) (by rw [build_flatten])).2.2
  have hp := pmerge_perm f L h
  have hl := hp.length_eq
  have hh := height_build_le L
  calc (pmerge f L).2 ≤ (pmerge f L).1.length * (build L).height := h3
    _ ≤ L.flatten.length * Nat.clog 2 L.length := by
      rw [hl]; exact Nat.mul_le_mul_left _ hh

end Merge

section RepSel

variable {α β : Type*} [LinearOrder β] (f : α → β)

/-- The smallest record of `a :: l` (the first one among equal keys is kept in place), and the
other records. -/
def extMin : α → List α → α × List α
  | a, [] => (a, [])
  | a, b :: l =>
    if f b < f a then ((extMin b l).1, a :: (extMin b l).2)
    else ((extMin a l).1, b :: (extMin a l).2)

theorem extMin_perm (a : α) (l : List α) :
    ((extMin f a l).1 :: (extMin f a l).2).Perm (a :: l) := by
  induction l generalizing a with
  | nil => simp [extMin]
  | cons b l ih =>
    by_cases h : f b < f a
    · simp only [extMin, if_pos h]
      exact (List.Perm.swap a _ _).trans ((ih b).cons a)
    · simp only [extMin, if_neg h]
      exact (List.Perm.swap b _ _).trans (((ih a).cons b).trans (List.Perm.swap a b l))

theorem extMin_le (a : α) (l : List α) : ∀ z ∈ a :: l, f (extMin f a l).1 ≤ f z := by
  induction l generalizing a with
  | nil => intro z hz; simp [extMin] at hz; simp [extMin, hz]
  | cons b l ih =>
    by_cases h : f b < f a
    · simp only [extMin, if_pos h]
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact (ih b b (by simp)).trans h.le
      · exact ih b z hz
    · simp only [extMin, if_neg h]
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ih z z (by simp)
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact (ih a a (by simp)).trans (not_lt.1 h)
        · exact ih a z (List.mem_cons_of_mem _ hz)

theorem extMin_length (a : α) (l : List α) : (extMin f a l).2.length = l.length := by
  have := (extMin_perm f a l).length_eq
  simpa using this

/-- The state of replacement selection: records of the current run in memory, records of the next
run in memory, the input not yet read, the current run so far, and the finished runs. -/
structure St (α : Type*) where
  cur : List α
  nxt : List α
  inp : List α
  out : List α
  done : List (List α)

/-- One step. When no record of the current run is left, the next run starts. Otherwise the smallest
record of the current run is output, and the next input record is read. A record whose key is smaller
than the key just output waits for the next run. -/
def St.step (s : St α) : St α :=
  match s.cur with
  | [] => { s with cur := s.nxt, nxt := [], out := [], done := s.done ++ [s.out] }
  | c :: cs =>
    match s.inp with
    | [] => { s with cur := (extMin f c cs).2, out := s.out ++ [(extMin f c cs).1] }
    | y :: ys =>
      if f y < f (extMin f c cs).1 then
        { s with cur := (extMin f c cs).2, nxt := y :: s.nxt, inp := ys,
                 out := s.out ++ [(extMin f c cs).1] }
      else
        { s with cur := y :: (extMin f c cs).2, inp := ys, out := s.out ++ [(extMin f c cs).1] }

/-- The loop with a supply of `n` steps; it stops when no record is in memory. -/
def rsAux : ℕ → St α → St α
  | 0, s => s
  | n + 1, s => if s.cur = [] ∧ s.nxt = [] then s else rsAux n (s.step f)

/-- The first `P` records fill the memory. -/
def St.init (P : ℕ) (l : List α) : St α := ⟨l.take P, [], l.drop P, [], []⟩

/-- Replacement selection with memory for `P` records: the list of runs. -/
def runs (P : ℕ) (l : List α) : List (List α) :=
  let s := rsAux f (2 * l.length) (St.init P l)
  if s.out = [] then s.done else s.done ++ [s.out]

/-- The invariant of replacement selection. -/
structure Inv (P : ℕ) (l : List α) (s : St α) : Prop where
  perm : (s.done.flatten ++ s.out ++ s.cur ++ s.nxt ++ s.inp).Perm l
  done_sorted : ∀ r ∈ s.done, KSorted f r
  out_sorted : KSorted f s.out
  out_le : ∀ o ∈ s.out, ∀ x ∈ s.cur, f o ≤ f x
  mem : s.cur.length + s.nxt.length ≤ P
  full : s.inp ≠ [] → s.cur.length + s.nxt.length = P
  big : P ≤ s.out.length + s.cur.length ∨ (s.inp = [] ∧ s.nxt = [])
  done_len : ∀ r ∈ s.done, P ≤ r.length

theorem Inv.step {P : ℕ} {l : List α} {s : St α} (hs : Inv f P l s)
    (hne : ¬(s.cur = [] ∧ s.nxt = [])) : Inv f P l (s.step f) := by
  obtain ⟨cur, nxt, inp, out, done⟩ := s
  obtain ⟨hperm, hds, hos, hole, hmem, hfull, hbig, hdl⟩ := hs
  simp only at hperm hds hos hole hmem hfull hbig hdl hne
  cases cur with
  | nil =>
    have hn : nxt ≠ [] := fun h => hne ⟨rfl, h⟩
    simp only [St.step]
    have hbig' : P ≤ out.length := by
      rcases hbig with h | h
      · simpa using h
      · exact absurd h.2 hn
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine List.Perm.trans ?_ hperm
      classical
      rw [List.perm_iff_count]; intro a
      simp [List.count_append] <;> omega
    · intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact hds r hr
      · rw [List.mem_singleton.1 hr]; exact hos
    · simp [KSorted]
    · simp
    · simpa using hmem
    · intro hi
      simpa using hfull hi
    · by_cases hi : inp = []
      · exact Or.inr ⟨hi, rfl⟩
      · left
        have := hfull hi
        simp only [List.length_nil, zero_add] at this
        simp [this]
    · intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact hdl r hr
      · simp at hr; subst hr; exact hbig'
  | cons c cs =>
    have hx := extMin_perm f c cs
    have hm := extMin_le f c cs
    have hlen := extMin_length f c cs
    set x := (extMin f c cs).1 with hxdef
    set r := (extMin f c cs).2 with hrdef
    have hxmem : x ∈ c :: cs := hx.subset (List.mem_cons_self)
    have hrmem : ∀ z ∈ r, z ∈ c :: cs := fun z hz => hx.subset (List.mem_cons_of_mem _ hz)
    have hout_sorted : KSorted f (out ++ [x]) := by
      unfold KSorted at hos ⊢
      rw [List.pairwise_append]
      refine ⟨hos, List.pairwise_singleton _ _, ?_⟩
      intro o ho y hy
      simp only [List.mem_singleton] at hy
      subst hy
      exact hole o ho x hxmem
    have hout_le : ∀ o ∈ out ++ [x], ∀ z ∈ r, f o ≤ f z := by
      intro o ho z hz
      rcases List.mem_append.1 ho with ho | ho
      · exact hole o ho z (hrmem z hz)
      · simp only [List.mem_singleton] at ho
        subst ho
        exact hm z (hrmem z hz)
    have hcount : ∀ a : α, True := fun _ => trivial
    cases inp with
    | nil =>
      simp only [St.step, ← hxdef, ← hrdef]
      refine ⟨?_, hds, hout_sorted, hout_le, ?_, by simp, ?_, hdl⟩
      all_goals try dsimp only
      · refine List.Perm.trans ?_ hperm
        classical
        rw [List.perm_iff_count]; intro a
        have := hx.count_eq a
        simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢
        omega
      · simp only [List.length_cons] at hmem
        omega
      · rcases hbig with h | h
        · left
          simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
          omega
        · exact Or.inr ⟨rfl, h.2⟩
    | cons y ys =>
      simp only [St.step, ← hxdef, ← hrdef]
      by_cases hy : f y < f x
      · simp only [hy, ↓reduceIte]
        refine ⟨?_, hds, hout_sorted, hout_le, ?_, ?_, ?_, hdl⟩
        all_goals try dsimp only
        · refine List.Perm.trans ?_ hperm
          classical
          rw [List.perm_iff_count]; intro a
          have := hx.count_eq a
          simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢
          omega
        · simp only [List.length_cons] at hmem ⊢
          omega
        · intro _
          have := hfull (by simp)
          simp only [List.length_cons] at this ⊢
          omega
        · rcases hbig with h | h
          · left
            simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
            omega
          · simp at h
      · simp only [hy, ↓reduceIte]
        refine ⟨?_, hds, hout_sorted, ?_, ?_, ?_, ?_, hdl⟩
        all_goals try dsimp only
        · refine List.Perm.trans ?_ hperm
          classical
          rw [List.perm_iff_count]; intro a
          have := hx.count_eq a
          simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢
          omega
        · intro o ho z hz
          rcases List.mem_cons.1 hz with rfl | hz
          · rcases List.mem_append.1 ho with ho | ho
            · exact (hole o ho x hxmem).trans (not_lt.1 hy)
            · simp only [List.mem_singleton] at ho
              subst ho
              exact not_lt.1 hy
          · exact hout_le o ho z hz
        · simp only [List.length_cons] at hmem ⊢
          omega
        · intro _
          have := hfull (by simp)
          simp only [List.length_cons] at this ⊢
          omega
        · rcases hbig with h | h
          · left
            simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
            omega
          · simp at h

theorem Inv.init (P : ℕ) (l : List α) : Inv f P l (St.init P l) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [St.init]
  · simp [St.init]
  · simp [St.init, KSorted]
  · simp [St.init]
  · simp [St.init]
  · intro h
    simp only [St.init, ne_eq, List.drop_eq_nil_iff, not_le] at h
    simp [St.init, h.le]
  · by_cases h : l.length ≤ P
    · right; simp [St.init, h]
    · left; simp [St.init]; omega
  · simp [St.init]

theorem ite_le_one (p : Prop) [Decidable p] : (if p then 1 else 0) ≤ 1 := by
  split_ifs <;> omega

/-- A measure that decreases at each step. -/
def St.meas (s : St α) : ℕ :=
  2 * (s.cur.length + s.nxt.length + s.inp.length) + (if s.cur = [] then 1 else 0)

theorem meas_step (s : St α) (hne : ¬(s.cur = [] ∧ s.nxt = [])) : (s.step f).meas < s.meas := by
  obtain ⟨cur, nxt, inp, out, done⟩ := s
  simp only at hne
  cases cur with
  | nil =>
    have hn : nxt ≠ [] := fun h => hne ⟨rfl, h⟩
    simp only [St.step, St.meas]
    simp [hn]
  | cons c cs =>
    have hlen := extMin_length f c cs
    have h1 := ite_le_one ((extMin f c cs).2 = [])
    cases inp with
    | nil =>
      simp only [St.step, St.meas, List.length_cons, List.length_nil, reduceCtorEq, ↓reduceIte]
      by_cases hr : (extMin f c cs).2 = [] <;> simp [hr] <;> omega
    | cons y ys =>
      by_cases hy : f y < f (extMin f c cs).1
      · simp only [St.step, St.meas, List.length_cons, reduceCtorEq, ↓reduceIte, hy]
        omega
      · simp only [St.step, St.meas, List.length_cons, reduceCtorEq, ↓reduceIte, hy]
        omega

theorem init_meas (P : ℕ) (l : List α) : (St.init P l).meas ≤ 2 * l.length + 1 := by
  simp only [St.meas, St.init, List.length_take, List.length_drop, List.length_nil]
  by_cases hp : List.take P l = [] <;> simp [hp] <;> omega

theorem rsAux_done (n : ℕ) (s : St α) (h : s.meas ≤ n + 1) :
    (rsAux f n s).cur = [] ∧ (rsAux f n s).nxt = [] := by
  induction n generalizing s with
  | zero =>
    simp only [rsAux]
    unfold St.meas at h
    by_cases hc : s.cur = []
    · refine ⟨hc, List.length_eq_zero_iff.1 ?_⟩
      simp only [hc, ↓reduceIte, List.length_nil] at h
      omega
    · exfalso
      have : s.cur.length ≠ 0 := fun h0 => hc (List.length_eq_zero_iff.1 h0)
      simp only [hc, ↓reduceIte] at h
      omega
  | succ n ih =>
    simp only [rsAux]
    by_cases hd : s.cur = [] ∧ s.nxt = []
    · simpa [hd] using hd
    · rw [if_neg hd]
      exact ih _ (by have := meas_step f s hd; omega)

theorem rsAux_inv {P : ℕ} {l : List α} (n : ℕ) (s : St α) (h : Inv f P l s) :
    Inv f P l (rsAux f n s) := by
  induction n generalizing s with
  | zero => simpa [rsAux] using h
  | succ n ih =>
    simp only [rsAux]
    by_cases hd : s.cur = [] ∧ s.nxt = []
    · simpa [hd] using h
    · rw [if_neg hd]
      exact ih _ (h.step f hd)

/-- The final state: nothing is left in memory or in the input. -/
theorem final_state {P : ℕ} (hP : 1 ≤ P) (l : List α) :
    Inv f P l (rsAux f (2 * l.length) (St.init P l)) ∧
      (rsAux f (2 * l.length) (St.init P l)).inp = [] := by
  have hinv := rsAux_inv f (2 * l.length) _ (Inv.init f P l)
  have hd := rsAux_done f (2 * l.length) (St.init P l) (init_meas P l)
  refine ⟨hinv, ?_⟩
  by_contra hne
  have := hinv.full hne
  rw [hd.1, hd.2] at this
  simp at this
  omega

theorem runs_perm {P : ℕ} (hP : 1 ≤ P) (l : List α) : (runs f P l).flatten.Perm l := by
  obtain ⟨hinv, hi⟩ := final_state f hP l
  have h := hinv.perm
  have hd := rsAux_done f (2 * l.length) (St.init P l) (init_meas P l)
  rw [hd.1, hd.2, hi] at h
  simp only [runs]
  split_ifs with ho
  · rw [ho] at h
    simpa using h
  · simpa using h

theorem runs_sorted {P : ℕ} (hP : 1 ≤ P) (l : List α) : ∀ r ∈ runs f P l, KSorted f r := by
  obtain ⟨hinv, -⟩ := final_state f hP l
  intro r hr
  simp only [runs] at hr
  split_ifs at hr with ho
  · exact hinv.done_sorted r hr
  · rcases List.mem_append.1 hr with hr | hr
    · exact hinv.done_sorted r hr
    · simp at hr; subst hr; exact hinv.out_sorted

/-- Every run except the last has at least `P` records. -/
theorem runs_length_ge {P : ℕ} (hP : 1 ≤ P) (l : List α) :
    ∀ r ∈ (runs f P l).dropLast, P ≤ r.length := by
  obtain ⟨hinv, -⟩ := final_state f hP l
  intro r hr
  simp only [runs] at hr
  split_ifs at hr with ho
  · exact hinv.done_len r (List.mem_of_mem_dropLast hr)
  · rw [List.dropLast_concat] at hr
    exact hinv.done_len r hr

theorem runs_nil (P : ℕ) : runs f P ([] : List α) = [] := by
  simp [runs, rsAux, St.init]


end RepSel

end TAOCP.S5_4_1
