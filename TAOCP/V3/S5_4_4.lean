/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_3

/-!
# Section 5.4.4: Reading tape backwards

A tape that is written forwards and read backwards is a stack, and a merge that reads its runs
backwards reverses their order. This file models the directions of the runs and the run counts of
the read-backward merges.

Part one works on the keys. A run of direction `A` is a list sorted in increasing order, a run of
direction `D` a list sorted in decreasing order (`IsRun`). A run read backwards has the opposite
direction (`isRun_reverse`), and the merge of runs of one direction read backwards and written
forwards is a run of the opposite direction that holds the same keys (`backMerge_isRun`,
`backMerge_perm`).

Part two works on the directions only. A tape is the list of the directions of its runs, from the
top (the run written last) to the bottom. A merge pattern of `(T - 1)`-way merges on `T` tapes
(`Merges`) takes, at each step, the top run of every tape but the output tape, all of the same
direction, and writes a run of the opposite direction on the output tape (`mstep`). The file proves
Gilstad's principle: if the runs of every tape alternate in direction and every nonempty tape has
the same direction on top (`Sync`), then every such merge can be done, and the same holds after it
with the opposite direction (`ready_of_sync`, `sync_mstep`, `sync_merges`). Each merge removes
`T - 2` runs (`tsize_merges`). The converse is exercise 11: a pattern of `(T - 1)`-way merges that
ends with one run needs alternating runs on every tape (`alt_of_merges`).

Part three is the distribution (1) of the book for read-backward polyphase merging: the perfect
distributions of Section 5.4.2 with the final output tape moved to the first place and the other
tapes in decreasing order (`rbCount`), on the levels whose final output tape is not the empty tape.
Their sum is the total of the level (`sum_rbCount`), the first count is odd and the others even
(`rbCount_parity`), the counts after the first never increase (`rbCount_anti`), and the table is
checked by `decide +kernel`. The number of merges from level `n` is the sum of the first-tape counts
of the lower levels (`total_add_merges`), and it is even exactly when the final output tape is not
the empty tape (`even_merges_iff`). Together with Gilstad's principle this gives exercise 3: with
alternating runs that start with `A` on the first tape and with `D` on the others, any pattern of
`P`-way merges that ends with one run ends with an ascending run (`rb_final`). The columns of the
table never decrease (exercise 2, `dist_le_of_lt`).

Part four runs merge patterns given by the merge vectors of the book on tapes of runs with their
directions and lengths (`vrun`), with the number of initial runs processed, which is the external
path length of the tree of the pattern. It checks the examples of the section: the balanced merge
of 8 runs and the cascade merge of 14 runs, the cascade merge without the copy and the polyphase
merge with all runs ascending (both stop on runs of opposite directions), the polyphase merge of
13 runs with alternating runs (50 runs processed), the pattern of exercise 7 (178) against
polyphase on 34 runs (180), and read-backward polyphase on the levels of table (1), which ends
with one ascending run on the first tape.

Part five is exercise 17(a): the perfect cascade distributions of six tapes that need an even
number of passes are the even levels of Section 5.4.3, with their recurrence (`cdist_even_step`).

Left out: the sentinels of exercise 1, the dummy runs and the merge numbers of exercise 5, the
tree representation and Karp's preorder merge with its asymptotic cost, the lower bound (9), the
table (10), and the exercises on optimum patterns, on read-forward merging, and on design.
-/

namespace TAOCP.S5_4_4

open Finset TAOCP.S5_4_2 TAOCP.S5_4_3

/-! ### Directions -/

/-- The direction of a run as written on tape: `A` for ascending, `D` for descending. -/
inductive Dir
  | A
  | D
  deriving DecidableEq, Repr

namespace Dir

/-- The opposite direction. -/
def flip : Dir → Dir
  | A => D
  | D => A

@[simp] lemma flip_A : flip A = D := rfl

@[simp] lemma flip_D : flip D = A := rfl

@[simp] lemma flip_flip (d : Dir) : d.flip.flip = d := by cases d <;> rfl

lemma flip_ne (d : Dir) : d.flip ≠ d := by cases d <;> decide

lemma ne_flip (d : Dir) : d ≠ d.flip := by cases d <;> decide

lemma eq_flip_of_ne {e d : Dir} (h : e ≠ d) : e = d.flip := by
  cases e <;> cases d <;> first | rfl | exact absurd rfl h

lemma eq_of_flip_ne {b d : Dir} (h : d.flip ≠ b) : b = d := by
  cases b <;> cases d <;> first | rfl | exact absurd rfl h

/-- `d` flipped `k` times. -/
def iter (d : Dir) : ℕ → Dir
  | 0 => d
  | k + 1 => (iter d k).flip

lemma iter_succ (d : Dir) (k : ℕ) : d.iter (k + 1) = (d.iter k).flip := rfl

lemma iter_flip (d : Dir) (k : ℕ) : d.flip.iter k = (d.iter k).flip := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ, iter_succ, ih]

lemma iter_succ' (d : Dir) (k : ℕ) : d.iter (k + 1) = d.flip.iter k := by
  rw [iter_flip, iter_succ]

lemma iter_two_mul (d : Dir) (m : ℕ) : d.iter (2 * m) = d := by
  induction m with
  | zero => rfl
  | succ m ih => rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, iter_succ, iter_succ, ih, flip_flip]

lemma iter_of_even (d : Dir) {k : ℕ} (h : Even k) : d.iter k = d := by
  obtain ⟨m, rfl⟩ := h
  rw [← two_mul, iter_two_mul]

lemma iter_of_odd (d : Dir) {k : ℕ} (h : Odd k) : d.iter k = d.flip := by
  obtain ⟨m, rfl⟩ := h
  rw [iter_succ, iter_two_mul]

/-- The order test of a run of direction `d`: `le d x y` says that `x` may come before `y`. -/
def le : Dir → ℕ → ℕ → Bool
  | A, x, y => decide (x ≤ y)
  | D, x, y => decide (y ≤ x)

lemma le_trans' (d : Dir) (a b c : ℕ) (h1 : d.le a b) (h2 : d.le b c) : d.le a c := by
  cases d <;> simp only [le, decide_eq_true_eq] at * <;> omega

lemma le_total' (d : Dir) (a b : ℕ) : (d.le a b || d.le b a) = true := by
  cases d <;> simp only [le, Bool.or_eq_true, decide_eq_true_eq] <;> omega

lemma flip_le (d : Dir) (a b : ℕ) : d.flip.le a b = d.le b a := by cases d <;> rfl

end Dir

open Dir

/-! ### Runs of keys and the backward merge -/

/-- A list of keys is a run of direction `d` when it is sorted in that direction. -/
def IsRun (d : Dir) (l : List ℕ) : Prop := l.Pairwise fun x y => d.le x y = true

/-- A run read backwards has the opposite direction. -/
theorem isRun_reverse {d : Dir} {l : List ℕ} (h : IsRun d l) : IsRun d.flip l.reverse := by
  unfold IsRun at *
  rw [List.pairwise_reverse]
  exact h.imp fun hab => (flip_le d _ _).trans hab

/-- The merge of the streams `ls`, each sorted in direction `d`, into one stream. -/
def mergeAll (d : Dir) : List (List ℕ) → List ℕ
  | [] => []
  | l :: ls => List.merge l (mergeAll d ls) d.le

theorem mergeAll_isRun {d : Dir} :
    ∀ {ls : List (List ℕ)}, (∀ l ∈ ls, IsRun d l) → IsRun d (mergeAll d ls)
  | [], _ => List.Pairwise.nil
  | l :: ls, h =>
    List.pairwise_merge (Dir.le_trans' d) (Dir.le_total' d) _ _ (h l (by simp))
      (mergeAll_isRun fun l' hl' => h l' (by simp [hl']))

theorem mergeAll_perm (d : Dir) : ∀ ls : List (List ℕ), (mergeAll d ls).Perm ls.flatten
  | [] => List.Perm.refl _
  | l :: ls => List.Perm.trans (List.merge_perm_append d.le) ((mergeAll_perm d ls).append_left l)

/-- The merge of the runs `rs` of a pass that reads backwards: each run `r` is read as
`r.reverse`, and the merged stream is written forwards. -/
def backMerge (d : Dir) (rs : List (List ℕ)) : List ℕ := mergeAll d.flip (rs.map List.reverse)

/-- Merging runs of direction `d` while reading backwards gives a run of the opposite direction. -/
theorem backMerge_isRun {d : Dir} {rs : List (List ℕ)} (h : ∀ r ∈ rs, IsRun d r) :
    IsRun d.flip (backMerge d rs) := by
  apply mergeAll_isRun
  intro l hl
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hl
  exact isRun_reverse (h r hr)

/-- The backward merge keeps the keys of the runs. -/
theorem backMerge_perm (d : Dir) (rs : List (List ℕ)) : (backMerge d rs).Perm rs.flatten := by
  refine (mergeAll_perm _ _).trans ?_
  induction rs with
  | nil => exact List.Perm.refl _
  | cons r rs ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact (List.reverse_perm r).append ih

/-! ### Tapes as stacks of directions -/

/-- The runs of a tape alternate in direction. The list holds the directions from the top of the
tape (the run written last) down. -/
def Alt : List Dir → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => a ≠ b ∧ Alt (b :: l)

lemma alt_cons {a : Dir} {l : List Dir} : Alt (a :: l) ↔ (∀ b ∈ l.head?, a ≠ b) ∧ Alt l := by
  cases l with
  | nil => simp [Alt]
  | cons b l => simp [Alt]

lemma eq_cons_of_head {l : List Dir} {d : Dir} (h : l.head? = some d) : l = d :: l.tail := by
  cases l with
  | nil => simp at h
  | cons a l => simp at h; simp [h]

variable {T : ℕ}

/-- The number of runs on all the tapes. -/
def tsize (t : Fin T → List Dir) : ℕ := ∑ j, (t j).length

/-- A `(T - 1)`-way merge onto tape `o` of runs of direction `d`: the top run of every other tape
is taken, and a run of direction `d.flip` is written on top of tape `o`. -/
def mstep (t : Fin T → List Dir) (o : Fin T) (d : Dir) : Fin T → List Dir :=
  fun j => if j = o then d.flip :: t o else (t j).tail

lemma mstep_self (t : Fin T → List Dir) (o : Fin T) (d : Dir) :
    mstep t o d o = d.flip :: t o := if_pos rfl

lemma mstep_ne (t : Fin T → List Dir) {o j : Fin T} (d : Dir) (h : j ≠ o) :
    mstep t o d j = (t j).tail := if_neg h

/-- The merge onto `o` can be done with runs of direction `d`: every other tape has a run of
direction `d` on top. -/
def Ready (t : Fin T → List Dir) (o : Fin T) (d : Dir) : Prop := ∀ j, j ≠ o → (t j).head? = some d

/-- `Merges t os t'`: the list `os` of output tapes is a read-backward merge pattern of
`(T - 1)`-way merges that takes the tapes `t` to the tapes `t'`. Each merge reads one run from
every tape but the output tape, all of the same direction. -/
inductive Merges : (Fin T → List Dir) → List (Fin T) → (Fin T → List Dir) → Prop
  | nil (t : Fin T → List Dir) : Merges t [] t
  | cons (t : Fin T → List Dir) (o : Fin T) (d : Dir) (os : List (Fin T)) (t' : Fin T → List Dir) :
      Ready t o d → Merges (mstep t o d) os t' → Merges t (o :: os) t'

/-- Every tape alternates, and every nonempty tape has a run of direction `d` on top. -/
def Sync (t : Fin T → List Dir) (d : Dir) : Prop := ∀ j, Alt (t j) ∧ ∀ e ∈ (t j).head?, e = d

/-- If the tapes are in step, any merge from all the nonempty tapes can be done. -/
theorem ready_of_sync {t : Fin T → List Dir} {o : Fin T} {d : Dir} (hs : Sync t d)
    (hne : ∀ j, j ≠ o → t j ≠ []) : Ready t o d := by
  intro j hj
  have h := hne j hj
  cases hc : t j with
  | nil => exact absurd hc h
  | cons a l =>
    have := (hs j).2 a (by simp [hc])
    simp [this]

/-- Gilstad's principle, one step: after a merge the tapes are in step again, with the opposite
direction on top. -/
theorem sync_mstep {t : Fin T → List Dir} {o : Fin T} {d : Dir} (hs : Sync t d)
    (hr : Ready t o d) : Sync (mstep t o d) d.flip := by
  intro j
  by_cases hj : j = o
  · subst hj
    rw [mstep_self]
    refine ⟨alt_cons.2 ⟨fun b hb => ?_, (hs j).1⟩, fun e he => ?_⟩
    · rw [(hs j).2 b hb]
      exact flip_ne d
    · simp at he
      exact he.symm
  · rw [mstep_ne t d hj]
    have hc := eq_cons_of_head (hr j hj)
    have ha := (hs j).1
    rw [hc] at ha
    obtain ⟨hne, har⟩ := alt_cons.1 ha
    exact ⟨har, fun e he => eq_flip_of_ne (hne e he).symm⟩

lemma exists_ne (hT : 2 ≤ T) (o : Fin T) : ∃ j : Fin T, j ≠ o := by
  by_cases h : (o : ℕ) = 0
  · exact ⟨⟨1, by omega⟩, fun e => by rw [Fin.ext_iff] at e; simp at e; omega⟩
  · exact ⟨⟨0, by omega⟩, fun e => by rw [Fin.ext_iff] at e; simp at e; omega⟩

/-- When the tapes are in step, a merge reads runs of the common direction. -/
theorem ready_eq (hT : 2 ≤ T) {t : Fin T → List Dir} {o : Fin T} {d e : Dir} (hs : Sync t d)
    (hr : Ready t o e) : e = d := by
  obtain ⟨j, hj⟩ := exists_ne hT o
  exact (hs j).2 e (by rw [hr j hj]; rfl)

/-- Gilstad's principle: from tapes in step with direction `d` on top, every pattern of
`(T - 1)`-way merges keeps them in step, and after `k` merges the direction on top is `d` flipped
`k` times. -/
theorem sync_merges (hT : 2 ≤ T) {t t' : Fin T → List Dir} {os : List (Fin T)} {d : Dir}
    (hs : Sync t d) (h : Merges t os t') : Sync t' (d.iter os.length) := by
  induction h generalizing d with
  | nil t => exact hs
  | cons t o e os t' hr _ ih =>
    have he := ready_eq hT hs hr
    subst he
    rw [List.length_cons, iter_succ']
    exact ih (sync_mstep hs hr)

/-- Backwards: if a merge can be done and the tapes are in step after it, they were in step
before it. -/
theorem sync_of_mstep {t : Fin T → List Dir} {o : Fin T} {d e : Dir} (hr : Ready t o d)
    (hs : Sync (mstep t o d) e) : Sync t d := by
  have ho := hs o
  rw [mstep_self] at ho
  have hed : d.flip = e := ho.2 d.flip (by simp)
  intro j
  by_cases hj : j = o
  · subst hj
    obtain ⟨hne, hal⟩ := alt_cons.1 ho.1
    exact ⟨hal, fun b hb => eq_of_flip_ne (hne b hb)⟩
  · have hc := eq_cons_of_head (hr j hj)
    have hj' := hs j
    rw [mstep_ne t d hj] at hj'
    rw [hc]
    refine ⟨alt_cons.2 ⟨fun b hb => ?_, hj'.1⟩, fun x hx => ?_⟩
    · rw [hj'.2 b hb, ← hed]
      exact ne_flip d
    · simp at hx
      exact hx.symm

theorem sync_of_merges {t t' : Fin T → List Dir} {os : List (Fin T)} {e : Dir}
    (h : Merges t os t') (hs : Sync t' e) : ∃ d, Sync t d := by
  induction h with
  | nil t => exact ⟨e, hs⟩
  | cons t o d os t' hr _ ih =>
    obtain ⟨d', hd'⟩ := ih hs
    exact ⟨d, sync_of_mstep hr hd'⟩

lemma length_le_tsize (t : Fin T → List Dir) (j : Fin T) : (t j).length ≤ tsize t :=
  Finset.single_le_sum (f := fun i => (t i).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)

lemma pair_le_tsize (t : Fin T → List Dir) {j k : Fin T} (hjk : j ≠ k) :
    (t j).length + (t k).length ≤ tsize t := by
  have := Finset.sum_le_sum_of_subset (f := fun i => (t i).length) (Finset.subset_univ {j, k})
  rwa [Finset.sum_pair hjk] at this

/-- One run in all is a state in step. -/
theorem sync_single {t : Fin T → List Dir} (h1 : tsize t = 1) : ∃ e, Sync t e := by
  by_cases hall : ∀ j, t j = []
  · simp [tsize, hall] at h1
  · simp only [not_forall] at hall
    obtain ⟨j, hj⟩ := hall
    have hl := length_le_tsize t j
    rw [h1] at hl
    obtain ⟨x, hx⟩ : ∃ x, t j = [x] := by
      rcases hc : t j with _ | ⟨x, _ | ⟨y, r⟩⟩
      · exact absurd hc hj
      · exact ⟨x, rfl⟩
      · rw [hc] at hl; simp at hl
    refine ⟨x, fun k => ?_⟩
    by_cases hk : k = j
    · subst hk
      rw [hx]
      exact ⟨trivial, fun e he => by simp at he; exact he.symm⟩
    · have := pair_le_tsize t (Ne.symm hk)
      rw [h1, hx, List.length_singleton] at this
      have h0 : t k = [] := List.length_eq_zero_iff.1 (by omega)
      rw [h0]
      exact ⟨trivial, fun e he => by simp at he⟩

/-- Exercise 11: a merge pattern of `(T - 1)`-way merges that ends with one run needs alternating
runs on every tape. -/
theorem alt_of_merges {t t' : Fin T → List Dir} {os : List (Fin T)} (h : Merges t os t')
    (h1 : tsize t' = 1) (j : Fin T) : Alt (t j) := by
  obtain ⟨e, he⟩ := sync_single h1
  obtain ⟨d, hd⟩ := sync_of_merges h he
  exact (hd j).1

/-- A merge removes `T - 2` runs: it reads `T - 1` and writes one. -/
theorem tsize_mstep {t : Fin T → List Dir} {o : Fin T} {d : Dir} (hr : Ready t o d) :
    tsize (mstep t o d) + T = tsize t + 2 := by
  unfold tsize
  have h : ∀ j, (mstep t o d j).length + 1 = (t j).length + if j = o then 2 else 0 := by
    intro j
    by_cases hj : j = o
    · subst hj
      rw [mstep_self, if_pos rfl, List.length_cons]
    · rw [mstep_ne t d hj, if_neg hj, eq_cons_of_head (hr j hj)]
      simp
  calc ∑ j, (mstep t o d j).length + T = ∑ j, ((mstep t o d j).length + 1) := by
        simp [Finset.sum_add_distrib]
    _ = ∑ j, ((t j).length + if j = o then 2 else 0) := Finset.sum_congr rfl fun j _ => h j
    _ = ∑ j, (t j).length + 2 := by simp [Finset.sum_add_distrib]

/-- The count of runs along a merge pattern: `s` merges on `T` tapes remove `(T - 2) s` runs. -/
theorem tsize_merges {t t' : Fin T → List Dir} {os : List (Fin T)} (h : Merges t os t') :
    tsize t' + T * os.length = tsize t + 2 * os.length := by
  induction h with
  | nil t => simp
  | cons t o d os t' hr _ ih =>
    have := tsize_mstep hr
    rw [List.length_cons, mul_add, mul_add]
    linarith

/-! ### The distribution (1) for read-backward polyphase merging -/

/-- The tape of Section 5.4.2 that is placed at position `j` of table (1): position `0` holds the
final output tape, and the next positions hold the other tapes in their order, which is the order
of decreasing counts. -/
def rbIdx (P n j : ℕ) : ℕ :=
  if j = 0 then finalTape P n else if j ≤ finalTape P n then j - 1 else j

/-- The count of runs at position `j` (tape `T(j+1)`) of table (1) on `P` input tapes at level
`n`. The subtraction `j - 1` in `rbIdx` is exact because `j ≠ 0` there. -/
def rbCount (P n j : ℕ) : ℕ := if j < P then dist P n (rbIdx P n j) else 0

/-- The row of table (1) at level `n`. -/
def rbRow (P n : ℕ) : List ℕ := (List.range P).map (rbCount P n)

/-- Table (1) of the book for six tapes: levels `0, 2, 3, 4, 5, 6, 8`. -/
example : [0, 2, 3, 4, 5, 6, 8].map (rbRow 5) =
    [[1, 0, 0, 0, 0], [1, 2, 2, 2, 2], [3, 4, 4, 4, 2], [7, 8, 8, 6, 4], [15, 16, 14, 12, 8],
      [31, 30, 28, 24, 16], [61, 120, 116, 108, 92]] := by decide +kernel

/-- The totals of table (1). -/
example : [0, 2, 3, 4, 5, 6, 8].map (total 5) = [1, 9, 17, 33, 65, 129, 497] := by decide +kernel

/-- Levels `1` and `7` are skipped: their final output tape is the empty tape. -/
example : [0, 1, 2, 3, 4, 5, 6, 7, 8].map (finalTape 5) = [0, 5, 4, 3, 2, 1, 0, 5, 4] := by
  decide +kernel

/-- The final tape goes down by one at each level, cyclically. -/
theorem finalTape_add_mod (P n : ℕ) : (finalTape P n + n) % (P + 1) = 0 := by
  induction n with
  | zero => simp [finalTape]
  | succ n ih =>
    simp only [finalTape]
    split_ifs with h
    · rw [h] at ih
      rw [show P + (n + 1) = n + (P + 1) by omega, Nat.add_mod_right]
      simpa using ih
    · rw [show finalTape P n - 1 + (n + 1) = finalTape P n + n by omega]
      exact ih

/-- For six tapes the skipped levels are `1, 7, 13, ...`. -/
theorem finalTape_five (n : ℕ) : finalTape 5 n = 5 ↔ n % 6 = 1 := by
  have h1 := finalTape_add_mod 5 n
  have h2 := finalTape_le 5 n
  omega

/-- The row of table (1) is the level of Section 5.4.2 in another order: same sum. -/
theorem sum_rbCount {P n : ℕ} (hf : finalTape P n < P) :
    ∑ j ∈ range P, rbCount P n j = total P n := by
  unfold total
  refine Finset.sum_nbij' (rbIdx P n)
    (fun i => if i = finalTape P n then 0 else if i < finalTape P n then i + 1 else i)
    ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    unfold rbIdx
    split_ifs <;> omega
  · intro i hi
    rw [Finset.mem_range] at hi ⊢
    split_ifs <;> omega
  · intro j hj
    rw [Finset.mem_range] at hj
    unfold rbIdx
    split_ifs <;> omega
  · intro i hi
    rw [Finset.mem_range] at hi
    rcases lt_trichotomy i (finalTape P n) with h | h | h
    · rw [if_neg (by omega), if_pos h]
      unfold rbIdx
      rw [if_neg (by omega), if_pos (by omega)]
      omega
    · rw [if_pos h]
      unfold rbIdx
      rw [if_pos rfl]
      exact h.symm
    · rw [if_neg (by omega), if_neg (by omega)]
      unfold rbIdx
      rw [if_neg (by omega), if_neg (by omega)]
  · intro j hj
    simp [rbCount, Finset.mem_range.1 hj]

/-- In table (1) the first tape gets an odd number of runs and the other tapes even numbers. -/
theorem rbCount_parity {P n : ℕ} (hP : 0 < P) (hf : finalTape P n < P) :
    Odd (rbCount P n 0) ∧ ∀ j, 1 ≤ j → Even (rbCount P n j) := by
  have hpar := (parity_rule hP n).2 hf
  refine ⟨?_, fun j hj => ?_⟩
  · simp only [rbCount, if_pos hP, rbIdx]
    exact (hpar _ hf).2 rfl
  · unfold rbCount
    split_ifs with hjP
    · rw [← Nat.not_odd_iff_even]
      intro ho
      have hi : rbIdx P n j < P := by unfold rbIdx; split_ifs <;> omega
      have := (hpar _ hi).1 ho
      unfold rbIdx at this
      split_ifs at this <;> omega
    · exact ⟨0, rfl⟩

/-- In table (1) the tapes after the first are in order of decreasing counts. -/
theorem rbCount_anti {P n j k : ℕ} (hP : 0 < P) (hj : 1 ≤ j) (hjk : j ≤ k) :
    rbCount P n k ≤ rbCount P n j := by
  unfold rbCount
  by_cases hk : k < P
  · rw [if_pos hk, if_pos (by omega)]
    apply dist_antitone hP n
    unfold rbIdx
    split_ifs <;> omega
  · rw [if_neg hk]
    exact Nat.zero_le _

/-- Exercise 2: the counts never decrease from a level to a higher level, whatever the tapes
compared. The smallest count of level `n + 1` is the largest count of level `n`. -/
theorem dist_le_of_lt {P : ℕ} (hP : 0 < P) {n m : ℕ} (hnm : n < m) {i j : ℕ}
    (hj : j < P) : dist P n i ≤ dist P m j := by
  have base : ∀ k a b, b < P → dist P k a ≤ dist P (k + 1) b := by
    intro k a b hb
    rw [dist_succ_of_lt hb]
    have := dist_antitone hP k (Nat.zero_le a)
    omega
  induction m, hnm using Nat.le_induction generalizing j with
  | base => exact base n i j hj
  | succ m hm ih => exact (ih hP).trans (base m 0 j hj)

/-- The tape whose bottom run has direction `b` and which holds `m` alternating runs, listed from
the top. -/
def stk (b : Dir) : ℕ → List Dir
  | 0 => []
  | m + 1 => b.iter m :: stk b m

lemma length_stk (b : Dir) (m : ℕ) : (stk b m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [stk, ih]

lemma alt_stk (b : Dir) (m : ℕ) : Alt (stk b m) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    refine alt_cons.2 ⟨fun x hx => ?_, ih⟩
    cases m with
    | zero => simp [stk] at hx
    | succ m =>
      simp only [stk, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      rw [← hx, iter_succ]
      exact flip_ne _

/-- The start of read-backward polyphase merging on `P + 1` tapes from level `n` of table (1):
tape `T1` starts with an ascending run, the next tapes with a descending run, the runs alternate,
and the last tape is empty. -/
def rbStart (P n : ℕ) : Fin (P + 1) → List Dir :=
  fun j => stk (if (j : ℕ) = 0 then A else D) (rbCount P n j)

theorem tsize_rbStart {P n : ℕ} (hf : finalTape P n < P) : tsize (rbStart P n) = total P n := by
  unfold tsize rbStart
  simp only [length_stk]
  rw [Fin.sum_univ_eq_sum_range (fun j => rbCount P n j) (P + 1), Finset.sum_range_succ,
    sum_rbCount hf]
  simp [rbCount]

/-- With the parities of table (1), every tape has an ascending run on top. -/
theorem sync_rbStart {P n : ℕ} (hP : 0 < P) (hf : finalTape P n < P) : Sync (rbStart P n) A := by
  obtain ⟨h0, h1⟩ := rbCount_parity hP hf
  intro j
  refine ⟨alt_stk _ _, fun e he => ?_⟩
  unfold rbStart at he
  by_cases hj : (j : ℕ) = 0
  · rw [if_pos hj, hj] at he
    obtain ⟨m, hm⟩ := h0
    rw [hm] at he
    simp only [stk, List.head?_cons, Option.mem_def, Option.some.injEq] at he
    rw [← he, iter_of_even A (by simp)]
  · rw [if_neg hj] at he
    have hev := h1 j (by omega)
    cases hc : rbCount P n j with
    | zero => rw [hc] at he; simp [stk] at he
    | succ m =>
      rw [hc] at he
      simp only [stk, List.head?_cons, Option.mem_def, Option.some.injEq] at he
      rw [hc] at hev
      have hm : Odd m := by
        rcases Nat.even_or_odd m with h | h
        · exact absurd hev (by rw [Nat.not_even_iff_odd]; exact h.add_one)
        · exact h
      rw [← he, iter_of_odd D hm, flip_D]

/-- The number of merges of read-backward polyphase from level `n`: the phase from level `k + 1`
does `a_k` merges, where `a_k` is the first-tape count of level `k`. -/
def rbMerges (P n : ℕ) : ℕ := ∑ k ∈ range n, dist P k 0

/-- The total of level `n` is `1 + (P - 1) M`, with `M` merges; written without subtraction. -/
theorem total_add_merges {P : ℕ} (hP : 0 < P) (n : ℕ) :
    total P n + rbMerges P n = 1 + P * rbMerges P n := by
  induction n with
  | zero => simp [rbMerges, total_zero hP]
  | succ n ih =>
    have h := total_step hP n
    rw [rbMerges, Finset.sum_range_succ, ← rbMerges, mul_add]
    linarith

lemma odd_dist_zero_iff {P : ℕ} (hP : 0 < P) (k : ℕ) :
    Odd (dist P k 0) ↔ finalTape P k = 0 ∨ finalTape P k = P := by
  obtain ⟨hA, hB⟩ := parity_rule hP k
  have hle := finalTape_le P k
  by_cases h : finalTape P k = P
  · exact ⟨fun _ => Or.inr h, fun _ => hA h 0 hP⟩
  · rw [(hB (by omega) 0 hP)]
    constructor
    · intro e; exact Or.inl e.symm
    · rintro (e | e)
      · exact e.symm
      · exact absurd e h

/-- The number of merges from level `n` is even exactly when the final output tape is not the
empty tape. -/
theorem even_merges_iff {P : ℕ} (hP : 0 < P) (n : ℕ) :
    Even (rbMerges P n) ↔ finalTape P n ≠ P := by
  induction n with
  | zero =>
    rw [show rbMerges P 0 = 0 from rfl, show finalTape P 0 = 0 from rfl]
    exact ⟨fun _ => by omega, fun _ => ⟨0, rfl⟩⟩
  | succ n ih =>
    have ha := odd_dist_zero_iff hP n
    have hf := finalTape_le P n
    rw [Nat.even_iff] at ih ⊢
    rw [Nat.odd_iff] at ha
    rw [show rbMerges P (n + 1) = rbMerges P n + dist P n 0 from Finset.sum_range_succ _ _]
    simp only [finalTape]
    by_cases h0 : finalTape P n = 0
    · have hfa : dist P n 0 % 2 = 1 := ha.2 (Or.inl h0)
      have hm : rbMerges P n % 2 = 0 := ih.2 (by omega)
      rw [if_pos h0]
      constructor
      · intro h; omega
      · intro h; exact absurd rfl h
    · rw [if_neg h0]
      by_cases hP' : finalTape P n = P
      · have hfa := ha.2 (Or.inr hP')
        have hm : rbMerges P n % 2 ≠ 0 := fun h => ih.1 h hP'
        constructor
        · intro _; omega
        · intro _; omega
      · have hfa : dist P n 0 % 2 ≠ 1 := fun h => by
          rcases ha.1 h with e | e
          · exact h0 e
          · exact hP' e
        have hm : rbMerges P n % 2 = 0 := ih.2 hP'
        constructor
        · intro _; omega
        · intro _; omega

/-- Exercise 3 for `P ≥ 2` input tapes: from a level of table (1), any pattern of `P`-way merges
that ends with one run ends with an ascending run. The number of merges is `M`, which is even. -/
theorem rb_final {P n : ℕ} (hP : 2 ≤ P) (hf : finalTape P n < P) {os : List (Fin (P + 1))}
    {t' : Fin (P + 1) → List Dir} (h : Merges (rbStart P n) os t') (h1 : tsize t' = 1)
    (j : Fin (P + 1)) (hj : t' j ≠ []) : t' j = [A] := by
  have hs := sync_merges (by omega) (sync_rbStart (by omega) hf) h
  have hsz := tsize_merges h
  rw [h1, tsize_rbStart hf] at hsz
  have hm := total_add_merges (P := P) (by omega) n
  have hsM : os.length = rbMerges P n := by
    have a : (1 : ℤ) + (P + 1) * os.length = total P n + 2 * os.length := by exact_mod_cast hsz
    have b : (total P n : ℤ) + rbMerges P n = 1 + P * rbMerges P n := by exact_mod_cast hm
    have c : ((P : ℤ) - 1) * os.length = ((P : ℤ) - 1) * rbMerges P n := by
      linear_combination a + b
    have hP1 : ((P : ℤ) - 1) ≠ 0 := by omega
    exact_mod_cast mul_left_cancel₀ hP1 c
  have he : Even os.length := by
    rw [hsM]
    exact (even_merges_iff (by omega) n).2 (by omega)
  rw [iter_of_even A he] at hs
  have hl := length_le_tsize t' j
  rw [h1] at hl
  obtain ⟨x, hx⟩ : ∃ x, t' j = [x] := by
    rcases hc : t' j with _ | ⟨x, _ | ⟨y, r⟩⟩
    · exact absurd hc hj
    · exact ⟨x, rfl⟩
    · rw [hc] at hl; simp at hl
  rw [hx, (hs j).2 x (by simp [hx])]

/-! ### Merge patterns given by merge vectors -/

/-- One merge given by a merge vector `y` of the book (`1` for an input tape, `-1` for the output
tape, `0` for a tape not used), on tapes that list their runs (direction and length in initial
runs) from the top. The result is `none` when an input tape is empty or when the runs on top of
the input tapes are not all of the same direction. Otherwise it is the new tapes and the length of
the run written. -/
def vstep (y : List ℤ) (s : List (List (Dir × ℕ))) : Option (List (List (Dir × ℕ)) × ℕ) := do
  let tops ← ((y.zip s).filter fun p => p.1 = 1).mapM fun p => p.2.head?
  let r ← tops.head?
  if tops.all fun q => q.1 = r.1 then
    let m := (tops.map Prod.snd).sum
    some ((y.zip s).map fun p =>
      if p.1 = 1 then p.2.tail else if p.1 = -1 then (r.1.flip, m) :: p.2 else p.2, m)
  else none

/-- Runs the merge vectors in order. The second component is the number of initial runs processed,
which is the external path length of the tree of the pattern. -/
def vrun : List (List ℤ) → List (List (Dir × ℕ)) → Option (List (List (Dir × ℕ)) × ℕ)
  | [], s => some (s, 0)
  | y :: ys, s => do
    let (s1, m) ← vstep y s
    let (s2, k) ← vrun ys s1
    pure (s2, m + k)

/-- Tapes of initial runs, each tape given by the directions of its runs in the order written. -/
def written (ws : List (List Dir)) : List (List (Dir × ℕ)) :=
  ws.map fun w => w.reverse.map fun d => (d, 1)

/-- `m` alternating runs in the order written, starting with direction `b`. -/
def altW (b : Dir) (m : ℕ) : List Dir := (List.range m).map b.iter

/-- The balanced merge of 8 runs on four tapes ends with a descending run of 8 on `T3`. -/
example : vrun [[1, 1, -1, 0], [1, 1, 0, -1], [1, 1, -1, 0], [1, 1, 0, -1], [-1, 0, 1, 1],
    [0, -1, 1, 1], [1, 1, -1, 0]] (written [[A, A, A, A], [A, A, A, A], [], []]) =
    some ([[], [], [(D, 8)], []], 24) := by decide +kernel

/-- The cascade merge of 14 runs on four tapes, with the copies, ends with a descending run of 14
on `T4`. -/
example : vrun [[1, 1, 1, -1], [1, 1, 1, -1], [1, 1, 1, -1], [1, 1, -1, 0], [1, 1, -1, 0],
    [1, -1, 0, 0], [-1, 1, 1, 1], [0, -1, 1, 1], [0, 0, -1, 1], [1, 1, 1, -1]]
    (written [altW A 0 ++ [A, A, A, A, A, A], [A, A, A, A, A], [A, A, A], []]) =
    some ([[], [], [], [(D, 14)]], 42) := by decide +kernel

/-- Without the copy from `T1` to `T2` the next three-way merge would mix directions. -/
example : vrun [[1, 1, 1, -1], [1, 1, 1, -1], [1, 1, 1, -1], [1, 1, -1, 0], [1, 1, -1, 0],
    [1, -1, 1, 1]] (written [[A, A, A, A, A, A], [A, A, A, A, A], [A, A, A], []]) = none := by
  decide +kernel

/-- The merge vectors of the polyphase merge of 13 runs on three tapes. -/
def poly13 : List (List ℤ) :=
  List.replicate 5 [1, 1, -1] ++ List.replicate 3 [-1, 1, 1] ++ List.replicate 2 [1, -1, 1] ++
    [[1, 1, -1], [-1, 1, 1]]

/-- Polyphase on 13 ascending runs gets stuck at the second phase. -/
example : vrun poly13 (written [List.replicate 5 A, List.replicate 8 A, []]) = none := by
  decide +kernel

/-- With alternating runs the polyphase merge of 13 runs ends with an ascending run of 13 on `T1`,
after processing 50 initial runs. -/
example : vrun poly13 (written [[A, D, A, D, A], [D, A, D, A, D, A, D, A], []]) =
    some ([[(A, 13)], [], []], 50) := by decide +kernel

/-- The merge vectors of exercise 7, from `y^(33)` down to `y^(1)`. -/
def ex7 : List (List ℤ) :=
  [[1, -1, 1], [1, 1, -1], [1, 1, -1], [1, 1, -1], [1, -1, 1], [-1, 1, 1], [1, -1, 1],
    [1, -1, 1], [1, 1, -1], [1, -1, 1], [1, -1, 1], [1, -1, 1], [-1, 1, 1], [1, 1, -1],
    [-1, 1, 1], [1, 1, -1], [1, 1, -1], [1, 1, -1], [1, 1, -1], [1, -1, 1], [1, -1, 1],
    [-1, 1, 1], [1, 1, -1], [1, 1, -1], [1, -1, 1], [1, 1, -1], [1, 1, -1], [1, 1, -1],
    [-1, 1, 1], [1, -1, 1], [-1, 1, 1], [1, -1, 1], [-1, 1, 1]]

/-- The pattern of exercise 7 on the distribution `(20, 9, 5)` with alternating runs ends with an
ascending run of 34 on `T1` and processes 178 initial runs. -/
example : vrun ex7 (written [altW A 20, altW D 9, altW D 5]) = some ([[(A, 34)], [], []], 178) := by
  decide +kernel

/-- The merge vectors of the polyphase merge on run counts `c` (one tape empty): each phase writes
on the empty tape as many runs as the smallest other tape holds. `fuel` bounds the number of
phases. The subtraction `c_j - k` is exact because `k` is the smallest count. -/
def polyPlan : ℕ → List ℕ → List (List ℤ)
  | 0, _ => []
  | fuel + 1, c =>
    match c.findIdx? (· == 0) with
    | none => []
    | some o =>
      let k := ((c.eraseIdx o).min?).getD 0
      if k = 0 then [] else
        List.replicate k ((List.range c.length).map fun j => if j = o then -1 else 1) ++
          polyPlan fuel ((List.range c.length).map fun j => if j = o then k else c.getD j 0 - k)

/-- Polyphase on 34 runs, distributed `(21, 13, 0)` with alternating runs, processes 180 initial
runs, more than the 178 of exercise 7. -/
example : vrun (polyPlan 10 [21, 13, 0]) (written [altW D 21, altW D 13, []]) =
    some ([[], [], [(A, 34)]], 180) := by decide +kernel

/-- The tapes of level `n` of table (1), with alternating runs that start with `A` on `T1` and
with `D` on the other tapes. -/
def rbTapes (P n : ℕ) : List (List (Dir × ℕ)) :=
  written ((List.range (P + 1)).map fun j => altW (if j = 0 then A else D) (rbCount P n j))

/-- Read-backward polyphase on the levels `2` to `6` of table (1) ends with one ascending run on
`T1`. The second component is the number of initial runs processed. -/
example : [2, 3, 4, 5, 6].map (fun n => vrun (polyPlan 20 (rbRow 5 n ++ [0])) (rbTapes 5 n)) =
    [some ([[(A, 9)], [], [], [], [], []], 14), some ([[(A, 17)], [], [], [], [], []], 36),
      some ([[(A, 33)], [], [], [], [], []], 88), some ([[(A, 65)], [], [], [], [], []], 208),
      some ([[(A, 129)], [], [], [], [], []], 480)] := by decide +kernel

/-! ### Exercise 17(a): cascade distributions with an even number of passes -/

lemma cstep5 (n : ℕ) :
    cdist 5 (n + 1) 0 = cdist 5 n 0 + cdist 5 n 1 + cdist 5 n 2 + cdist 5 n 3 + cdist 5 n 4 ∧
    cdist 5 (n + 1) 1 = cdist 5 n 0 + cdist 5 n 1 + cdist 5 n 2 + cdist 5 n 3 ∧
    cdist 5 (n + 1) 2 = cdist 5 n 0 + cdist 5 n 1 + cdist 5 n 2 ∧
    cdist 5 (n + 1) 3 = cdist 5 n 0 + cdist 5 n 1 ∧ cdist 5 (n + 1) 4 = cdist 5 n 0 := by
  simp [cdist, Finset.sum_range_succ]

/-- A cascade sort from level `L` makes `L` passes, so the perfect distributions with an even
number of passes are the levels `2 n`. Two levels up, the counts `(a, b, c, d, e)` become
`(5a + 4b + 3c + 2d + e, 4a + 4b + 3c + 2d + e, 3a + 3b + 3c + 2d + e, 2a + 2b + 2c + 2d + e,
a + b + c + d + e)`. -/
theorem cdist_even_step (n : ℕ) :
    cdist 5 (n + 2) 0 = 5 * cdist 5 n 0 + 4 * cdist 5 n 1 + 3 * cdist 5 n 2 + 2 * cdist 5 n 3
      + cdist 5 n 4 ∧
    cdist 5 (n + 2) 1 = 4 * cdist 5 n 0 + 4 * cdist 5 n 1 + 3 * cdist 5 n 2 + 2 * cdist 5 n 3
      + cdist 5 n 4 ∧
    cdist 5 (n + 2) 2 = 3 * cdist 5 n 0 + 3 * cdist 5 n 1 + 3 * cdist 5 n 2 + 2 * cdist 5 n 3
      + cdist 5 n 4 ∧
    cdist 5 (n + 2) 3 = 2 * cdist 5 n 0 + 2 * cdist 5 n 1 + 2 * cdist 5 n 2 + 2 * cdist 5 n 3
      + cdist 5 n 4 ∧
    cdist 5 (n + 2) 4 = cdist 5 n 0 + cdist 5 n 1 + cdist 5 n 2 + cdist 5 n 3 + cdist 5 n 4 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := cstep5 n
  obtain ⟨b0, b1, b2, b3, b4⟩ := cstep5 (n + 1)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The table of exercise 17 (levels `0, 2, 4, 6` of Section 5.4.3) and its totals. -/
example : [0, 2, 4, 6].map (clev 5) = [[1, 0, 0, 0, 0], [5, 4, 3, 2, 1], [55, 50, 41, 29, 15],
    [671, 616, 511, 365, 190]] ∧ [0, 2, 4, 6].map (ctotal 5) = [1, 15, 190, 2353] := by
  decide +kernel

end TAOCP.S5_4_4
