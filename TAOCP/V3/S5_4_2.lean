/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 5.4.2: The polyphase merge

The section sorts with `T = P + 1` tapes by `P`-way merging. This file models the run counts of the tapes, not the records.

Part one defines the generalized Fibonacci numbers of order `p` (`gfib`). They are given by a window of `p` consecutive values that moves one step at a time (`gwin`), and the file proves the rule of the book that each value from index `p` on is the sum of the `p` values before it (`gfib_add`), the start values (`gfib_of_lt`, `gfib_pred`), the identity `F (n + p + 1) + F n = 2 F (n + p)` behind the second form of Schlegel's generating function (`gfib_add_succ`), and that `gfib 2` is `Nat.fib` (`gfib_two`).

Part two defines the perfect distributions (`dist P n i`, the number of runs on tape `i` at level `n`, with tapes numbered from `0`). Level `n + 1` is obtained from level `n` by the rule of the book: tape `i` gets the old count of tape `0` plus the old count of tape `i + 1`, and tape `P - 1` gets the old count of tape `0` only. The file proves the closed form of equations (3) and (6) in terms of `gfib` (`dist_succ_eq_sum`), the number of runs on the first tape `a_n = F (n + P - 1)` (`dist_zero_eq`), the total `t_n` of equation (6) (`total_succ_eq`), the step `t (n + 1) + a_n = t n + P a_n` (`total_step`), and tables of the levels for `P = 2`, `3` and `5`, checked by `decide`.

Part three is the polyphase merge as an operation on run counts. A state lists the counts of the `P` input tapes and, last, the empty output tape (`lev`). One phase (`phase`) merges as many runs as the shortest input tape holds, from every input tape, onto the output tape, and then moves the output tape to the front, which is the cyclic relabelling of Algorithm D. The file proves that one phase takes the perfect distribution of level `n + 1` to the one of level `n` (`phase_lev`), that `n` phases take level `n` to one run in all (`phase_iterate`, `sum_phase_iterate`), and that the merge reads `P a_n` runs and writes `a_n` runs in the phase from level `n + 1` (`phase_reads`).

Part four is the final tape of the sort (`finalTape`), and the dummy-run counts of step D4 of Algorithm D, which are the differences of two consecutive levels, are in non-increasing order from the first tape to the last (`levelUp_antitone`).

Part six is the generating functions of equation (7) for six tapes (exercise 4), the matrix of exercise 12, the parity rule of exercise 13 (`parity_rule`), and the count `N` of ordered sums with parts at most `p` of exercise 8 (`comps_card`).

Left out: the exact asymptotics of Table 1 and the tables of merge numbers, Algorithm D as a whole (with its distribution of the dummy runs), tape splitting and Caron's variant, and the exercises about the optimum placing of the dummy runs.
-/

namespace TAOCP.S5_4_2

/-! ### Generalized Fibonacci numbers -/

/-- The window of `p` consecutive values of the generalized Fibonacci sequence that starts at
index `n`. At index `0` it is `0, ..., 0, 1` (the number of zeros is `p - 1`, which is `0` for
`p = 0`, a case that carries no meaning), and each step drops the first value and appends the sum
of the window. -/
def gwin (p : ℕ) : ℕ → List ℕ
  | 0 => List.replicate (p - 1) 0 ++ [1]
  | n + 1 => (gwin p n).tail ++ [(gwin p n).sum]

/-- The generalized Fibonacci number `F_n^(p)`: it starts with `p - 1` zeros and a one, and each
later value is the sum of the `p` values before it. -/
def gfib (p n : ℕ) : ℕ := (gwin p n).headD 0

lemma length_gwin {p : ℕ} (hp : 0 < p) (n : ℕ) : (gwin p n).length = p := by
  induction n with
  | zero => simp [gwin]; omega
  | succ n ih => simp [gwin, ih]; omega

lemma sum_eq_range_getD (l : List ℕ) : l.sum = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Finset.sum_range_succ', ih, add_comm]

lemma gwin_getD {p : ℕ} (hp : 0 < p) (n i : ℕ) (hi : i < p) :
    (gwin p n).getD i 0 = gfib p (n + i) := by
  induction i generalizing n with
  | zero =>
    unfold gfib
    cases h : gwin p n <;> simp
  | succ i ih =>
    have h1 : (gwin p n).getD (i + 1) 0 = (gwin p (n + 1)).getD i 0 := by
      have hl := length_gwin hp n
      simp only [gwin, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp [hl]; omega)]
      simp [List.getElem?_tail]
    rw [h1, ih (n + 1) (by omega)]
    congr 1
    omega

/-- The rule `F_n = F_{n-1} + ... + F_{n-p}` of the book, with `n` replaced by `n + p`. -/
theorem gfib_add {p : ℕ} (hp : 0 < p) (n : ℕ) :
    gfib p (n + p) = ∑ i ∈ Finset.range p, gfib p (n + i) := by
  have h1 : gfib p (n + p) = (gwin p (n + 1)).getD (p - 1) 0 := by
    rw [gwin_getD hp (n + 1) (p - 1) (by omega)]
    congr 1
    omega
  have hl := length_gwin hp n
  have h2 : (gwin p (n + 1)).getD (p - 1) 0 = (gwin p n).sum := by
    simp only [gwin, List.getD_eq_getElem?_getD]
    have : (gwin p n).tail.length = p - 1 := by simp [hl]
    rw [List.getElem?_append_right (by omega)]
    simp [this]
  rw [h1, h2, sum_eq_range_getD, hl]
  exact Finset.sum_congr rfl fun i hi => gwin_getD hp n i (Finset.mem_range.1 hi)

/-- The first `p - 1` values are zero. -/
theorem gfib_of_lt {p : ℕ} (hp : 0 < p) {n : ℕ} (hn : n + 1 < p) : gfib p n = 0 := by
  rw [← Nat.zero_add n, ← gwin_getD hp 0 n (by omega)]
  simp only [gwin, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp; omega)]
  simp [List.getElem?_replicate, hn.ne, show n < p - 1 by omega]

/-- The value at index `p - 1` is one. -/
theorem gfib_pred {p : ℕ} (hp : 0 < p) : gfib p (p - 1) = 1 := by
  rw [← Nat.zero_add (p - 1), ← gwin_getD hp 0 (p - 1) (by omega)]
  simp only [gwin, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp

/-- The identity `F_{n+p+1} + F_n = 2 F_{n+p}`, which is the recurrence behind the second form
`(z^(p-1) - z^p) / (1 - 2 z + z^(p+1))` of the generating function (5). -/
theorem gfib_add_succ {p : ℕ} (hp : 0 < p) (n : ℕ) :
    gfib p (n + 1 + p) + gfib p n = 2 * gfib p (n + p) := by
  have h1 := gfib_add hp n
  have h2 := gfib_add hp (n + 1)
  have h3 : ∑ i ∈ Finset.range (p + 1), gfib p (n + i)
      = ∑ i ∈ Finset.range p, gfib p (n + i) + gfib p (n + p) := Finset.sum_range_succ _ _
  have h4 : ∑ i ∈ Finset.range (p + 1), gfib p (n + i)
      = ∑ i ∈ Finset.range p, gfib p (n + 1 + i) + gfib p n := by
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by congr 1; omega
  omega

/-- For `p = 2` the sequence is the Fibonacci sequence of Mathlib. -/
theorem gfib_two (n : ℕ) : gfib 2 n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih1 ih2 =>
    have := gfib_add (p := 2) (by omega) n
    simp [Finset.sum_range_succ] at this
    rw [Nat.fib_add_two, ← ih1, ← ih2]
    exact this

/-- For `p = 3` the first values (the tribonacci numbers). -/
example : (List.range 14).map (gfib 3) = [0, 0, 1, 1, 2, 4, 7, 13, 24, 44, 81, 149, 274, 504] := by
  decide

/-- For `p = 4` the first values; they include `F_13 = 401` and `F_14 = 773`. -/
example : (List.range 15).map (gfib 4) =
    [0, 0, 0, 1, 1, 2, 4, 8, 15, 29, 56, 108, 208, 401, 773] := by
  decide

/-! ### Perfect distributions -/

/-- The perfect distribution of level `n` on `P` tapes: `dist P n i` is the number of runs on
tape `i`, the tapes being numbered `0, 1, ...`. Level `0` is a single run on tape `0`. For `i < P`
the level `n + 1` gives tape `i` the count of tape `0` plus the count of tape `i + 1` of level `n`.
Beyond the last tape the count is `0`. -/
def dist (P : ℕ) : ℕ → ℕ → ℕ
  | 0, i => if i = 0 then 1 else 0
  | n + 1, i => if i < P then dist P n 0 + dist P n (i + 1) else 0

/-- The run counts of level `n` on all `P + 1` tapes, the last tape being the empty one. -/
def lev (P n : ℕ) : List ℕ := (List.range (P + 1)).map (dist P n)

/-- The number of runs on the `P` input tapes of level `n`. -/
def total (P n : ℕ) : ℕ := ∑ i ∈ Finset.range P, dist P n i

lemma dist_eq_zero {P : ℕ} (hP : 0 < P) (n : ℕ) {i : ℕ} (hi : P ≤ i) : dist P n i = 0 := by
  cases n with
  | zero => simp [dist]; omega
  | succ n => simp [dist]; omega

lemma dist_succ_of_lt {P n i : ℕ} (hi : i < P) :
    dist P (n + 1) i = dist P n 0 + dist P n (i + 1) := by
  simp [dist, hi]

/-- Level `n + 1` in closed form: the tape `i` holds `F_{n+i} + ... + F_{n+P-1}` runs
(equations (3) and (6) of the book, with `n + 1` for the book's `n`). -/
theorem dist_succ_eq_sum {P : ℕ} (hP : 0 < P) (n i : ℕ) :
    dist P (n + 1) i = ∑ j ∈ Finset.Ico i P, gfib P (n + j) := by
  induction n generalizing i with
  | zero =>
    by_cases hi : i < P
    · have e1 : dist P 0 0 = 1 := by simp [dist]
      have e2 : dist P 0 (i + 1) = 0 := by simp [dist]
      rw [dist_succ_of_lt hi, e1, e2]
      simp only [zero_add]
      have : Finset.Ico i P = insert (P - 1) (Finset.Ico i (P - 1)) := by
        ext x; simp; omega
      rw [this, Finset.sum_insert (by simp), gfib_pred hP]
      rw [Finset.sum_eq_zero fun j hj => gfib_of_lt hP (by simp at hj; omega)]
    · simp [dist, hi, Finset.Ico_eq_empty_of_le (not_lt.1 hi)]
  | succ n ih =>
    by_cases hi : i < P
    · rw [dist_succ_of_lt hi, ih, ih]
      have h0 : ∑ j ∈ Finset.Ico 0 P, gfib P (n + j) = gfib P (n + P) := by
        rw [gfib_add hP, Finset.range_eq_Ico]
      rw [h0]
      have : ∑ j ∈ Finset.Ico i P, gfib P (n + 1 + j)
          = ∑ j ∈ Finset.Ico (i + 1) (P + 1), gfib P (n + j) := by
        refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
          (Finset.sum_Ico_add' (fun j => gfib P (n + j)) i P 1)
        show gfib P (n + 1 + j) = gfib P (n + (j + 1))
        congr 1; omega
      rw [this, Finset.sum_Ico_succ_top (by omega), add_comm]
    · simp [dist, hi, Finset.Ico_eq_empty_of_le (not_lt.1 hi)]

/-- The number of runs on the first tape is `a_n = F_{n+P-1}`. The subtraction `P - 1` cannot
truncate because `P > 0`. -/
theorem dist_zero_eq {P : ℕ} (hP : 0 < P) (n : ℕ) : dist P n 0 = gfib P (n + (P - 1)) := by
  cases n with
  | zero => simp [dist, gfib_pred hP]
  | succ n =>
    rw [dist_succ_eq_sum hP, ← Finset.range_eq_Ico, ← gfib_add hP]
    congr 1; omega

/-- The total of equation (6): `t_{n+1} = P F_{n+P-1} + ... + 2 F_{n+1} + F_n`, written as
`∑ (j + 1) F_{n+j}` over `j < P`. -/
theorem total_succ_eq {P : ℕ} (hP : 0 < P) (n : ℕ) :
    total P (n + 1) = ∑ j ∈ Finset.range P, (j + 1) * gfib P (n + j) := by
  unfold total
  simp only [dist_succ_eq_sum hP]
  rw [Finset.sum_comm' (t' := Finset.range P) (s' := fun j => Finset.range (j + 1))]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp
  · intro i j
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega

lemma total_eq_sum_succ {P : ℕ} (hP : 0 < P) (n : ℕ) :
    total P n = dist P n 0 + ∑ i ∈ Finset.range P, dist P n (i + 1) := by
  unfold total
  have h := Finset.sum_range_succ (dist P n) P
  rw [Finset.sum_range_succ' (dist P n) P, dist_eq_zero hP n le_rfl] at h
  omega

/-- One level up adds `(P - 1) a_n` runs. Written without subtraction. -/
theorem total_step {P : ℕ} (hP : 0 < P) (n : ℕ) :
    total P (n + 1) + dist P n 0 = total P n + P * dist P n 0 := by
  have h1 : total P (n + 1) = ∑ i ∈ Finset.range P, (dist P n 0 + dist P n (i + 1)) :=
    Finset.sum_congr rfl fun i hi => dist_succ_of_lt (Finset.mem_range.1 hi)
  rw [h1, Finset.sum_add_distrib, total_eq_sum_succ hP n]
  simp
  ring

/-- The first tape holds at least as many runs as the next (condition (2) of the book), at every
level. -/
theorem dist_antitone {P : ℕ} (hP : 0 < P) (n : ℕ) {i j : ℕ} (hij : i ≤ j) :
    dist P n j ≤ dist P n i := by
  cases n with
  | zero => simp only [dist]; split_ifs <;> omega
  | succ n =>
    by_cases hj : j < P
    · rw [dist_succ_of_lt hj, dist_succ_of_lt (by omega)]
      -- compare tape `j + 1` with tape `i + 1` of level `n`
      have key : ∀ m, ∀ i j, i ≤ j → dist P m j ≤ dist P m i := by
        intro m
        induction m with
        | zero => intro i j h; simp only [dist]; split_ifs <;> omega
        | succ m ih =>
          intro i j h
          by_cases hj' : j < P
          · rw [dist_succ_of_lt hj', dist_succ_of_lt (by omega)]
            have := ih (i + 1) (j + 1) (by omega)
            omega
          · simp [dist, hj']
      have := key n (i + 1) (j + 1) (by omega)
      omega
    · simp [dist, hj]

/-! #### Tables of perfect distributions -/

/-- The table of the book for six tapes (`P = 5`), levels 0 to 8, with the empty tape last. -/
example : (List.range 9).map (lev 5) =
    [[1, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0], [2, 2, 2, 2, 1, 0], [4, 4, 4, 3, 2, 0],
     [8, 8, 7, 6, 4, 0], [16, 15, 14, 12, 8, 0], [31, 30, 28, 24, 16, 0],
     [61, 59, 55, 47, 31, 0], [120, 116, 108, 92, 61, 0]] := by decide

/-- The totals of the table for six tapes. -/
example : (List.range 9).map (total 5) = [1, 5, 9, 17, 33, 65, 129, 253, 497] := by decide

/-- Three tapes (`P = 2`): the Fibonacci distributions of the first example. -/
example : (List.range 8).map (lev 2) =
    [[1, 0, 0], [1, 1, 0], [2, 1, 0], [3, 2, 0], [5, 3, 0], [8, 5, 0], [13, 8, 0], [21, 13, 0]] := by
  decide

/-- Four tapes (`P = 3`). -/
example : (List.range 7).map (lev 3) =
    [[1, 0, 0, 0], [1, 1, 1, 0], [2, 2, 1, 0], [4, 3, 2, 0], [7, 6, 4, 0], [13, 11, 7, 0],
     [24, 20, 13, 0]] := by decide

/-- For three tapes the tape counts are consecutive Fibonacci numbers of Mathlib. -/
theorem dist_two (n : ℕ) : dist 2 (n + 1) 0 = Nat.fib (n + 2) ∧ dist 2 (n + 1) 1 = Nat.fib (n + 1) := by
  have h0 := dist_zero_eq (P := 2) (by omega) (n + 1)
  have h1 := dist_succ_eq_sum (P := 2) (by omega) n 1
  simp only [gfib_two] at h0 h1
  exact ⟨by simpa using h0, by simpa using h1⟩

/-! ### The merge phase -/

/-- The smallest entry of a nonempty list, `0` for the empty list. -/
def minList (l : List ℕ) : ℕ := l.foldl min (l.headD 0)

lemma foldl_min_le_init (i : ℕ) (l : List ℕ) : l.foldl min i ≤ i := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => exact (ih _).trans (min_le_left _ _)

lemma foldl_min_le_of_mem {i x : ℕ} {l : List ℕ} (h : x ∈ l) : l.foldl min i ≤ x := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact (foldl_min_le_init _ _).trans (min_le_right _ _)
    · exact ih h

lemma le_foldl_min {c i : ℕ} {l : List ℕ} (hi : c ≤ i) (hl : ∀ x ∈ l, c ≤ x) :
    c ≤ l.foldl min i := by
  induction l generalizing i with
  | nil => simpa using hi
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact ih (le_min hi (hl a (by simp))) fun x hx => hl x (by simp [hx])

lemma minList_eq {a : ℕ} {l : List ℕ} (hmem : a ∈ l) (hle : ∀ x ∈ l, a ≤ x) : minList l = a := by
  apply le_antisymm (foldl_min_le_of_mem hmem)
  apply le_foldl_min _ hle
  cases l with
  | nil => simp at hmem
  | cons b l => exact hle b (by simp)

/-- One phase of the polyphase merge. The state lists the run counts of the `P` input tapes
followed by the empty output tape. The phase merges one run from each input tape, as often as the
shortest input tape allows, onto the output tape (so each input tape loses that many runs and the
output tape gains that many). Then the output tape becomes the first tape and the emptied tape the
last. The subtraction `x - m` cannot truncate, because `m` is the smallest of the counts. -/
def phase (v : List ℕ) : List ℕ :=
  minList v.dropLast :: v.dropLast.map (· - minList v.dropLast)

/-- The input tapes of level `n + 1` are `(range P).map (dist P (n + 1))`, and their smallest count
is `a_n`. -/
lemma minList_dist {P : ℕ} (hP : 0 < P) (n : ℕ) :
    minList ((List.range P).map (dist P (n + 1))) = dist P n 0 := by
  apply minList_eq
  · refine List.mem_map.2 ⟨P - 1, List.mem_range.2 (by omega), ?_⟩
    have h0 : dist P n (P - 1 + 1) = 0 := dist_eq_zero hP n (by omega)
    rw [dist_succ_of_lt (show P - 1 < P by omega), h0]
    rfl
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    rw [dist_succ_of_lt (List.mem_range.1 hi)]
    omega

/-- One phase takes the perfect distribution of level `n + 1` to the perfect distribution of
level `n`. -/
theorem phase_lev {P : ℕ} (hP : 0 < P) (n : ℕ) : phase (lev P (n + 1)) = lev P n := by
  have hd : (lev P (n + 1)).dropLast = (List.range P).map (dist P (n + 1)) := by
    simp [lev, List.range_succ, List.dropLast_concat]
  unfold phase
  rw [hd, minList_dist hP n, List.map_map]
  unfold lev
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  simp only [Function.comp, Nat.succ_eq_add_one]
  rw [dist_succ_of_lt (List.mem_range.1 hi)]
  omega

/-- After `n` phases from level `n` the sort is done: the counts are those of level `0`. -/
theorem phase_iterate {P : ℕ} (hP : 0 < P) (n : ℕ) : phase^[n] (lev P n) = lev P 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, phase_lev hP]; exact ih

/-- Level `0` has one run in all, on the first tape. -/
theorem total_zero {P : ℕ} (hP : 0 < P) : total P 0 = 1 := by
  unfold total
  rw [Finset.sum_eq_single 0]
  · simp [dist]
  · intro i _ hi; simp [dist, hi]
  · intro h; simp at h; omega

/-- Level `0` is the single run on tape `0`: after `n` phases, one run is left on the input tapes
and the output tape is empty. -/
theorem lev_zero {P : ℕ} (hP : 0 < P) :
    lev P 0 = 1 :: List.replicate P 0 := by
  unfold lev
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [dist]

/-- The merge of the phase from level `n + 1` reads `P a_n` runs and writes `a_n` runs: the smallest
input tape holds `a_n` runs, every input tape gives that many, and the output tape receives that
many. -/
theorem phase_reads {P : ℕ} (hP : 0 < P) (n : ℕ) :
    minList (lev P (n + 1)).dropLast = dist P n 0 ∧
      (phase (lev P (n + 1))).headD 0 = dist P n 0 := by
  have hd : (lev P (n + 1)).dropLast = (List.range P).map (dist P (n + 1)) := by
    simp [lev, List.range_succ]
  rw [hd, minList_dist hP n]
  refine ⟨rfl, ?_⟩
  unfold phase
  rw [hd, minList_dist hP n]
  rfl

/-- After `n` phases from level `n` there is one run in all. -/
theorem sum_phase_iterate {P : ℕ} (hP : 0 < P) (n : ℕ) : (phase^[n] (lev P n)).sum = 1 := by
  rw [phase_iterate hP, lev_zero hP]
  simp

/-! ### The final tape and step D4 -/

/-- The tape (numbered from `0`, among the `P + 1` tapes) that holds the sorted file at the end of a
sort that starts from level `n`. The output tape of the first phase is the last tape, and each
phase moves the output one tape down, from tape `0` back to the last tape. So the sorted file is
on tape `0` at level `0`, and the tape of level `n + 1` is the one before the tape of level `n`,
cyclically. This is the last column of the table of the book. -/
def finalTape (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if finalTape P n = 0 then P else finalTape P n - 1

/-- The final tapes of the six-tape table: `T1, T6, T5, T4, T3, T2, T1, T6, T5`, numbered from `0`. -/
example : (List.range 9).map (finalTape 5) = [0, 5, 4, 3, 2, 1, 0, 5, 4] := by decide

lemma finalTape_le (P n : ℕ) : finalTape P n ≤ P := by
  induction n with
  | zero => simp [finalTape]
  | succ n ih => simp only [finalTape]; split_ifs <;> omega

lemma gfib_mono {p : ℕ} (hp : 0 < p) (m : ℕ) : gfib p m ≤ gfib p (m + 1) := by
  by_cases h : m + 1 < p
  · rw [gfib_of_lt hp h]; exact Nat.zero_le _
  · obtain ⟨n, hn⟩ : ∃ n, m + 1 = n + p := ⟨m + 1 - p, by omega⟩
    rw [hn, gfib_add hp n]
    have hm : m = n + (p - 1) := by omega
    rw [hm]
    exact Finset.single_le_sum (f := fun i => gfib p (n + i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))

lemma gfib_mono_le {p : ℕ} (hp : 0 < p) {a b : ℕ} (h : a ≤ b) : gfib p a ≤ gfib p b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (gfib_mono hp _)

/-- Step D4 of Algorithm D, from level `n + 1` to level `n + 2`: the new count of dummy runs of
tape `j` is `a + A[j + 1] - A[j]`, which is `dist P (n + 2) j - dist P (n + 1) j`. The statement
is written without subtraction: for `i ≤ j < P` the new count of `j` is at most that of `i`, that is
`D[j] ≤ D[i]`. It starts from level `1` and not level `0`, as in the book, where step D1 sets up
level `1` directly. -/
theorem levelUp_antitone {P : ℕ} (hP : 0 < P) (n : ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j < P) :
    dist P (n + 2) j + dist P (n + 1) i ≤ dist P (n + 2) i + dist P (n + 1) j := by
  have hd : ∀ k, k < P → dist P (n + 1) k = gfib P (n + k) + dist P (n + 1) (k + 1) := by
    intro k hk
    rw [dist_succ_eq_sum hP, dist_succ_eq_sum hP, Finset.sum_eq_sum_Ico_succ_bot hk]
  have e1 : dist P (n + 2) j = dist P (n + 1) 0 + dist P (n + 1) (j + 1) := dist_succ_of_lt hj
  have e2 : dist P (n + 2) i = dist P (n + 1) 0 + dist P (n + 1) (i + 1) :=
    dist_succ_of_lt (by omega)
  have h1 := hd i (by omega)
  have h2 := hd j hj
  have h3 := gfib_mono_le hP (show n + i ≤ n + j by omega)
  omega

/-! ### Generating functions (exercise 4) -/

open PowerSeries in
/-- The series `a (z) = ∑ a_n z^n` of the first tape for six tapes. -/
noncomputable def aSeries : PowerSeries ℤ := PowerSeries.mk fun n => (dist 5 n 0 : ℤ)

open PowerSeries in
/-- The series `t (z) = ∑_{n ≥ 1} t_n z^n` of the totals for six tapes. -/
noncomputable def tSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (total 5 n : ℤ)

open PowerSeries in
/-- The denominator `1 - z - z^2 - z^3 - z^4 - z^5` of equation (7). -/
noncomputable def denom5 : PowerSeries ℤ := 1 - X ^ 1 - X ^ 2 - X ^ 3 - X ^ 4 - X ^ 5

open PowerSeries in
lemma coeff_denom_big (f : PowerSeries ℤ) (n : ℕ) :
    coeff (n + 5) (f * denom5) = coeff (n + 5) f - coeff (n + 4) f - coeff (n + 3) f
      - coeff (n + 2) f - coeff (n + 1) f - coeff n f := by
  simp only [denom5, mul_sub, mul_one, map_sub, coeff_mul_X_pow']
  simp

open PowerSeries in
lemma coeff_denom_small (f : PowerSeries ℤ) :
    coeff 0 (f * denom5) = coeff 0 f ∧
    coeff 1 (f * denom5) = coeff 1 f - coeff 0 f ∧
    coeff 2 (f * denom5) = coeff 2 f - coeff 1 f - coeff 0 f ∧
    coeff 3 (f * denom5) = coeff 3 f - coeff 2 f - coeff 1 f - coeff 0 f ∧
    coeff 4 (f * denom5) = coeff 4 f - coeff 3 f - coeff 2 f - coeff 1 f - coeff 0 f := by
  simp only [denom5, mul_sub, mul_one, map_sub, coeff_mul_X_pow']
  simp

lemma gfib5 (m : ℕ) : gfib 5 (m + 5) = gfib 5 m + gfib 5 (m + 1) + gfib 5 (m + 2)
    + gfib 5 (m + 3) + gfib 5 (m + 4) := by
  have h := gfib_add (p := 5) (by norm_num) m
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  exact h

lemma total5 (m : ℕ) : total 5 (m + 1) = gfib 5 m + 2 * gfib 5 (m + 1) + 3 * gfib 5 (m + 2)
    + 4 * gfib 5 (m + 3) + 5 * gfib 5 (m + 4) := by
  rw [total_succ_eq (by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring_nf

open PowerSeries in
lemma coeff_aSeries (n : ℕ) : coeff n aSeries = (dist 5 n 0 : ℤ) := by
  simp [aSeries]

open PowerSeries in
lemma coeff_tSeries (n : ℕ) : coeff n tSeries = if n = 0 then 0 else (total 5 n : ℤ) := by
  simp [tSeries]

lemma dist5_zero (m : ℕ) : dist 5 m 0 = gfib 5 (m + 4) := dist_zero_eq (by norm_num) m

open PowerSeries in
/-- Exercise 4, first half: `a (z) (1 - z - z^2 - z^3 - z^4 - z^5) = 1`. -/
theorem aSeries_mul : aSeries * denom5 = 1 := by
  ext n
  obtain ⟨c0, c1, c2, c3, c4⟩ := coeff_denom_small aSeries
  rcases lt_or_ge n 5 with h | h
  · have d0 : dist 5 0 0 = 1 := by decide
    have d1 : dist 5 1 0 = 1 := by decide
    have d2 : dist 5 2 0 = 2 := by decide
    have d3 : dist 5 3 0 = 4 := by decide
    have d4 : dist 5 4 0 = 8 := by decide
    interval_cases n <;> simp [coeff_aSeries, coeff_one, c0, c1, c2, c3, c4, d0, d1, d2, d3, d4]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    rw [coeff_denom_big, coeff_one, if_neg (by omega)]
    simp only [coeff_aSeries]
    have e := gfib5 (k + 4)
    have v0 : dist 5 k 0 = gfib 5 (k + 4) := dist5_zero k
    have v1 : dist 5 (k + 1) 0 = gfib 5 (k + 5) := dist5_zero (k + 1)
    have v2 : dist 5 (k + 2) 0 = gfib 5 (k + 6) := dist5_zero (k + 2)
    have v3 : dist 5 (k + 3) 0 = gfib 5 (k + 7) := dist5_zero (k + 3)
    have v4 : dist 5 (k + 4) 0 = gfib 5 (k + 8) := dist5_zero (k + 4)
    have v5 : dist 5 (k + 5) 0 = gfib 5 (k + 9) := dist5_zero (k + 5)
    simp only [v0, v1, v2, v3, v4, v5]
    have e' : gfib 5 (k + 9) = gfib 5 (k + 4) + gfib 5 (k + 5) + gfib 5 (k + 6)
      + gfib 5 (k + 7) + gfib 5 (k + 8) := e
    omega

open PowerSeries in
/-- Exercise 4, second half: `t (z) (1 - z - z^2 - z^3 - z^4 - z^5) = 5 z + 4 z^2 + 3 z^3 + 2 z^4
+ z^5`. -/
theorem tSeries_mul :
    tSeries * denom5 = C 5 * X + C 4 * X ^ 2 + C 3 * X ^ 3 + C 2 * X ^ 4 + C 1 * X ^ 5 := by
  ext n
  obtain ⟨c0, c1, c2, c3, c4⟩ := coeff_denom_small tSeries
  have t1 : total 5 1 = 5 := by decide
  have t2 : total 5 2 = 9 := by decide
  have t3 : total 5 3 = 17 := by decide
  have t4 : total 5 4 = 33 := by decide
  have t5 : total 5 5 = 65 := by decide
  rcases lt_or_ge n 5 with h | h
  · interval_cases n <;>
      simp [coeff_tSeries, c0, c1, c2, c3, c4, t1, t2, t3, t4, coeff_X_pow, coeff_X]
  · rcases Nat.eq_or_lt_of_le h with h5 | h6
    · subst h5
      have := coeff_denom_big tSeries 0
      simp [coeff_tSeries, t1, t2, t3, t4, t5, coeff_X_pow, coeff_X] at this ⊢
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
      have := coeff_denom_big tSeries (k + 1)
      simp only [coeff_tSeries, add_assoc, Nat.reduceAdd] at this
      simp only [map_add, coeff_C_mul, coeff_X_pow, coeff_X]
      have r1 := total5 k
      have r2 := total5 (k + 1)
      have r3 := total5 (k + 2)
      have r4 := total5 (k + 3)
      have r5 := total5 (k + 4)
      have r6 := total5 (k + 5)
      have g0 := gfib5 k
      have g1 := gfib5 (k + 1)
      have g2 := gfib5 (k + 2)
      have g3 := gfib5 (k + 3)
      have g4 := gfib5 (k + 4)
      simp only [add_assoc, Nat.reduceAdd] at r1 r2 r3 r4 r5 r6 g0 g1 g2 g3 g4
      simp only [if_neg (show ¬ (k + 6 = 0) by omega), if_neg (show ¬ (k + 5 = 0) by omega),
        if_neg (show ¬ (k + 4 = 0) by omega), if_neg (show ¬ (k + 3 = 0) by omega),
        if_neg (show ¬ (k + 2 = 0) by omega), if_neg (show ¬ (k + 1 = 0) by omega)] at this
      simp
      omega

/-! ### The parity rule (exercise 13) -/

/-- Exercise 13: if the sorted file ends on the last tape, every input tape holds an odd number of
runs; otherwise the tape that will hold the file has an odd number and the others an even number. -/
theorem parity_rule {P : ℕ} (hP : 0 < P) (n : ℕ) :
    (finalTape P n = P → ∀ i, i < P → Odd (dist P n i)) ∧
      (finalTape P n < P → ∀ i, i < P → (Odd (dist P n i) ↔ i = finalTape P n)) := by
  induction n with
  | zero =>
    refine ⟨fun h => by simp [finalTape] at h; omega, fun _ i hi => ?_⟩
    simp only [finalTape, dist]
    by_cases h : i = 0 <;> simp [h]
  | succ n ih =>
    obtain ⟨ihA, ihB⟩ := ih
    have hf := finalTape_le P n
    have hz : ∀ k, P ≤ k → dist P n k = 0 := fun k hk => dist_eq_zero hP n hk
    simp only [Nat.odd_iff] at ihA ihB ⊢
    by_cases hfP : finalTape P n = P
    · have hn : finalTape P (n + 1) = P - 1 := by
        simp only [finalTape]; rw [if_neg (by omega)]; omega
      rw [hn]
      refine ⟨fun h => by omega, fun _ i hi => ?_⟩
      rw [dist_succ_of_lt hi]
      have h0 := ihA hfP 0 hP
      by_cases hi1 : i + 1 < P
      · have := ihA hfP (i + 1) hi1
        omega
      · have := hz (i + 1) (by omega)
        omega
    · have hfl : finalTape P n < P := by omega
      by_cases hf0 : finalTape P n = 0
      · have hn : finalTape P (n + 1) = P := by simp [finalTape, hf0]
        rw [hn]
        refine ⟨fun _ i hi => ?_, fun h => by omega⟩
        rw [dist_succ_of_lt hi]
        have h0 := (ihB hfl 0 hP).2 hf0.symm
        by_cases hi1 : i + 1 < P
        · have := (ihB hfl (i + 1) hi1).not.2 (by omega)
          omega
        · have := hz (i + 1) (by omega)
          omega
      · have hn : finalTape P (n + 1) = finalTape P n - 1 := by simp [finalTape, hf0]
        rw [hn]
        refine ⟨fun h => by omega, fun _ i hi => ?_⟩
        rw [dist_succ_of_lt hi]
        have h0 : ¬ dist P n 0 % 2 = 1 := fun h => hf0 ((ihB hfl 0 hP).1 h).symm
        by_cases hi1 : i + 1 < P
        · have := ihB hfl (i + 1) hi1
          omega
        · have := hz (i + 1) (by omega)
          omega

/-! ### The matrix of exercise 12 -/

/-- The matrix of exercise 12: ones on the superdiagonal and in the whole last row. -/
def cMat : Matrix (Fin 5) (Fin 5) ℕ :=
  !![0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1; 1, 1, 1, 1, 1]

/-- The last row of `C ^ n` is the perfect distribution of level `n`, read from the last input
tape back to the first. -/
theorem cMat_pow_last (n : ℕ) (j : Fin 5) : (cMat ^ n) (Fin.last 4) j = dist 5 n (Fin.rev j : ℕ) := by
  induction n generalizing j with
  | zero =>
    fin_cases j <;> simp [dist, Fin.last, Fin.rev]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [Fin.sum_univ_five, ih]
    have h5 : dist 5 n 5 = 0 := dist_eq_zero (by norm_num) n le_rfl
    fin_cases j <;> simp [cMat, dist, Fin.rev] <;> omega

lemma cMat_pow_succ_rows (m : ℕ) (j : Fin 5) :
    (cMat ^ (m + 1)) 0 j = (cMat ^ m) 1 j ∧ (cMat ^ (m + 1)) 1 j = (cMat ^ m) 2 j ∧
      (cMat ^ (m + 1)) 2 j = (cMat ^ m) 3 j ∧ (cMat ^ (m + 1)) 3 j = (cMat ^ m) 4 j := by
  rw [pow_succ']
  simp [Matrix.mul_apply, Fin.sum_univ_five, cMat]

/-- Row `i` of `C ^ (n + 4)` is the perfect distribution of level `n + i`, read backwards. -/
theorem cMat_pow_rows (n : ℕ) (i j : Fin 5) :
    (cMat ^ (n + 4)) i j = dist 5 (n + i) (Fin.rev j : ℕ) := by
  obtain ⟨i, hi⟩ := i
  interval_cases i
  · exact ((cMat_pow_succ_rows (n + 3) j).1.trans
      ((cMat_pow_succ_rows (n + 2) j).2.1.trans
        ((cMat_pow_succ_rows (n + 1) j).2.2.1.trans
          ((cMat_pow_succ_rows n j).2.2.2.trans (cMat_pow_last n j)))))
  · exact ((cMat_pow_succ_rows (n + 3) j).2.1.trans
      ((cMat_pow_succ_rows (n + 2) j).2.2.1.trans
        ((cMat_pow_succ_rows (n + 1) j).2.2.2.trans (cMat_pow_last (n + 1) j))))
  · exact ((cMat_pow_succ_rows (n + 3) j).2.2.1.trans
      ((cMat_pow_succ_rows (n + 2) j).2.2.2.trans (cMat_pow_last (n + 2) j)))
  · exact ((cMat_pow_succ_rows (n + 3) j).2.2.2.trans (cMat_pow_last (n + 3) j))
  · exact cMat_pow_last (n + 4) j

/-! ### Ordered sums with parts at most `p` (exercise 8) -/

/-- The ordered sums (compositions) of `m` into parts from `{1, ..., p}`, as a finite set of
lists. The first part is `k + 1` for some `k < p` with `k + 1 ≤ m`, and the rest is an ordered sum
of `m - (k + 1)`. -/
def comps (p : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m + 1 =>
    (Finset.range (min p (m + 1))).biUnion fun k => (comps p (m - k)).image (List.cons (k + 1))
termination_by m => m
decreasing_by omega

/-- The lists of `comps p m` are exactly the lists of parts in `{1, ..., p}` with sum `m`. -/
theorem mem_comps {p : ℕ} (m : ℕ) (l : List ℕ) :
    l ∈ comps p m ↔ (∀ x ∈ l, 1 ≤ x ∧ x ≤ p) ∧ l.sum = m := by
  induction m using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    cases m with
    | zero =>
      rw [comps]
      cases l with
      | nil => simp
      | cons a l =>
        simp only [Finset.mem_singleton, reduceCtorEq, List.mem_cons, forall_eq_or_imp,
          List.sum_cons, false_iff, not_and]
        intro h1 _
        omega
    | succ m =>
      rw [comps]
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨k, hk, l', hl', rfl⟩
        rw [ih (m - k) (by omega)] at hl'
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · exact hl'.1 x hx
        · simp [hl'.2]; omega
      · rintro ⟨h1, h2⟩
        cases l with
        | nil => simp at h2
        | cons a l =>
          have ha := h1 a (by simp)
          refine ⟨a - 1, by simp at h2; omega, l, ?_, ?_⟩
          · rw [ih (m - (a - 1)) (by omega)]
            refine ⟨fun x hx => h1 x (by simp [hx]), ?_⟩
            simp at h2; omega
          · congr 1; omega

/-- The number of ordered sums of `m` with parts at most `p` is `F^{(p)}_{m+p-1}` (exercise 8).
It is proved from the recurrence by the position of the first part. -/
theorem comps_card {p : ℕ} (hp : 0 < p) (m : ℕ) : (comps p m).card = gfib p (m + (p - 1)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simp [comps, gfib_pred hp]
    | succ m =>
      rw [comps, Finset.card_biUnion]
      · have h1 : ∀ k ∈ Finset.range (min p (m + 1)),
            ((comps p (m - k)).image (List.cons (k + 1))).card = gfib p (m - k + (p - 1)) := by
          intro k hk
          rw [Finset.card_image_of_injective _ (List.cons_injective), ih (m - k) (by omega)]
        rw [Finset.sum_congr rfl h1]
        have h2 : gfib p (m + 1 + (p - 1)) = ∑ i ∈ Finset.range p, gfib p (m + i) := by
          rw [← gfib_add hp]; congr 1; omega
        rw [h2, ← Finset.sum_range_reflect (fun i => gfib p (m + i)) p]
        have h3 : ∑ k ∈ Finset.range (min p (m + 1)), gfib p (m - k + (p - 1))
            = ∑ k ∈ Finset.range (min p (m + 1)), gfib p (m + (p - 1 - k)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [Finset.mem_range] at hk
          congr 1; omega
        rw [h3]
        apply Finset.sum_subset
        · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
        · intro k hk hk'
          simp only [Finset.mem_range] at hk hk'
          exact gfib_of_lt hp (by omega)
      · intro a ha b hb hab
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        rw [Function.onFun, Finset.disjoint_left]
        intro l hl hl'
        simp only [Finset.mem_image] at hl hl'
        obtain ⟨x, _, rfl⟩ := hl
        obtain ⟨y, _, hy⟩ := hl'
        exact hab (by simpa using (List.cons.inj hy).1.symm)

end TAOCP.S5_4_2
