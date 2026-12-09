/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_4

/-!
# Section 5.4.5: The oscillating sort

The oscillating sort does not distribute all the initial runs before merging: it alternates short
distributions with merges, reading tapes backwards, so that most of the work is done before the
end of the input.

The tapes are modelled as stacks of runs with a direction (`TAOCP.S5_4_4.Dir`) and a length
counted in initial runs (`St`, `Op`, `exec`). A write puts an ascending run of length `1` on top
of a tape, or a dummy run of length `0` once the input is exhausted. A merge onto tape `j` reads
the top runs of all other tapes, which must have one direction, and writes the opposite direction;
the cost counts every initial run written. The final merge rewinds the tapes as needed and writes
one ascending run.

* Sobel's method on `T = P + 1` tapes (`build`, `sobel`): a run of level `k + 1` on tape `t` is
  made of `P` runs of level `k`, built on the tapes after `t` cyclically and merged onto `t`.
  `exec_build` is the invariant: from any state, `build P k t` adds one run on top of tape `t`, of
  direction `A` flipped `k` times and length `P ^ k` (or what is left of the input, with dummy
  runs for the rest), leaves every other tape as it was, and costs `k + 1` passes over the new
  run. Hence `sobel_sorts`: for `S ≤ P ^ L` the result is one run of length `S` at cost
  `(L + 1) S`, and `sobel_passes`: `⌈log_P S⌉ + 1` passes, with `clog_pow_eq` and
  `clog_pow_add_one` for `S = P ^ m` and `S = P ^ m + 1`.
* Counts: `P ^ k` writes and `nmerge P k` merges for a run of level `k`, with
  `nmerge (k + 1) = P nmerge k + 1` and the closed form `nmerge_closed`.
* The example of the text, `T = 5` and `S = 16`: `textPhases_eq` and the chart `text_chart`,
  phase by phase with the costs, by `decide +kernel`.
* The iterative form O1 to O4 of the answer to exercise 1 (`oscOps`), equal to `sobel` for
  `T ≤ 5` and `L ≤ 3` (`oscOps_eq_sobel`).
* The ending of exercise 2 (`withEnd`, `sobelE`): the final merge as soon as every tape holds at
  most one run; the example `S = 6` (`sobelE_six`), a case with no gain (`sobelE_thirty`), the
  prefix property `withEnd_prefix` and the claims of the exercise for `T ≤ 5` and `S ≤ 40`
  (`ex2_small`).
* Algorithm B, Bencher's criss-cross merge, as a machine with fuel (`BSt`, `runB`, `algB`), with
  the dummy runs counted per tape as in the text, determinism (`runB_unique`), the chart of the
  text for `T = 5` (`algB_chart`), the comparison for `S = 5` (`five_runs`: `12` against `14`),
  the chart of exercise 3 for `T = 3, S = 9` (`algB_nine`) and the cheaper ending
  (`TAOCP.S5_4_5.Ex3.solved`), and the special cases `ex4_small` and `ex5_small` of exercises 4
  and 5.

Left out: the recursion induction proof of Algorithm B for all `T` and `S`, its efficiency curve
(Fig. 78), the correction of exercise 3 (step B7), the general proofs of exercises 2, 4 and 5,
Karp's gyrating sort, and Goetz's read-forward oscillating sort.
-/

namespace TAOCP.S5_4_5

open TAOCP.S5_4_4 Dir

/-! ### Tapes of runs -/

/-- A run on tape: its direction and its length, counted in initial runs. A run of length `0` is a
dummy run. -/
abbrev Run := Dir × ℕ

/-- The tapes as stacks of runs (each list starts with the run on top), the number of initial runs
not yet read, and the cost so far: the number of initial runs written, by the distribution or by a
merge. -/
@[ext]
structure St where
  /-- The runs of each tape, from the top down. -/
  tape : ℕ → List Run
  /-- The number of initial runs still to be read. -/
  rest : ℕ
  /-- The number of initial runs written so far. -/
  cost : ℕ

/-- Empty tapes and `S` initial runs to read. -/
def St.init (S : ℕ) : St := ⟨fun _ => [], S, 0⟩

/-- `push f j x` puts the run `x` on top of tape `j`. -/
def push (f : ℕ → List Run) (j : ℕ) (x : Run) : ℕ → List Run :=
  fun i => if i = j then x :: f i else f i

/-- Write the next initial run, in ascending order, on top of tape `j`. When the input is
exhausted, a dummy run `A0` is written instead, at no cost. The subtraction `rest - 1` is exact
because `rest ≠ 0` there. -/
def St.write (s : St) (j : ℕ) : St :=
  if s.rest = 0 then ⟨push s.tape j (A, 0), s.rest, s.cost⟩
  else ⟨push s.tape j (A, 1), s.rest - 1, s.cost + 1⟩

/-- The tapes other than `j` among `0, ..., T - 1`. -/
def others (T j : ℕ) : List ℕ := (List.range T).filter (· ≠ j)

/-- The runs on top of the tapes `is`, or `none` if one of them is empty. -/
def tops (f : ℕ → List Run) : List ℕ → Option (List Run)
  | [] => some []
  | i :: is => match f i with
    | [] => none
    | x :: _ => (tops f is).map (x :: ·)

/-- Merge onto tape `j`, reading backwards: the run on top of every other tape is read, all of
them must have the same direction, and the merged run, of the opposite direction, is written on top
of tape `j`. Its length is added to the cost. The result is `none` if a tape is empty or if the
directions differ. -/
def St.merge (T : ℕ) (s : St) (j : ℕ) : Option St :=
  match tops s.tape (others T j) with
  | some (x :: xs) =>
    if xs.all (fun y => decide (y.1 = x.1)) then
      some ⟨fun i => if i = j then (x.1.flip, x.2 + (xs.map Prod.snd).sum) :: s.tape i
          else if i < T then (s.tape i).tail else s.tape i,
        s.rest, s.cost + (x.2 + (xs.map Prod.snd).sum)⟩
    else none
  | _ => none

/-- The runs of positive length on a tape. -/
def reals (l : List Run) : List Run := l.filter (fun x => 0 < x.2)

/-- The final merge onto tape `j`: every tape holds at most one run of positive length and tape
`j` holds none. The tapes that hold an ascending run are rewound and read forwards, the others are
read backwards, so all runs are read in ascending order, and the output is one ascending run on
tape `j`. -/
def St.final (T : ℕ) (s : St) (j : ℕ) : Option St :=
  if reals (s.tape j) = [] ∧ ∀ i ∈ List.range T, (reals (s.tape i)).length ≤ 1 then
    some ⟨fun i => if i = j then [(A, ((List.range T).map fun i => ((s.tape i).map Prod.snd).sum).sum)]
        else if i < T then [] else s.tape i, s.rest,
      s.cost + ((List.range T).map fun i => ((s.tape i).map Prod.snd).sum).sum⟩
  else none

/-- The operations on `T` tapes: write an initial run, merge, and the final merge. -/
inductive Op
  | write (j : ℕ)
  | merge (j : ℕ)
  | final (j : ℕ)
  deriving DecidableEq, Repr

/-- One operation. -/
def St.step (T : ℕ) (s : St) : Op → Option St
  | .write j => some (s.write j)
  | .merge j => s.merge T j
  | .final j => s.final T j

/-- Runs a list of operations; `none` if one of them cannot be done. -/
def exec (T : ℕ) : List Op → St → Option St
  | [], s => some s
  | o :: os, s => (s.step T o).bind (exec T os)

theorem exec_append (T : ℕ) (a b : List Op) (s : St) :
    exec T (a ++ b) s = (exec T a s).bind (exec T b) := by
  induction a generalizing s with
  | nil => rfl
  | cons o os ih =>
    simp only [List.cons_append, exec]
    cases s.step T o with
    | none => rfl
    | some s' => exact ih s'

lemma tops_eq (f : ℕ → List Run) :
    ∀ (L : List ℕ), (∀ v ∈ L, f v ≠ []) → tops f L = some (L.map fun v => (f v).headD (A, 0))
  | [], _ => rfl
  | i :: is, h => by
    have hi := h i (by simp)
    have ih := tops_eq f is (fun v hv => h v (by simp [hv]))
    simp only [tops, List.map_cons]
    cases hc : f i with
    | nil => exact absurd hc hi
    | cons x l => simp [ih]

/-! ### Sobel's oscillating sort -/

/-- The tape that receives part `i` (from `0`) of a run built on tape `t`: the tapes after `t`,
cyclically. -/
def tgt (T t i : ℕ) : ℕ := (t + i + 1) % T

/-- Sobel's method on `T = P + 1` tapes: `build P k t` puts on top of tape `t` a run made of `P ^ k`
initial runs. For `k = 0` it writes one initial run; otherwise it builds `P` runs of level `k - 1`,
one on each of the tapes after `t`, and merges them onto `t`. -/
def build (P : ℕ) : ℕ → ℕ → List Op
  | 0, t => [.write t]
  | k + 1, t => (List.range P).flatMap (fun i => build P k (tgt (P + 1) t i)) ++ [.merge t]

/-- The state after `build P k t`: a run of direction `A` flipped `k` times and of length
`P ^ k` (or less if the input ends) on top of tape `t`, and the cost of `k + 1` passes over its
initial runs. -/
def St.addRun (P k t : ℕ) (s : St) : St :=
  ⟨push s.tape t (A.iter k, min (P ^ k) s.rest), s.rest - min (P ^ k) s.rest,
    s.cost + (k + 1) * min (P ^ k) s.rest⟩

lemma tgt_eq {P t i : ℕ} (ht : t < P + 1) (hi : i < P) :
    tgt (P + 1) t i = if t + i + 1 < P + 1 then t + i + 1 else t + i - P := by
  unfold tgt
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

lemma tgt_lt (P t i : ℕ) : tgt (P + 1) t i < P + 1 := Nat.mod_lt _ (by omega)

lemma tgt_ne {P t i : ℕ} (ht : t < P + 1) (hi : i < P) : tgt (P + 1) t i ≠ t := by
  rw [tgt_eq ht hi]; split_ifs <;> omega

lemma tgt_inj {P t i i' : ℕ} (ht : t < P + 1) (hi : i < P) (hi' : i' < P)
    (h : tgt (P + 1) t i = tgt (P + 1) t i') : i = i' := by
  rw [tgt_eq ht hi, tgt_eq ht hi'] at h; split_ifs at h <;> omega

lemma mem_others {T j v : ℕ} : v ∈ others T j ↔ v < T ∧ v ≠ j := by
  simp [others]

lemma exists_tgt {P t v : ℕ} (ht : t < P + 1) (hv : v < P + 1) (hvt : v ≠ t) :
    ∃ i < P, tgt (P + 1) t i = v := by
  by_cases h : t < v
  · refine ⟨v - t - 1, by omega, ?_⟩
    rw [tgt_eq ht (by omega)]; split_ifs <;> omega
  · refine ⟨v + P - t, by omega, ?_⟩
    rw [tgt_eq ht (by omega)]; split_ifs <;> omega

/-- The parts of a run on tape `t` go to the other tapes, each once. -/
theorem perm_others {P t : ℕ} (ht : t < P + 1) :
    ((List.range P).map (tgt (P + 1) t)).Perm (others (P + 1) t) := by
  refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_range.filter _)).2 ?_
  · exact List.Nodup.map_on (fun i hi i' hi' h => tgt_inj ht (List.mem_range.1 hi)
      (List.mem_range.1 hi') h) List.nodup_range
  · intro v
    simp only [List.mem_map, List.mem_range, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨tgt_lt P t i, tgt_ne ht hi⟩
    · rintro ⟨hv, hvt⟩
      exact exists_tgt ht hv hvt

/-- The lengths of the parts: `min a r`, then `min a (r - a)`, and so on, add up to `min (n a) r`.
The subtractions are truncated on purpose: a part after the end of the input is a dummy run of
length `0`. -/
theorem sum_parts (a r : ℕ) :
    ∀ n, ((List.range n).map fun i => min a (r - min (i * a) r)).sum = min (n * a) r
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_parts a r n, Nat.succ_mul]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega

/-- The state after the first `n` parts of a run of level `k + 1` on tape `t`. -/
def partsSt (P k t : ℕ) (s : St) : ℕ → St
  | 0 => s
  | n + 1 => (partsSt P k t s n).addRun P k (tgt (P + 1) t n)

lemma partsSt_rest (P k t : ℕ) (s : St) :
    ∀ n, (partsSt P k t s n).rest = s.rest - min (n * P ^ k) s.rest
  | 0 => by simp [partsSt]
  | n + 1 => by
    simp only [partsSt, St.addRun, partsSt_rest P k t s n, Nat.succ_mul]
    omega

lemma partsSt_cost (P k t : ℕ) (s : St) :
    ∀ n, (partsSt P k t s n).cost = s.cost + (k + 1) * min (n * P ^ k) s.rest
  | 0 => by simp [partsSt]
  | n + 1 => by
    simp only [partsSt, St.addRun, partsSt_cost P k t s n, partsSt_rest P k t s n]
    have h : min ((n + 1) * P ^ k) s.rest =
        min (n * P ^ k) s.rest + min (P ^ k) (s.rest - min (n * P ^ k) s.rest) := by
      rw [Nat.succ_mul]; omega
    rw [h, mul_add, add_assoc]

lemma partsSt_tape_out {P k t : ℕ} (s : St) :
    ∀ n, ∀ v, (∀ i < n, tgt (P + 1) t i ≠ v) → (partsSt P k t s n).tape v = s.tape v
  | 0, _, _ => rfl
  | n + 1, v, hv => by
    simp only [partsSt, St.addRun, push]
    rw [if_neg (fun h => hv n (by omega) h.symm)]
    exact partsSt_tape_out s n v (fun i hi => hv i (by omega))

lemma partsSt_tape_of {P k t : ℕ} (s : St) (ht : t < P + 1) :
    ∀ n, n ≤ P → ∀ i < n, (partsSt P k t s n).tape (tgt (P + 1) t i) =
      (A.iter k, min (P ^ k) (s.rest - min (i * P ^ k) s.rest)) :: s.tape (tgt (P + 1) t i)
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, hn, i, hi => by
    simp only [partsSt, St.addRun, push]
    by_cases hin : i = n
    · subst hin
      rw [if_pos rfl, partsSt_rest]
      congr 1
      exact partsSt_tape_out s i _ (fun i' hi' h => by
        have := tgt_inj ht (by omega) (by omega) h; omega)
    · rw [if_neg (fun h => hin (tgt_inj ht (by omega) (by omega) h))]
      exact partsSt_tape_of s ht n (by omega) i (by omega)

/-- The invariant of Sobel's method: `build P k t` adds on top of tape `t` one run of direction
`A` flipped `k` times, made of `P ^ k` initial runs (or of the ones left, if fewer), and leaves
the other tapes as they were. Every merge reads runs of one direction. The cost is `k + 1` passes
over the initial runs of the new run. -/
theorem exec_build {P : ℕ} (hP : 1 ≤ P) :
    ∀ (k t : ℕ) (s : St), t < P + 1 → exec (P + 1) (build P k t) s = some (s.addRun P k t)
  | 0, t, s, _ => by
    simp only [build, exec, St.step, Option.bind_some]
    unfold St.write St.addRun
    split_ifs with h
    · simp [h, Dir.iter]
    · have h1 : min 1 s.rest = 1 := by omega
      simp [h1, Dir.iter]
  | k + 1, t, s, ht => by
    have hparts : ∀ n, n ≤ P → exec (P + 1)
        ((List.range n).flatMap (fun i => build P k (tgt (P + 1) t i))) s =
        some (partsSt P k t s n) := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ, List.flatMap_append, exec_append, ih (by omega)]
        simp only [Option.bind_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact exec_build hP k _ _ (tgt_lt P t n)
    simp only [build]
    rw [exec_append, hparts P le_rfl]
    simp only [Option.bind_some, exec, St.step]
    -- the tops of the other tapes
    generalize hs' : partsSt P k t s P = s'
    have hpart : ∀ v ∈ others (P + 1) t, ∃ i < P, tgt (P + 1) t i = v ∧ s'.tape v =
        (A.iter k, min (P ^ k) (s.rest - min (i * P ^ k) s.rest)) :: s.tape v := by
      intro v hv
      obtain ⟨hv1, hv2⟩ := mem_others.1 hv
      obtain ⟨i, hi, rfl⟩ := exists_tgt ht hv1 hv2
      refine ⟨i, hi, rfl, ?_⟩
      rw [← hs']
      exact partsSt_tape_of s ht P le_rfl i hi
    have htops : tops s'.tape (others (P + 1) t) =
        some ((others (P + 1) t).map fun v => s'.tape v |>.headD (A, 0)) := by
      apply tops_eq
      intro v hv
      obtain ⟨i, _, _, h⟩ := hpart v hv
      rw [h]; exact List.cons_ne_nil _ _
    have hdir : ∀ v ∈ others (P + 1) t, ((s'.tape v).headD (A, 0)).1 = A.iter k := by
      intro v hv
      obtain ⟨i, _, _, h⟩ := hpart v hv
      rw [h]; rfl
    have hsum : ((others (P + 1) t).map fun v => ((s'.tape v).headD (A, 0)).2).sum =
        min (P ^ (k + 1)) s.rest := by
      rw [← ((perm_others ht).map _).sum_eq, List.map_map]
      have : ∀ i ∈ List.range P, ((fun v => ((s'.tape v).headD (A, 0)).2) ∘ tgt (P + 1) t) i =
          min (P ^ k) (s.rest - min (i * P ^ k) s.rest) := by
        intro i hi
        simp only [Function.comp]
        rw [← hs', partsSt_tape_of s ht P le_rfl i (List.mem_range.1 hi)]
        rfl
      rw [List.map_congr_left this, sum_parts, pow_succ, mul_comm]
    obtain ⟨v0, hv0⟩ : ∃ v0, v0 ∈ others (P + 1) t :=
      ⟨tgt (P + 1) t 0, mem_others.2 ⟨tgt_lt P t 0, tgt_ne ht (by omega)⟩⟩
    obtain ⟨x, xs, hxs⟩ : ∃ x xs, (others (P + 1) t).map
        (fun v => (s'.tape v).headD (A, 0)) = x :: xs := by
      cases hc : (others (P + 1) t).map (fun v => (s'.tape v).headD (A, 0)) with
      | nil => rw [List.map_eq_nil_iff] at hc; rw [hc] at hv0; simp at hv0
      | cons x xs => exact ⟨x, xs, rfl⟩
    have hall : ∀ y ∈ x :: xs, y.1 = A.iter k := by
      rw [← hxs]
      intro y hy
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
      exact hdir v hv
    have hsnd : (x :: xs).map Prod.snd =
        (others (P + 1) t).map (fun v => ((s'.tape v).headD (A, 0)).2) := by
      rw [← hxs, List.map_map]
      rfl
    have hsum' : x.2 + (xs.map Prod.snd).sum = min (P ^ (k + 1)) s.rest := by
      rw [← hsum, ← hsnd]
      simp
    have hx1 : x.1 = A.iter k := hall x (by simp)
    have hcheck : xs.all (fun y => decide (y.1 = x.1)) = true := by
      rw [List.all_eq_true]
      intro y hy
      rw [hx1, hall y (by simp [hy])]
      simp
    have hm : St.merge (P + 1) s' t = some (s.addRun P (k + 1) t) := by
      unfold St.merge
      rw [htops, hxs]
      simp only
      rw [if_pos hcheck, hsum', hx1]
      congr 1
      apply St.ext
      · funext v
        simp only [St.addRun, push]
        by_cases hvt : v = t
        · rw [if_pos hvt, if_pos hvt, Dir.iter_succ, ← hs', hvt,
            partsSt_tape_out s P t (fun i hi => tgt_ne ht hi)]
        · rw [if_neg hvt, if_neg hvt]
          by_cases hv : v < P + 1
          · rw [if_pos hv]
            obtain ⟨i, _, _, h⟩ := hpart v (mem_others.2 ⟨hv, hvt⟩)
            rw [h]; rfl
          · rw [if_neg hv, ← hs']
            exact partsSt_tape_out s P v (fun i hi h => hv (h ▸ tgt_lt P t i))
      · simp only [St.addRun, ← hs', partsSt_rest, pow_succ, mul_comm (P ^ k) P]
      · simp only [St.addRun, ← hs', partsSt_cost, pow_succ, mul_comm (P ^ k) P]
        ring
    rw [hm]
    rfl

/-- Sobel's method as the answer to exercise 1 specifies it: the run is built on tape
`(-L) mod T`, so that the first initial run goes to tape `0`. The subtraction is exact because
`L % (P + 1) < P + 1`. -/
def sobel (P L : ℕ) : List Op := build P L ((P + 1 - L % (P + 1)) % (P + 1))

lemma sobel_tape_lt (P L : ℕ) : (P + 1 - L % (P + 1)) % (P + 1) < P + 1 :=
  Nat.mod_lt _ (by omega)

/-- Sobel's method sorts `S ≤ P ^ L` initial runs on `P + 1` tapes: the result is one run of
length `S` on tape `t`, ascending if and only if `L` is even, all other tapes are empty, and the
cost is `(L + 1) S`, that is `L + 1` passes over the data. -/
theorem sobel_sorts {P : ℕ} (hP : 1 ≤ P) (L t S : ℕ) (ht : t < P + 1) (hS : S ≤ P ^ L) :
    exec (P + 1) (build P L t) (St.init S) =
      some ⟨push (fun _ => []) t (A.iter L, S), 0, (L + 1) * S⟩ := by
  rw [exec_build hP L t _ ht]
  simp [St.addRun, St.init, min_eq_right hS]

/-- With `L = ⌈log_P S⌉`, the smallest `L` with `S ≤ P ^ L`, the method makes
`⌈log_P S⌉ + 1` passes over the data. -/
theorem sobel_passes {P : ℕ} (hP : 2 ≤ P) (t S : ℕ) (ht : t < P + 1) :
    exec (P + 1) (build P (Nat.clog P S) t) (St.init S) =
      some ⟨push (fun _ => []) t (A.iter (Nat.clog P S), S), 0, (Nat.clog P S + 1) * S⟩ :=
  sobel_sorts (by omega) _ t S ht (Nat.le_pow_clog (by omega) S)

/-- For `S = P ^ m` there are `m + 1` passes. -/
theorem clog_pow_eq {P : ℕ} (hP : 2 ≤ P) (m : ℕ) : Nat.clog P (P ^ m) = m :=
  Nat.clog_pow P m (by omega)

/-- For `S = P ^ m + 1`, one more than a power of `P`, there are `m + 2` passes: nearly a whole
pass is wasted. -/
theorem clog_pow_add_one {P : ℕ} (hP : 2 ≤ P) (m : ℕ) : Nat.clog P (P ^ m + 1) = m + 1 := by
  apply le_antisymm
  · apply Nat.clog_le_of_le_pow
    have := Nat.one_le_pow m P (by omega)
    rw [pow_succ]
    nlinarith
  · rw [Nat.succ_le_iff, Nat.lt_clog_iff_pow_lt (by omega)]
    omega

/-! ### Counts -/

/-- The merges, not counting the final merge. -/
def Op.isMerge : Op → Bool
  | .merge _ => true
  | _ => false

/-- The writes of initial runs. -/
def Op.isWrite : Op → Bool
  | .write _ => true
  | _ => false

/-- The number of merges of Sobel's method for a run of level `k`: none for `k = 0`, and
`P m + 1` at level `k + 1` if `m` is the number at level `k`. -/
def nmerge (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => P * nmerge P k + 1

/-- The closed form of the number of merges, `(P ^ k - 1) / (P - 1)`, written without subtraction
or division: `m (P - 1) = P ^ k - 1`. -/
theorem nmerge_closed (P k : ℕ) : nmerge P k * P + 1 = nmerge P k + P ^ k := by
  induction k with
  | zero => simp [nmerge]
  | succ k ih =>
    have h := congrArg (· * P) ih
    simp only [add_mul, one_mul] at h
    simp only [nmerge, pow_succ]
    nlinarith [h]

theorem countP_merge_build (P : ℕ) : ∀ k t, (build P k t).countP Op.isMerge = nmerge P k
  | 0, _ => rfl
  | k + 1, t => by
    simp only [build, List.countP_append, List.countP_flatMap, Function.comp_def,
      countP_merge_build P k, List.map_const', List.sum_replicate, List.length_range,
      smul_eq_mul]
    simp [Op.isMerge, nmerge]

theorem countP_write_build (P : ℕ) : ∀ k t, (build P k t).countP Op.isWrite = P ^ k
  | 0, _ => rfl
  | k + 1, t => by
    simp only [build, List.countP_append, List.countP_flatMap, Function.comp_def,
      countP_write_build P k, List.map_const', List.sum_replicate, List.length_range,
      smul_eq_mul]
    simp [Op.isWrite, pow_succ, mul_comm]

/-! ### The example of the text: `T = 5`, `S = 16` -/

/-- The nine phases of the text's example, with the tapes `T1, ..., T5` numbered `0, ..., 4`. -/
def textPhases : List (List Op) :=
  [[.write 0, .write 1, .write 2, .write 3], [.merge 4], [.write 1, .write 2, .write 3, .write 4],
    [.merge 0], [.write 2, .write 3, .write 4, .write 0], [.merge 1],
    [.write 3, .write 4, .write 0, .write 1], [.merge 2], [.merge 3]]

theorem textPhases_eq : textPhases.flatten = sobel 4 2 := by decide +kernel

/-- The tapes `0, ..., T - 1`, each from the top down. -/
def St.snap (T : ℕ) (s : St) : List (List Run) := (List.range T).map s.tape

/-- Runs phases one after the other and records after each one the tapes and the cost of the
phase. The subtraction is exact because the cost never decreases. -/
def runPhases (T : ℕ) : List (List Op) → St → Option (List (List (List Run) × ℕ))
  | [], _ => some []
  | ph :: phs, s => (exec T ph s).bind fun s' =>
      (runPhases T phs s').map ((s'.snap T, s'.cost - s.cost) :: ·)

/-- The chart of the text, phase by phase; each tape is listed from the top down, so `D4A1` on a
tape of the text is `[(A, 1), (D, 4)]` here. -/
theorem text_chart : runPhases 5 textPhases (St.init 16) = some
    [([[(.A, 1)], [(.A, 1)], [(.A, 1)], [(.A, 1)], []], 4),
     ([[], [], [], [], [(.D, 4)]], 4),
     ([[], [(.A, 1)], [(.A, 1)], [(.A, 1)], [(.A, 1), (.D, 4)]], 4),
     ([[(.D, 4)], [], [], [], [(.D, 4)]], 4),
     ([[(.A, 1), (.D, 4)], [], [(.A, 1)], [(.A, 1)], [(.A, 1), (.D, 4)]], 4),
     ([[(.D, 4)], [(.D, 4)], [], [], [(.D, 4)]], 4),
     ([[(.A, 1), (.D, 4)], [(.A, 1), (.D, 4)], [], [(.A, 1)], [(.A, 1), (.D, 4)]], 4),
     ([[(.D, 4)], [(.D, 4)], [(.D, 4)], [], [(.D, 4)]], 4),
     ([[], [], [], [(.A, 16)], []], 16)] := by
  decide +kernel

/-! ### The iterative form of exercise 1 -/

/-- The algorithm of the answer to exercise 1, steps O2 to O4, as a loop with fuel `n`. The state
is the table of digits `a` (a counter in radix `P`), the tape `q`, the level `l`, and whether the
next step is O2. The tape of the merge is `(q - l) mod T`, written without truncation. -/
def oscRun (P L : ℕ) : ℕ → List ℕ → ℕ → ℕ → Bool → List Op → List Op
  | 0, _, _, _, _, acc => acc.reverse
  | n + 1, a, q, _, true, acc => oscRun P L n a q 0 false (.write q :: acc)
  | n + 1, a, q, l, false, acc =>
    if l = L then acc.reverse
    else
      let d := a.getD l 0 + 1
      let q := (q + 1) % (P + 1)
      if d < P then oscRun P L n (a.set l d) q l true acc
      else oscRun P L n (a.set l 0) ((q + 1) % (P + 1)) (l + 1) false
        (.merge ((q + (P + 1) - l % (P + 1)) % (P + 1)) :: acc)

/-- Steps O1 to O4, with enough fuel for the `P ^ L` initial runs. -/
def oscOps (P L : ℕ) : List Op := oscRun P L (3 * P ^ L + 3) (List.replicate L 0) 0 0 true []

/-- The iterative algorithm does the same operations as the recursive one, for `T = 3, 4, 5`
tapes and up to `L = 3` levels. -/
theorem oscOps_eq_sobel : ∀ P ∈ [2, 3, 4], ∀ L ∈ [0, 1, 2, 3], oscOps P L = sobel P L := by
  decide +kernel

/-! ### The ending of exercise 2 -/

/-- Whether the final merge can go to tape `j` and is worth doing now: every tape holds at most
one run of positive length, tape `j` holds none, and at least two tapes hold one. -/
def goodAt (T : ℕ) (s : St) (j : ℕ) : Bool :=
  decide (reals (s.tape j) = [] ∧ (∀ i ∈ List.range T, (reals (s.tape i)).length ≤ 1) ∧
    2 ≤ ((List.range T).filter fun i => reals (s.tape i) ≠ []).length)

/-- Follows the operations `os` until the input is exhausted and the final merge can be done;
then does the final merge onto the last tape that can receive it. -/
def withEnd (T : ℕ) : List Op → St → List Op
  | [], _ => []
  | o :: os, s =>
    match (if s.rest = 0 then (List.range T).reverse.find? (goodAt T s) else none) with
    | some j => [.final j]
    | none => match s.step T o with
      | some s' => o :: withEnd T os s'
      | none => []

/-- Sobel's method with the ending of exercise 2, for `S` initial runs: the operations of
`sobel P L` with `L = ⌈log_P S⌉`, until the ending applies. -/
def sobelE (P S : ℕ) : List Op := withEnd (P + 1) (sobel P (Nat.clog P S)) (St.init S)

/-- The result is one run of `S` initial runs, and no run of positive length is left anywhere
else. -/
def Sorted (T S : ℕ) (s : St) : Prop :=
  s.rest = 0 ∧ ∃ j < T, (reals (s.tape j)).map Prod.snd = [S] ∧
    ∀ i < T, i ≠ j → reals (s.tape i) = []

instance (T S : ℕ) (s : St) : Decidable (Sorted T S s) := by unfold Sorted; infer_instance

/-- The operations of `withEnd` are a prefix of the given ones, followed by the final merge or
not. -/
theorem withEnd_prefix (T : ℕ) : ∀ (os : List Op) (s : St), ∃ pre, pre <+: os ∧
    (withEnd T os s = pre ∨ ∃ j, withEnd T os s = pre ++ [.final j])
  | [], _ => ⟨[], List.prefix_refl _, Or.inl rfl⟩
  | o :: os, s => by
    unfold withEnd
    split
    · next j _ => exact ⟨[], List.nil_prefix, Or.inr ⟨j, rfl⟩⟩
    · split
      · next s' _ =>
        obtain ⟨pre, hp, h⟩ := withEnd_prefix T os s'
        refine ⟨o :: pre, List.cons_prefix_cons.2 ⟨rfl, hp⟩, ?_⟩
        rcases h with h | ⟨j, h⟩
        · exact Or.inl (by rw [h])
        · exact Or.inr ⟨j, by rw [h]; rfl⟩
      · exact ⟨[], List.nil_prefix, Or.inl rfl⟩

/-- Checks the claims of exercise 2 for `sobelE P S`. -/
def chk2 (P S : ℕ) : Bool :=
  S = 0 || match exec (P + 1) (sobelE P S) (St.init S) with
  | some s => decide (Sorted (P + 1) S s ∧ s.cost ≤ (Nat.clog P S + 1) * S)
  | none => false

/-- A special case of exercise 2: for `T = 3, 4, 5` and at most `40` initial runs, Sobel's
method with the ending above sorts and never costs more than the method padded with dummy runs.
It does not always cost less: for `T = 5` and `S = 30` both cost `120`. -/
theorem ex2_small : ∀ P ∈ [2, 3, 4], ∀ S, 1 ≤ S → S ≤ 40 →
    ∃ s, exec (P + 1) (sobelE P S) (St.init S) = some s ∧ Sorted (P + 1) S s ∧
      s.cost ≤ (Nat.clog P S + 1) * S := by
  have h : ∀ P ∈ [2, 3, 4], ∀ S ∈ List.range 41, chk2 P S = true := by decide +kernel
  intro P hP S hS1 hS
  have hc := h P hP S (List.mem_range.2 (by omega))
  have hS0 : S ≠ 0 := by omega
  cases e : exec (P + 1) (sobelE P S) (St.init S) with
  | none => simp [chk2, e, hS0] at hc
  | some s =>
    simp only [chk2, e, hS0, decide_false, Bool.false_or, decide_eq_true_eq] at hc
    exact ⟨s, rfl, hc.1, hc.2⟩

/-- The example of exercise 2: with `S = 6` and five tapes, the ending stops after Phase 3 and
produces `A6` on `T4` by a three-way merge, for a cost of `16` instead of `18`. -/
theorem sobelE_six :
    (exec 5 (sobelE 4 6) (St.init 6)).map (fun s => (s.snap 5, s.cost)) =
      some ([[], [], [], [(.A, 6)], []], 16) ∧
    (exec 5 (sobel 4 2) (St.init 6)).map St.cost = some 18 := by
  decide +kernel

/-- The ending does not always help: with `S = 30` and five tapes it costs `120`, as much as the
method padded to `64` runs. -/
theorem sobelE_thirty : (exec 5 (sobelE 4 30) (St.init 30)).map St.cost = some 120 ∧
    (exec 5 (sobel 4 3) (St.init 30)).map St.cost = some 120 := by
  decide +kernel

/-! ### Algorithm B: the criss-cross distribution -/

/-- The steps of Algorithm B where the machine below can stand. -/
inductive Lbl
  | b2 | b3 | b4 | done
  deriving DecidableEq, Repr

/-- The state of Algorithm B. The tapes hold the runs of positive length, from the top down;
`dum j` dummy runs are assumed on top of tape `j`, as in the text. `A` is the table of levels by
rows, `l, q, r, s` are the variables of the algorithm, `pc` the next step, `log` the operations on
tapes done so far (the last one first) and `rew` the number of tapes rewound in step B2. -/
structure BSt where
  /-- The runs of positive length of each tape, from the top down. -/
  tp : List (List Run)
  /-- The number of dummy runs on top of each tape. -/
  dum : List ℕ
  /-- The number of initial runs still to be read. -/
  rest : ℕ
  /-- The number of initial runs written so far. -/
  cost : ℕ
  /-- The table `A[l, j]`, by rows. -/
  A : List (List ℤ)
  /-- The level. -/
  l : ℕ
  /-- The tape `q`. -/
  q : ℕ
  /-- The tape `r`. -/
  r : ℕ
  /-- The counter `s`. -/
  s : ℤ
  /-- The next step. -/
  pc : Lbl
  /-- The operations done so far, the last one first. -/
  log : List Op
  /-- The number of tapes rewound before the final merge. -/
  rew : ℕ
  deriving DecidableEq, Repr

/-- The entry `A[l, j]`; an entry never set reads as `-1`. -/
def getA (A : List (List ℤ)) (l j : ℕ) : ℤ := (A.getD l []).getD j (-1)

/-- Sets `A[l, j]` to `v`, extending the table if needed. -/
def setA (A : List (List ℤ)) (l j : ℕ) (v : ℤ) : List (List ℤ) :=
  let A := A ++ List.replicate (l + 1 - A.length) []
  let row := A.getD l []
  A.set l ((row ++ List.replicate (j + 1 - row.length) (-1)).set j v)

/-- "Write an initial run on tape `j`": `A[l, j]` becomes `0`, and a run of length `1` is written,
or a dummy run is counted if the input is exhausted. The subtraction is exact since `rest ≠ 0`
there. -/
def BSt.write (b : BSt) (j : ℕ) : BSt :=
  if b.rest = 0 then
    { b with
      A := setA b.A b.l j 0, log := .write j :: b.log,
      dum := b.dum.set j (b.dum.getD j 0 + 1) }
  else
    { b with
      A := setA b.A b.l j 0, log := .write j :: b.log,
      tp := b.tp.set j ((.A, 1) :: b.tp.getD j []), rest := b.rest - 1, cost := b.cost + 1 }

/-- "Merge to tape `j`": if every other tape has a dummy run on top, one dummy run is taken from
each of them and one is added on tape `j`; otherwise the tapes without dummy runs are merged
backwards onto `j` and one dummy run is taken from each of the others. The subtraction `- 1` stops
at `0` on purpose: the tapes without dummy runs keep none. -/
def BSt.merge (T : ℕ) (b : BSt) (j : ℕ) : Option BSt :=
  if (others T j).all (fun i => decide (0 < b.dum.getD i 0)) then
    some { b with
      log := .merge j :: b.log,
      dum := (List.range T).map fun i => if i = j then b.dum.getD i 0 + 1 else b.dum.getD i 0 - 1 }
  else
    let rs := (others T j).filter (fun i => b.dum.getD i 0 = 0)
    match tops (fun i => b.tp.getD i []) rs with
    | some (x :: xs) =>
      if xs.all (fun y => decide (y.1 = x.1)) then
        let m := x.2 + (xs.map Prod.snd).sum
        some { b with
          log := .merge j :: b.log,
          tp := (List.range T).map fun i => if i = j then (x.1.flip, m) :: b.tp.getD i []
            else if i ∈ rs then (b.tp.getD i []).tail else b.tp.getD i [],
          dum := (List.range T).map fun i => if i = j then b.dum.getD i 0 else b.dum.getD i 0 - 1,
          cost := b.cost + m }
      else none
    | _ => none

/-- Step B2 when the input is exhausted: the tapes `j ≠ q` with `A[0, j]` even are rewound, and
all runs are merged onto tape `q`, which must be empty, while every other tape holds at most one
run. -/
def BSt.final (T : ℕ) (b : BSt) : Option BSt :=
  if b.tp.getD b.q [] = [] ∧ ∀ i ∈ List.range T, (b.tp.getD i []).length ≤ 1 then
    let m := ((List.range T).map fun i => ((b.tp.getD i []).map Prod.snd).sum).sum
    some { b with
      tp := (List.range T).map fun i => if i = b.q then [(.A, m)] else [],
      dum := List.replicate T 0, cost := b.cost + m, pc := .done, log := .final b.q :: b.log,
      rew := ((others T b.q).filter fun j => decide (getA b.A 0 j % 2 = 0)).length }
  else none

/-- Step B1: the table and the variables are set and an initial run is written on tapes `1` to
`P`. -/
def BSt.init (P S : ℕ) : BSt :=
  (List.range P).foldl (fun b j => b.write (j + 1))
    ⟨List.replicate (P + 1) [], List.replicate (P + 1) 0, S, 0, setA [] 0 0 (-1), 0, 0, 0, 0, .b2,
      [], 0⟩

/-- One step of Algorithm B on `T = P + 1` tapes. Step B3 sets `A[l, q]` to `vq` and `A[l, r]`
to `vr`, or leaves them alone if `none`; the text has `vq = some (-1)` and `vr = some (-2)`.
Step B4 goes on with B5 and B6 when it does not return to B3. The level `l` is positive at B4,
so `l - 1` is exact; `r < T`, so `(2 q - r) mod T` is computed without truncation. -/
def BSt.step (P : ℕ) (vq vr : Option ℤ) (b : BSt) : Option BSt :=
  match b.pc with
  | .b2 => if b.rest = 0 then b.final (P + 1) else some { b with pc := .b3 }
  | .b3 =>
    let l := b.l + 1
    let q := (b.q + 1) % (P + 1)
    let b' := (List.range (P - 1)).foldl (fun c j => c.write ((q + j + 1) % (P + 1)))
      { b with l := l, r := b.q, s := 0, q := q }
    let A1 := match vq with
      | none => b'.A
      | some v => setA b'.A l q v
    let A2 := match vr with
      | none => A1
      | some v => setA A1 l b.q v
    some { b' with A := A2, pc := .b4 }
  | .b4 =>
    if getA b.A (b.l - 1) b.q ≠ b.s then some { b with pc := .b3 }
    else (b.merge (P + 1) b.r).map fun c =>
      let s := c.s + 1
      let l := c.l - 1
      let A := setA (setA c.A l c.r s) l c.q (-1)
      let r := (2 * c.q + (P + 1) - c.r) % (P + 1)
      { c with
        s := s, l := l, A := A, r := r,
        pc := if l = 0 then .b2
          else if (List.range (P + 1)).all (fun j => decide (j = c.q ∨ j = r ∨ getA A l j = s))
          then .b4 else .b3 }
  | .done => some b

/-- Runs Algorithm B with fuel `n`; the result is `none` unless the sort is complete. -/
def runB (P : ℕ) (vq vr : Option ℤ) : ℕ → BSt → Option BSt
  | 0, _ => none
  | n + 1, b => if b.pc = .done then some b else (b.step P vq vr).bind (runB P vq vr n)

theorem runB_add (P : ℕ) (vq vr : Option ℤ) :
    ∀ n m b b', runB P vq vr n b = some b' → runB P vq vr (n + m) b = some b'
  | 0, _, _, _, h => by simp [runB] at h
  | n + 1, m, b, b', h => by
    rw [Nat.add_right_comm]
    simp only [runB] at h ⊢
    split_ifs at h ⊢ with hd
    · exact h
    · cases hs : b.step P vq vr with
      | none => simp [hs] at h
      | some c =>
        simp only [hs, Option.bind_some] at h ⊢
        exact runB_add P vq vr n m c b' h

/-- Algorithm B is deterministic: all complete runs give the same result. -/
theorem runB_unique {P : ℕ} {vq vr : Option ℤ} {n n' : ℕ} {b b1 b2 : BSt}
    (h1 : runB P vq vr n b = some b1) (h2 : runB P vq vr n' b = some b2) : b1 = b2 := by
  have e1 := runB_add P vq vr n n' b b1 h1
  have e2 := runB_add P vq vr n' n b b2 h2
  rw [Nat.add_comm] at e2
  rw [e1] at e2
  exact Option.some.inj e2

/-- Algorithm B as stated in the text, for `S` initial runs on `P + 1` tapes, with fuel `n`. -/
def algB (P S n : ℕ) : Option BSt := runB P (some (-1)) (some (-2)) n (BSt.init P S)

/-- The operations of Algorithm B, in order. -/
def opsB (P S : ℕ) : List Op := ((algB P S (40 * S + 40)).map fun b => b.log.reverse).getD []

/-- The total cost of Algorithm B. -/
def costB (P S : ℕ) : ℕ := ((algB P S (40 * S + 40)).map BSt.cost).getD 0

/-- Splits the operations of Algorithm B into the phases of the text's chart: the `P` writes of
step B1, then each maximal block of writes, each merge and the final merge. -/
def phasesOf (P : ℕ) (os : List Op) : List (List Op) :=
  os.take P :: (os.drop P).foldr (fun o acc => match o, acc with
    | .write j, (.write k :: ws) :: rest => (.write j :: .write k :: ws) :: rest
    | o, acc => [o] :: acc) []

/-- The chart of Algorithm B is the text's: the phases 1, 2, 3, 9, 15, 16, 22 and 23 for `T = 5`
and a long input (here `S = 100`), each tape from the top down, with the costs of the phases. -/
theorem algB_chart :
    ((runPhases 5 ((phasesOf 4 (opsB 4 100)).take 23) (St.init 100)).map fun ph =>
      [0, 1, 2, 8, 14, 15, 21, 22].map fun i => ph.getD i ([], 0)) = some
    [([[], [(.A, 1)], [(.A, 1)], [(.A, 1)], [(.A, 1)]], 4),
     ([[], [(.A, 1)], [(.A, 1), (.A, 1)], [(.A, 1), (.A, 1)], [(.A, 1), (.A, 1)]], 3),
     ([[(.D, 4)], [], [(.A, 1)], [(.A, 1)], [(.A, 1)]], 4),
     ([[(.D, 4)], [(.D, 4)], [(.D, 4)], [(.D, 4)], []], 4),
     ([[(.D, 4), (.D, 4)], [(.D, 4), (.D, 4)], [(.D, 4), (.D, 4)], [(.D, 4)], []], 4),
     ([[(.D, 4)], [(.D, 4)], [(.D, 4)], [], [(.A, 16)]], 16),
     ([[(.D, 4), (.D, 4)], [(.D, 4), (.D, 4)], [(.D, 4)], [], [(.D, 4), (.A, 16)]], 4),
     ([[(.D, 4)], [(.D, 4)], [], [(.A, 16)], [(.A, 16)]], 16)] := by
  decide +kernel

/-- With `S = 5` and five tapes, Algorithm B costs `12` (a two-way merge, then a four-way merge),
while Sobel's method with the ending of exercise 2 costs `14`. -/
theorem five_runs : costB 4 5 = 12 ∧ (exec 5 (sobelE 4 5) (St.init 5)).map St.cost = some 14 := by
  decide +kernel

/-- Two deterministic runs with fuel that complete with the same log have the same complete
logs. -/
lemma log_iff_of_runs {r1 r2 : ℕ → Option BSt}
    (u1 : ∀ {n n' b b'}, r1 n = some b → r1 n' = some b' → b = b')
    (u2 : ∀ {n n' b b'}, r2 n = some b → r2 n' = some b' → b = b')
    {F : ℕ} {b1 b2 : BSt} (h1 : r1 F = some b1) (h2 : r2 F = some b2) (h : b1.log = b2.log)
    (L : List Op) :
    (∃ n b, r1 n = some b ∧ b.log = L) ↔ (∃ n b, r2 n = some b ∧ b.log = L) := by
  constructor
  · rintro ⟨n, b, hb, rfl⟩
    exact ⟨F, b2, h2, by rw [← h, u1 h1 hb]⟩
  · rintro ⟨n, b, hb, rfl⟩
    exact ⟨F, b1, h1, by rw [h, u2 h2 hb]⟩

/-! ### Exercise 3: `T = 3` and `S = 9` -/

/-- The chart of Algorithm B for `T = 3` and `S = 9`, phase by phase, each tape from the top
down, with the cost of each phase. Its total is `41`. -/
theorem algB_nine : runPhases 3 (phasesOf 2 (opsB 2 9)) (St.init 9) = some
    [([[], [(.A, 1)], [(.A, 1)]], 2),
     ([[], [(.A, 1)], [(.A, 1), (.A, 1)]], 1),
     ([[(.D, 2)], [], [(.A, 1)]], 2),
     ([[(.A, 1), (.D, 2)], [], [(.A, 1)]], 1),
     ([[(.D, 2)], [(.D, 2)], []], 2),
     ([[(.D, 2)], [(.A, 1), (.D, 2)], [(.A, 1)]], 2),
     ([[(.D, 2), (.D, 2)], [(.D, 2)], []], 2),
     ([[(.D, 2)], [], [(.A, 4)]], 4),
     ([[(.A, 1), (.D, 2)], [(.A, 1)], [(.A, 4)]], 2),
     ([[(.D, 2)], [], [(.D, 2), (.A, 4)]], 2),
     ([[], [(.A, 4)], [(.A, 4)]], 4),
     ([[(.A, 0)], [(.A, 4)], [(.A, 1), (.A, 4)]], 1),
     ([[], [(.D, 1), (.A, 4)], [(.A, 4)]], 1),
     ([[], [(.A, 0), (.D, 1), (.A, 4)], [(.A, 0), (.A, 4)]], 0),
     ([[(.D, 0)], [(.D, 1), (.A, 4)], [(.A, 4)]], 0),
     ([[], [(.A, 4)], [(.A, 1), (.A, 4)]], 1),
     ([[(.D, 5)], [], [(.A, 4)]], 5),
     ([[], [(.A, 9)], []], 9)] ∧
    costB 2 9 = 41 := by
  decide +kernel

/-! ### Exercise 4 -/

/-- Compares Algorithm B with `A[l, q]` set to `v` in step B3 (or not set, for `none`) with the
algorithm of the text, both with fuel `F`. -/
def chk4 (P S F : ℕ) (v : Option ℤ) : Bool :=
  match runB P v (some (-2)) F (BSt.init P S), algB P S F with
  | some b1, some b2 => b1.log == b2.log
  | _, _ => false

/-- A special case of exercise 4: for `T = 3, 4, 5`, at most `20` initial runs and the values
`-1` to `3` (or no value at all) for `A[l, q]` in step B3, the operations on tapes are the same. -/
theorem ex4_small : ∀ P ∈ [2, 3, 4], ∀ S ∈ List.range 21,
    ∀ v ∈ [none, some (-1), some 0, some 1, some 2, some 3], ∀ L : List Op,
    (∃ n b, runB P v (some (-2)) n (BSt.init P S) = some b ∧ b.log = L) ↔
      (∃ n b, algB P S n = some b ∧ b.log = L) := by
  have h : ∀ P ∈ [2, 3, 4], ∀ S ∈ List.range 21,
      ∀ v ∈ [none, some (-1), some 0, some 1, some 2, some 3], chk4 P S 1000 v = true := by
    decide +kernel
  intro P hP S hS v hv L
  have hc := h P hP S hS v hv
  cases e1 : runB P v (some (-2)) 1000 (BSt.init P S) with
  | none => simp [chk4, e1] at hc
  | some b1 =>
    cases e2 : algB P S 1000 with
    | none => simp [chk4, e1, e2] at hc
    | some b2 =>
      simp only [chk4, e1, e2, beq_iff_eq] at hc
      exact log_iff_of_runs (r1 := fun n => runB P v (some (-2)) n (BSt.init P S))
        (r2 := fun n => algB P S n) (fun h h' => runB_unique h h')
        (fun h h' => runB_unique h h') e1 e2 hc L

/-! ### Exercise 5 -/

/-- The condition of the answer to exercise 5 for a given `k`, that is
`P ^ (2 k) - (P - 1) P ^ (2 k - 2) < S ≤ P ^ (2 k)` with `k + 1` in place of `k`, written without
subtraction. -/
def noRewCond (P S k : ℕ) : Prop :=
  P ^ (2 * k + 2) + P ^ (2 * k) < S + P ^ (2 * k + 1) ∧ S ≤ P ^ (2 * k + 2)

instance (P S k : ℕ) : Decidable (noRewCond P S k) := by unfold noRewCond; infer_instance

lemma lt_of_noRewCond {P S k : ℕ} (hP : 2 ≤ P) (h : noRewCond P S k) : k < S := by
  have h1 : P ^ (2 * k + 1) ≤ P ^ (2 * k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : k < P ^ (2 * k) :=
    lt_of_lt_of_le (Nat.lt_pow_self (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
  unfold noRewCond at h
  omega

/-- Compares the rewinding of Algorithm B, with fuel `F`, with the condition of the answer. -/
def chk5 (P S F : ℕ) : Bool :=
  match algB P S F with
  | some b => decide (b.rew = 0) == decide (∃ k < S, noRewCond P S k)
  | none => false

/-- A special case of exercise 5: for `T = 3` and `S ≤ 64`, and for `T = 4, 5` and `S ≤ 30`,
no tape is rewound in step B2 exactly when the condition of the answer holds. -/
theorem ex5_small : ∀ P ∈ [2, 3, 4], ∀ S, 1 ≤ S → S ≤ (if P = 2 then 64 else 30) →
    ((∃ n b, algB P S n = some b ∧ b.rew = 0) ↔ ∃ k, noRewCond P S k) := by
  have h : ∀ P ∈ [2, 3, 4], ∀ S ∈ List.range (if P = 2 then 65 else 31), chk5 P S 3000 = true := by
    decide +kernel
  intro P hP S _ hS
  have hP2 : 2 ≤ P := by simp at hP; omega
  have hc := h P hP S (List.mem_range.2 (by split_ifs at hS ⊢ <;> omega))
  cases e : algB P S 3000 with
  | none => simp [chk5, e] at hc
  | some b =>
    have hk : (∃ k, noRewCond P S k) ↔ ∃ k < S, noRewCond P S k :=
      ⟨fun ⟨k, hk⟩ => ⟨k, lt_of_noRewCond hP2 hk, hk⟩, fun ⟨k, _, hk⟩ => ⟨k, hk⟩⟩
    rw [hk]
    have hb : (b.rew = 0) ↔ ∃ k < S, noRewCond P S k := by
      simp only [chk5, e, beq_iff_eq, decide_eq_decide] at hc
      exact hc
    constructor
    · rintro ⟨n, b', hb', h0⟩
      rw [← runB_unique (P := P) e hb'] at h0
      exact hb.1 h0
    · intro hx
      exact ⟨3000, b, e, hb.2 hx⟩

end TAOCP.S5_4_5
