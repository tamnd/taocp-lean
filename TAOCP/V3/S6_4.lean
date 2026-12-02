/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 6.4: Hashing

Open addressing keeps all keys in a table of `M` cells and finds a key by following a probe sequence. The file has three parts.

The first part is a pure model of open addressing. The cells are `ZMod M`, a table is a map `ZMod M → Option α`, and a probe sequence `p k t` gives the `t`-th cell tried for the key `k`. The functions `search`, `put` and `build` follow Algorithms L and D: a search looks at the cells `p k 0, p k 1, ...` until it meets an empty cell or the key, and an insertion writes the key into the empty cell where an unsuccessful search ends. The probe sequences of the two algorithms are `probeL h` (the cells `h k - t`) and `probeD h₁ h₂` (the cells `h₁ k - t * h₂ k`, with `h₂ k` prime to `M`). The theorem `build_spec` is the main induction: if `Good` holds (every key sits at a cell reached from its hash address through occupied cells), then insertion keeps it, and the keys of the table are the old ones and the new one. It gives `algL_found_iff` and `algD_found_iff`: after inserting at most `M` keys, a search succeeds exactly for the keys inserted, and `algL_vacant` says that an absent key ends at an empty cell while the table is not full. A successful search for a key makes as many probes as the unsuccessful search before its insertion (`probes_put_of_vacant`). Quadratic probing with `M = 2 ^ m` also covers the table (`quadratic_bijective`, exercise 20).

The second part is uniform probing. For `N` occupied cells out of `M`, the cost of an unsuccessful search that tries the cells in a fixed order is `uCost S`, and the sum over all `C(M, N)` occupied sets `S` is `C(M + 1, N)` (`sum_uCost`). This gives equation (32), the mean `(M + 1) / (M + 1 - N)` over `ℚ` (`mean_uCost`), and equation (34), the mean `((M + 1) / N) (H_{M+1} - H_{M-N+1})` of a successful search (`meanSucc_eq`). Any other fixed order of the probes gives the same sum by relabelling the cells, so the order `0, 1, 2, ...` loses nothing.

The third part counts hash sequences for linear probing. The number `lpEmptyCount M N` of sequences of `N` addresses that leave cell `0` empty satisfies `M * f(M, N) = (M - N) * M ^ N` (`lp_empty_count_mul`), that is equation (37), `f(M, N) = (1 - N / M) M ^ N` (`lp_empty_prob`). The proof uses the circular symmetry (`put_shift`, `build_shift`) and the fact that exactly `M - N` cells are empty (`card_empty_cells`).

Left out: the MIX programs and their running times, the deletion Algorithm R, Brent's variation, chaining, the proof of Theorem K (the functions `Q_r`), and the asymptotic estimates. The overflow rule of Algorithms L and D, which stops at `N = M - 1`, is not modelled; the model fills all `M` cells.
-/

open Finset

set_option linter.unusedSectionVars false

namespace TAOCP.S6_4

/-! ### Open addressing as a pure model -/

section OpenAddressing

variable {M : ℕ} [NeZero M] {α : Type*} [DecidableEq α]

/-- The first index `s` with `t ≤ s < t + f` that satisfies `P`, found by looking at `t`, `t + 1`, and so on, at most `f` times. -/
def firstIdx (P : ℕ → Prop) [DecidablePred P] : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | f + 1, t => if P t then some t else firstIdx P f (t + 1)

/-- `firstIdx` returns the least index in its window that satisfies the predicate. -/
theorem firstIdx_eq_some_iff (P : ℕ → Prop) [DecidablePred P] (f t s : ℕ) :
    firstIdx P f t = some s ↔ t ≤ s ∧ s < t + f ∧ P s ∧ ∀ r, t ≤ r → r < s → ¬ P r := by
  induction f generalizing t with
  | zero =>
    simp only [firstIdx, reduceCtorEq, false_iff]
    rintro ⟨h1, h2, -⟩
    omega
  | succ f ih =>
    by_cases h : P t
    · simp only [firstIdx, h, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨le_rfl, by omega, h, fun r h1 h2 => by omega⟩
      · rintro ⟨h1, -, -, h4⟩
        by_contra hne
        exact h4 t le_rfl (by omega) h
    · simp only [firstIdx, h, ↓reduceIte, ih]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨by omega, by omega, h3, fun r hr hrs => ?_⟩
        rcases Nat.eq_or_lt_of_le hr with rfl | hlt
        · exact h
        · exact h4 r hlt hrs
      · rintro ⟨h1, h2, h3, h4⟩
        have hts : t ≠ s := by
          rintro rfl
          exact h h3
        exact ⟨by omega, by omega, h3, fun r hr hrs => h4 r (by omega) hrs⟩

/-- `firstIdx` returns `none` exactly when no index of the window satisfies the predicate. -/
theorem firstIdx_eq_none_iff (P : ℕ → Prop) [DecidablePred P] (f t : ℕ) :
    firstIdx P f t = none ↔ ∀ r, t ≤ r → r < t + f → ¬ P r := by
  induction f generalizing t with
  | zero =>
    simp only [firstIdx, true_iff]
    intro r h1 h2
    omega
  | succ f ih =>
    by_cases h : P t
    · simp only [firstIdx, h, ↓reduceIte]
      exact ⟨fun hh => by simp at hh, fun H => absurd h (H t le_rfl (by omega))⟩
    · simp only [firstIdx, h, ↓reduceIte, ih]
      constructor
      · intro H r hr hr2
        rcases Nat.eq_or_lt_of_le hr with rfl | hlt
        · exact h
        · exact H r (by omega) (by omega)
      · intro H r hr hr2
        exact H r (by omega) (by omega)

/-- The probe `t` of key `k` stops the search when the cell is empty or holds `k`. -/
def StopAt (T : ZMod M → Option α) (p : α → ℕ → ZMod M) (k : α) (t : ℕ) : Prop :=
  T (p k t) = none ∨ T (p k t) = some k

instance (T : ZMod M → Option α) (p : α → ℕ → ZMod M) (k : α) : DecidablePred (StopAt T p k) :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The index of the probe where the search for `k` stops, looking at the cells `p k 0, ..., p k (M - 1)`. A table of `M` cells is a map `ZMod M → Option α`, and `p k t` is the cell of the `t`-th probe for the key `k`. -/
def stop (T : ZMod M → Option α) (p : α → ℕ → ZMod M) (k : α) : Option ℕ :=
  firstIdx (StopAt T p k) M 0

/-- The result of a search: the key was found in a cell, an empty cell was reached, or `M` probes met neither. -/
inductive Outcome (M : ℕ)
  | found (i : ZMod M)
  | vacant (i : ZMod M)
  | exhausted

/-- Search for `k` along the probe sequence `p k`. -/
def search (T : ZMod M → Option α) (p : α → ℕ → ZMod M) (k : α) : Outcome M :=
  match stop T p k with
  | none => .exhausted
  | some t =>
    match T (p k t) with
    | none => .vacant (p k t)
    | some _ => .found (p k t)

/-- The number of probes of a search, counting every cell looked at. -/
def probes (T : ZMod M → Option α) (p : α → ℕ → ZMod M) (k : α) : ℕ :=
  match stop T p k with
  | none => M
  | some t => t + 1

/-- Insertion of `k`: the key goes into the empty cell where the search ends, and nothing changes if the key is present or `M` probes fail. -/
def put (T : ZMod M → Option α) (p : α → ℕ → ZMod M) (k : α) : ZMod M → Option α :=
  match search T p k with
  | .vacant i => Function.update T i (some k)
  | _ => T

/-- The table obtained from `T₀` by inserting the keys of the list from left to right. -/
def build (p : α → ℕ → ZMod M) (T₀ : ZMod M → Option α) (l : List α) : ZMod M → Option α :=
  l.foldl (fun T k => put T p k) T₀

@[simp] theorem build_nil (p : α → ℕ → ZMod M) (T₀ : ZMod M → Option α) :
    build p T₀ [] = T₀ := rfl

@[simp] theorem build_cons (p : α → ℕ → ZMod M) (T₀ : ZMod M → Option α) (a : α) (l : List α) :
    build p T₀ (a :: l) = build p (put T₀ p a) l := rfl

variable (T : ZMod M → Option α) (p : α → ℕ → ZMod M) (k : α)

/-- The stopping index is the least probe that sees an empty cell or the key. -/
theorem stop_eq_some_iff (t : ℕ) :
    stop T p k = some t ↔ t < M ∧ StopAt T p k t ∧ ∀ s < t, ¬ StopAt T p k s := by
  unfold stop
  rw [firstIdx_eq_some_iff]
  constructor
  · rintro ⟨-, h2, h3, h4⟩
    exact ⟨by omega, h3, fun s hs => h4 s (Nat.zero_le _) hs⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨Nat.zero_le _, by omega, h2, fun r _ hr => h3 r hr⟩

/-- The search does not stop exactly when none of the `M` probes sees an empty cell or the key. -/
theorem stop_eq_none_iff : stop T p k = none ↔ ∀ t < M, ¬ StopAt T p k t := by
  unfold stop
  rw [firstIdx_eq_none_iff]
  constructor
  · intro H t ht
    exact H t (Nat.zero_le _) (by omega)
  · intro H r _ hr
    exact H r (by omega)

/-- The three shapes that a search can take, with the stopping index. -/
theorem search_spec :
    (stop T p k = none ∧ search T p k = .exhausted) ∨
    (∃ t, stop T p k = some t ∧ T (p k t) = none ∧ search T p k = .vacant (p k t)) ∨
    (∃ t k', stop T p k = some t ∧ T (p k t) = some k' ∧ search T p k = .found (p k t)) := by
  rcases hs : stop T p k with _ | t
  · left
    exact ⟨rfl, by simp [search, hs]⟩
  · rcases hc : T (p k t) with _ | k'
    · right; left
      exact ⟨t, rfl, hc, by simp [search, hs, hc]⟩
    · right; right
      exact ⟨t, k', rfl, hc, by simp [search, hs, hc]⟩

/-- A successful search ends in a cell that holds the key. -/
theorem search_found_cell {i : ZMod M} (h : search T p k = .found i) : T i = some k := by
  rcases search_spec T p k with ⟨-, h'⟩ | ⟨t, -, -, h'⟩ | ⟨t, k', hs, hc, h'⟩
  · rw [h'] at h; cases h
  · rw [h'] at h; cases h
  · rw [h'] at h
    cases h
    rcases ((stop_eq_some_iff T p k t).1 hs).2.1 with h1 | h1
    · rw [hc] at h1; cases h1
    · exact h1

/-- A search that reaches an empty cell ends in an empty cell. -/
theorem search_vacant_cell {i : ZMod M} (h : search T p k = .vacant i) : T i = none := by
  rcases search_spec T p k with ⟨-, h'⟩ | ⟨t, -, hc, h'⟩ | ⟨t, k', hs, hc, h'⟩
  · rw [h'] at h; cases h
  · rw [h'] at h; cases h; exact hc
  · rw [h'] at h; cases h

/-- Every probe before the stopping index sees an occupied cell holding another key. -/
theorem prefix_occupied {t : ℕ} (ht : stop T p k = some t) {s : ℕ} (hs : s < t) :
    T (p k s) ≠ none ∧ T (p k s) ≠ some k := by
  have := ((stop_eq_some_iff T p k t).1 ht).2.2 s hs
  unfold StopAt at this
  exact not_or.1 this

/-- The invariant of an open hash table: every key is reachable from its hash address, that is, it sits in the cell of some probe number `t < M` of its own sequence, and all earlier cells of that sequence are occupied. -/
def Good : Prop :=
  ∀ i k, T i = some k → ∃ t < M, p k t = i ∧ ∀ s < t, T (p k s) ≠ none

/-- The probe sequences of all keys reach every cell within `M` probes. -/
def Covers : Prop := ∀ k i, ∃ t < M, p k t = i

/-- The empty table is good. -/
theorem good_empty : Good (fun _ => (none : Option α)) p := by
  intro i k h
  simp at h

/-- Search finds exactly the keys of a good table. -/
theorem search_found_iff (hg : Good T p) :
    (∃ i, search T p k = .found i) ↔ ∃ i, T i = some k := by
  constructor
  · rintro ⟨i, h⟩
    exact ⟨i, search_found_cell T p k h⟩
  · rintro ⟨i, hi⟩
    obtain ⟨t0, ht0, hp, hpre⟩ := hg i k hi
    have hst0 : StopAt T p k t0 := Or.inr (by rw [hp]; exact hi)
    rcases hs : stop T p k with _ | t
    · exact absurd hst0 (((stop_eq_none_iff T p k).1 hs) t0 ht0)
    · obtain ⟨htm, hst, hmin⟩ := (stop_eq_some_iff T p k t).1 hs
      have hle : t ≤ t0 := by
        by_contra hlt
        exact hmin t0 (by omega) hst0
      have hcell : T (p k t) = some k := by
        rcases hle.lt_or_eq with hlt | heq
        · rcases hst with h1 | h1
          · exact absurd h1 (hpre t hlt)
          · exact h1
        · subst heq
          rw [hp]; exact hi
      refine ⟨p k t, ?_⟩
      simp [search, hs, hcell]

/-- A key that is absent from the table, with the table not full and the probes covering all cells, ends in an empty cell. -/
theorem search_vacant_of_not_mem (hc : Covers p) (hvac : ∃ j, T j = none)
    (hk : ¬ ∃ i, T i = some k) : ∃ j, search T p k = .vacant j := by
  rcases search_spec T p k with ⟨hs, -⟩ | ⟨t, -, -, h'⟩ | ⟨t, k', hs, hcell, h'⟩
  · obtain ⟨j, hj⟩ := hvac
    obtain ⟨t, ht, hp⟩ := hc k j
    exact absurd (Or.inl (by rw [hp]; exact hj)) (((stop_eq_none_iff T p k).1 hs) t ht)
  · exact ⟨_, h'⟩
  · have := ((stop_eq_some_iff T p k t).1 hs).2.1
    rcases this with h1 | h1
    · rw [hcell] at h1; cases h1
    · exact absurd ⟨p k t, h1⟩ hk

/-- With the probes covering all cells and one empty cell, the search always ends. -/
theorem search_ne_exhausted (hc : Covers p) (hvac : ∃ j, T j = none) :
    search T p k ≠ .exhausted := by
  rcases search_spec T p k with ⟨hs, -⟩ | ⟨t, -, -, h'⟩ | ⟨t, k', -, -, h'⟩
  · obtain ⟨j, hj⟩ := hvac
    obtain ⟨t, ht, hp⟩ := hc k j
    exact absurd (Or.inl (by rw [hp]; exact hj)) (((stop_eq_none_iff T p k).1 hs) t ht)
  · rw [h']; intro h; cases h
  · rw [h']; intro h; cases h

/-- Occupied cells stay occupied when one cell is written. -/
theorem update_ne_none {x i : ZMod M} {v : Option α} (hv : v ≠ none) (h : T x ≠ none) :
    Function.update T i v x ≠ none := by
  rw [Function.update_apply]
  split_ifs
  · exact hv
  · exact h

/-- Insertion keeps the table good. -/
theorem good_put (hg : Good T p) : Good (put T p k) p := by
  rcases search_spec T p k with ⟨-, h'⟩ | ⟨t, hs, hcell, h'⟩ | ⟨t, k', -, -, h'⟩
  · have : put T p k = T := by simp [put, h']
    rw [this]; exact hg
  · have hput : put T p k = Function.update T (p k t) (some k) := by simp [put, h']
    rw [hput]
    obtain ⟨htm, -, -⟩ := (stop_eq_some_iff T p k t).1 hs
    intro j k'' hj
    by_cases hjt : j = p k t
    · subst hjt
      rw [Function.update_self] at hj
      cases hj
      refine ⟨t, htm, rfl, fun s hsl => ?_⟩
      exact update_ne_none T (by simp) (prefix_occupied T p k hs hsl).1
    · rw [Function.update_of_ne hjt] at hj
      obtain ⟨t', ht', hp', hpre'⟩ := hg j k'' hj
      exact ⟨t', ht', hp', fun s hsl => update_ne_none T (by simp) (hpre' s hsl)⟩
  · have : put T p k = T := by simp [put, h']
    rw [this]; exact hg

/-- The number of occupied cells. -/
def occ : ℕ := (univ.filter fun i : ZMod M => T i ≠ none).card

/-- A table with fewer than `M` occupied cells has an empty cell. -/
theorem exists_vacant_of_occ_lt (h : occ T < M) : ∃ j, T j = none := by
  by_contra hne
  have : occ T = M := by
    unfold occ
    have hf : (univ.filter fun i : ZMod M => T i ≠ none) = univ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, iff_true]
      exact fun h => hne ⟨i, h⟩
    rw [hf, card_univ, ZMod.card]
  omega

/-- Writing a key into an empty cell adds one occupied cell. -/
theorem occ_update {i : ZMod M} (hi : T i = none) (k : α) :
    occ (Function.update T i (some k)) = occ T + 1 := by
  unfold occ
  have : (univ.filter fun x : ZMod M => Function.update T i (some k) x ≠ none) =
      insert i (univ.filter fun x : ZMod M => T x ≠ none) := by
    ext x
    by_cases hx : x = i
    · subst hx; simp
    · simp [Function.update_of_ne hx, hx]
  rw [this, card_insert_of_notMem]
  simp [hi]

/-- Insertion adds at most one occupied cell. -/
theorem occ_put_le : occ (put T p k) ≤ occ T + 1 := by
  rcases search_spec T p k with ⟨-, h'⟩ | ⟨t, -, hcell, h'⟩ | ⟨t, k', -, -, h'⟩
  · have : put T p k = T := by simp [put, h']
    rw [this]; omega
  · have hput : put T p k = Function.update T (p k t) (some k) := by simp [put, h']
    rw [hput, occ_update T hcell]
  · have : put T p k = T := by simp [put, h']
    rw [this]; omega

/-- With a table that is not full, insertion puts the key in the table and nothing else. -/
theorem mem_put_iff (hc : Covers p) (hvac : ∃ j, T j = none) (k' : α) :
    (∃ i, put T p k i = some k') ↔ (∃ i, T i = some k') ∨ k' = k := by
  rcases search_spec T p k with ⟨-, h'⟩ | ⟨t, hs, hcell, h'⟩ | ⟨t, k'', -, -, h'⟩
  · exact absurd h' (search_ne_exhausted T p k hc hvac)
  · have hput : put T p k = Function.update T (p k t) (some k) := by simp [put, h']
    rw [hput]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hit : i = p k t
      · subst hit
        rw [Function.update_self] at hi
        right; exact (Option.some.inj hi).symm
      · rw [Function.update_of_ne hit] at hi
        left; exact ⟨i, hi⟩
    · rintro (⟨i, hi⟩ | hkk)
      · have hit : i ≠ p k t := by
          rintro rfl
          rw [hcell] at hi; cases hi
        exact ⟨i, by rw [Function.update_of_ne hit]; exact hi⟩
      · rw [hkk]
        exact ⟨p k t, by rw [Function.update_self]⟩
  · have hput : put T p k = T := by simp [put, h']
    rw [hput]
    have hk : ∃ i, T i = some k := ⟨_, search_found_cell T p k h'⟩
    constructor
    · intro h; left; exact h
    · rintro (h | rfl)
      · exact h
      · exact hk

/-- The stopping index does not change when the key is inserted at the end of an unsuccessful search. -/
theorem stop_put_of_vacant {i : ZMod M} (hs : search T p k = .vacant i) :
    stop (put T p k) p k = stop T p k := by
  rcases search_spec T p k with ⟨-, h'⟩ | ⟨t, hst, hcell, h'⟩ | ⟨t, k', -, -, h'⟩
  · rw [h'] at hs; cases hs
  · have hput : put T p k = Function.update T (p k t) (some k) := by simp [put, h']
    rw [hst, stop_eq_some_iff]
    obtain ⟨htm, -, -⟩ := (stop_eq_some_iff T p k t).1 hst
    refine ⟨htm, Or.inr (by rw [hput, Function.update_self]), fun s hsl => ?_⟩
    have hocc := prefix_occupied T p k hst hsl
    rw [hput]
    unfold StopAt
    rw [not_or]
    by_cases hit : p k s = p k t
    · exact absurd (by rw [hit]; exact hcell) hocc.1
    · rw [Function.update_of_ne hit]
      exact ⟨hocc.1, hocc.2⟩
  · rw [h'] at hs; cases hs

/-- A successful search for a key after its insertion makes exactly as many probes as the unsuccessful search that preceded the insertion. -/
theorem probes_put_of_vacant {i : ZMod M} (hs : search T p k = .vacant i) :
    probes (put T p k) p k = probes T p k := by
  unfold probes
  rw [stop_put_of_vacant T p k hs]

/-- The unsuccessful search that ends at an empty cell makes `t + 1` probes, where `t` is the number of occupied cells passed. -/
theorem probes_of_stop {t : ℕ} (h : stop T p k = some t) : probes T p k = t + 1 := by
  simp [probes, h]

/-- The main induction: inserting the keys of a list into a good table. If the list fits, the table stays good, its keys are the old keys and the inserted ones, and the number of occupied cells grows by the length of the list when the keys are new and distinct. -/
theorem build_spec (hc : Covers p) (l : List α) :
    ∀ T : ZMod M → Option α, Good T p → occ T + l.length ≤ M →
      Good (build p T l) p ∧
      (∀ k, (∃ i, build p T l i = some k) ↔ (∃ i, T i = some k) ∨ k ∈ l) ∧
      occ (build p T l) ≤ occ T + l.length ∧
      (l.Nodup → (∀ k ∈ l, ¬ ∃ i, T i = some k) → occ (build p T l) = occ T + l.length) := by
  induction l with
  | nil =>
    intro T hT _
    simp [hT]
  | cons a l ih =>
    intro T hT hocc
    simp only [List.length_cons] at hocc
    have hvac : ∃ j, T j = none := exists_vacant_of_occ_lt T (by omega)
    have hle := occ_put_le T p a
    obtain ⟨h1, h2, h3, h4⟩ := ih (put T p a) (good_put T p a hT) (by omega)
    refine ⟨by simpa using h1, ?_, by simp; omega, ?_⟩
    · intro k
      rw [build_cons, h2 k, mem_put_iff T p a hc hvac k]
      simp only [List.mem_cons]
      tauto
    · intro hnd hdisj
      rw [List.nodup_cons] at hnd
      have hnew : ¬ ∃ i, T i = some a := hdisj a (by simp)
      obtain ⟨j, hj⟩ := search_vacant_of_not_mem T p a hc hvac hnew
      have hput : occ (put T p a) = occ T + 1 := by
        rcases search_spec T p a with ⟨-, h'⟩ | ⟨t, -, hcell, h'⟩ | ⟨t, k', -, -, h'⟩
        · rw [h'] at hj; cases hj
        · have hp : put T p a = Function.update T (p a t) (some a) := by simp [put, h']
          rw [hp, occ_update T hcell]
        · rw [h'] at hj; cases hj
      rw [build_cons, h4 hnd.2 (fun k hk hex => ?_), hput]
      · simp; omega
      · rcases (mem_put_iff T p a hc hvac k).1 hex with h | h
        · exact hdisj k (by simp [hk]) h
        · exact hnd.1 (h ▸ hk)

/-- Searching the table built by inserting a list of at most `M` keys finds exactly those keys, for any probe sequences that cover the table. -/
theorem search_build_found_iff (hc : Covers p) (l : List α) (hl : l.length ≤ M) :
    ∀ k, (∃ i, search (build p (fun _ => none) l) p k = .found i) ↔ k ∈ l := by
  have hocc : occ (fun _ : ZMod M => (none : Option α)) = 0 := by simp [occ]
  obtain ⟨h1, h2, -, -⟩ := build_spec p hc l (fun _ => none) (good_empty p) (by omega)
  intro k
  rw [search_found_iff _ p k h1, h2 k]
  simp

/-- Each key of the list sits at a cell reachable from its hash address: its own probe sequence meets only occupied cells before the cell that holds it. -/
theorem good_build (hc : Covers p) (l : List α) (hl : l.length ≤ M) :
    Good (build p (fun _ => none) l) p := by
  have hocc : occ (fun _ : ZMod M => (none : Option α)) = 0 := by simp [occ]
  exact (build_spec p hc l (fun _ => none) (good_empty p) (by omega)).1

/-- A key that was not inserted, into a table that is not full, makes a search that ends at an empty cell. -/
theorem search_build_vacant (hc : Covers p) (l : List α) (hl : l.length < M) (k : α)
    (hk : k ∉ l) : ∃ j, search (build p (fun _ => none) l) p k = .vacant j := by
  have hocc : occ (fun _ : ZMod M => (none : Option α)) = 0 := by simp [occ]
  obtain ⟨h1, h2, h3, -⟩ := build_spec p hc l (fun _ => none) (good_empty p) (by omega)
  refine search_vacant_of_not_mem _ p k hc (exists_vacant_of_occ_lt _ (by omega)) ?_
  rw [h2 k]
  simp [hk]

end OpenAddressing

/-! ### The probe sequences of Algorithms L and D -/

section Probing

variable {M : ℕ} [NeZero M] {α : Type*} [DecidableEq α]

/-- The probe sequence of Algorithm D: the cell `h₁ k`, then every `h₂ k` steps down, all modulo `M`. -/
def probeD (h₁ h₂ : α → ZMod M) (k : α) (t : ℕ) : ZMod M := h₁ k - t * h₂ k

/-- The probe sequence of Algorithm L: the cells `h k`, `h k - 1`, `h k - 2`, and so on, modulo `M`. -/
def probeL (h : α → ZMod M) (k : α) (t : ℕ) : ZMod M := h k - t

/-- Double hashing visits every cell within `M` probes when each `h₂ k` is a unit modulo `M`, that is, relatively prime to `M`. -/
theorem covers_probeD (h₁ h₂ : α → ZMod M) (hu : ∀ k, IsUnit (h₂ k)) :
    Covers (probeD h₁ h₂) := by
  intro k i
  obtain ⟨u, hu'⟩ := hu k
  refine ⟨((h₁ k - i) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M)).val, ZMod.val_lt _, ?_⟩
  rw [probeD, ZMod.natCast_zmod_val, ← hu']
  calc h₁ k - (h₁ k - i) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * (u : ZMod M)
      = h₁ k - (h₁ k - i) := by rw [mul_assoc, Units.inv_mul, mul_one]
    _ = i := by ring

/-- Linear probing visits every cell within `M` probes. -/
theorem covers_probeL (h : α → ZMod M) : Covers (probeL h) := by
  intro k i
  refine ⟨(h k - i).val, ZMod.val_lt _, ?_⟩
  rw [probeL, ZMod.natCast_zmod_val]
  ring

/-- Algorithm L: after inserting at most `M` keys, a search succeeds exactly for the keys inserted. -/
theorem algL_found_iff (h : α → ZMod M) (l : List α) (hl : l.length ≤ M) (k : α) :
    (∃ i, search (build (probeL h) (fun _ => none) l) (probeL h) k = .found i) ↔ k ∈ l :=
  search_build_found_iff _ (covers_probeL h) l hl k

/-- Algorithm L: every inserted key is reachable from its hash address, by a run of occupied cells. -/
theorem algL_good (h : α → ZMod M) (l : List α) (hl : l.length ≤ M) :
    Good (build (probeL h) (fun _ => none) l) (probeL h) :=
  good_build _ (covers_probeL h) l hl

/-- Algorithm D, with each `h₂ k` relatively prime to `M`: after inserting at most `M` keys, a search succeeds exactly for the keys inserted. -/
theorem algD_found_iff (h₁ h₂ : α → ZMod M) (hu : ∀ k, IsUnit (h₂ k)) (l : List α)
    (hl : l.length ≤ M) (k : α) :
    (∃ i, search (build (probeD h₁ h₂) (fun _ => none) l) (probeD h₁ h₂) k = .found i) ↔
      k ∈ l :=
  search_build_found_iff _ (covers_probeD h₁ h₂ hu) l hl k

/-- Algorithm D: every inserted key is reachable from its hash address. -/
theorem algD_good (h₁ h₂ : α → ZMod M) (hu : ∀ k, IsUnit (h₂ k)) (l : List α)
    (hl : l.length ≤ M) :
    Good (build (probeD h₁ h₂) (fun _ => none) l) (probeD h₁ h₂) :=
  good_build _ (covers_probeD h₁ h₂ hu) l hl

/-- A key that is not in the table, with a free cell left, makes Algorithm L stop at an empty cell. -/
theorem algL_vacant (h : α → ZMod M) (l : List α) (hl : l.length < M) (k : α) (hk : k ∉ l) :
    ∃ j, search (build (probeL h) (fun _ => none) l) (probeL h) k = .vacant j :=
  search_build_vacant _ (covers_probeL h) l hl k hk

/-- The triangular numbers `t (t + 1) / 2` are distinct modulo `2 ^ m` for `0 ≤ t < 2 ^ m`. The division by `2` is exact. -/
theorem tri_injective (m : ℕ) {a b : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m)
    (h : a * (a + 1) / 2 ≡ b * (b + 1) / 2 [MOD 2 ^ m]) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha h.symm (by omega)).symm
  by_contra hne
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hd : 0 < d := by omega
  have e1 : 2 * (a * (a + 1) / 2) = a * (a + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self a)
  have e2 : 2 * ((a + d) * (a + d + 1) / 2) = (a + d) * (a + d + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (a + d))
  have h3 := Nat.ModEq.mul_left' 2 h
  rw [e1, e2, ← pow_succ'] at h3
  have hdiv : 2 ^ (m + 1) ∣ d * (2 * a + d + 1) := by
    have h4 := Nat.modEq_iff_dvd.1 h3
    have e : (((a + d) * (a + d + 1) : ℕ) : ℤ) - ((a * (a + 1) : ℕ) : ℤ) =
        ((d * (2 * a + d + 1) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e] at h4
    exact_mod_cast h4
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  rcases Nat.even_or_odd d with hde | hdo
  · have hodd : Odd (2 * a + d + 1) := by
      obtain ⟨r, hr⟩ := hde
      exact ⟨a + r, by omega⟩
    have hcop : Nat.Coprime (2 ^ (m + 1)) (2 * a + d + 1) :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hodd)
    have := Nat.le_of_dvd hd (hcop.dvd_of_dvd_mul_right hdiv)
    omega
  · have hcop : Nat.Coprime (2 ^ (m + 1)) d :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hdo)
    have := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hdiv)
    omega

/-- Quadratic probing with `M = 2 ^ m`: the probe cells `c - t (t + 1) / 2`, for `0 ≤ t < 2 ^ m`, are a permutation of the cells. -/
theorem quadratic_bijective (m : ℕ) (c : ZMod (2 ^ m)) :
    Function.Bijective
      (fun t : Fin (2 ^ m) => c - (((t : ℕ) * ((t : ℕ) + 1) / 2 : ℕ) : ZMod (2 ^ m))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun s t hst => ?_, by simp [ZMod.card]⟩
  have h1 := sub_right_injective hst
  rw [ZMod.natCast_eq_natCast_iff] at h1
  exact Fin.ext (tri_injective m s.2 t.2 h1)

/-- Quadratic probing covers all the cells of a table of size `2 ^ m` within `2 ^ m` probes. -/
theorem covers_quadratic (m : ℕ) (h : α → ZMod (2 ^ m)) :
    Covers (fun k (t : ℕ) => h k - ((t * (t + 1) / 2 : ℕ) : ZMod (2 ^ m))) := by
  intro k i
  obtain ⟨t, ht⟩ := (quadratic_bijective m (h k)).2 i
  exact ⟨t, t.2, ht⟩

end Probing

/-! ### Uniform probing -/

section Uniform

/-- The first cell, counted from `0`, that is not in the set `S` of occupied cells. -/
noncomputable def firstEmpty (S : Finset ℕ) : ℕ := sInf {k | k ∉ S}

/-- The cell `firstEmpty S` is empty. -/
theorem firstEmpty_not_mem (S : Finset ℕ) : firstEmpty S ∉ S := by
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range S
  have hne : ({k | k ∉ S} : Set ℕ).Nonempty := ⟨n, fun h => by simpa using hn h⟩
  exact Nat.sInf_mem hne

/-- Every cell before `firstEmpty S` is occupied. -/
theorem mem_of_lt_firstEmpty {S : Finset ℕ} {j : ℕ} (h : j < firstEmpty S) : j ∈ S := by
  by_contra hj
  have : firstEmpty S ≤ j := Nat.sInf_le hj
  omega

/-- No empty cell comes before `firstEmpty S`. -/
theorem firstEmpty_le {S : Finset ℕ} {j : ℕ} (h : j ∉ S) : firstEmpty S ≤ j := Nat.sInf_le h

/-- The number of probes of an unsuccessful search that tries the cells `0, 1, 2, ...` in this order, when the cells of `S` are occupied. -/
noncomputable def uCost (S : Finset ℕ) : ℕ := firstEmpty S + 1

/-- Counting the leading occupied cells: `firstEmpty S` is the number of `j < M` such that the cells `0, ..., j` are all in `S`. -/
theorem firstEmpty_eq_card {M : ℕ} {S : Finset ℕ} (hS : S ⊆ range M) :
    firstEmpty S = ((range M).filter fun j => range (j + 1) ⊆ S).card := by
  have hle : firstEmpty S ≤ M := firstEmpty_le (fun h => by simpa using hS h)
  have : (range M).filter (fun j => range (j + 1) ⊆ S) = range (firstEmpty S) := by
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨-, hj⟩
      by_contra hge
      exact firstEmpty_not_mem S (hj (mem_range.2 (by omega)))
    · intro hj
      refine ⟨by omega, fun x hx => mem_of_lt_firstEmpty (by rw [mem_range] at hx; omega)⟩
  rw [this, card_range]

/-- The number of `N`-subsets of `range M` that contain `range j` is `C(M - j, N - j)`. The subtractions cannot truncate because `j ≤ N ≤ M`. -/
theorem card_supersets {M N j : ℕ} (hj : j ≤ N) (hN : N ≤ M) :
    ((powersetCard N (range M)).filter fun S => range j ⊆ S).card =
      (M - j).choose (N - j) := by
  have hc : (M - j).choose (N - j) = (powersetCard (N - j) (Ico j M)).card := by
    rw [card_powersetCard, Nat.card_Ico]
  rw [hc]
  have hdisj : ∀ U : Finset ℕ, U ⊆ Ico j M → Disjoint U (range j) := by
    intro U hU
    refine disjoint_left.2 fun x hx hxr => ?_
    have := hU hx
    simp only [mem_Ico] at this
    simp only [mem_range] at hxr
    omega
  refine card_nbij' (fun S => S \ range j) (fun U => U ∪ range j) ?_ ?_ ?_ ?_
  · intro S hS
    have hS' := Finset.mem_coe.1 hS
    rw [mem_filter, mem_powersetCard] at hS'
    obtain ⟨⟨hsub, hcard⟩, hr⟩ := hS'
    rw [Finset.mem_coe, mem_powersetCard]
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [mem_sdiff] at hx
      have := hsub hx.1
      simp only [mem_range] at this hx
      simp only [mem_Ico]
      omega
    · rw [card_sdiff_of_subset hr, hcard, card_range]
  · intro U hU
    have hU' := Finset.mem_coe.1 hU
    rw [mem_powersetCard] at hU'
    obtain ⟨hsub, hcard⟩ := hU'
    rw [Finset.mem_coe, mem_filter, mem_powersetCard]
    refine ⟨⟨fun x hx => ?_, ?_⟩, subset_union_right⟩
    · rw [mem_union] at hx
      rcases hx with hx | hx
      · have := hsub hx
        simp only [mem_Ico] at this
        simp only [mem_range]
        omega
      · simp only [mem_range] at hx ⊢
        omega
    · rw [card_union_of_disjoint (hdisj U hsub), hcard, card_range]
      omega
  · intro S hS
    have hS' := Finset.mem_coe.1 hS
    rw [mem_filter] at hS'
    exact sdiff_union_of_subset hS'.2
  · intro U hU
    have hU' := Finset.mem_coe.1 hU
    rw [mem_powersetCard] at hU'
    exact union_sdiff_cancel_right (hdisj U hU'.1)

/-- No `N`-subset contains `j > N` given cells. -/
theorem card_supersets_zero {M N j : ℕ} (hj : N < j) :
    ((powersetCard N (range M)).filter fun S => range j ⊆ S).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro S hS hsub
  rw [mem_powersetCard] at hS
  have := card_le_card hsub
  rw [card_range, hS.2] at this
  omega

/-- Summing the leading run over all occupied sets, as a double count. -/
theorem sum_firstEmpty (M N : ℕ) :
    ∑ S ∈ powersetCard N (range M), firstEmpty S =
      ∑ j ∈ range M, ((powersetCard N (range M)).filter fun S => range (j + 1) ⊆ S).card := by
  calc ∑ S ∈ powersetCard N (range M), firstEmpty S
      = ∑ S ∈ powersetCard N (range M), ∑ j ∈ range M, if range (j + 1) ⊆ S then 1 else 0 := by
        refine sum_congr rfl fun S hS => ?_
        rw [firstEmpty_eq_card (mem_powersetCard.1 hS).1, card_filter]
    _ = ∑ j ∈ range M, ∑ S ∈ powersetCard N (range M), if range (j + 1) ⊆ S then 1 else 0 :=
        sum_comm
    _ = _ := by
        refine sum_congr rfl fun j _ => ?_
        rw [card_filter]

/-- A hockey stick identity, written with the shape that the sum over `j` has. -/
theorem hockey (a : ℕ) : ∀ n : ℕ,
    ∑ j ∈ range (n + 1), (n + 1 + a - (j + 1)).choose (n + 1 - (j + 1)) =
      (n + 1 + a).choose n
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ']
    have : ∑ j ∈ range (n + 1),
        (n + 1 + 1 + a - (j + 1 + 1)).choose (n + 1 + 1 - (j + 1 + 1)) =
        ∑ j ∈ range (n + 1), (n + 1 + a - (j + 1)).choose (n + 1 - (j + 1)) := by
      refine sum_congr rfl fun j _ => ?_
      congr 1 <;> omega
    rw [this, hockey a n]
    have e1 : n + 1 + 1 + a - (0 + 1) = n + 1 + a := by omega
    have e2 : n + 1 + 1 - (0 + 1) = n + 1 := by omega
    rw [e1, e2, show n + 1 + 1 + a = (n + 1 + a) + 1 by ring, Nat.choose_succ_succ]

/-- The total number of probes of an unsuccessful search, over all `C(M, N)` sets of `N` occupied cells among `M`, is `C(M + 1, N)`. -/
theorem sum_uCost {M N : ℕ} (hN : N ≤ M) :
    ∑ S ∈ powersetCard N (range M), uCost S = (M + 1).choose N := by
  unfold uCost
  rw [sum_add_distrib, sum_firstEmpty, sum_const, card_powersetCard, card_range, smul_eq_mul,
    mul_one]
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · rw [sum_eq_zero (fun j _ => card_supersets_zero (Nat.succ_pos j))]
    simp
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hN
    have h1 : ∑ j ∈ range (n.succ + a),
        ((powersetCard n.succ (range (n.succ + a))).filter fun S => range (j + 1) ⊆ S).card =
        ∑ j ∈ range (n + 1),
        ((powersetCard n.succ (range (n.succ + a))).filter fun S => range (j + 1) ⊆ S).card := by
      symm
      apply sum_subset
      · intro x hx
        simp only [mem_range] at hx ⊢
        omega
      · intro x hx hxn
        simp only [mem_range] at hx hxn
        exact card_supersets_zero (by omega)
    rw [h1]
    have h2 : ∑ j ∈ range (n + 1),
        ((powersetCard n.succ (range (n.succ + a))).filter fun S => range (j + 1) ⊆ S).card =
        ∑ j ∈ range (n + 1), (n + 1 + a - (j + 1)).choose (n + 1 - (j + 1)) := by
      refine sum_congr rfl fun j hj => ?_
      simp only [mem_range] at hj
      exact card_supersets (by omega) hN
    rw [h2, hockey a n]
    exact (Nat.choose_succ_succ _ _).symm

/-- Equation (32): with `N` of `M` cells occupied, all occupied sets equally likely, and the probes taken in a fixed order, the mean number of probes of an unsuccessful search is `(M + 1) / (M + 1 - N)`. The subtraction in the denominator cannot truncate since `N ≤ M`. -/
theorem mean_uCost {M N : ℕ} (hN : N ≤ M) :
    (∑ S ∈ powersetCard N (range M), (uCost S : ℚ)) / (M.choose N : ℚ) =
      ((M : ℚ) + 1) / ((M + 1 - N : ℕ) : ℚ) := by
  rw [← Nat.cast_sum, sum_uCost hN]
  have h := Nat.choose_mul_succ_eq M N
  have hpos : 0 < M.choose N := Nat.choose_pos hN
  have hd : 0 < M + 1 - N := by omega
  rw [div_eq_div_iff (by exact_mod_cast hpos.ne') (by exact_mod_cast hd.ne')]
  have := congrArg (Nat.cast (R := ℚ)) h.symm
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
  rw [this]
  ring

/-- The mean number of probes of an unsuccessful search with `N` of `M` cells occupied. -/
noncomputable def meanU (M N : ℕ) : ℚ :=
  (∑ S ∈ powersetCard N (range M), (uCost S : ℚ)) / (M.choose N : ℚ)

/-- The mean of an unsuccessful search, in closed form. -/
theorem meanU_eq {M N : ℕ} (hN : N ≤ M) :
    meanU M N = ((M : ℚ) + 1) / ((M + 1 - N : ℕ) : ℚ) := mean_uCost hN

/-- The mean number of probes of a successful search in a table with `N` keys: the average of the unsuccessful costs seen when the keys were inserted, as in equation (36). -/
noncomputable def meanSucc (M N : ℕ) : ℚ := (∑ k ∈ range N, meanU M k) / N

/-- A telescoping sum of reciprocals is a difference of harmonic numbers. -/
theorem sum_inv_eq_harmonic (M : ℕ) : ∀ N : ℕ, N ≤ M →
    ∑ k ∈ range N, (1 : ℚ) / ((M + 1 - k : ℕ) : ℚ) = harmonic (M + 1) - harmonic (M + 1 - N)
  | 0, _ => by simp
  | N + 1, h => by
    rw [sum_range_succ, sum_inv_eq_harmonic M N (by omega)]
    have e : M + 1 - N = (M - N) + 1 := by omega
    have e2 : M + 1 - (N + 1) = M - N := by omega
    rw [e, e2, harmonic_succ (M - N)]
    push_cast
    simp only [one_div]
    ring

/-- Equation (34): the mean number of probes of a successful search under uniform probing is `((M + 1) / N) (H_{M+1} - H_{M-N+1})`. The subtraction `M - N` cannot truncate since `N ≤ M`. -/
theorem meanSucc_eq {M N : ℕ} (hN : N ≤ M) :
    meanSucc M N =
      (((M : ℚ) + 1) / N) * (harmonic (M + 1) - harmonic (M - N + 1)) := by
  have h1 : ∑ k ∈ range N, meanU M k =
      ((M : ℚ) + 1) * ∑ k ∈ range N, (1 : ℚ) / ((M + 1 - k : ℕ) : ℚ) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [meanU_eq (by have := mem_range.1 hk; omega)]
    ring
  have e : M - N + 1 = M + 1 - N := by omega
  rw [meanSucc, h1, sum_inv_eq_harmonic M N hN, e]
  ring

end Uniform

/-! ### Linear probing: hash sequences that leave cell 0 empty -/

section Shift

variable {M : ℕ} [NeZero M] {α : Type*} [DecidableEq α]

/-- Two searches whose stopping probes agree at every index stop at the same index. -/
theorem stop_congr (T : ZMod M → Option α) (p : α → ℕ → ZMod M) (k : α)
    {T' : ZMod M → Option α} {p' : α → ℕ → ZMod M}
    (h : ∀ t, StopAt T p k t ↔ StopAt T' p' k t) : stop T' p' k = stop T p k := by
  rcases hs : stop T p k with _ | t
  · rw [stop_eq_none_iff] at hs
    exact (stop_eq_none_iff T' p' k).2 fun t ht hst => hs t ht ((h t).2 hst)
  · rw [stop_eq_some_iff] at hs
    obtain ⟨h1, h2, h3⟩ := hs
    exact (stop_eq_some_iff T' p' k t).2
      ⟨h1, (h t).1 h2, fun s hs' hh => h3 s hs' ((h s).2 hh)⟩

/-- Rotating the table by `s` rotates the insertion: the circular symmetry of open addressing. -/
theorem put_shift (s : ZMod M) (T : ZMod M → Option α) (p p' : α → ℕ → ZMod M)
    (hp : ∀ k t, p' k t = p k t + s) (k : α) :
    put (fun x => T (x - s)) p' k = fun x => put T p k (x - s) := by
  have hstop : stop (fun x => T (x - s)) p' k = stop T p k :=
    stop_congr T p k (fun t => by simp [StopAt, hp])
  rcases search_spec T p k with ⟨hs, h'⟩ | ⟨t, hst, hcell, h'⟩ | ⟨t, k', hst, hcell, h'⟩
  · have hs' : search (fun x => T (x - s)) p' k = .exhausted := by simp [search, hstop, hs]
    funext x
    simp [put, h', hs']
  · have hs' : search (fun x => T (x - s)) p' k = .vacant (p' k t) := by
      simp [search, hstop, hst, hp, hcell]
    funext x
    simp only [put, h', hs']
    rw [Function.update_apply, Function.update_apply, hp]
    by_cases hx : x = p k t + s
    · simp [hx]
    · have : x - s ≠ p k t := fun h => hx (by rw [← h]; ring)
      simp [hx, this]
  · have hs' : search (fun x => T (x - s)) p' k = .found (p' k t) := by
      simp [search, hstop, hst, hp, hcell]
    funext x
    simp [put, h', hs']

/-- Rotating the table and all hash addresses by `s` rotates the result of any number of insertions. -/
theorem build_shift (s : ZMod M) (p p' : α → ℕ → ZMod M) (hp : ∀ k t, p' k t = p k t + s)
    (l : List α) : ∀ T : ZMod M → Option α,
    build p' (fun x => T (x - s)) l = fun x => build p T l (x - s) := by
  induction l with
  | nil => intro T; rfl
  | cons a l ih =>
    intro T
    rw [build_cons, build_cons, put_shift s T p p' hp a]
    exact ih (put T p a)

/-- The table after inserting the keys `0, ..., N - 1` by linear probing from the hash addresses `a 0, ..., a (N - 1)`, the hash sequence of the section. -/
def lpTable {N : ℕ} (a : Fin N → ZMod M) : ZMod M → Option (Fin N) :=
  build (probeL a) (fun _ => none) (List.finRange N)

/-- Adding `s` to every hash address rotates the final table by `s`. -/
theorem lpTable_shift {N : ℕ} (a : Fin N → ZMod M) (s x : ZMod M) :
    lpTable (fun j => a j + s) x = lpTable a (x - s) := by
  have := build_shift s (probeL a) (probeL (fun j => a j + s))
    (fun k t => by unfold probeL; ring) (List.finRange N) (fun _ => none)
  exact congrFun this x

/-- The number `f(M, N)` of hash sequences `a 0, ..., a (N - 1)` in `ZMod M` such that cell `0` is empty after the keys are inserted by Algorithm L. -/
def lpEmptyCount (M N : ℕ) [NeZero M] : ℕ :=
  (univ.filter fun a : Fin N → ZMod M => lpTable a 0 = none).card

/-- Circular symmetry: cell `r` is empty for as many hash sequences as cell `0`. -/
theorem card_empty_shift {N : ℕ} (r : ZMod M) :
    (univ.filter fun a : Fin N → ZMod M => lpTable a r = none).card = lpEmptyCount M N := by
  symm
  unfold lpEmptyCount
  refine card_nbij' (fun a j => a j + r) (fun b j => b j - r) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at ha ⊢
    rw [lpTable_shift, sub_self]
    exact ha
  · intro b hb
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hb ⊢
    have := lpTable_shift (fun j => b j - r) r r
    simp only [sub_add_cancel, sub_self] at this
    rw [← this]
    exact hb
  · intro a _
    funext j
    simp
  · intro b _
    funext j
    simp

/-- The number of occupied cells after `N ≤ M` insertions is `N`. -/
theorem occ_lpTable {N : ℕ} (h : N ≤ M) (a : Fin N → ZMod M) : occ (lpTable a) = N := by
  have hocc0 : occ (fun _ : ZMod M => (none : Option (Fin N))) = 0 := by simp [occ]
  obtain ⟨-, -, -, h4⟩ := build_spec (probeL a) (covers_probeL a) (List.finRange N)
    (fun _ => none) (good_empty _) (by simp [hocc0, h])
  have := h4 (List.nodup_finRange N) (by
    intro k _ hk
    obtain ⟨i, hi⟩ := hk
    simp at hi)
  simpa [lpTable, hocc0] using this

/-- After `N ≤ M` insertions exactly `M - N` cells are empty. The subtraction cannot truncate since `N ≤ M`. -/
theorem card_empty_cells {N : ℕ} (h : N ≤ M) (a : Fin N → ZMod M) :
    (univ.filter fun r : ZMod M => lpTable a r = none).card = M - N := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (ZMod M)))
    (fun r => lpTable a r = none)
  have h2 := occ_lpTable h a
  unfold occ at h2
  simp only [ne_eq] at h2
  rw [card_univ, ZMod.card] at h1
  omega

/-- Counting pairs (cell, hash sequence) with the cell empty, in two ways. -/
theorem sum_empty_count {N : ℕ} (h : N ≤ M) :
    ∑ r : ZMod M, (univ.filter fun a : Fin N → ZMod M => lpTable a r = none).card =
      M ^ N * (M - N) := by
  calc ∑ r : ZMod M, (univ.filter fun a : Fin N → ZMod M => lpTable a r = none).card
      = ∑ r : ZMod M, ∑ a : Fin N → ZMod M, if lpTable a r = none then 1 else 0 := by
        refine sum_congr rfl fun r _ => ?_
        rw [card_filter]
    _ = ∑ a : Fin N → ZMod M, ∑ r : ZMod M, if lpTable a r = none then 1 else 0 := sum_comm
    _ = ∑ a : Fin N → ZMod M, (M - N) := by
        refine sum_congr rfl fun a _ => ?_
        rw [← card_filter]
        exact card_empty_cells h a
    _ = M ^ N * (M - N) := by
        rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul]

/-- Equation (37), in whole numbers: `M · f(M, N) = (M - N) · M ^ N` for `N ≤ M`. The subtraction cannot truncate. -/
theorem lp_empty_count_mul {N : ℕ} (h : N ≤ M) :
    M * lpEmptyCount M N = (M - N) * M ^ N := by
  have h1 := sum_empty_count h
  simp only [card_empty_shift] at h1
  rw [sum_const, card_univ, ZMod.card, smul_eq_mul] at h1
  rw [h1]
  ring

/-- Equation (37): when `n + 1 ≤ M`, exactly `(M - (n + 1)) M ^ n` hash sequences of length `n + 1` leave cell `0` empty. The subtraction cannot truncate. -/
theorem lp_empty_count {n : ℕ} (h : n + 1 ≤ M) :
    lpEmptyCount M (n + 1) = (M - (n + 1)) * M ^ n := by
  have h1 := lp_empty_count_mul h
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  refine Nat.eq_of_mul_eq_mul_left hM ?_
  rw [h1, pow_succ]
  ring

/-- Equation (37) as a probability: cell `0` is empty with probability `1 - N / M`. -/
theorem lp_empty_prob {N : ℕ} (h : N ≤ M) :
    (lpEmptyCount M N : ℚ) = (1 - (N : ℚ) / M) * (M : ℚ) ^ N := by
  have h1 := lp_empty_count_mul h
  have hM : (M : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have h2 : (M : ℚ) * lpEmptyCount M N = ((M : ℚ) - N) * (M : ℚ) ^ N := by
    have := congrArg (Nat.cast (R := ℚ)) h1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h, Nat.cast_pow] at this
    exact this
  field_simp
  linarith

end Shift

end TAOCP.S6_4
