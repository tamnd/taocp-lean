/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 3.4.2: random sampling and shuffling

This file treats the two algorithms of the section that have an exact finite description.

* Shuffling (Algorithm P). A choice sequence gives, for each place `j`, the place that is
  exchanged with it. The map from choice sequences to permutations is `shufflePerm`. It is proved
  to be a bijection (`shufflePerm_bijective`), so each permutation of `n` objects comes from
  exactly one of the `n!` choice sequences.
* Selection sampling (Algorithm S). The algorithm is a function of the uniform numbers
  (`runS`, `stateS`). A probability is a count: the weight of a decision sequence is the product of
  the probabilities `k / r` of the decisions (`wt`), and the probability of an event is the sum of
  the weights of the decision sequences in it (`expect`, `prob`). It is proved that the sample
  always has exactly `n` records (`count_runS`, `stateS_snd_eq`), that the algorithm never reads
  past record `N` (`stateS_inv`), that each `n`-subset has probability `1 / C(N, n)`
  (`prob_eq_uniform`), and that the mean number of records inspected is `(N + 1) n / (n + 1)`
  (`expect_inspected`), by a sum over the position of the last selected record (`sum_sup`).
* Reservoir sampling (Algorithm R). The state is the table of `n` slots. All choice sequences are
  listed as a multiset (`Rout`). Each `n`-subset of the first `n + r` records is the outcome of
  exactly `r!` of them (`Rout_count`).

The imperative form of Algorithm P (exchanging array entries) is replaced by the permutation of
places that it applies, as `X ∘ shufflePerm n c`. The uniform random numbers are not modelled
as a measure: the decision of step S3 is `u < k / r`, which has probability `k / r` for `u` uniform
on `[0, 1)`, and the weights `wt` are those probabilities. The estimates for the generating
function and the deviation (exercises 6 and 11) are left out.
-/

namespace TAOCP.S3_4_2

open Finset
open scoped Nat

/-! ### Algorithm P: shuffling -/

/-- A choice sequence of Algorithm P with `n` objects, numbering the places from `0`: for the
place `j` the place `c j` with `c j ≤ j` that is exchanged with it. -/
abbrev Choice (n : ℕ) := (j : Fin n) → Fin (j.val + 1)

/-- The permutation of `n + 1` places that fixes the last place and acts as `p` on the others. -/
def liftLast {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  finSuccEquivLast.trans ((Equiv.optionCongr p).trans finSuccEquivLast.symm)

/-- The lift acts as `p` on the first places. -/
theorem liftLast_castSucc {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    liftLast p i.castSucc = (p i).castSucc := by
  simp [liftLast]

/-- The lift fixes the last place. -/
theorem liftLast_last {n : ℕ} (p : Equiv.Perm (Fin n)) :
    liftLast p (Fin.last n) = Fin.last n := by
  simp [liftLast]

/-- The lift is injective. -/
theorem liftLast_injective {n : ℕ} : Function.Injective (liftLast : Equiv.Perm (Fin n) → _) := by
  intro p q h
  ext i
  have := DFunLike.congr_fun h i.castSucc
  rw [liftLast_castSucc, liftLast_castSucc] at this
  exact congrArg Fin.val (Fin.castSucc_injective _ this)

/-- Algorithm P as a pure function: the permutation of places produced by a choice sequence. The
first exchange swaps the last place with place `c (last)`, and then the first `n` places are
shuffled by the remaining choices. The shuffled array is `X ∘ shufflePerm n c`. -/
def shufflePerm : (n : ℕ) → Choice n → Equiv.Perm (Fin n)
  | 0, _ => 1
  | n + 1, c =>
    Equiv.swap (α := Fin (n + 1)) (c (Fin.last n)) (Fin.last n) * liftLast (shufflePerm n fun j => c j.castSucc)

/-- The array `X` after Algorithm P with the choice sequence `c`. -/
def shuffle {α : Type*} {n : ℕ} (X : Fin n → α) (c : Choice n) : Fin n → α :=
  X ∘ shufflePerm n c

/-- Different choice sequences give different permutations. -/
theorem shufflePerm_injective : ∀ n : ℕ, Function.Injective (shufflePerm n)
  | 0 => fun c c' _ => funext fun j => j.elim0
  | n + 1 => by
    intro c c' h
    have h1 : c (Fin.last n) = c' (Fin.last n) := by
      have := DFunLike.congr_fun h (Fin.last n)
      simpa [shufflePerm, liftLast_last] using this
    have h2 : liftLast (shufflePerm n fun j => c j.castSucc) =
        liftLast (shufflePerm n fun j => c' j.castSucc) := by
      simp only [shufflePerm, h1] at h
      exact mul_left_cancel h
    have h3 := shufflePerm_injective n (liftLast_injective h2)
    funext j
    induction j using Fin.lastCases with
    | last => exact h1
    | cast i => exact congrFun h3 i

/-- There are `n!` choice sequences. -/
theorem card_choice (n : ℕ) : Fintype.card (Choice n) = n ! := by
  simp only [Fintype.card_pi, Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i => i + 1) n]
  exact Finset.prod_range_add_one_eq_factorial n

/-- The uniformity theorem of Algorithm P: the map from the `n!` choice sequences to the `n!`
permutations of the places is a bijection. -/
theorem shufflePerm_bijective (n : ℕ) : Function.Bijective (shufflePerm n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨shufflePerm_injective n, ?_⟩
  rw [card_choice, Fintype.card_perm, Fintype.card_fin]

/-- Each permutation arises from exactly one choice sequence. -/
theorem existsUnique_choice {n : ℕ} (π : Equiv.Perm (Fin n)) : ∃! c : Choice n, shufflePerm n c = π :=
  let ⟨c, hc⟩ := (shufflePerm_bijective n).2 π
  ⟨c, hc, fun c' hc' => (shufflePerm_injective n (hc'.trans hc.symm))⟩

/-- Shuffling `n` distinct objects: different choice sequences give different arrangements. -/
theorem shuffle_injective {α : Type*} {n : ℕ} {X : Fin n → α} (hX : Function.Injective X) :
    Function.Injective (shuffle X) := by
  intro c c' h
  apply shufflePerm_injective n
  ext i
  exact congrArg Fin.val (hX (congrFun h i))

/-- Every arrangement of `n` distinct objects is reached by some choice sequence. -/
theorem shuffle_surjective {α : Type*} {n : ℕ} {Y : Fin n → α} (hY : Function.Bijective Y)
    (Z : Fin n → α) (hZ : Function.Bijective Z) :
    ∃ c : Choice n, shuffle Y c = Z := by
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm (Fin n), Y ∘ e = Z := by
    refine ⟨(Equiv.ofBijective Z hZ).trans (Equiv.ofBijective Y hY).symm, ?_⟩
    funext i
    simp only [Function.comp, Equiv.trans_apply]
    exact (Equiv.ofBijective Y hY).apply_symm_apply _ |>.trans rfl
  obtain ⟨c, hc⟩ := (shufflePerm_bijective n).2 e
  exact ⟨c, by simp [shuffle, hc, he]⟩

/-! ### Algorithm S: selection sampling -/

/-- Algorithm S on the uniform numbers `us`, one per remaining record, with `k` records still
wanted. The result lists, record by record, whether the record is selected. At the record with `r`
records left (itself included) the test of step S3 is `r * u < k`. When `k = 0` the algorithm has
stopped, and the remaining records are skipped. -/
def runS : ℕ → List ℚ → List Bool
  | _, [] => []
  | 0, _ :: us => false :: runS 0 us
  | k + 1, u :: us =>
    if ((us.length + 1 : ℕ) : ℚ) * u < (k + 1 : ℕ) then true :: runS k us
    else false :: runS (k + 1) us

/-- The result of `runS` has one entry per record. -/
theorem length_runS : ∀ (k : ℕ) (us : List ℚ), (runS k us).length = us.length
  | _, [] => rfl
  | 0, _ :: us => by simp [runS, length_runS 0 us]
  | k + 1, u :: us => by
    unfold runS
    split_ifs <;> simp [length_runS]

/-- Algorithm S always selects exactly `n` records, whatever the numbers `u` in `[0, 1)`, when
`n ≤ N`, the number of records. -/
theorem count_runS : ∀ (us : List ℚ) (k : ℕ), k ≤ us.length → (∀ u ∈ us, 0 ≤ u ∧ u < 1) →
    (runS k us).count true = k
  | [], k, hk, _ => by
    have : k = 0 := by simpa using hk
    simp [runS, this]
  | u :: us, k, hk, hu => by
    have hu' : ∀ v ∈ us, 0 ≤ v ∧ v < 1 := fun v hv => hu v (List.mem_cons_of_mem _ hv)
    have hu0 := hu u (List.mem_cons_self ..)
    cases k with
    | zero =>
      simp only [runS, List.count_cons]
      simpa using count_runS us 0 (Nat.zero_le _) hu'
    | succ k =>
      simp only [List.length_cons] at hk
      unfold runS
      split_ifs with h
      · have := count_runS us k (by omega) hu'
        simp [this]
      · have hne : k + 1 ≠ us.length + 1 := by
          intro heq
          apply h
          rw [← heq]
          push_cast
          nlinarith [hu0.2]
        have := count_runS us (k + 1) (by omega) hu'
        simpa [List.count_cons] using this

/-- One step of the stopping form of Algorithm S, on the state `(t, m)`: `t` records have been
read and `m` selected. The test uses the number `u t`, so `(N - t) * u t` is computed in `ℚ`. -/
def stepS (N n : ℕ) (u : ℕ → ℚ) (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.2 < n then
    (s.1 + 1, if ((N : ℚ) - s.1) * u s.1 < (n : ℚ) - s.2 then s.2 + 1 else s.2)
  else s

/-- The state `(t, m)` of Algorithm S after `i` steps. -/
def stateS (N n : ℕ) (u : ℕ → ℚ) (i : ℕ) : ℕ × ℕ := (stepS N n u)^[i] (0, 0)

/-- The invariant of exercise 3.4.2-2: never more than `n` selected, never more than `N` records
read, and the records still wanted never outnumber the records not yet read, written without
subtraction as `n + t ≤ N + m`. Also, until `n` records are selected, `t` counts the steps. -/
theorem stateS_inv {N n : ℕ} (hn : n ≤ N) {u : ℕ → ℚ} (hu : ∀ i, 0 ≤ u i ∧ u i < 1) (i : ℕ) :
    (stateS N n u i).2 ≤ n ∧ (stateS N n u i).1 ≤ N ∧
      n + (stateS N n u i).1 ≤ N + (stateS N n u i).2 ∧
      ((stateS N n u i).2 = n ∨ (stateS N n u i).1 = i) := by
  induction i with
  | zero => simp [stateS, hn]
  | succ i ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have e : stateS N n u (i + 1) = stepS N n u (stateS N n u i) := by
      simp only [stateS]; rw [Function.iterate_succ_apply']
    rw [e]
    generalize stateS N n u i = s at *
    obtain ⟨t, m⟩ := s
    simp only at h1 h2 h3 h4
    unfold stepS
    by_cases hm : m < n
    · simp only [hm, ite_true]
      by_cases ht : n + t = N + m
      · have hc : ((N : ℚ) - t) = (n : ℚ) - m := by
          have : (n : ℚ) + t = N + m := by exact_mod_cast ht
          linarith
        have hpos : (0 : ℚ) < (n : ℚ) - m := by
          have : (m : ℚ) < n := by exact_mod_cast hm
          linarith
        have hlt : ((N : ℚ) - t) * u t < (n : ℚ) - m := by
          rw [hc]
          nlinarith [(hu t).2]
        simp only [hlt, ite_true]
        refine ⟨by omega, by omega, by omega, ?_⟩
        omega
      · split_ifs
        · refine ⟨by omega, by omega, by omega, ?_⟩
          omega
        · refine ⟨by omega, by omega, by omega, ?_⟩
          omega
    · simp only [hm, ite_false]
      refine ⟨h1, h2, h3, ?_⟩
      omega

/-- Algorithm S terminates with exactly `n` records selected, after at most `N` steps. -/
theorem stateS_snd_eq {N n : ℕ} (hn : n ≤ N) {u : ℕ → ℚ} (hu : ∀ i, 0 ≤ u i ∧ u i < 1) :
    (stateS N n u N).2 = n := by
  obtain ⟨h1, h2, h3, h4⟩ := stateS_inv hn hu N
  omega

/-! ### The probabilities of Algorithm S, as counts -/

/-- The weight of a decision sequence `ds` of Algorithm S when `k` records are still wanted. A
record with `r` records left, itself included, is taken with probability `k / r` and skipped with
probability `1 - k / r`. The truncated `k - 1` is used only for `true` with `k = 0`, where the
factor `k / r` is zero. -/
def wt : ℕ → List Bool → ℚ
  | k, [] => if k = 0 then 1 else 0
  | k, d :: ds =>
    if d then ((k : ℚ) / ((ds.length : ℚ) + 1)) * wt (k - 1) ds
    else (1 - (k : ℚ) / ((ds.length : ℚ) + 1)) * wt k ds

/-- The weight of a decision sequence is `1 / C(N, n)` if it selects exactly `n` records, and `0`
otherwise. This is the heart of exercise 3.4.2-7. -/
theorem wt_eq : ∀ (ds : List Bool) (k : ℕ),
    wt k ds = if ds.count true = k then 1 / ((ds.length.choose k : ℕ) : ℚ) else 0
  | [], k => by
    by_cases hk : k = 0
    · subst hk; simp [wt]
    · simp [wt, hk, Ne.symm hk]
  | d :: ds, k => by
    have ih := wt_eq ds
    have hc : ds.count true ≤ ds.length := List.count_le_length
    have hL : (0 : ℚ) < (ds.length : ℚ) + 1 := by positivity
    cases d
    · -- the record is skipped
      simp only [wt, Bool.false_eq_true, ite_false, List.count_cons, ih]
      by_cases h : ds.count true = k
      · have hk : k ≤ ds.length := h ▸ hc
        simp only [h, ite_true, ite_false, beq_iff_eq, Bool.false_eq_true, add_zero, List.length_cons]
        have h1 := Nat.choose_mul_succ_eq ds.length k
        have h1' : ((ds.length.choose k : ℕ) : ℚ) * ((ds.length : ℚ) + 1) =
            (((ds.length + 1).choose k : ℕ) : ℚ) * ((ds.length : ℚ) + 1 - k) := by
          have := congrArg (Nat.cast : ℕ → ℚ) h1
          push_cast [Nat.cast_sub (show k ≤ ds.length + 1 by omega)] at this
          linarith
        have p1 : (0 : ℚ) < ((ds.length.choose k : ℕ) : ℚ) := by
          exact_mod_cast Nat.choose_pos hk
        have p2 : (0 : ℚ) < (((ds.length + 1).choose k : ℕ) : ℚ) := by
          exact_mod_cast Nat.choose_pos (by omega)
        have hL1 : (0 : ℚ) < (ds.length : ℚ) + 1 := by positivity
        rw [show (1 - (k : ℚ) / ((ds.length : ℚ) + 1)) = ((ds.length : ℚ) + 1 - k) / ((ds.length : ℚ) + 1) by
          field_simp, div_mul_div_comm, mul_one, div_eq_div_iff (mul_pos hL p1).ne' p2.ne']
        nlinarith [h1']
      · simp [h]
    · -- the record is taken
      cases k with
      | zero => simp [wt, List.count_cons]
      | succ k =>
        simp only [wt, ite_true, List.count_cons, ih, Nat.add_sub_cancel]
        by_cases h : ds.count true = k
        · have hk : k ≤ ds.length := h ▸ hc
          simp only [h, ite_true, beq_self_eq_true, List.length_cons]
          have h1 := Nat.add_one_mul_choose_eq ds.length k
          have h1' : ((ds.length : ℚ) + 1) * ((ds.length.choose k : ℕ) : ℚ) =
              (((ds.length + 1).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) := by
            exact_mod_cast h1
          have p1 : (0 : ℚ) < ((ds.length.choose k : ℕ) : ℚ) := by
            exact_mod_cast Nat.choose_pos hk
          have p2 : (0 : ℚ) < (((ds.length + 1).choose (k + 1) : ℕ) : ℚ) := by
            exact_mod_cast Nat.choose_pos (by omega)
          push_cast
          rw [div_mul_div_comm, mul_one, div_eq_div_iff (mul_pos hL p1).ne' p2.ne']
          nlinarith [h1']
        · have : ¬ ds.count true + 1 = k + 1 := by omega
          simp [h, this]

/-- The decision sequence of `N` records in which exactly the records of `T` (numbered from `0`)
are taken. The sequences of length `N` correspond one to one to the subsets of `range N`. -/
def decisions : ℕ → Finset ℕ → List Bool
  | 0, _ => []
  | N + 1, T => decisions N T ++ [decide (N ∈ T)]

/-- The sequence has one decision per record. -/
theorem length_decisions (N : ℕ) (T : Finset ℕ) : (decisions N T).length = N := by
  induction N with
  | zero => rfl
  | succ N ih => simp [decisions, ih]

/-- The number of records taken is the number of elements of `T` below `N`. -/
theorem count_decisions (N : ℕ) (T : Finset ℕ) :
    (decisions N T).count true = (T.filter (· < N)).card := by
  induction N with
  | zero => simp [decisions]
  | succ N ih =>
    by_cases h : N ∈ T
    · have : T.filter (· < N + 1) = insert N (T.filter (· < N)) := by
        ext x
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨hx, hlt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | h'
          · exact Or.inr ⟨hx, h'⟩
          · exact Or.inl h'
        · rintro (rfl | ⟨hx, hlt⟩)
          · exact ⟨h, Nat.lt_succ_self _⟩
          · exact ⟨hx, Nat.lt_succ_of_lt hlt⟩
      rw [this, card_insert_of_notMem (by simp)]
      simp [decisions, List.count_append, ih, h]
    · have : T.filter (· < N + 1) = T.filter (· < N) := by
        ext x
        simp only [mem_filter]
        constructor
        · rintro ⟨hx, hlt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | h'
          · exact ⟨hx, h'⟩
          · exact absurd (h' ▸ hx) h
        · rintro ⟨hx, hlt⟩
          exact ⟨hx, Nat.lt_succ_of_lt hlt⟩
      rw [this]
      simp [decisions, List.count_append, ih, h]

/-- The decision sequences of length `N` are exactly the `decisions N T`. -/
theorem exists_decisions {N : ℕ} {ds : List Bool} (h : ds.length = N) :
    ∃ T ∈ (range N).powerset, decisions N T = ds := by
  subst h
  induction ds using List.reverseRecOn with
  | nil => exact ⟨∅, by simp, rfl⟩
  | append_singleton ds b ih =>
    obtain ⟨T, hT, hd⟩ := ih
    have hT0 := mem_powerset.mp hT
    simp only [List.length_append, List.length_singleton]
    cases b
    · refine ⟨T, ?_, ?_⟩
      · simp only [mem_powerset] at hT ⊢
        exact hT.trans (range_subset_range.mpr (Nat.le_succ _))
      · have hn : ds.length ∉ T := fun hm => by simpa using hT0 hm
        simp [decisions, hd, hn]
    · refine ⟨insert ds.length T, ?_, ?_⟩
      · simp only [mem_powerset] at hT ⊢
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · simp
        · have := hT hx
          simp only [mem_range] at this ⊢
          omega
      · have : decisions ds.length (insert ds.length T) = ds := by
          have hh : ∀ M : ℕ, ∀ S : Finset ℕ, ∀ y, M ≤ y →
              decisions M (insert y S) = decisions M S := by
            intro M
            induction M with
            | zero => intros; rfl
            | succ M ihM =>
              intro S y hy
              simp only [decisions]
              rw [ihM S y (by omega)]
              have : (M ∈ insert y S) ↔ M ∈ S := by
                simp only [mem_insert]
                constructor
                · rintro (h | h)
                  · omega
                  · exact h
                · exact Or.inr
              simp [this]
          rw [hh _ T _ le_rfl, hd]
        simp [decisions, this]

/-- The expectation of `f`, over the decision sequences of Algorithm S for `N` records and a
sample of `n`, with each sequence counted with its weight. -/
def expect (N n : ℕ) (f : Finset ℕ → ℚ) : ℚ :=
  ∑ T ∈ (range N).powerset, wt n (decisions N T) * f T

/-- The probability, in the same sense, of the event `E` on the set of selected records. -/
def prob (N n : ℕ) (E : Finset ℕ → Prop) [DecidablePred E] : ℚ :=
  expect N n fun T => if E T then 1 else 0

/-- The weights of the sequences in the powerset: `1 / C(N, n)` for the sequences that take `n`
records, and `0` for all others. -/
theorem wt_decisions {N n : ℕ} {T : Finset ℕ} (hT : T ∈ (range N).powerset) :
    wt n (decisions N T) = if T.card = n then 1 / ((N.choose n : ℕ) : ℚ) else 0 := by
  rw [wt_eq, count_decisions, length_decisions]
  have : T.filter (· < N) = T := by
    apply filter_true_of_mem
    intro x hx
    simpa using (mem_powerset.mp hT) hx
  rw [this]

/-- Rewriting an expectation as a sum over the subsets of `n` records. -/
theorem expect_eq (N n : ℕ) (f : Finset ℕ → ℚ) :
    expect N n f = ∑ T ∈ powersetCard n (range N), (1 / ((N.choose n : ℕ) : ℚ)) * f T := by
  unfold expect
  rw [powersetCard_eq_filter, sum_filter]
  refine sum_congr rfl fun T hT => ?_
  rw [wt_decisions hT]
  split_ifs <;> simp

/-- The sum of all the weights is `1`: the weights form a probability. -/
theorem total_weight {N n : ℕ} (hn : n ≤ N) : expect N n (fun _ => 1) = 1 := by
  rw [expect_eq]
  simp only [mul_one, sum_const, card_powersetCard, card_range, nsmul_eq_mul]
  have : (0 : ℚ) < ((N.choose n : ℕ) : ℚ) := by exact_mod_cast Nat.choose_pos hn
  field_simp

/-- Every `n`-subset of the `N` records is the sample with probability `1 / C(N, n)`: the whole
statement of exercise 3.4.2-7. -/
theorem prob_eq_uniform {N n : ℕ} {S : Finset ℕ} (hS : S ⊆ range N) (hc : S.card = n) :
    prob N n (fun T => T = S) = 1 / ((N.choose n : ℕ) : ℚ) := by
  unfold prob
  rw [expect_eq]
  rw [sum_eq_single S]
  · simp
  · intro T _ hne; simp [hne]
  · intro h; exact absurd (mem_powersetCard.mpr ⟨hS, hc⟩) h

/-- The sample always has exactly `n` records: the event "not `n` records" has probability `0`. -/
theorem prob_card_ne {N n : ℕ} : prob N n (fun T => T.card ≠ n) = 0 := by
  unfold prob
  rw [expect_eq]
  apply sum_eq_zero
  intro T hT
  have := (mem_powersetCard.mp hT).2
  simp [this]

/-! ### The cost of Algorithm S -/

/-- The number of records that Algorithm S reads, as a function of the decisions, when `k`
records are wanted: it stops after taking the `k`th record. -/
def inspected : ℕ → List Bool → ℕ
  | _, [] => 0
  | 0, _ :: _ => 0
  | k + 1, d :: ds => 1 + inspected (if d then k else k + 1) ds

theorem inspected_of_count_lt : ∀ (ds : List Bool) (k : ℕ), ds.count true < k →
    inspected k ds = ds.length
  | [], k, _ => rfl
  | d :: ds, k, h => by
    cases k with
    | zero => omega
    | succ k =>
      cases d
      · simp only [List.count_cons] at h
        simp only [inspected, Bool.false_eq_true, ite_false, List.length_cons]
        rw [inspected_of_count_lt ds (k + 1) (by simpa using h)]
        omega
      · simp only [List.count_cons] at h
        simp only [inspected, ite_true, List.length_cons]
        rw [inspected_of_count_lt ds k (by simpa using h)]
        omega

theorem inspected_append_of_le : ∀ (ds es : List Bool) (k : ℕ), k ≤ ds.count true →
    inspected k (ds ++ es) = inspected k ds
  | [], es, k, h => by
    have : k = 0 := by simpa using h
    subst this
    cases es <;> rfl
  | d :: ds, es, k, h => by
    cases k with
    | zero => rfl
    | succ k =>
      cases d
      · simp only [List.count_cons] at h
        simp only [List.cons_append, inspected, Bool.false_eq_true, ite_false]
        rw [inspected_append_of_le ds es (k + 1) (by simpa using h)]
      · simp only [List.count_cons] at h
        simp only [List.cons_append, inspected, ite_true]
        rw [inspected_append_of_le ds es k (by simpa using h)]

theorem inspected_append_true : ∀ (ds : List Bool) (k : ℕ), ds.count true + 1 = k →
    inspected k (ds ++ [true]) = ds.length + 1
  | [], k, h => by
    simp at h
    subst h
    rfl
  | d :: ds, k, h => by
    cases d
    · simp only [List.count_cons] at h
      subst h
      simp only [List.cons_append, inspected, Bool.false_eq_true, ite_false, List.length_cons]
      rw [inspected_append_true ds _ (by simp)]
      omega
    · simp only [List.count_cons] at h
      subst h
      simp only [List.cons_append, inspected, ite_true, beq_self_eq_true, List.length_cons]
      rw [inspected_append_true ds (ds.count true + 1) rfl]
      omega

/-- The records inspected are those up to the last selected one. -/
theorem inspected_decisions : ∀ (N : ℕ) (T : Finset ℕ), T ⊆ range N →
    inspected T.card (decisions N T) = T.sup (fun i => i + 1)
  | 0, T, h => by
    have : T = ∅ := subset_empty.mp (by simpa using h)
    subst this
    simp [decisions, inspected]
  | N + 1, T, h => by
    by_cases hN : N ∈ T
    · have hsub : T.erase N ⊆ range N := by
        intro x hx
        have := h (mem_of_mem_erase hx)
        have hne := ne_of_mem_erase hx
        simp only [mem_range] at this ⊢
        omega
      have hf : T.filter (· < N) = T.erase N := by
        ext x
        simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨hx, hlt⟩; exact ⟨by omega, hx⟩
        · rintro ⟨hne, hx⟩
          have := h hx
          simp only [mem_range] at this
          exact ⟨hx, by omega⟩
      have hcard : (T.erase N).card + 1 = T.card := card_erase_add_one hN
      have hcount : (decisions N T).count true + 1 = T.card := by
        rw [count_decisions, hf]; exact hcard
      simp only [decisions, decide_eq_true hN]
      rw [inspected_append_true _ _ hcount, length_decisions]
      apply le_antisymm
      · exact le_sup (f := fun i => i + 1) hN
      · apply Finset.sup_le
        intro i hi
        have := h hi
        simp only [mem_range] at this
        omega
    · have hsub : T ⊆ range N := by
        intro x hx
        have := h hx
        simp only [mem_range] at this ⊢
        have : x ≠ N := fun e => hN (e ▸ hx)
        omega
      have hcount : T.card ≤ (decisions N T).count true := by
        rw [count_decisions]
        apply card_le_card
        intro x hx
        simp only [mem_filter]
        exact ⟨hx, by simpa using hsub hx⟩
      simp only [decisions, decide_eq_true_eq, hN, decide_false]
      rw [inspected_append_of_le _ _ _ hcount]
      exact inspected_decisions N T hsub

/-- The sum over `n`-subsets of the position of the last selected record, counted from `1`. The
sum is arranged by the position of the last record. -/
theorem sum_sup : ∀ (N n : ℕ),
    ∑ T ∈ powersetCard n (range N), T.sup (fun i => i + 1) = n * (N + 1).choose (n + 1)
  | 0, n => by
    cases n with
    | zero => simp
    | succ n =>
      rw [powersetCard_eq_empty.mpr (by simp)]
      simp [Nat.choose_eq_zero_of_lt (show 1 < n + 1 + 1 by omega)]
  | N + 1, n => by
    cases n with
    | zero => simp
    | succ n =>
      have hN : N ∉ range N := by simp
      have hdisj : Disjoint (powersetCard (n + 1) (range N))
          ((powersetCard n (range N)).image (insert N)) := by
        rw [disjoint_left]
        intro A hA hB
        obtain ⟨B, _, rfl⟩ := mem_image.mp hB
        exact hN ((mem_powersetCard.mp hA).1 (mem_insert_self _ _))
      have hinj : Set.InjOn (insert N) (powersetCard n (range N) : Set (Finset ℕ)) := by
        intro A hA B hB h
        have hA' := (mem_powersetCard.mp (mem_coe.mp hA)).1
        have hB' := (mem_powersetCard.mp (mem_coe.mp hB)).1
        have := congrArg (fun S => S.erase N) h
        simpa [erase_insert (fun hm => hN (hA' hm)), erase_insert (fun hm => hN (hB' hm))]
          using this
      have hsup : ∀ A ∈ powersetCard n (range N), (insert N A).sup (fun i => i + 1) = N + 1 := by
        intro A hA
        rw [sup_insert]
        apply sup_eq_left.mpr
        apply Finset.sup_le
        intro i hi
        have := (mem_powersetCard.mp hA).1 hi
        simp only [mem_range] at this
        omega
      rw [range_add_one, powersetCard_succ_insert hN, sum_union hdisj, sum_image hinj,
        sum_sup N (n + 1), sum_congr rfl hsup, sum_const, card_powersetCard, card_range,
        smul_eq_mul, Nat.choose_succ_succ (N + 1) (n + 1)]
      have := Nat.add_one_mul_choose_eq N n
      nlinarith [this]

/-- The mean number of records inspected by Algorithm S is `(N + 1) n / (n + 1)`, as an exact
identity over all `n`-subsets, each counted with the weight `1 / C(N, n)`. -/
theorem expect_inspected {N n : ℕ} (hn : n ≤ N) :
    expect N n (fun T => (inspected n (decisions N T) : ℚ)) = ((N : ℚ) + 1) * n / (n + 1) := by
  rw [expect_eq]
  have h1 : ∀ T ∈ powersetCard n (range N),
      (1 / ((N.choose n : ℕ) : ℚ)) * (inspected n (decisions N T) : ℚ) =
        (1 / ((N.choose n : ℕ) : ℚ)) * ((T.sup (fun i => i + 1) : ℕ) : ℚ) := by
    intro T hT
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hT
    rw [← inspected_decisions N T hs, hc]
  rw [sum_congr rfl h1, ← mul_sum, ← Nat.cast_sum, sum_sup]
  have h2 := Nat.add_one_mul_choose_eq N n
  have p : (0 : ℚ) < ((N.choose n : ℕ) : ℚ) := by exact_mod_cast Nat.choose_pos hn
  have h2' : ((N : ℚ) + 1) * (N.choose n : ℕ) = (((N + 1).choose (n + 1) : ℕ) : ℚ) * ((n : ℚ) + 1) := by
    exact_mod_cast h2
  have h3 : (n : ℚ) * (((N : ℚ) + 1) * (N.choose n : ℕ)) =
      (n : ℚ) * ((((N + 1).choose (n + 1) : ℕ) : ℚ) * ((n : ℚ) + 1)) := by rw [h2']
  push_cast
  field_simp
  linarith [h3]


/-! ### Algorithm R: reservoir sampling -/

/-- Step R3 and R4 of Algorithm R for record number `t`, with the random number `M` in `1..t`:
the table `a` holds the record in each slot `1..n`, and if `M ≤ n` the record `t` takes slot `M`. -/
def rstep (n : ℕ) (a : ℕ → ℕ) (t M : ℕ) : ℕ → ℕ :=
  if 1 ≤ M ∧ M ≤ n then Function.update a M t else a

/-- The sample held by the table `a`: the records in its slots `1..n`. -/
def sample (n : ℕ) (a : ℕ → ℕ) : Finset ℕ := (Icc 1 n).image a

/-- All the outcomes of Algorithm R on `n + r` records, one for each of the `(n+1)(n+2)...(n+r)`
choice sequences `(M_{n+1}, ..., M_{n+r})` with `1 ≤ M_t ≤ t`, as a multiset of tables. At the
start the slot `i` holds record `i`. -/
def Rout (n : ℕ) : ℕ → Multiset (ℕ → ℕ)
  | 0 => {id}
  | r + 1 => (Rout n r).bind fun a =>
      (Icc 1 (n + r + 1)).val.map (rstep n a (n + r + 1))

/-- The tables of the outcomes hold distinct records among the first `n + r`. -/
def RInv (n r : ℕ) (a : ℕ → ℕ) : Prop :=
  Set.InjOn a (Icc 1 n) ∧ ∀ i ∈ Icc 1 n, a i ∈ Icc 1 (n + r)

theorem rstep_inv {n r : ℕ} {a : ℕ → ℕ} (h : RInv n r a) {M : ℕ} :
    RInv n (r + 1) (rstep n a (n + r + 1) M) := by
  obtain ⟨h1, h2⟩ := h
  unfold rstep
  split_ifs with hM
  · have hlt : ∀ i ∈ Icc 1 n, a i < n + r + 1 := fun i hi => by
      have := mem_Icc.mp (h2 i hi); omega
    refine ⟨?_, ?_⟩
    · intro i hi j hj hij
      simp only [mem_coe] at hi hj
      by_cases hiM : i = M <;> by_cases hjM : j = M
      · omega
      · simp only [Function.update_apply, hiM, hjM, ite_true, ite_false] at hij
        have := hlt j hj; omega
      · simp only [Function.update_apply, hiM, hjM, ite_true, ite_false] at hij
        have := hlt i hi; omega
      · simp only [Function.update_apply, hiM, hjM, ite_false] at hij
        exact h1 hi hj hij
    · intro i hi
      by_cases hiM : i = M
      · subst hiM; simp
      · simp only [Function.update_apply, hiM, ite_false]
        have := mem_Icc.mp (h2 i hi)
        simp only [mem_Icc]; omega
  · refine ⟨h1, fun i hi => ?_⟩
    have := mem_Icc.mp (h2 i hi)
    simp only [mem_Icc]; omega

theorem Rout_inv (n : ℕ) : ∀ (r : ℕ) (a : ℕ → ℕ), a ∈ Rout n r → RInv n r a
  | 0, a, h => by
    simp only [Rout, Multiset.mem_singleton] at h
    subst h
    refine ⟨Set.injOn_id _, fun i hi => ?_⟩
    simpa using hi
  | r + 1, a, h => by
    simp only [Rout, Multiset.mem_bind, Multiset.mem_map] at h
    obtain ⟨b, hb, M, _, rfl⟩ := h
    exact rstep_inv (Rout_inv n r b hb)

theorem card_sample {n r : ℕ} {a : ℕ → ℕ} (h : RInv n r a) : (sample n a).card = n := by
  unfold sample
  rw [card_image_of_injOn h.1]
  simp

theorem sample_subset {n r : ℕ} {a : ℕ → ℕ} (h : RInv n r a) : sample n a ⊆ Icc 1 (n + r) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  exact h.2 i hi

/-- A random number above `n` leaves the sample alone. -/
theorem sample_rstep_big (n : ℕ) (a : ℕ → ℕ) (t M : ℕ) (h : n < M) :
    sample n (rstep n a t M) = sample n a := by
  unfold rstep
  rw [if_neg (by omega)]

/-- A random number `M ≤ n` puts the new record in the sample and removes the record of slot
`M`. -/
theorem sample_rstep_small {n r : ℕ} {a : ℕ → ℕ} (h : RInv n r a) {t M : ℕ}
    (h1 : 1 ≤ M) (h2 : M ≤ n) :
    sample n (rstep n a t M) = insert t ((sample n a).erase (a M)) := by
  unfold rstep
  rw [if_pos ⟨h1, h2⟩]
  ext x
  simp only [sample, mem_image, mem_Icc, mem_insert, mem_erase, Function.update_apply]
  constructor
  · rintro ⟨i, hi, hix⟩
    by_cases hiM : i = M
    · subst hiM; left; simpa using hix.symm
    · right
      simp only [hiM, ite_false] at hix
      refine ⟨?_, i, hi, hix⟩
      intro hx
      apply hiM
      exact h.1 (mem_Icc.mpr hi) (mem_Icc.mpr ⟨h1, h2⟩) (hix.trans hx)
  · rintro (rfl | ⟨hx, i, hi, hix⟩)
    · exact ⟨M, ⟨h1, h2⟩, by simp⟩
    · refine ⟨i, hi, ?_⟩
      have hiM : i ≠ M := by
        rintro rfl; exact hx hix.symm
      simp [hiM, hix]

/-- Counting the random numbers `M` that carry the sample of `a` to `S`, when the new record
`n + r + 1` is not in `S`: all numbers above `n` if `S` is the sample of `a`, and none else. -/
theorem step_count_notin {n r : ℕ} {a : ℕ → ℕ} (h : RInv n r a) {S : Finset ℕ}
    (hm : n + r + 1 ∉ S) :
    ((Icc 1 (n + r + 1)).filter (fun M => sample n (rstep n a (n + r + 1) M) = S)).card =
      if sample n a = S then r + 1 else 0 := by
  by_cases hS : sample n a = S
  · rw [if_pos hS]
    have : (Icc 1 (n + r + 1)).filter (fun M => sample n (rstep n a (n + r + 1) M) = S) =
        Ioc n (n + r + 1) := by
      ext M
      simp only [mem_filter, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        by_contra hle
        have hM : M ≤ n := by omega
        rw [sample_rstep_small h h1 hM] at h3
        exact hm (h3 ▸ mem_insert_self _ _)
      · rintro ⟨h1, h2⟩
        exact ⟨⟨by omega, h2⟩, by rw [sample_rstep_big n a _ M h1]; exact hS⟩
    rw [this, Nat.card_Ioc]
    omega
  · rw [if_neg hS]
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro M hM hc
    rcases le_or_gt M n with hle | hgt
    · rw [sample_rstep_small h (mem_Icc.mp hM).1 hle] at hc
      exact hm (hc ▸ mem_insert_self _ _)
    · rw [sample_rstep_big n a _ M hgt] at hc
      exact hS hc

/-- Counting the random numbers `M` that carry the sample of `a` to `S`, when the new record
`n + r + 1` is in `S`: exactly one if `S` without the new record lies in the sample of `a`, and
none else. -/
theorem step_count_in {n r : ℕ} {a : ℕ → ℕ} (h : RInv n r a) {S : Finset ℕ}
    (hm : n + r + 1 ∈ S) (hS : S.card = n) :
    ((Icc 1 (n + r + 1)).filter (fun M => sample n (rstep n a (n + r + 1) M) = S)).card =
      if S.erase (n + r + 1) ⊆ sample n a then 1 else 0 := by
  have hnot : n + r + 1 ∉ sample n a := fun hx => by
    have := mem_Icc.mp (sample_subset h hx); omega
  have hfil : (Icc 1 (n + r + 1)).filter (fun M => sample n (rstep n a (n + r + 1) M) = S) =
      (Icc 1 n).filter (fun M => (sample n a).erase (a M) = S.erase (n + r + 1)) := by
    ext M
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hle : M ≤ n := by
        by_contra hgt
        rw [sample_rstep_big n a _ M (by omega)] at h3
        exact hnot (h3 ▸ hm)
      refine ⟨⟨h1, hle⟩, ?_⟩
      rw [sample_rstep_small h h1 hle] at h3
      rw [← h3, erase_insert (fun hx => hnot (mem_of_mem_erase hx))]
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, by omega⟩, ?_⟩
      rw [sample_rstep_small h h1 h2, h3, insert_erase hm]
  rw [hfil]
  have hcard := card_sample h
  have hmem : ∀ M, 1 ≤ M → M ≤ n → a M ∈ sample n a := fun M h1 h2 =>
    mem_image_of_mem a (mem_Icc.mpr ⟨h1, h2⟩)
  by_cases hsub : S.erase (n + r + 1) ⊆ sample n a
  · rw [if_pos hsub]
    have hc' : (S.erase (n + r + 1)).card + 1 = n := by
      rw [card_erase_of_mem hm]
      have : 0 < S.card := card_pos.mpr ⟨_, hm⟩
      omega
    obtain ⟨y, hy, hyS⟩ : ∃ y ∈ sample n a, y ∉ S.erase (n + r + 1) := by
      by_contra hcon
      push_neg at hcon
      have := card_le_card (show sample n a ⊆ S.erase (n + r + 1) from hcon)
      omega
    obtain ⟨M0, hM0, hM0y⟩ := mem_image.mp hy
    have hM0' := mem_Icc.mp hM0
    have heq : (sample n a).erase y = S.erase (n + r + 1) := by
      symm
      apply eq_of_subset_of_card_le
      · intro x hx
        exact mem_erase.mpr ⟨fun e => hyS (e ▸ hx), hsub hx⟩
      · rw [card_erase_of_mem hy]; omega
    rw [card_eq_one]
    refine ⟨M0, ?_⟩
    ext M
    simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hA : a M ∈ sample n a := hmem M h1 h2
      have e1 : sample n a = insert (a M) (S.erase (n + r + 1)) := by
        rw [← h3, insert_erase hA]
      have e2 : sample n a = insert y (S.erase (n + r + 1)) := by
        rw [← heq, insert_erase hy]
      have hnotin : a M ∉ S.erase (n + r + 1) := by
        rw [← h3]; exact notMem_erase _ _
      have : a M ∈ insert y (S.erase (n + r + 1)) := e2 ▸ hA
      rcases mem_insert.mp this with e | e
      · exact h.1 (mem_Icc.mpr ⟨h1, h2⟩) hM0 (e.trans hM0y.symm)
      · exact absurd e hnotin
    · rintro rfl
      exact ⟨⟨hM0'.1, hM0'.2⟩, by rw [hM0y]; exact heq⟩
  · rw [if_neg hsub]
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro M _ hc
    exact hsub (hc ▸ erase_subset _ _)

/-- The count over a bind is the sum of the counts. -/
theorem countP_bind' {α β : Type*} (s : Multiset α) (f : α → Multiset β) (P : β → Prop)
    [DecidablePred P] :
    (s.bind f).countP P = (s.map fun a => (f a).countP P).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.cons_bind, Multiset.countP_add, ih]

/-- The count of the elements `a` of a multiset that satisfy `P`, when each such element satisfies
`Q y` for exactly one `y` of `Y`, and `Q y` implies `P`. -/
theorem countP_decomp {α β : Type*} (Y : Finset β) (P : α → Prop) (Q : β → α → Prop)
    [DecidablePred P] [∀ y, DecidablePred (Q y)] (s : Multiset α)
    (h : ∀ a ∈ s, P a → ∃! y, y ∈ Y ∧ Q y a) (h' : ∀ a ∈ s, ∀ y, Q y a → P a) :
    s.countP P = ∑ y ∈ Y, s.countP (Q y) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ih' := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
      (fun b hb => h' b (Multiset.mem_cons_of_mem hb))
    simp only [Multiset.countP_cons, sum_add_distrib]
    rw [ih']
    congr 1
    by_cases hP : P a
    · obtain ⟨y, ⟨hyY, hQ⟩, huniq⟩ := h a (Multiset.mem_cons_self _ _) hP
      rw [if_pos hP, sum_eq_single_of_mem y hyY]
      · simp [hQ]
      · intro z hz hne
        have : ¬ Q z a := fun hq => hne (huniq z ⟨hz, hq⟩)
        simp [this]
    · rw [if_neg hP]
      symm
      apply sum_eq_zero
      intro y _
      have : ¬ Q y a := fun hq => hP (h' a (Multiset.mem_cons_self _ _) y hq)
      simp [this]

/-- A sum of `c` or `0` over a multiset is `c` times a count. -/
theorem sum_map_ite {α : Type*} (s : Multiset α) (P : α → Prop) [DecidablePred P] (c : ℕ) :
    (s.map fun a => if P a then c else 0).sum = c * s.countP P := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.countP_cons, ih]
    split_ifs <;> ring

/-- The uniformity theorem of Algorithm R: each `n`-subset of the first `n + r` records is the
final sample of exactly `r!` of the choice sequences. -/
theorem Rout_count (n : ℕ) : ∀ (r : ℕ) (S : Finset ℕ), S ⊆ Icc 1 (n + r) → S.card = n →
    (Rout n r).countP (fun a => sample n a = S) = r !
  | 0, S, hS, hc => by
    have h1 : S = Icc 1 n := by
      apply eq_of_subset_of_card_le (by simpa using hS)
      simp [hc]
    have : sample n id = S := by simp [sample, h1]
    simp [Rout]
    rw [← Multiset.cons_zero, Multiset.countP_cons_of_pos (p := fun a => sample n a = S) _ this]
    simp
  | r + 1, S, hS, hc => by
    have hinner : ∀ a ∈ Rout n r,
        ((Icc 1 (n + r + 1)).val.map (rstep n a (n + r + 1))).countP
          (fun x => sample n x = S) =
        ((Icc 1 (n + r + 1)).filter
          (fun M => sample n (rstep n a (n + r + 1) M) = S)).card := by
      intro a _
      rw [Multiset.countP_map]
      rfl
    rw [Rout, countP_bind', Multiset.map_congr rfl hinner]
    by_cases hmS : n + r + 1 ∈ S
    · have hn1 : 1 ≤ n := by
        have := card_pos.mpr ⟨_, hmS⟩
        omega
      have hsub' : S.erase (n + r + 1) ⊆ Icc 1 (n + r) := by
        intro x hx
        have h1 := hS (mem_of_mem_erase hx)
        have h2 := ne_of_mem_erase hx
        simp only [mem_Icc] at h1 ⊢
        omega
      have hc' : (S.erase (n + r + 1)).card + 1 = n := by
        rw [card_erase_of_mem hmS]; omega
      have step : ∀ a ∈ Rout n r, ((Icc 1 (n + r + 1)).filter
          (fun M => sample n (rstep n a (n + r + 1) M) = S)).card =
          if S.erase (n + r + 1) ⊆ sample n a then 1 else 0 :=
        fun a ha => step_count_in (Rout_inv n r a ha) hmS hc
      rw [Multiset.map_congr rfl step, sum_map_ite, one_mul]
      have hd := countP_decomp ((Icc 1 (n + r)) \ S.erase (n + r + 1))
        (fun a => S.erase (n + r + 1) ⊆ sample n a)
        (fun y a => sample n a = insert y (S.erase (n + r + 1))) (Rout n r)
        (fun a ha hP => by
          have hI := Rout_inv n r a ha
          have hcard := card_sample hI
          obtain ⟨y, hy, hyS⟩ : ∃ y ∈ sample n a, y ∉ S.erase (n + r + 1) := by
            by_contra hcon
            push_neg at hcon
            have := card_le_card (show sample n a ⊆ S.erase (n + r + 1) from hcon)
            omega
          have hyY : y ∈ (Icc 1 (n + r)) \ S.erase (n + r + 1) :=
            mem_sdiff.mpr ⟨sample_subset hI hy, hyS⟩
          have hq : sample n a = insert y (S.erase (n + r + 1)) := by
            symm
            apply eq_of_subset_of_card_le
            · exact insert_subset hy hP
            · rw [card_insert_of_notMem hyS]; omega
          refine ⟨y, ⟨hyY, hq⟩, fun y' ⟨hy'Y, hq'⟩ => ?_⟩
          have h1 : y' ∈ sample n a := hq' ▸ mem_insert_self _ _
          rw [hq] at h1
          rcases mem_insert.mp h1 with e | e
          · exact e
          · exact absurd e (mem_sdiff.mp hy'Y).2)
        (fun a _ y hq x hx => hq ▸ mem_insert_of_mem hx)
      rw [hd]
      have hterm : ∀ y ∈ (Icc 1 (n + r)) \ S.erase (n + r + 1),
          (Rout n r).countP (fun a => sample n a = insert y (S.erase (n + r + 1))) = r ! := by
        intro y hy
        obtain ⟨hy1, hy2⟩ := mem_sdiff.mp hy
        apply Rout_count n r
        · exact insert_subset hy1 hsub'
        · rw [card_insert_of_notMem hy2]; omega
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
      have hY := card_sdiff_add_card_eq_card hsub'
      simp only [Nat.card_Icc] at hY
      have : ((Icc 1 (n + r)) \ S.erase (n + r + 1)).card = r + 1 := by omega
      rw [this, Nat.factorial_succ]
    · have hsubS : S ⊆ Icc 1 (n + r) := by
        intro x hx
        have h1 := hS hx
        have h2 : x ≠ n + r + 1 := fun e => hmS (e ▸ hx)
        simp only [mem_Icc] at h1 ⊢
        omega
      have step : ∀ a ∈ Rout n r, ((Icc 1 (n + r + 1)).filter
          (fun M => sample n (rstep n a (n + r + 1) M) = S)).card =
          if sample n a = S then r + 1 else 0 :=
        fun a ha => step_count_notin (Rout_inv n r a ha) hmS
      rw [Multiset.map_congr rfl step, sum_map_ite, Rout_count n r S hsubS hc, Nat.factorial_succ]

/-- There are `(n + r)! / n!` choice sequences. -/
theorem card_Rout (n : ℕ) : ∀ r : ℕ, Multiset.card (Rout n r) * n ! = (n + r)!
  | 0 => by simp [Rout]
  | r + 1 => by
    have h : Multiset.card (Rout n (r + 1)) = Multiset.card (Rout n r) * (n + r + 1) := by
      simp [Rout, Multiset.card_bind, Function.comp_def, Multiset.map_const', Multiset.sum_replicate]
    rw [h, mul_right_comm, card_Rout n r, show n + (r + 1) = n + r + 1 by ring,
      Nat.factorial_succ]
    ring

/-- Each `n`-subset of the `n + r` records is the final sample with probability `1 / C(n + r, n)`,
as a fraction of the choice sequences. -/
theorem Rout_uniform (n r : ℕ) {S : Finset ℕ} (hS : S ⊆ Icc 1 (n + r)) (hc : S.card = n) :
    ((Rout n r).countP (fun a => sample n a = S) : ℚ) / (Multiset.card (Rout n r) : ℚ) =
      1 / (((n + r).choose n : ℕ) : ℚ) := by
  rw [Rout_count n r S hS hc]
  have h := Nat.add_choose_mul_factorial_mul_factorial r n
  rw [add_comm r n] at h
  have hcard : Multiset.card (Rout n r) = (n + r).choose n * r ! :=
    Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n)
      (by rw [card_Rout, ← h])
  have p1 : (0 : ℚ) < ((n + r).choose n : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have p2 : (0 : ℚ) < (r ! : ℕ) := by exact_mod_cast Nat.factorial_pos r
  rw [hcard]
  push_cast
  field_simp


/-- A run of Algorithm R on a given list of random numbers, one for each record after the first
`n`. The arguments are the number `t` of records read, the table, the list of records put into the
reservoir (the first `n` and then each record whose number is at most `n`), and the random
numbers. The result is the final table and the reservoir. A run starts with
`runR n n id (List.range' 1 n) ms`. -/
def runR (n : ℕ) : ℕ → (ℕ → ℕ) → List ℕ → List ℕ → (ℕ → ℕ) × List ℕ
  | _, a, res, [] => (a, res)
  | t, a, res, M :: ms =>
    runR n (t + 1) (rstep n a (t + 1) M) (if 1 ≤ M ∧ M ≤ n then res ++ [t + 1] else res) ms

/-! ### Floyd's sampling method (exercise 17) -/

/-- The step of Floyd's method for the value `j`, with the random number `k` in `1..j`: if `k` is
already in the set `S`, add `j`, and otherwise add `k`. -/
def floydStep (S : Finset ℕ) (j k : ℕ) : Finset ℕ :=
  if k ∈ S then insert j S else insert k S

/-- All the outcomes of `r` steps of Floyd's method, for the values `m + 1, ..., m + r`, one for
each choice sequence, as a multiset. For a sample of `n` from `N` take `m = N - n` and `r = n`. -/
def Fout (m : ℕ) : ℕ → Multiset (Finset ℕ)
  | 0 => {∅}
  | r + 1 => (Fout m r).bind fun S =>
      (Icc 1 (m + r + 1)).val.map (floydStep S (m + r + 1))

/-- The sets of the outcomes have `r` elements among `1, ..., m + r`. -/
def FInv (m r : ℕ) (S : Finset ℕ) : Prop := S ⊆ Icc 1 (m + r) ∧ S.card = r

theorem floydStep_inv {m r : ℕ} {S : Finset ℕ} (h : FInv m r S) {k : ℕ}
    (hk : k ∈ Icc 1 (m + r + 1)) : FInv m (r + 1) (floydStep S (m + r + 1) k) := by
  obtain ⟨h1, h2⟩ := h
  have hj : m + r + 1 ∉ S := fun hx => by
    have := mem_Icc.mp (h1 hx); omega
  unfold floydStep
  split_ifs with hkS
  · refine ⟨?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simp
      · have := mem_Icc.mp (h1 hx); simp only [mem_Icc]; omega
    · rw [card_insert_of_notMem hj, h2]
  · refine ⟨?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · rw [← add_assoc]; exact hk
      · have := mem_Icc.mp (h1 hx); simp only [mem_Icc]; omega
    · rw [card_insert_of_notMem hkS, h2]

theorem Fout_inv (m : ℕ) : ∀ (r : ℕ) (S : Finset ℕ), S ∈ Fout m r → FInv m r S
  | 0, S, h => by
    simp only [Fout, Multiset.mem_singleton] at h
    subst h
    exact ⟨by simp, by simp⟩
  | r + 1, S, h => by
    simp only [Fout, Multiset.mem_bind, Multiset.mem_map] at h
    obtain ⟨S', hS', k, hk, rfl⟩ := h
    exact floydStep_inv (Fout_inv m r S' hS') (Finset.mem_val.mp hk)

/-- The count of the random numbers `k` that carry `S` to `T`, when the new value `m + r + 1` is
in `T`: all `r + 1` numbers `k ∈ S` or `k = m + r + 1` if `S` is `T` without the new value. -/
theorem floyd_count_in {m r : ℕ} {S : Finset ℕ} (h : FInv m r S) {T : Finset ℕ}
    (hT : m + r + 1 ∈ T) :
    ((Icc 1 (m + r + 1)).filter (fun k => floydStep S (m + r + 1) k = T)).card =
      if S = T.erase (m + r + 1) then r + 1 else 0 := by
  obtain ⟨h1, h2⟩ := h
  have hj : m + r + 1 ∉ S := fun hx => by
    have := mem_Icc.mp (h1 hx); omega
  by_cases hS : S = T.erase (m + r + 1)
  · rw [if_pos hS]
    have : (Icc 1 (m + r + 1)).filter (fun k => floydStep S (m + r + 1) k = T) =
        insert (m + r + 1) S := by
      ext k
      simp only [mem_filter, mem_Icc, mem_insert]
      constructor
      · rintro ⟨⟨hk1, hk2⟩, hk⟩
        by_cases hkS : k ∈ S
        · exact Or.inr hkS
        · left
          unfold floydStep at hk
          rw [if_neg hkS] at hk
          by_contra hne
          have : m + r + 1 ∈ insert k S := hk ▸ hT
          rcases mem_insert.mp this with e | e
          · exact hne e.symm
          · exact hj e
      · rintro (rfl | hkS)
        · refine ⟨⟨by omega, le_rfl⟩, ?_⟩
          unfold floydStep
          split_ifs <;> rw [hS, insert_erase hT]
        · have := mem_Icc.mp (h1 hkS)
          refine ⟨⟨this.1, by omega⟩, ?_⟩
          unfold floydStep
          rw [if_pos hkS, hS, insert_erase hT]
    rw [this, card_insert_of_notMem hj, h2]
  · rw [if_neg hS]
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro k hk hc
    apply hS
    unfold floydStep at hc
    split_ifs at hc with hkS
    · rw [← hc, erase_insert hj]
    · have : m + r + 1 ∈ insert k S := hc ▸ hT
      rcases mem_insert.mp this with e | e
      · rw [← hc, ← e]
        exact (erase_insert (by rwa [e])).symm
      · exact absurd e hj

/-- The count of the random numbers `k` that carry `S` to `T`, when the new value `m + r + 1` is
not in `T`: one if `S ⊆ T`, and none else. -/
theorem floyd_count_notin {m r : ℕ} {S : Finset ℕ} (h : FInv m r S) {T : Finset ℕ}
    (hT : m + r + 1 ∉ T) (hTs : T ⊆ Icc 1 (m + r + 1)) (hc : T.card = r + 1) :
    ((Icc 1 (m + r + 1)).filter (fun k => floydStep S (m + r + 1) k = T)).card =
      if S ⊆ T then 1 else 0 := by
  obtain ⟨h1, h2⟩ := h
  have hj : m + r + 1 ∉ S := fun hx => by
    have := mem_Icc.mp (h1 hx); omega
  by_cases hsub : S ⊆ T
  · rw [if_pos hsub]
    obtain ⟨k0, hk0, hk0S⟩ : ∃ k ∈ T, k ∉ S := by
      by_contra hcon
      push_neg at hcon
      have := card_le_card (show T ⊆ S from hcon)
      omega
    have heq : insert k0 S = T := by
      apply eq_of_subset_of_card_le
      · exact insert_subset hk0 hsub
      · rw [card_insert_of_notMem hk0S]; omega
    rw [card_eq_one]
    refine ⟨k0, ?_⟩
    ext k
    simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨_, hk⟩
      unfold floydStep at hk
      split_ifs at hk with hkS
      · exact absurd (hk ▸ mem_insert_self _ _ : m + r + 1 ∈ T) hT
      · have : k ∈ insert k0 S := heq ▸ hk ▸ mem_insert_self _ _
        rcases mem_insert.mp this with e | e
        · exact e
        · exact absurd e hkS
    · rintro rfl
      have := mem_Icc.mp (hTs hk0)
      refine ⟨this, ?_⟩
      unfold floydStep
      rw [if_neg hk0S, heq]
  · rw [if_neg hsub]
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro k _ hk
    apply hsub
    unfold floydStep at hk
    split_ifs at hk with hkS
    · exact absurd (hk ▸ mem_insert_self _ _ : m + r + 1 ∈ T) hT
    · rw [← hk]; exact subset_insert _ _

/-- The uniformity theorem for Floyd's method (exercise 3.4.2-17): each set of `r` values among
`1, ..., m + r` is the outcome of exactly `r!` of the choice sequences. -/
theorem Fout_count (m : ℕ) : ∀ (r : ℕ) (T : Finset ℕ), T ⊆ Icc 1 (m + r) → T.card = r →
    (Fout m r).countP (fun S => S = T) = r !
  | 0, T, hT, hc => by
    have : T = ∅ := card_eq_zero.mp hc
    subst this
    simp [Fout]
    rw [← Multiset.cons_zero, Multiset.countP_cons_of_pos (p := fun S => S = ∅) _ rfl]
    simp
  | r + 1, T, hT, hc => by
    have hinner : ∀ S ∈ Fout m r,
        ((Icc 1 (m + r + 1)).val.map (floydStep S (m + r + 1))).countP (fun x => x = T) =
        ((Icc 1 (m + r + 1)).filter (fun k => floydStep S (m + r + 1) k = T)).card := by
      intro S _
      rw [Multiset.countP_map]
      rfl
    rw [Fout, countP_bind', Multiset.map_congr rfl hinner]
    by_cases hjT : m + r + 1 ∈ T
    · have step : ∀ S ∈ Fout m r, ((Icc 1 (m + r + 1)).filter
          (fun k => floydStep S (m + r + 1) k = T)).card =
          if S = T.erase (m + r + 1) then r + 1 else 0 :=
        fun S hS => floyd_count_in (Fout_inv m r S hS) hjT
      rw [Multiset.map_congr rfl step, sum_map_ite]
      have hsub : T.erase (m + r + 1) ⊆ Icc 1 (m + r) := by
        intro x hx
        have h1 := hT (mem_of_mem_erase hx)
        have h2 := ne_of_mem_erase hx
        simp only [mem_Icc] at h1 ⊢
        omega
      rw [Fout_count m r _ hsub (by rw [card_erase_of_mem hjT]; omega), Nat.factorial_succ]
    · have step : ∀ S ∈ Fout m r, ((Icc 1 (m + r + 1)).filter
          (fun k => floydStep S (m + r + 1) k = T)).card = if S ⊆ T then 1 else 0 :=
        fun S hS => floyd_count_notin (Fout_inv m r S hS) hjT (by simpa [add_assoc] using hT) hc
      rw [Multiset.map_congr rfl step, sum_map_ite, one_mul]
      have hsubT : T ⊆ Icc 1 (m + r) := by
        intro x hx
        have h1 := hT hx
        have h2 : x ≠ m + r + 1 := fun e => hjT (e ▸ hx)
        simp only [mem_Icc] at h1 ⊢
        omega
      have hd := countP_decomp T (fun S => S ⊆ T) (fun k S => S = T.erase k) (Fout m r)
        (fun S hS hP => by
          obtain ⟨hS1, hS2⟩ := Fout_inv m r S hS
          obtain ⟨k0, hk0, hk0S⟩ : ∃ k ∈ T, k ∉ S := by
            by_contra hcon
            push_neg at hcon
            have := card_le_card (show T ⊆ S from hcon)
            omega
          have heq : S = T.erase k0 := by
            apply eq_of_subset_of_card_le
            · intro x hx
              exact mem_erase.mpr ⟨fun e => hk0S (e ▸ hx), hP hx⟩
            · rw [card_erase_of_mem hk0]; omega
          refine ⟨k0, ⟨hk0, heq⟩, fun k ⟨hk, hq⟩ => ?_⟩
          by_contra hne
          have : k ∈ S := heq ▸ mem_erase.mpr ⟨hne, hk⟩
          exact notMem_erase k T (hq ▸ this))
        (fun S _ k hq x hx => by subst hq; exact mem_of_mem_erase hx)
      rw [hd]
      have hterm : ∀ k ∈ T, (Fout m r).countP (fun S => S = T.erase k) = r ! := by
        intro k hk
        apply Fout_count m r
        · exact (erase_subset _ _).trans hsubT
        · rw [card_erase_of_mem hk]; omega
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul, hc, Nat.factorial_succ]

/-- There are `(m + r)! / m!` choice sequences. -/
theorem card_Fout (m : ℕ) : ∀ r : ℕ, Multiset.card (Fout m r) * m ! = (m + r)!
  | 0 => by simp [Fout]
  | r + 1 => by
    have h : Multiset.card (Fout m (r + 1)) = Multiset.card (Fout m r) * (m + r + 1) := by
      simp [Fout, Multiset.card_bind, Function.comp_def, Multiset.map_const',
        Multiset.sum_replicate]
    rw [h, mul_right_comm, card_Fout m r, show m + (r + 1) = m + r + 1 by ring,
      Nat.factorial_succ]
    ring

/-- Floyd's method for a sample of `n` from `N` (with `n ≤ N`, so `N - n` does not truncate):
each `n`-subset of `1, ..., N` has probability `1 / C(N, n)` among the choice sequences. -/
theorem Fout_uniform {N n : ℕ} (hn : n ≤ N) {T : Finset ℕ} (hT : T ⊆ Icc 1 N) (hc : T.card = n) :
    ((Fout (N - n) n).countP (fun S => S = T) : ℚ) / (Multiset.card (Fout (N - n) n) : ℚ) =
      1 / ((N.choose n : ℕ) : ℚ) := by
  have hN : N - n + n = N := Nat.sub_add_cancel hn
  rw [Fout_count (N - n) n T (by rw [hN]; exact hT) hc]
  have h := Nat.add_choose_mul_factorial_mul_factorial (N - n) n
  rw [hN] at h
  have hcard : Multiset.card (Fout (N - n) n) = N.choose n * n ! := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (N - n))
    rw [card_Fout, hN, ← h]
    ring
  have p1 : (0 : ℚ) < (N.choose n : ℕ) := by exact_mod_cast Nat.choose_pos hn
  have p2 : (0 : ℚ) < (n ! : ℕ) := by exact_mod_cast Nat.factorial_pos n
  rw [hcard]
  push_cast
  field_simp

end TAOCP.S3_4_2
