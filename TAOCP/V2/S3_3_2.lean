/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation.Stirling

/-!
# Section 3.3.2: Empirical tests

The tests of this section are applied to a sequence of numbers that should be independent and uniform. Each test sorts observations into categories, and the chi-square or the Kolmogorov-Smirnov test then needs the exact probability of each category. This file proves those probabilities as statements about finite uniform models: a random `k`-tuple of values in a finite type `α` with `d` elements is a function `Fin k → α`, each of the `d ^ k` functions equally likely, and a random ordering of `n` distinct values is a permutation of `Fin n`, each of the `n!` permutations equally likely.

* The poker test: the number of `k`-tuples with exactly `r` distinct values is `d (d - 1) ... (d - r + 1) {k r}` (`pokerCount_eq`), which is Eq. (5), with the sum over `r` (`sum_pokerCount`).
* The coupon collector's test, in the general form of exercise 9 where a segment stops at the first moment it holds `w` distinct values: the number of segments of length exactly `s + 1` is `d (d - 1) ... (d - w + 1) {s, w - 1}` (`card_stopsAt`), the case `w = d` is Eq. (6) (`card_stopsAt_full`), and the tail is a sum of poker counts (`card_short`, `card_incomplete`).
* The gap test: with a range `A` of `a` values out of `d`, a gap of length exactly `r` has `(d - a) ^ r a` cases out of `d ^ (r + 1)` and a gap of length at least `t` has `(d - a) ^ t` out of `d ^ t` (`card_gap`, `card_gap_ge`), which gives Eq. (4) (`gap_prob`, `gap_prob_ge`, `gap_prob_sum`).
* The permutation test: among the tuples of distinct values, each of the `t!` relative orders has the same number of cases (`perm_test`).
* The run test: a general counting lemma says that two disjoint sets of positions are both in increasing order in exactly `n! / (p! q!)` permutations (`two_blocks`). From it come the mean values (14) of the indicators `Z_pi` and their products (`card_Z`, `mean_Z`, `mean_Z_Z_adj`, `mean_Z_Z_sep`), and the mean (17) of the number of runs of length at least `p` (`mean_runsGe`). A permutation starts with a run of length exactly `r` in `r n! / (r + 1)!` cases (`card_run_exact`), which is exercise 14.
* The maximum-of-`t` test: the maximum of `t` independent uniform numbers on `[0, 1]` has distribution function `x ^ t` (`volume_max_le`), and in the finite model with values in `Fin (m + 1)` the count is `(y + 1) ^ t` (`card_max_le`).
* The collision test: the mean number of collisions of `n` balls in `m` urns is `n - m + m (1 - 1/m) ^ n` (`collision_mean`), and the number of placements with `c` collisions is a poker count (`card_collisions`).
* The serial test: cutting a sequence of `n t` values into `n` blocks of `t` is a bijection onto the tuples of blocks (`blocks_bijective`, `card_blocks_eq`), so the blocks are independent, and each block has each of the `d ^ t` values in the same number of cases (`card_block_eq`).
* The algorithms of the exercises as list functions, checked on the text's data by `decide +kernel`: the coupon segments of exercise 7 (`couponLengths_ex7`), the runs of exercise 11 (`runsDown_example`), and Algorithm P of exercises 21 and 22 (`algP_ex21`, `algP_ex22`).
* The maximum-of-`t` test applied to the maximum of `s + 1` numbers raised to the power `s + 1` (`volume_max_pow_le`), and the recurrence for maxima of windows (`windowMax_succ`).
* The serial correlation coefficient (23) and the correlation (24): the values `-1` and `-1/2` for two and three numbers (`serialCorr_two`, `serialCorr_three`), the zero denominator (`serialDen_eq_zero_iff`), Lagrange's identity (`lagrange`) and the linear relation when the correlation is `1` or `-1` (`collinear_of_corr`).
* The waiting time for `m + 1` successes with probability `p` each: the negative binomial distribution, its total `1`, mean `(m + 1) / p` and variance `(m + 1) (1 - p) / p ^ 2` (`waitProb_hasSum`, `waitProb_mean`, `waitProb_var`), which is exercise 3.

Left out: the chi-square statistics themselves, the covariances (18) and (19) and the matrices (11) and (22), the birthday spacings test, the serial correlation test beyond the algebra of exercises 17 and 18, and the tests on subsequences.
-/

open Finset Function

namespace TAOCP.S3_3_2

/-! ## Sums over tuples -/

section Tuples

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem sum_cons {M : Type*} [AddCommMonoid M] {k : ℕ} (F : (Fin (k + 1) → α) → M) :
    ∑ y, F y = ∑ v : α, ∑ g : Fin k → α, F (Fin.cons v g) := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  rfl

theorem sum_snoc {M : Type*} [AddCommMonoid M] {k : ℕ} (F : (Fin (k + 1) → α) → M) :
    ∑ y, F y = ∑ v : α, ∑ g : Fin k → α, F (Fin.snoc g v) := by
  rw [← (Fin.snocEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  rfl

end Tuples

/-! ## The poker test -/

section Poker

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The number of distinct values in a tuple. -/
def distinct {k : ℕ} (y : Fin k → α) : ℕ := (univ.image y).card

/-- The number of `k`-tuples of values in `α` that have exactly `r` distinct values. -/
def pokerCount (α : Type*) [Fintype α] [DecidableEq α] (k r : ℕ) : ℕ :=
  (univ.filter fun y : Fin k → α => distinct y = r).card

theorem image_cons {k : ℕ} (v : α) (g : Fin k → α) :
    univ.image (Fin.cons v g : Fin (k + 1) → α) = insert v (univ.image g) := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_insert, Fin.exists_fin_succ, Fin.cons_zero,
    Fin.cons_succ]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h

theorem image_snoc {k : ℕ} (v : α) (g : Fin k → α) :
    univ.image (Fin.snoc g v : Fin (k + 1) → α) = insert v (univ.image g) := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_insert, Fin.exists_fin_succ', Fin.snoc_castSucc,
    Fin.snoc_last]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h.symm
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h

theorem distinct_le {k : ℕ} (y : Fin k → α) : distinct y ≤ k := by
  simpa [distinct] using card_image_le (s := (univ : Finset (Fin k))) (f := y)

theorem distinct_le_card {k : ℕ} (y : Fin k → α) : distinct y ≤ Fintype.card α := by
  simpa [distinct] using card_le_univ (univ.image y)

/-- The new values that raise `r` distinct values to `r + 1`, or keep `r + 1` of them.
The subtraction `Fintype.card α - r` is the number of values outside a set of `r` values. -/
theorem card_insert_eq (S : Finset α) (r : ℕ) :
    (univ.filter fun v => (insert v S).card = r + 1).card =
      (if S.card = r + 1 then r + 1 else 0) + (if S.card = r then Fintype.card α - r else 0) := by
  by_cases h1 : S.card = r + 1
  · have e : (univ.filter fun v => (insert v S).card = r + 1) = S := by
      ext v
      by_cases hv : v ∈ S
      · simp [hv, insert_eq_of_mem, h1]
      · simp [hv, card_insert_of_notMem hv, h1]
    rw [e]; simp [h1]
  · by_cases h2 : S.card = r
    · have e : (univ.filter fun v => (insert v S).card = r + 1) = Sᶜ := by
        ext v
        by_cases hv : v ∈ S
        · simp [hv, insert_eq_of_mem, h2]
        · simp [hv, card_insert_of_notMem hv, h2]
      rw [e, card_compl, h2]; simp
    · have e : (univ.filter fun v => (insert v S).card = r + 1) = ∅ := by
        ext v
        by_cases hv : v ∈ S
        · simp [hv, insert_eq_of_mem, h1]
        · simp only [mem_filter, mem_univ, true_and, card_insert_of_notMem hv,
            Finset.notMem_empty, iff_false]
          omega
      rw [e]; simp [h1, h2]

/-- The recurrence of the poker counts: a new value either repeats one of the `r + 1` values
already present or is one of the `d - r` others. The subtraction is harmless: when `r` exceeds
`d` there are no tuples with `r` distinct values. -/
theorem pokerCount_succ (k r : ℕ) :
    pokerCount α (k + 1) (r + 1) =
      (r + 1) * pokerCount α k (r + 1) + (Fintype.card α - r) * pokerCount α k r := by
  have key : ∀ g : Fin k → α,
      ∑ v, (if distinct (Fin.cons v g : Fin (k + 1) → α) = r + 1 then 1 else 0) =
        (if distinct g = r + 1 then r + 1 else 0) +
          (if distinct g = r then Fintype.card α - r else 0) := by
    intro g
    rw [← card_filter]
    simp only [distinct, image_cons]
    exact card_insert_eq _ r
  unfold pokerCount
  rw [card_filter, sum_cons, sum_comm, sum_congr rfl fun g _ => key g, sum_add_distrib,
    ← sum_filter, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  ring

/-- Eq. (5): exactly `d (d - 1) ... (d - r + 1) {k r}` of the `d ^ k` tuples of length `k` have
`r` distinct values. -/
theorem pokerCount_eq (k r : ℕ) :
    pokerCount α k r = (Fintype.card α).descFactorial r * stirling2 k r := by
  induction k generalizing r with
  | zero =>
    cases r with
    | zero => simp [pokerCount, distinct, stirling2]
    | succ r => simp [pokerCount, distinct, stirling2]
  | succ k ih =>
    cases r with
    | zero =>
      simp only [stirling2, Nat.stirlingSecond_succ_zero, mul_zero]
      unfold pokerCount
      rw [card_eq_zero, filter_eq_empty_iff]
      intro y _
      simp only [distinct, card_eq_zero, image_eq_empty]
      exact univ_nonempty.ne_empty
    | succ r =>
      rw [pokerCount_succ, ih, ih, stirling2_succ_succ, Nat.descFactorial_succ]
      ring

/-- Eq. (5) as a probability. -/
theorem poker_prob (k r : ℕ) :
    (pokerCount α k r : ℚ) / (Fintype.card α : ℚ) ^ k =
      ((Fintype.card α).descFactorial r : ℚ) / (Fintype.card α : ℚ) ^ k * stirling2 k r := by
  rw [pokerCount_eq]
  push_cast
  ring

/-- The poker probabilities add up to `1`: every tuple has between `0` and `k` distinct values. -/
theorem sum_pokerCount (k : ℕ) :
    ∑ r ∈ range (k + 1), pokerCount α k r = Fintype.card α ^ k := by
  have h := card_eq_sum_card_fiberwise (f := fun y : Fin k → α => distinct y)
    (s := univ) (t := range (k + 1))
    (fun y _ => by simpa [Nat.lt_succ_iff] using distinct_le y)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h
  rw [h]
  rfl

/-- The classical poker test with `d = 10` and `k = 5`: out of `100000` hands, `30240` are all
different, `50400` have one pair, `18000` have two values repeated in any way with three
distinct values, `1350` have two distinct values and `10` are five of a kind. -/
theorem poker_ten_five :
    (10 : ℕ).descFactorial 5 * stirling2 5 5 = 30240 ∧
      (10 : ℕ).descFactorial 4 * stirling2 5 4 = 50400 ∧
      (10 : ℕ).descFactorial 3 * stirling2 5 3 = 18000 ∧
      (10 : ℕ).descFactorial 2 * stirling2 5 2 = 1350 ∧
      (10 : ℕ).descFactorial 1 * stirling2 5 1 = 10 := by
  decide +kernel

/-- A brute-force check of Eq. (5) for `d = 3` and `k = 4`: the counts are `3`, `42` and `36`. -/
theorem pokerCount_three_four :
    pokerCount (Fin 3) 4 1 = 3 ∧ pokerCount (Fin 3) 4 2 = 42 ∧ pokerCount (Fin 3) 4 3 = 36 := by
  decide +kernel

end Poker

/-! ## The coupon collector's test -/

section Coupon

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A segment of length `s + 1` stops at its last value when the target is `w` distinct values:
the first `s` values show fewer than `w` distinct values, and all `s + 1` of them show `w`. -/
def StopsAt (w : ℕ) {s : ℕ} (y : Fin (s + 1) → α) : Prop :=
  distinct (Fin.init y) < w ∧ distinct y = w

instance (w s : ℕ) (y : Fin (s + 1) → α) : Decidable (StopsAt w y) := by
  unfold StopsAt; infer_instance

theorem card_insert_stop (S : Finset α) (v : ℕ) :
    (univ.filter fun x => S.card < v + 1 ∧ (insert x S).card = v + 1).card =
      if S.card = v then Fintype.card α - v else 0 := by
  by_cases h : S.card = v
  · have e : (univ.filter fun x => S.card < v + 1 ∧ (insert x S).card = v + 1) = Sᶜ := by
      ext x
      by_cases hx : x ∈ S
      · simp [hx, insert_eq_of_mem, h]
      · simp [hx, card_insert_of_notMem hx, h]
    rw [e, card_compl, h]; simp
  · have e : (univ.filter fun x => S.card < v + 1 ∧ (insert x S).card = v + 1) = ∅ := by
      ext x
      by_cases hx : x ∈ S
      · simp only [mem_filter, mem_univ, true_and, insert_eq_of_mem hx, Finset.notMem_empty,
          iff_false]
        omega
      · simp only [mem_filter, mem_univ, true_and, card_insert_of_notMem hx,
          Finset.notMem_empty, iff_false]
        omega
    rw [e]; simp [h]

/-- Exercise 9 (and Eq. (6) for `w = d`): a segment stops at length exactly `s + 1`, for the
target of `v + 1` distinct values, in `d (d - 1) ... (d - v) {s v}` of the `d ^ (s + 1)` cases. -/
theorem card_stopsAt (s v : ℕ) :
    (univ.filter fun y : Fin (s + 1) → α => StopsAt (v + 1) y).card =
      (Fintype.card α).descFactorial (v + 1) * stirling2 s v := by
  have key : ∀ g : Fin s → α,
      ∑ x, (if StopsAt (v + 1) (Fin.snoc g x : Fin (s + 1) → α) then 1 else 0) =
        if distinct g = v then Fintype.card α - v else 0 := by
    intro g
    rw [← card_filter]
    simp only [StopsAt, distinct, Fin.init_snoc, image_snoc]
    exact card_insert_stop _ v
  rw [card_filter, sum_snoc, sum_comm, sum_congr rfl fun g _ => key g, ← sum_filter, sum_const,
    smul_eq_mul, Nat.descFactorial_succ, mul_assoc, ← pokerCount_eq]
  unfold pokerCount
  ring

/-- Eq. (6): with `d = v + 1` values and the full set as the target, a segment has length
exactly `s + 1` in `d! {s, d - 1}` cases. -/
theorem card_stopsAt_full (s v : ℕ) (hd : Fintype.card α = v + 1) :
    (univ.filter fun y : Fin (s + 1) → α => StopsAt (v + 1) y).card =
      (v + 1).factorial * stirling2 s v := by
  rw [card_stopsAt, hd, Nat.descFactorial_self]

/-- The tail of exercise 9: the first `s` values show fewer than `w` distinct values in
`∑_{j < w} d (d - 1) ... (d - j + 1) {s j}` cases. -/
theorem card_short (s w : ℕ) :
    (univ.filter fun y : Fin s → α => distinct y < w).card =
      ∑ j ∈ range w, (Fintype.card α).descFactorial j * stirling2 s j := by
  have h := card_eq_sum_card_fiberwise (f := fun y : Fin s → α => distinct y)
    (s := univ.filter fun y : Fin s → α => distinct y < w) (t := range w)
    (fun y hy => by simpa using hy)
  rw [h]
  refine sum_congr rfl fun j hj => ?_
  rw [← pokerCount_eq]
  unfold pokerCount
  rw [filter_filter]
  congr 1
  refine filter_congr fun y _ => ?_
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨h ▸ mem_range.1 hj, h⟩

/-- The last probability of Eq. (6): the first `s` values miss one of the `d` values in
`d ^ s - d! {s d}` cases, written without subtraction. -/
theorem card_incomplete (s : ℕ) :
    (univ.filter fun y : Fin s → α => distinct y < Fintype.card α).card +
        (Fintype.card α).factorial * stirling2 s (Fintype.card α) = Fintype.card α ^ s := by
  rw [← Nat.descFactorial_self, ← pokerCount_eq]
  unfold pokerCount
  have e : (univ.filter fun y : Fin s → α => distinct y = Fintype.card α) =
      univ.filter fun y : Fin s → α => ¬ distinct y < Fintype.card α := by
    refine filter_congr fun y _ => ?_
    have := distinct_le_card y
    omega
  rw [e, card_filter_add_card_filter_not, card_univ, Fintype.card_fun, Fintype.card_fin]

/-- The last probability of Eq. (6) in the form of the text: `p_t = 1 - d! {t - 1, d} / d ^ (t - 1)`,
here with `s = t - 1`. -/
theorem incomplete_prob (s : ℕ) [Nonempty α] :
    ((univ.filter fun y : Fin s → α => distinct y < Fintype.card α).card : ℚ) /
        (Fintype.card α : ℚ) ^ s =
      1 - ((Fintype.card α).factorial * stirling2 s (Fintype.card α) : ℚ) /
        (Fintype.card α : ℚ) ^ s := by
  have h := card_incomplete (α := α) s
  have hd : (Fintype.card α : ℚ) ^ s ≠ 0 := pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hd]
  exact_mod_cast h

end Coupon

/-! ## The gap test -/

section Gap

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- A gap of length exactly `r`: the first `r` values miss the range `A` and the next one is in
it. The count is `(d - a) ^ r a`, where `a` is the size of `A`. -/
theorem card_gap (A : Finset Ω) (r : ℕ) :
    (univ.filter fun u : Fin (r + 1) → Ω =>
        (∀ i : Fin r, u i.castSucc ∉ A) ∧ u (Fin.last r) ∈ A).card = Aᶜ.card ^ r * A.card := by
  have e : (univ.filter fun u : Fin (r + 1) → Ω =>
        (∀ i : Fin r, u i.castSucc ∉ A) ∧ u (Fin.last r) ∈ A) =
      Fintype.piFinset fun i : Fin (r + 1) => if i = Fin.last r then A else Aᶜ := by
    ext u
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    rw [Fin.forall_fin_succ']
    simp [Fin.castSucc_ne_last]
  rw [e, Fintype.card_piFinset, Fin.prod_univ_castSucc]
  simp [Fin.castSucc_ne_last]

/-- A gap of length at least `t`: the first `t` values all miss the range. -/
theorem card_gap_ge (A : Finset Ω) (t : ℕ) :
    (univ.filter fun u : Fin t → Ω => ∀ i, u i ∉ A).card = Aᶜ.card ^ t := by
  have e : (univ.filter fun u : Fin t → Ω => ∀ i, u i ∉ A) = Fintype.piFinset fun _ => Aᶜ := by
    ext u
    simp
  rw [e, Fintype.card_piFinset]
  simp

/-- Eq. (4): a gap has length exactly `r` with probability `p (1 - p) ^ r`, where `p = a / d`. -/
theorem gap_prob [Nonempty Ω] (A : Finset Ω) (r : ℕ) :
    ((univ.filter fun u : Fin (r + 1) → Ω =>
        (∀ i : Fin r, u i.castSucc ∉ A) ∧ u (Fin.last r) ∈ A).card : ℚ) /
        (Fintype.card Ω : ℚ) ^ (r + 1) =
      (A.card / Fintype.card Ω : ℚ) * (1 - A.card / Fintype.card Ω) ^ r := by
  have hd : (Fintype.card Ω : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [card_gap, card_compl]
  have hA : A.card ≤ Fintype.card Ω := card_le_univ A
  push_cast [hA]
  rw [one_sub_div hd, div_pow]
  field_simp
  ring

/-- Eq. (4): a gap has length at least `t` with probability `(1 - p) ^ t`. -/
theorem gap_prob_ge [Nonempty Ω] (A : Finset Ω) (t : ℕ) :
    ((univ.filter fun u : Fin t → Ω => ∀ i, u i ∉ A).card : ℚ) / (Fintype.card Ω : ℚ) ^ t =
      (1 - A.card / Fintype.card Ω : ℚ) ^ t := by
  have hd : (Fintype.card Ω : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [card_gap_ge, card_compl]
  have hA : A.card ≤ Fintype.card Ω := card_le_univ A
  push_cast [hA]
  rw [one_sub_div hd, div_pow]

/-- The probabilities (4) add up to `1`. -/
theorem gap_prob_sum {R : Type*} [CommRing R] (p : R) (t : ℕ) :
    ∑ r ∈ range t, p * (1 - p) ^ r + (1 - p) ^ t = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ]
    linear_combination ih

end Gap

/-! ## The permutation test -/

section Order

variable {β : Type*} [LinearOrder β]

/-- Being strictly increasing is decidable for a tuple. -/
instance decStrictMono {k : ℕ} {γ : Type*} [Preorder γ] [DecidableRel (α := γ) (· < ·)]
    (f : Fin k → γ) : Decidable (StrictMono f) := by
  unfold StrictMono; infer_instance

/-- For a tuple of distinct values, the ordering that sorts it is the only one. -/
theorem strictMono_comp_iff {k : ℕ} {f : Fin k → β} (hf : Injective f) (σ : Equiv.Perm (Fin k)) :
    StrictMono (f ∘ σ) ↔ σ = Tuple.sort f := by
  constructor
  · intro h
    have e := Tuple.unique_monotone h.monotone (Tuple.monotone_sort f)
    exact Equiv.ext fun i => hf (congrFun e i)
  · rintro rfl
    exact (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)

variable [Fintype β]

/-- The number of `t`-tuples of distinct values is `d (d - 1) ... (d - t + 1)`. -/
theorem card_injective (t : ℕ) :
    (univ.filter fun u : Fin t → β => Injective u).card = (Fintype.card β).descFactorial t := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
    Fintype.card_embedding_eq, Fintype.card_fin]

/-- The permutation test: for each of the `t!` relative orders `σ`, the tuples of values whose
order is `σ` make up `1 / t!` of the tuples of distinct values. -/
theorem perm_test (t : ℕ) (σ : Equiv.Perm (Fin t)) :
    t.factorial * (univ.filter fun u : Fin t → β => StrictMono (u ∘ σ)).card =
      (univ.filter fun u : Fin t → β => Injective u).card := by
  have shift : ∀ τ : Equiv.Perm (Fin t),
      (univ.filter fun u : Fin t → β => StrictMono (u ∘ τ)).card =
        (univ.filter fun u : Fin t → β => StrictMono u).card := by
    intro τ
    refine card_nbij' (fun u => u ∘ τ) (fun u => u ∘ τ.symm) ?_ ?_ ?_ ?_
    · intro u hu
      simpa using hu
    · intro u hu
      simpa [Function.comp_assoc] using hu
    · intro u _
      ext i
      simp
    · intro u _
      ext i
      simp
  have h := card_eq_sum_card_fiberwise (f := fun u : Fin t → β => Tuple.sort u)
    (s := univ.filter fun u : Fin t → β => Injective u) (t := univ) (fun _ _ => mem_univ _)
  have fib : ∀ τ : Equiv.Perm (Fin t),
      ((univ.filter fun u : Fin t → β => Injective u).filter fun u => Tuple.sort u = τ).card =
        (univ.filter fun u : Fin t → β => StrictMono (u ∘ τ)).card := by
    intro τ
    rw [filter_filter]
    congr 1
    refine filter_congr fun u _ => ?_
    constructor
    · rintro ⟨hu, rfl⟩
      exact (strictMono_comp_iff hu _).2 rfl
    · intro h
      have hu : Injective u := by
        have := h.injective
        intro a b hab
        have := this (a₁ := τ.symm a) (a₂ := τ.symm b) (by simpa using hab)
        simpa using this
      exact ⟨hu, ((strictMono_comp_iff hu _).1 h).symm⟩
  rw [h, sum_congr rfl fun τ _ => (fib τ).trans (shift τ), sum_const, card_univ,
    Fintype.card_perm, Fintype.card_fin, smul_eq_mul, shift σ]

/-- The permutation test as a probability: `1 / t!` for each order, among tuples of distinct
values. -/
theorem perm_test_prob (t : ℕ) (σ : Equiv.Perm (Fin t)) (ht : t ≤ Fintype.card β) :
    ((univ.filter fun u : Fin t → β => StrictMono (u ∘ σ)).card : ℚ) /
        (univ.filter fun u : Fin t → β => Injective u).card = 1 / t.factorial := by
  have h := perm_test (β := β) t σ
  have hpos : (univ.filter fun u : Fin t → β => Injective u).card ≠ 0 := by
    rw [card_injective]
    exact (Nat.descFactorial_pos.2 ht).ne'
  have hc : (univ.filter fun u : Fin t → β => StrictMono (u ∘ σ)).card ≠ 0 := by
    intro h0
    apply hpos
    rw [← h, h0, mul_zero]
  have hc' : ((univ.filter fun u : Fin t → β => StrictMono (u ∘ σ)).card : ℚ) ≠ 0 := by
    exact_mod_cast hc
  have ht' : (t.factorial : ℚ) ≠ 0 := by exact_mod_cast t.factorial_ne_zero
  rw [← h]
  push_cast
  field_simp

end Order

/-! ## The run test -/

section Runs

/-- Rearranging the values inside each of two disjoint sets of positions is done by one
permutation of all the positions. -/
theorem exists_perm_blocks {n p q : ℕ} {e₁ : Fin p → Fin n} {e₂ : Fin q → Fin n}
    (h₁ : Injective e₁) (h₂ : Injective e₂) (hd : ∀ a b, e₁ a ≠ e₂ b)
    (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin q)) :
    ∃ τ : Equiv.Perm (Fin n), (∀ k, τ (e₁ k) = e₁ (σ₁ k)) ∧ ∀ k, τ (e₂ k) = e₂ (σ₂ k) := by
  classical
  let τ₁ := σ₁.extendDomain (Equiv.ofInjective e₁ h₁)
  let τ₂ := σ₂.extendDomain (Equiv.ofInjective e₂ h₂)
  have a₁ : ∀ k, τ₁ (e₁ k) = e₁ (σ₁ k) := fun k => by
    have := σ₁.extendDomain_apply_image (Equiv.ofInjective e₁ h₁) k
    simp only [Equiv.ofInjective_apply] at this
    exact this
  have a₂ : ∀ k, τ₂ (e₂ k) = e₂ (σ₂ k) := fun k => by
    have := σ₂.extendDomain_apply_image (Equiv.ofInjective e₂ h₂) k
    simp only [Equiv.ofInjective_apply] at this
    exact this
  have b₁ : ∀ k, τ₁ (e₂ k) = e₂ k := fun k =>
    σ₁.extendDomain_apply_not_subtype (Equiv.ofInjective e₁ h₁)
      (by simp only [Set.mem_range, not_exists]; exact fun a ha => hd a k ha)
  have b₂ : ∀ k, τ₂ (e₁ k) = e₁ k := fun k =>
    σ₂.extendDomain_apply_not_subtype (Equiv.ofInjective e₂ h₂)
      (by simp only [Set.mem_range, not_exists]; exact fun a ha => hd k a ha.symm)
  refine ⟨τ₁ * τ₂, fun k => ?_, fun k => ?_⟩
  · rw [Equiv.Perm.mul_apply, b₂, a₁]
  · rw [Equiv.Perm.mul_apply, a₂, b₁]

/-- Two disjoint sets of `p` and `q` positions both hold increasing values in `n! / (p! q!)` of
the `n!` orderings of `n` distinct values. -/
theorem two_blocks {n p q : ℕ} {e₁ : Fin p → Fin n} {e₂ : Fin q → Fin n}
    (h₁ : Injective e₁) (h₂ : Injective e₂) (hd : ∀ a b, e₁ a ≠ e₂ b) :
    p.factorial * q.factorial *
        (univ.filter fun π : Equiv.Perm (Fin n) =>
          StrictMono (⇑π ∘ e₁) ∧ StrictMono (⇑π ∘ e₂)).card = n.factorial := by
  have shift : ∀ (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin q)),
      (univ.filter fun π : Equiv.Perm (Fin n) =>
          StrictMono ((⇑π ∘ e₁) ∘ ⇑σ₁) ∧ StrictMono ((⇑π ∘ e₂) ∘ ⇑σ₂)).card =
        (univ.filter fun π : Equiv.Perm (Fin n) =>
          StrictMono (⇑π ∘ e₁) ∧ StrictMono (⇑π ∘ e₂)).card := by
    intro σ₁ σ₂
    obtain ⟨τ, t₁, t₂⟩ := exists_perm_blocks h₁ h₂ hd σ₁ σ₂
    have c₁ : ∀ π : Equiv.Perm (Fin n), ⇑(π * τ) ∘ e₁ = (⇑π ∘ e₁) ∘ ⇑σ₁ := fun π => by
      funext k
      simp [t₁]
    have c₂ : ∀ π : Equiv.Perm (Fin n), ⇑(π * τ) ∘ e₂ = (⇑π ∘ e₂) ∘ ⇑σ₂ := fun π => by
      funext k
      simp [t₂]
    refine card_nbij' (fun π => π * τ) (fun π => π * τ⁻¹) ?_ ?_ ?_ ?_
    · intro π hπ
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hπ ⊢
      rw [c₁, c₂]
      exact hπ
    · intro π hπ
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hπ ⊢
      have d₁ := c₁ (π * τ⁻¹)
      have d₂ := c₂ (π * τ⁻¹)
      rw [inv_mul_cancel_right] at d₁ d₂
      rw [← d₁, ← d₂]
      exact hπ
    · intro π _
      simp
    · intro π _
      simp
  have fib : ∀ σ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q),
      (univ.filter fun π : Equiv.Perm (Fin n) =>
          (Tuple.sort (⇑π ∘ e₁), Tuple.sort (⇑π ∘ e₂)) = σ).card =
        (univ.filter fun π : Equiv.Perm (Fin n) =>
          StrictMono ((⇑π ∘ e₁) ∘ ⇑σ.1) ∧ StrictMono ((⇑π ∘ e₂) ∘ ⇑σ.2)).card := by
    intro σ
    congr 1
    refine filter_congr fun π _ => ?_
    simp only [Prod.ext_iff]
    exact and_congr (eq_comm.trans (strictMono_comp_iff (π.injective.comp h₁) σ.1).symm)
      (eq_comm.trans (strictMono_comp_iff (π.injective.comp h₂) σ.2).symm)
  have h := card_eq_sum_card_fiberwise
    (f := fun π : Equiv.Perm (Fin n) => (Tuple.sort (⇑π ∘ e₁), Tuple.sort (⇑π ∘ e₂)))
    (s := univ) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h
  rw [h, sum_congr rfl fun σ _ => (fib σ).trans (shift σ.1 σ.2), sum_const, card_univ,
    Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
    smul_eq_mul]

/-- The positions `i, i + 1, ..., i + p - 1` as a tuple, when `i + p ≤ n`. -/
def blk (n i p : ℕ) (h : i + p ≤ n) : Fin p → Fin n := fun k => ⟨i + k, by omega⟩

theorem blk_injective (n i p : ℕ) (h : i + p ≤ n) : Injective (blk n i p h) := fun a b hab => by
  have : i + (a : ℕ) = i + (b : ℕ) := congrArg Fin.val hab
  exact Fin.ext (by omega)

variable {β : Type*} [LinearOrder β]

/-- The values at positions `i, ..., i + p - 1` of a sequence increase. -/
def Inc {n : ℕ} (u : Fin n → β) (i p : ℕ) : Prop :=
  ∀ a b : Fin n, i ≤ a.val → a < b → b.val < i + p → u a < u b

instance {n : ℕ} (u : Fin n → β) (i p : ℕ) : Decidable (Inc u i p) := by
  unfold Inc; infer_instance

/-- Position `i` starts an ascending run of length at least `p`: the values at positions
`i, ..., i + p - 1` increase, and unless `i = 0` the value just before position `i` is larger
than the value at `i`. This is the indicator `Z_{p,i+1}` of the text, which numbers positions
from `1`. -/
def Z {n : ℕ} (u : Fin n → β) (p i : ℕ) : Prop :=
  i + p ≤ n ∧ Inc u i p ∧ ∀ a b : Fin n, a.val + 1 = i → b.val = i → u b < u a

instance {n : ℕ} (u : Fin n → β) (p i : ℕ) : Decidable (Z u p i) := by
  unfold Z; infer_instance

/-- The number `R'_p` of ascending runs of length at least `p`. -/
def runsGe {n : ℕ} (u : Fin n → β) (p : ℕ) : ℕ := ((range n).filter fun i => Z u p i).card

theorem inc_iff {n i p : ℕ} (h : i + p ≤ n) (u : Fin n → β) :
    Inc u i p ↔ StrictMono (u ∘ blk n i p h) := by
  constructor
  · intro hu a b hab
    apply hu
    · show i ≤ i + (a : ℕ)
      omega
    · show i + (a : ℕ) < i + (b : ℕ)
      have : (a : ℕ) < b := hab
      omega
    · show i + (b : ℕ) < i + p
      have := b.isLt
      omega
  · intro hu a b ha hab hb
    have hab' : (a : ℕ) < b := hab
    have e₁ : blk n i p h ⟨a - i, by omega⟩ = a := Fin.ext (by show i + (a - i) = a; omega)
    have e₂ : blk n i p h ⟨b - i, by omega⟩ = b := Fin.ext (by show i + (b - i) = b; omega)
    have := @hu ⟨a - i, by omega⟩ ⟨b - i, by omega⟩ (by show (a : ℕ) - i < b - i; omega)
    simp only [comp_apply, e₁, e₂] at this
    exact this

theorem inc_of_inc {n : ℕ} {u : Fin n → β} {i p : ℕ} (h : Inc u i (p + 1)) :
    Inc u (i + 1) p := fun a b ha hab hb => h a b (by omega) hab (by omega)

/-- Two increasing stretches that share one position make one increasing stretch. -/
theorem inc_append {n : ℕ} {u : Fin n → β} {i a b : ℕ} :
    Inc u i (a + 1) ∧ Inc u (i + a) (b + 1) ↔ Inc u i (a + b + 1) := by
  constructor
  · rintro ⟨h₁, h₂⟩ x y hx hxy hy
    have hxy' : (x : ℕ) < y := hxy
    by_cases hy' : (y : ℕ) < i + (a + 1)
    · exact h₁ x y hx hxy hy'
    · by_cases hx' : i + a ≤ (x : ℕ)
      · exact h₂ x y hx' hxy (by omega)
      · have hm : i + a < n := by have := y.isLt; omega
        let m : Fin n := ⟨i + a, hm⟩
        exact (h₁ x m hx (show (x : ℕ) < i + a by omega) (show i + a < i + (a + 1) by omega)).trans
          (h₂ m y (show i + a ≤ i + a from le_rfl) (show i + a < (y : ℕ) by omega) (by omega))
  · intro h
    exact ⟨fun x y hx hxy hy => h x y hx hxy (by omega),
      fun x y hx hxy hy => h x y (by omega) hxy (by omega)⟩

theorem Z_zero_iff {n : ℕ} (u : Fin n → β) (p : ℕ) : Z u p 0 ↔ p ≤ n ∧ Inc u 0 p := by
  unfold Z
  constructor
  · rintro ⟨h, hi, _⟩
    exact ⟨by omega, hi⟩
  · rintro ⟨h, hi⟩
    exact ⟨by omega, hi, fun a _ ha => by omega⟩

/-- For distinct values and `i ≥ 1`, `Z_{p,i}` says that positions `i, ..., i + p - 1` increase
but positions `i - 1, ..., i + p - 1` do not. -/
theorem Z_succ_iff {n p i : ℕ} (hp : 1 ≤ p) {u : Fin n → β} (hu : Injective u) :
    Z u p (i + 1) ↔ i + 1 + p ≤ n ∧ Inc u (i + 1) p ∧ ¬ Inc u i (p + 1) := by
  unfold Z
  constructor
  · rintro ⟨h, hinc, hadj⟩
    refine ⟨h, hinc, fun hI => ?_⟩
    have h1 := hadj ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl rfl
    have h2 := hI ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (le_refl i) (by show i < i + 1; omega)
      (by show i + 1 < i + (p + 1); omega)
    exact lt_asymm h1 h2
  · rintro ⟨h, hinc, hI⟩
    refine ⟨h, hinc, fun a b ha hb => ?_⟩
    by_contra hlt
    apply hI
    have hne : a ≠ b := fun e => by subst e; omega
    have hab : u a < u b := by
      rcases lt_or_gt_of_ne (hu.ne hne) with h' | h'
      · exact h'
      · exact absurd h' hlt
    intro x y hx hxy hy
    have hxy' : (x : ℕ) < y := hxy
    by_cases hx' : i + 1 ≤ x.val
    · exact hinc x y hx' hxy (by omega)
    · have hxa : x = a := Fin.ext (by omega)
      subst hxa
      by_cases hy' : (y : ℕ) = i + 1
      · have hyb : y = b := Fin.ext (by omega)
        subst hyb
        exact hab
      · exact hab.trans (hinc b y (by omega) (show (b : ℕ) < y by omega) (by omega))

/-- One stretch of `p` positions increases in `n! / p!` orderings. -/
theorem card_inc {n i p : ℕ} (h : i + p ≤ n) :
    p.factorial * (univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) i p).card =
      n.factorial := by
  have key := two_blocks (e₂ := (Fin.elim0 : Fin 0 → Fin n)) (blk_injective n i p h)
    (fun a => a.elim0) (fun _ b => b.elim0)
  rw [Nat.factorial_zero, mul_one] at key
  rw [← key]
  congr 2
  refine filter_congr fun π _ => ?_
  rw [inc_iff h]
  constructor
  · intro h'
    exact ⟨h', by intro a; exact a.elim0⟩
  · exact fun h' => h'.1

/-- Two stretches of positions that do not overlap both increase in `n! / (p! q!)`
orderings. -/
theorem card_inc_inc {n i p j q : ℕ} (hij : i + p ≤ j) (h : j + q ≤ n) :
    p.factorial * q.factorial *
        (univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) i p ∧ Inc (⇑π) j q).card =
      n.factorial := by
  have h' : i + p ≤ n := by omega
  rw [← two_blocks (blk_injective n i p h') (blk_injective n j q h) (fun a b hab => by
    have : i + (a : ℕ) = j + (b : ℕ) := congrArg Fin.val hab
    have := a.isLt
    omega)]
  congr 2
  refine filter_congr fun π _ => ?_
  rw [inc_iff h', inc_iff h]

/-- Inclusion and exclusion for two events, each the difference of two nested events. -/
theorem card_ie {γ : Type*} (s : Finset γ) (A₁ B₁ A₂ B₂ : γ → Prop) [DecidablePred A₁]
    [DecidablePred B₁] [DecidablePred A₂] [DecidablePred B₂] (h₁ : ∀ x, B₁ x → A₁ x)
    (h₂ : ∀ x, B₂ x → A₂ x) :
    (s.filter fun x => (A₁ x ∧ ¬ B₁ x) ∧ (A₂ x ∧ ¬ B₂ x)).card +
        (s.filter fun x => B₁ x ∧ A₂ x).card + (s.filter fun x => A₁ x ∧ B₂ x).card =
      (s.filter fun x => A₁ x ∧ A₂ x).card + (s.filter fun x => B₁ x ∧ B₂ x).card := by
  simp only [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have := h₁ x
  have := h₂ x
  by_cases a₁ : A₁ x <;> by_cases b₁ : B₁ x <;> by_cases a₂ : A₂ x <;> by_cases b₂ : B₂ x <;>
    simp_all

/-- Eq. (14), the mean of `Z_{p,i}`: for `1 ≤ p` and `i + p ≤ n` (positions counted from `0`),
`(p + 1)! / n!` times the number of orderings with `Z_{p,i} = 1` is `p + [i = 0]`. -/
theorem card_Z {n p i : ℕ} (hp : 1 ≤ p) (h : i + p ≤ n) :
    (p + 1).factorial * (univ.filter fun π : Equiv.Perm (Fin n) => Z (⇑π) p i).card =
      n.factorial * (p + if i = 0 then 1 else 0) := by
  cases i with
  | zero =>
    have e : (univ.filter fun π : Equiv.Perm (Fin n) => Z (⇑π) p 0) =
        univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) 0 p :=
      filter_congr fun π _ => by
        rw [Z_zero_iff]
        exact ⟨fun h' => h'.2, fun h' => ⟨by omega, h'⟩⟩
    have c := card_inc (i := 0) (p := p) (n := n) h
    rw [e, Nat.factorial_succ, mul_assoc, c]
    simp
    ring
  | succ i =>
    have e : (univ.filter fun π : Equiv.Perm (Fin n) => Z (⇑π) p (i + 1)) =
        (univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) (i + 1) p).filter
          fun π : Equiv.Perm (Fin n) => ¬ Inc (⇑π) i (p + 1) := by
      rw [filter_filter]
      exact filter_congr fun π _ => by
        rw [Z_succ_iff hp π.injective]
        exact ⟨fun h' => ⟨h'.2.1, h'.2.2⟩, fun h' => ⟨h, h'.1, h'.2⟩⟩
    have sub : (univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) (i + 1) p).filter
        (fun π : Equiv.Perm (Fin n) => Inc (⇑π) i (p + 1)) =
          univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) i (p + 1) := by
      rw [filter_filter]
      exact filter_congr fun π _ => ⟨fun h' => h'.2, fun h' => ⟨inc_of_inc h', h'⟩⟩
    have hA := card_inc (show i + 1 + p ≤ n from h)
    have hB := card_inc (show i + (p + 1) ≤ n by omega)
    have split := card_filter_add_card_filter_not
      (s := univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) (i + 1) p)
      (fun π => Inc (⇑π) i (p + 1))
    rw [sub, ← e] at split
    simp only [Nat.add_one_ne_zero, ite_false, add_zero]
    rw [Nat.factorial_succ] at hB ⊢
    set A := (univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) (i + 1) p).card
    set B := (univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) i (p + 1)).card
    set C := (univ.filter fun π : Equiv.Perm (Fin n) => Z (⇑π) p (i + 1)).card
    have hA' : (p.factorial * A : ℤ) = n.factorial := by exact_mod_cast hA
    have hB' : ((p + 1) * p.factorial * B : ℤ) = n.factorial := by exact_mod_cast hB
    have split' : (B + C : ℤ) = A := by exact_mod_cast split
    have : ((p + 1) * p.factorial * C : ℤ) = n.factorial * p := by
      linear_combination (p + 1 : ℤ) * hA' - hB' + (p + 1) * (p.factorial : ℤ) * split'
    exact_mod_cast this

/-- Eq. (14) as a probability: `Z_{p,i}` has mean `(p + [i = 0]) / (p + 1)!`. -/
theorem mean_Z {n p i : ℕ} (hp : 1 ≤ p) (h : i + p ≤ n) :
    ((univ.filter fun π : Equiv.Perm (Fin n) => Z (⇑π) p i).card : ℚ) / n.factorial =
      (p + if i = 0 then 1 else 0) / (p + 1).factorial := by
  have c := card_Z hp h
  have h1 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : ((p + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (p + 1).factorial_ne_zero
  rw [div_eq_div_iff h1 h2]
  have c' : ((p + 1).factorial * (univ.filter fun π : Equiv.Perm (Fin n) => Z (⇑π) p i).card : ℚ)
      = n.factorial * (p + if i = 0 then 1 else 0) := by
    have := congrArg (Nat.cast : ℕ → ℚ) c
    push_cast at this
    exact this
  linear_combination c'

/-- Beyond the end, `Z_{p,i}` is zero. -/
theorem card_Z_of_lt {n p i : ℕ} (h : n < i + p) :
    (univ.filter fun π : Equiv.Perm (Fin n) => Z (⇑π) p i).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun π _ hZ => by have := hZ.1; omega

/-- Eq. (14), the case `i + p < j`: when the two runs are separated, `Z_{p,i} Z_{q,j}` has mean
`(p + [i = 0]) q / ((p + 1)! (q + 1)!)`. -/
theorem mean_Z_Z_sep {n p q i j : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hij : i + p < j)
    (hj : j + q ≤ n) :
    ((univ.filter fun π : Equiv.Perm (Fin n) => Z (⇑π) p i ∧ Z (⇑π) q j).card : ℚ) /
        n.factorial =
      (p + if i = 0 then 1 else 0) * q / ((p + 1).factorial * (q + 1).factorial) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hp' : (p.factorial : ℚ) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
  have hq' : (q.factorial : ℚ) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
  have hp1 : (p + 1 : ℚ) ≠ 0 := by positivity
  have hq1 : (q + 1 : ℚ) ≠ 0 := by positivity
  have eZ₂ : ∀ π : Equiv.Perm (Fin n), Z (⇑π) q (j + 1) ↔
      Inc (⇑π) (j + 1) q ∧ ¬ Inc (⇑π) j (q + 1) := fun π => by
    rw [Z_succ_iff hq π.injective]
    exact ⟨fun h' => h'.2, fun h' => ⟨hj, h'⟩⟩
  -- the counts of the four events of inclusion and exclusion
  have X₁ := card_inc_inc (n := n) (i := i) (p := p) (j := j + 1) (q := q) (by omega) hj
  have X₃ := card_inc_inc (n := n) (i := i) (p := p) (j := j) (q := q + 1) (by omega)
    (by omega)
  cases i with
  | zero =>
    have e : ∀ π : Equiv.Perm (Fin n), (Z (⇑π) p 0 ∧ Z (⇑π) q (j + 1)) ↔
        Inc (⇑π) 0 p ∧ (Inc (⇑π) (j + 1) q ∧ ¬ Inc (⇑π) j (q + 1)) := fun π => by
      rw [Z_zero_iff, eZ₂]
      exact ⟨fun h' => ⟨h'.1.2, h'.2⟩, fun h' => ⟨⟨by omega, h'.1⟩, h'.2⟩⟩
    have split := card_filter_add_card_filter_not
      (s := univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) 0 p ∧ Inc (⇑π) (j + 1) q)
      (fun π => Inc (⇑π) j (q + 1))
    rw [filter_filter, filter_filter] at split
    have e₁ : (univ.filter fun π : Equiv.Perm (Fin n) =>
        (Inc (⇑π) 0 p ∧ Inc (⇑π) (j + 1) q) ∧ Inc (⇑π) j (q + 1)) =
          univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) 0 p ∧ Inc (⇑π) j (q + 1) :=
      filter_congr fun π _ =>
        ⟨fun h' => ⟨h'.1.1, h'.2⟩, fun h' => ⟨⟨h'.1, inc_of_inc h'.2⟩, h'.2⟩⟩
    have e₂ : (univ.filter fun π : Equiv.Perm (Fin n) =>
        (Inc (⇑π) 0 p ∧ Inc (⇑π) (j + 1) q) ∧ ¬ Inc (⇑π) j (q + 1)) =
          univ.filter fun π : Equiv.Perm (Fin n) => Z (⇑π) p 0 ∧ Z (⇑π) q (j + 1) :=
      filter_congr fun π _ => by rw [e]; tauto
    rw [e₁, e₂] at split
    set A := (univ.filter fun π : Equiv.Perm (Fin n) =>
      Inc (⇑π) 0 p ∧ Inc (⇑π) (j + 1) q).card
    set B := (univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) 0 p ∧ Inc (⇑π) j (q + 1)).card
    set C := (univ.filter fun π : Equiv.Perm (Fin n) => Z (⇑π) p 0 ∧ Z (⇑π) q (j + 1)).card
    have hA : (A : ℚ) = n.factorial / (p.factorial * q.factorial) := by
      rw [eq_div_iff (mul_ne_zero hp' hq')]
      exact_mod_cast (by rw [← X₁]; ring : A * (p.factorial * q.factorial) = n.factorial)
    have hB : (B : ℚ) = n.factorial / (p.factorial * (q + 1).factorial) := by
      have hq2 : ((q + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (q + 1).factorial_ne_zero
      rw [eq_div_iff (mul_ne_zero hp' hq2)]
      exact_mod_cast (by rw [← X₃]; ring : B * (p.factorial * (q + 1).factorial) = n.factorial)
    have hC : (C : ℚ) = A - B := by
      have : (B + C : ℚ) = A := by exact_mod_cast split
      linarith
    rw [hC, hA, hB]
    simp only [ite_true, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  | succ i =>
    have X₂ := card_inc_inc (n := n) (i := i) (p := p + 1) (j := j + 1) (q := q) (by omega) hj
    have X₄ := card_inc_inc (n := n) (i := i) (p := p + 1) (j := j) (q := q + 1) (by omega)
      (by omega)
    have ie := card_ie univ (fun π : Equiv.Perm (Fin n) => Inc (⇑π) (i + 1) p)
      (fun π => Inc (⇑π) i (p + 1)) (fun π => Inc (⇑π) (j + 1) q) (fun π => Inc (⇑π) j (q + 1))
      (fun _ h' => inc_of_inc h') (fun _ h' => inc_of_inc h')
    have e : (univ.filter fun π : Equiv.Perm (Fin n) =>
        (Inc (⇑π) (i + 1) p ∧ ¬ Inc (⇑π) i (p + 1)) ∧
          (Inc (⇑π) (j + 1) q ∧ ¬ Inc (⇑π) j (q + 1))) =
        univ.filter fun π : Equiv.Perm (Fin n) => Z (⇑π) p (i + 1) ∧ Z (⇑π) q (j + 1) :=
      filter_congr fun π _ => by
        rw [Z_succ_iff hp π.injective, eZ₂]
        exact ⟨fun h' => ⟨⟨by omega, h'.1⟩, h'.2⟩, fun h' => ⟨h'.1.2, h'.2⟩⟩
    rw [e] at ie
    set A := (univ.filter fun π : Equiv.Perm (Fin n) =>
      Inc (⇑π) (i + 1) p ∧ Inc (⇑π) (j + 1) q).card
    set B := (univ.filter fun π : Equiv.Perm (Fin n) =>
      Inc (⇑π) i (p + 1) ∧ Inc (⇑π) (j + 1) q).card
    set B' := (univ.filter fun π : Equiv.Perm (Fin n) =>
      Inc (⇑π) (i + 1) p ∧ Inc (⇑π) j (q + 1)).card
    set D := (univ.filter fun π : Equiv.Perm (Fin n) =>
      Inc (⇑π) i (p + 1) ∧ Inc (⇑π) j (q + 1)).card
    set C := (univ.filter fun π : Equiv.Perm (Fin n) =>
      Z (⇑π) p (i + 1) ∧ Z (⇑π) q (j + 1)).card
    have hC : (C : ℚ) = A + D - B - B' := by
      have : (C + B + B' : ℚ) = A + D := by exact_mod_cast ie
      linarith
    have val : ∀ (a b X : ℕ), a.factorial * b.factorial * X = n.factorial →
        (X : ℚ) = n.factorial / (a.factorial * b.factorial) := by
      intro a b X hX
      have ha : (a.factorial : ℚ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
      have hb : (b.factorial : ℚ) ≠ 0 := by exact_mod_cast b.factorial_ne_zero
      rw [eq_div_iff (mul_ne_zero ha hb)]
      exact_mod_cast (by rw [← hX]; ring : X * (a.factorial * b.factorial) = n.factorial)
    rw [hC, val _ _ _ X₁, val _ _ _ X₂, val _ _ _ X₃, val _ _ _ X₄]
    simp only [Nat.add_one_ne_zero, ite_false, add_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp
    ring


/-- A count of orderings as a fraction of `n!`. -/
theorem cast_eq_div {n a b X : ℕ} (h : a.factorial * b.factorial * X = n.factorial) :
    (X : ℚ) = n.factorial / (a.factorial * b.factorial) := by
  have ha : (a.factorial : ℚ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  have hb : (b.factorial : ℚ) ≠ 0 := by exact_mod_cast b.factorial_ne_zero
  rw [eq_div_iff (mul_ne_zero ha hb)]
  exact_mod_cast (by rw [← h]; ring : X * (a.factorial * b.factorial) = n.factorial)

theorem cast_eq_div' {n a X : ℕ} (h : a.factorial * X = n.factorial) :
    (X : ℚ) = n.factorial / a.factorial := by
  have ha : (a.factorial : ℚ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  rw [eq_div_iff ha]
  exact_mod_cast (by rw [← h]; ring : X * a.factorial = n.factorial)

theorem Z_iff_of_eq {n p i k : ℕ} (hp : 1 ≤ p) {u : Fin n → β} (hu : Injective u)
    (hik : i = k + 1) : Z u p i ↔ i + p ≤ n ∧ Inc u i p ∧ ¬ Inc u k (p + 1) := by
  subst hik
  exact Z_succ_iff hp hu

/-- Eq. (14), the case `j = i + p`: when the second run starts right after the first,
`Z_{p,i} Z_{q,j}` has mean `(p + [i = 0]) / ((p + 1)! q!) - (p + q + [i = 0]) / (p + q + 1)!`. -/
theorem mean_Z_Z_adj {n p q i : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hj : i + p + q ≤ n) :
    ((univ.filter fun π : Equiv.Perm (Fin n) => Z (⇑π) p i ∧ Z (⇑π) q (i + p)).card : ℚ) /
        n.factorial =
      (p + if i = 0 then 1 else 0) / ((p + 1).factorial * q.factorial) -
        (p + q + if i = 0 then 1 else 0) / (p + q + 1).factorial := by
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have eZ₂ : ∀ π : Equiv.Perm (Fin n), Z (⇑π) q (i + (p + 1)) ↔
      Inc (⇑π) (i + (p + 1)) q ∧ ¬ Inc (⇑π) (i + p) (q + 1) := fun π => by
    rw [Z_iff_of_eq hq π.injective (show i + (p + 1) = i + p + 1 by omega)]
    exact ⟨fun h' => h'.2, fun h' => ⟨by omega, h'⟩⟩
  have X₁ := card_inc_inc (n := n) (i := i) (p := p + 1) (j := i + (p + 1)) (q := q) le_rfl
    (by omega)
  have eB : ∀ π : Equiv.Perm (Fin n), (Inc (⇑π) i (p + 1) ∧ Inc (⇑π) (i + p) (q + 1)) ↔
      Inc (⇑π) i (p + q + 1) := fun π => inc_append
  have X₃ := card_inc (n := n) (i := i) (p := p + q + 1) (by omega)
  have hpq : p + 1 + q = p + q + 1 := by omega
  cases i with
  | zero =>
    have split := card_filter_add_card_filter_not
      (s := univ.filter fun π : Equiv.Perm (Fin n) =>
        Inc (⇑π) 0 (p + 1) ∧ Inc (⇑π) (0 + (p + 1)) q)
      (fun π => Inc (⇑π) (0 + p) (q + 1))
    rw [filter_filter, filter_filter] at split
    have e₁ : (univ.filter fun π : Equiv.Perm (Fin n) =>
        (Inc (⇑π) 0 (p + 1) ∧ Inc (⇑π) (0 + (p + 1)) q) ∧ Inc (⇑π) (0 + p) (q + 1)) =
          univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) 0 (p + q + 1) :=
      filter_congr fun π _ => by
        rw [← eB]
        exact ⟨fun h' => ⟨h'.1.1, h'.2⟩, fun h' => ⟨⟨h'.1, inc_of_inc h'.2⟩, h'.2⟩⟩
    have e₂ : (univ.filter fun π : Equiv.Perm (Fin n) =>
        (Inc (⇑π) 0 (p + 1) ∧ Inc (⇑π) (0 + (p + 1)) q) ∧ ¬ Inc (⇑π) (0 + p) (q + 1)) =
          univ.filter fun π : Equiv.Perm (Fin n) => Z (⇑π) (p + 1) 0 ∧ Z (⇑π) q (0 + (p + 1)) :=
      filter_congr fun π _ => by
        rw [Z_zero_iff, eZ₂]
        exact ⟨fun h' => ⟨⟨by omega, h'.1.1⟩, h'.1.2, h'.2⟩,
          fun h' => ⟨⟨h'.1.2, h'.2.1⟩, h'.2.2⟩⟩
    rw [e₁, e₂] at split
    have hC : ((univ.filter fun π : Equiv.Perm (Fin n) =>
        Z (⇑π) (p + 1) 0 ∧ Z (⇑π) q (0 + (p + 1))).card : ℚ) =
          (n.factorial / ((p + 1).factorial * q.factorial) : ℚ) -
            n.factorial / (p + q + 1).factorial := by
      rw [← cast_eq_div X₁, ← cast_eq_div' X₃]
      have : ((univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) 0 (p + q + 1)).card +
          (univ.filter fun π : Equiv.Perm (Fin n) =>
            Z (⇑π) (p + 1) 0 ∧ Z (⇑π) q (0 + (p + 1))).card : ℚ) =
          (univ.filter fun π : Equiv.Perm (Fin n) =>
            Inc (⇑π) 0 (p + 1) ∧ Inc (⇑π) (0 + (p + 1)) q).card := by
        exact_mod_cast split
      linarith
    rw [hC]
    simp only [ite_true, hpq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  | succ i =>
    have X₂ := card_inc_inc (n := n) (i := i) (p := p + 1 + 1) (j := i + 1 + (p + 1)) (q := q)
      (by omega) (by omega)
    have X₄ := card_inc (n := n) (i := i) (p := p + 1 + q + 1) (by omega)
    have ie := card_ie univ (fun π : Equiv.Perm (Fin n) => Inc (⇑π) (i + 1) (p + 1))
      (fun π => Inc (⇑π) i (p + 1 + 1)) (fun π => Inc (⇑π) (i + 1 + (p + 1)) q)
      (fun π => Inc (⇑π) (i + 1 + p) (q + 1))
      (fun _ h' => inc_of_inc h') (fun _ h' => by
        have : i + 1 + (p + 1) = i + 1 + p + 1 := by omega
        rw [this]
        exact inc_of_inc h')
    have e : (univ.filter fun π : Equiv.Perm (Fin n) =>
        (Inc (⇑π) (i + 1) (p + 1) ∧ ¬ Inc (⇑π) i (p + 1 + 1)) ∧
          (Inc (⇑π) (i + 1 + (p + 1)) q ∧ ¬ Inc (⇑π) (i + 1 + p) (q + 1))) =
        univ.filter fun π : Equiv.Perm (Fin n) =>
          Z (⇑π) (p + 1) (i + 1) ∧ Z (⇑π) q (i + 1 + (p + 1)) :=
      filter_congr fun π _ => by
        rw [Z_succ_iff (by omega) π.injective, eZ₂]
        exact ⟨fun h' => ⟨⟨by omega, h'.1⟩, h'.2⟩, fun h' => ⟨h'.1.2, h'.2⟩⟩
    have e₃ : (univ.filter fun π : Equiv.Perm (Fin n) =>
        Inc (⇑π) (i + 1) (p + 1) ∧ Inc (⇑π) (i + 1 + p) (q + 1)) =
          univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) (i + 1) (p + q + 1) :=
      filter_congr fun π _ => eB π
    have e₄ : (univ.filter fun π : Equiv.Perm (Fin n) =>
        Inc (⇑π) i (p + 1 + 1) ∧ Inc (⇑π) (i + 1 + p) (q + 1)) =
          univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) i (p + 1 + q + 1) :=
      filter_congr fun π _ => by
        rw [show i + 1 + p = i + (p + 1) by omega]
        exact inc_append
    rw [e, e₃, e₄] at ie
    have hC : ((univ.filter fun π : Equiv.Perm (Fin n) =>
        Z (⇑π) (p + 1) (i + 1) ∧ Z (⇑π) q (i + 1 + (p + 1))).card : ℚ) =
          n.factorial / ((p + 1).factorial * q.factorial) +
            n.factorial / (p + 1 + q + 1).factorial -
            n.factorial / ((p + 1 + 1).factorial * q.factorial) -
            n.factorial / (p + q + 1).factorial := by
      rw [← cast_eq_div X₁, ← cast_eq_div X₂, ← cast_eq_div' X₃, ← cast_eq_div' X₄]
      have := congrArg (fun x : ℕ => (x : ℚ)) ie
      push_cast at this
      linarith
    rw [hC]
    simp only [Nat.add_one_ne_zero, ite_false, add_zero, hpq, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-- Exercise 13: the pattern (15) on `p + q + 1` distinct values, a descent, an ascending run of
`p` values, a descent and an ascending run of `q` values, occurs in
`(p + q + 1) C(p + q, p) - C(p + q + 1, p + 1) - C(p + q + 1, 1) + 1` orderings. The identity is
written with the subtracted terms moved to the left. -/
theorem card_pattern {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (univ.filter fun π : Equiv.Perm (Fin (p + q + 1)) => Z (⇑π) p 1 ∧ Z (⇑π) q (1 + p)).card +
        (p + q + 1).choose (p + 1) + (p + q + 1).choose 1 =
      (p + q + 1) * (p + q).choose p + 1 := by
  have h := mean_Z_Z_adj (n := p + q + 1) (i := 1) hp hq (by omega)
  simp only [one_ne_zero, ite_false, add_zero] at h
  have c₁ := Nat.add_choose_mul_factorial_mul_factorial q (p + 1)
  have c₂ := Nat.add_choose_mul_factorial_mul_factorial q p
  rw [show q + (p + 1) = p + q + 1 by omega] at c₁
  rw [show q + p = p + q by omega] at c₂
  have hn : ((p + q + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (p + q + 1).factorial_ne_zero
  have hp' : (p.factorial : ℚ) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
  have hq' : (q.factorial : ℚ) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
  have hpq' : ((p + q).factorial : ℚ) ≠ 0 := by exact_mod_cast (p + q).factorial_ne_zero
  have C₁ : (((p + q + 1).choose (p + 1)) : ℚ) =
      (p + q + 1).factorial / ((p + 1).factorial * q.factorial) := by
    have hp1 : ((p + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (p + 1).factorial_ne_zero
    rw [eq_div_iff (mul_ne_zero hp1 hq')]
    exact_mod_cast (by rw [← c₁]; ring :
      (p + q + 1).choose (p + 1) * ((p + 1).factorial * q.factorial) = (p + q + 1).factorial)
  have C₂ : (((p + q).choose p) : ℚ) = (p + q).factorial / (p.factorial * q.factorial) := by
    rw [eq_div_iff (mul_ne_zero hp' hq')]
    exact_mod_cast (by rw [← c₂]; ring :
      (p + q).choose p * (p.factorial * q.factorial) = (p + q).factorial)
  rw [div_eq_iff hn] at h
  have goal : ((univ.filter fun π : Equiv.Perm (Fin (p + q + 1)) =>
      Z (⇑π) p 1 ∧ Z (⇑π) q (1 + p)).card + (p + q + 1).choose (p + 1) +
        (p + q + 1).choose 1 : ℚ) = (p + q + 1) * (p + q).choose p + 1 := by
    rw [h, C₁, C₂, Nat.choose_one_right]
    push_cast
    rw [Nat.factorial_succ (p + q), Nat.factorial_succ p]
    push_cast
    field_simp
    ring
  exact_mod_cast goal

/-- The total of `R'_p` over all orderings, with `n = m + p`: `(p + 1)!` times it is
`n! ((m + 1) p + 1)`, since `Z_{p,0}` has mean `(p + 1) / (p + 1)!` and the `m` positions after
it each have mean `p / (p + 1)!`. -/
theorem sum_runsGe_add {m p : ℕ} (hp : 1 ≤ p) :
    (p + 1).factorial * ∑ π : Equiv.Perm (Fin (m + p)), runsGe (⇑π) p =
      (m + p).factorial * ((m + 1) * p + 1) := by
  simp only [runsGe, card_filter]
  rw [sum_comm, mul_sum]
  have term : ∀ i ∈ range (m + p),
      (p + 1).factorial * ∑ π : Equiv.Perm (Fin (m + p)), (if Z (⇑π) p i then 1 else 0) =
        if i + p ≤ m + p then (m + p).factorial * (p + if i = 0 then 1 else 0) else 0 := by
    intro i _
    rw [← card_filter]
    by_cases h : i + p ≤ m + p
    · rw [if_pos h]
      exact card_Z hp h
    · rw [if_neg h, card_Z_of_lt (by omega), mul_zero]
  rw [sum_congr rfl term, ← sum_filter]
  have e : (range (m + p)).filter (fun i => i + p ≤ m + p) = range (m + 1) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [e, ← mul_sum, sum_range_succ']
  simp only [Nat.add_one_ne_zero, ite_false, add_zero, sum_const, card_range, smul_eq_mul,
    ite_true]
  ring

/-- Eq. (17): for `1 ≤ p ≤ n`, the mean of the number `R'_p` of ascending runs of length at least
`p` is `(n + 1) p / (p + 1)! - (p - 1) / p!`. -/
theorem mean_runsGe {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    ((∑ π : Equiv.Perm (Fin n), runsGe (⇑π) p : ℕ) : ℚ) / n.factorial =
      ((n : ℚ) + 1) * p / (p + 1).factorial - ((p : ℚ) - 1) / p.factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hpn
  have h := sum_runsGe_add (m := m) hp
  have hp1 : ((p + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (p + 1).factorial_ne_zero
  have hp' : (p.factorial : ℚ) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
  have hn : ((m + p).factorial : ℚ) ≠ 0 := by exact_mod_cast (m + p).factorial_ne_zero
  have hS : ((∑ π : Equiv.Perm (Fin (m + p)), runsGe (⇑π) p : ℕ) : ℚ) =
      (m + p).factorial * ((m + 1) * p + 1) / (p + 1).factorial := by
    rw [eq_div_iff hp1]
    exact_mod_cast (by rw [mul_comm]; exact h :
      (∑ π : Equiv.Perm (Fin (m + p)), runsGe (⇑π) p) * (p + 1).factorial =
        (m + p).factorial * ((m + 1) * p + 1))
  rw [hS, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The example (9) of the text: the sequence `1 2 9 8 5 3 6 7 0 4` has the ascending runs
`1 2 9`, `8`, `5`, `3 6 7` and `0 4`, so `R'_1 = 5`, `R'_2 = 3`, `R'_3 = 2` and `R'_4 = 0`. -/
theorem runsGe_example :
    runsGe ![(1 : ℕ), 2, 9, 8, 5, 3, 6, 7, 0, 4] 1 = 5 ∧
      runsGe ![(1 : ℕ), 2, 9, 8, 5, 3, 6, 7, 0, 4] 2 = 3 ∧
      runsGe ![(1 : ℕ), 2, 9, 8, 5, 3, 6, 7, 0, 4] 3 = 2 ∧
      runsGe ![(1 : ℕ), 2, 9, 8, 5, 3, 6, 7, 0, 4] 4 = 0 := by
  decide +kernel

end Runs

/-! ## The maximum-of-`t` test -/

section MaxOfT

/-- The finite model of the maximum-of-`t` test: with values `0, ..., m`, the largest of `t`
values is at most `y` in `(y + 1) ^ t` of the `(m + 1) ^ t` cases. -/
theorem card_max_le (m t : ℕ) (y : Fin (m + 1)) :
    (univ.filter fun u : Fin t → Fin (m + 1) => univ.sup u ≤ y).card = ((y : ℕ) + 1) ^ t := by
  have e : (univ.filter fun u : Fin t → Fin (m + 1) => univ.sup u ≤ y) =
      Fintype.piFinset fun _ => Iic y := by
    ext u
    simp [Finset.sup_le_iff]
  rw [e, Fintype.card_piFinset]
  simp

/-- The maximum of `t` independent uniform numbers on `[0, 1]` has distribution function
`x ^ t`: the part of the unit cube where every coordinate is at most `x` has volume `x ^ t`. -/
theorem volume_max_le (t : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    MeasureTheory.volume {u : Fin t → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i, u i ≤ x} =
      ENNReal.ofReal x ^ t := by
  have e : {u : Fin t → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i, u i ≤ x} =
      Set.Icc (fun _ => 0) (fun _ => x) := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_Icc, Pi.le_def]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => (h1 i).1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => ⟨h1 i, (h2 i).trans hx1⟩, h2⟩
  rw [e, Real.volume_Icc_pi]
  simp

end MaxOfT

/-! ## The collision test -/

section Collision

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The number of collisions when ball `k` goes into urn `f k`: each ball that lands in an urn
already occupied is one collision. The subtraction cannot truncate, since at most `n` urns are
occupied (`distinct_le`). -/
def collisions {n : ℕ} (f : Fin n → α) : ℕ := n - distinct f

/-- The distribution of the collision test: `c` collisions occur in
`m (m - 1) ... (m - n + c + 1) {n, n - c}` of the `m ^ n` placements. The subtraction `n - c` is
the number of occupied urns, as `c ≤ n`. -/
theorem card_collisions {n c : ℕ} (hc : c ≤ n) :
    (univ.filter fun f : Fin n → α => collisions f = c).card =
      (Fintype.card α).descFactorial (n - c) * stirling2 n (n - c) := by
  rw [← pokerCount_eq]
  unfold pokerCount
  congr 1
  refine filter_congr fun f _ => ?_
  have := distinct_le f
  unfold collisions
  omega

/-- Urn `v` stays empty in `(d - 1) ^ n` placements, written here for `d = m + 1` urns. -/
theorem card_empty_urn {n m : ℕ} (hd : Fintype.card α = m + 1) (v : α) :
    (univ.filter fun f : Fin n → α => v ∉ univ.image f).card = m ^ n := by
  have e : (univ.filter fun f : Fin n → α => v ∉ univ.image f) =
      Fintype.piFinset fun _ => ({v}ᶜ : Finset α) := by
    ext f
    simp [eq_comm]
  rw [e, Fintype.card_piFinset]
  simp [card_compl, hd]

/-- The total number of occupied urns over all placements of `n` balls into `d = m + 1` urns:
`d ^ (n + 1) - d m ^ n`, written without subtraction. -/
theorem sum_distinct {n m : ℕ} (hd : Fintype.card α = m + 1) :
    ∑ f : Fin n → α, distinct f + (m + 1) * m ^ n = (m + 1) ^ (n + 1) := by
  have h1 : ∀ f : Fin n → α, distinct f = ∑ v, if v ∈ univ.image f then 1 else 0 := by
    intro f
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
    rfl
  have h2 : (m + 1) * m ^ n = ∑ v : α, ∑ f : Fin n → α, if v ∈ univ.image f then 0 else 1 := by
    rw [← hd, ← smul_eq_mul, ← card_univ, ← sum_const]
    refine sum_congr rfl fun v _ => ?_
    rw [← card_empty_urn hd v, card_filter]
    refine sum_congr rfl fun f _ => ?_
    split_ifs <;> rfl
  rw [h2, sum_congr rfl fun f _ => h1 f, sum_comm, ← sum_add_distrib]
  have h3 : ∀ v : α, ∑ f : Fin n → α, (if v ∈ univ.image f then 1 else 0) +
      ∑ f : Fin n → α, (if v ∈ univ.image f then 0 else 1) = (m + 1) ^ n := by
    intro v
    rw [← sum_add_distrib]
    have : ∀ f : Fin n → α, ((if v ∈ univ.image f then 1 else 0) +
        if v ∈ univ.image f then 0 else 1) = 1 := fun f => by split_ifs <;> rfl
    rw [sum_congr rfl fun f _ => this f, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      hd, smul_eq_mul, mul_one]
  rw [sum_congr rfl fun v _ => h3 v, sum_const, card_univ, hd, smul_eq_mul, pow_succ]
  ring

/-- The mean number of collisions of `n` balls in `d` urns is `n - d + d (1 - 1/d) ^ n`, the
exact value behind the estimate `n ^ 2 / (2 d)` of the text. -/
theorem collision_mean {n : ℕ} [Nonempty α] :
    ((∑ f : Fin n → α, collisions f : ℕ) : ℚ) / (Fintype.card α : ℚ) ^ n =
      n - Fintype.card α + Fintype.card α * (1 - 1 / (Fintype.card α : ℚ)) ^ n := by
  obtain ⟨m, hd⟩ : ∃ m, Fintype.card α = m + 1 := ⟨Fintype.card α - 1, by
    have := Fintype.card_pos (α := α); omega⟩
  have h := sum_distinct (n := n) hd
  have hc : ((∑ f : Fin n → α, collisions f : ℕ) : ℚ) =
      n * (m + 1 : ℚ) ^ n - ((∑ f : Fin n → α, distinct f : ℕ) : ℚ) := by
    push_cast
    rw [eq_sub_iff_add_eq, ← sum_add_distrib]
    have : ∀ f : Fin n → α, ((collisions f : ℕ) : ℚ) + (distinct f : ℚ) = n := fun f => by
      have := distinct_le f
      unfold collisions
      push_cast [this]
      ring
    rw [sum_congr rfl fun f _ => this f, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      hd, nsmul_eq_mul]
    push_cast
    ring
  have hs : ((∑ f : Fin n → α, distinct f : ℕ) : ℚ) = (m + 1 : ℚ) ^ (n + 1) - (m + 1) * m ^ n := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h
  rw [hc, hs, hd]
  have hm : (m + 1 : ℚ) ≠ 0 := by positivity
  push_cast
  rw [show (1 : ℚ) - 1 / (m + 1) = m / (m + 1) by field_simp; ring, div_pow]
  field_simp
  ring

/-- A brute-force check of the mean: `3` balls in `4` urns make `44` collisions in all over the
`64` placements, and `n - d + d (1 - 1/d) ^ n = 3 - 4 + 27/16 = 44/64`. -/
theorem collisions_four_three :
    ∑ f : Fin 3 → Fin 4, collisions f = 44 := by
  decide +kernel

end Collision

/-! ## The serial test -/

section Serial

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Cutting a sequence of `n t` values into `n` consecutive blocks of length `t`. -/
def blocks {n t : ℕ} (y : Fin (n * t) → α) : Fin n → Fin t → α :=
  fun j k => y (finProdFinEquiv (j, k))

/-- Cutting into blocks is a bijection: every sequence of `n` blocks comes from exactly one
sequence of values, so the blocks of a uniform random sequence are independent and uniform. -/
theorem blocks_bijective (n t : ℕ) : Bijective (blocks : (Fin (n * t) → α) → Fin n → Fin t → α) := by
  constructor
  · intro y y' h
    funext x
    obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective x
    exact congrFun (congrFun h j) k
  · intro c
    refine ⟨fun x => c (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2, ?_⟩
    funext j k
    simp [blocks]

/-- The serial test: each of the `d ^ (n t)` choices of the `n` blocks comes from exactly one
sequence, so every block value has probability `1 / d ^ t` independently of the others. -/
theorem card_blocks_eq {n t : ℕ} (c : Fin n → Fin t → α) :
    (univ.filter fun y : Fin (n * t) → α => blocks y = c).card = 1 := by
  obtain ⟨y₀, hy₀⟩ := (blocks_bijective (α := α) n t).2 c
  rw [card_eq_one]
  refine ⟨y₀, ?_⟩
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    exact (blocks_bijective n t).1 (h.trans hy₀.symm)
  · rintro rfl
    exact hy₀

/-- Each block on its own: block `j` equals a given `t`-tuple `x` in `d ^ (n t) / d ^ t` of the
cases, written here as a product. So each block takes each of its `d ^ t` values with
probability `1 / d ^ t`, which is the serial test for `t`-tuples. -/
theorem card_block_eq {n t : ℕ} (j : Fin n) (x : Fin t → α) :
    (univ.filter fun y : Fin (n * t) → α => blocks y j = x).card * Fintype.card α ^ t =
      Fintype.card α ^ (n * t) := by
  have e1 : (univ.filter fun y : Fin (n * t) → α => blocks y j = x).card =
      (univ.filter fun c : Fin n → Fin t → α => c j = x).card := by
    refine card_bij (fun y _ => blocks y) (fun y hy => by simpa using hy)
      (fun y₁ _ y₂ _ h => (blocks_bijective n t).1 h) (fun c hc => ?_)
    obtain ⟨y, hy⟩ := (blocks_bijective (α := α) n t).2 c
    exact ⟨y, by simpa [hy] using hc, hy⟩
  have e2 : (univ.filter fun c : Fin n → Fin t → α => c j = x) =
      Fintype.piFinset fun i => if i = j then {x} else univ := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro rfl i
      split_ifs with h
      · subst h; simp
      · simp
    · intro h
      simpa using h j
  rw [e1, e2, Fintype.card_piFinset,
    prod_eq_mul_prod_sdiff_singleton j _ (fun h => absurd (mem_univ j) h)]
  have e3 : ∏ i ∈ univ \ {j}, (if i = j then ({x} : Finset (Fin t → α)) else univ).card =
      ∏ i ∈ univ \ {j}, Fintype.card α ^ t := by
    refine prod_congr rfl fun i hi => ?_
    have : i ≠ j := by simpa using hi
    simp [this]
  have e4 : ∏ _i : Fin n, Fintype.card α ^ t =
      Fintype.card α ^ t * ∏ _i ∈ univ \ {j}, Fintype.card α ^ t :=
    prod_eq_mul_prod_sdiff_singleton j _ (fun h => absurd (mem_univ j) h)
  rw [prod_const, card_univ, Fintype.card_fin] at e4
  rw [e3, mul_comm n t, pow_mul, e4]
  simp only [↓reduceIte, card_singleton, one_mul]
  ring

end Serial

/-! ## Algorithms C and P, and the runs of a list -/

section Algorithms

/-- One segment of Algorithm C: scan the values, keeping the list `seen` of distinct values met
so far, and stop as soon as `w` distinct values have been met. The result is the length of the
segment and the rest of the input, or `none` when the input runs out first. -/
def couponSeg (w : ℕ) (seen : List ℕ) : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | a :: l =>
    let s := if a ∈ seen then seen else a :: seen
    if s.length = w then some (1, l)
    else (couponSeg w s l).map fun p => (p.1 + 1, p.2)

/-- Algorithm C with `d` values: the lengths of the first `n` segments, each one ending as soon
as it holds all `d` values. -/
def couponLengths (d : ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | n + 1, l =>
    match couponSeg d [] l with
    | none => []
    | some (r, rest) => r :: couponLengths d n rest

/-- Exercise 7: Algorithm C with `d = 3` and `n = 7` on the sequence of the exercise (as printed
in the book) finds segments of lengths `5, 3, 5, 6, 5, 5, 4`. -/
theorem couponLengths_ex7 :
    couponLengths 3 7 [1, 1, 0, 1, 2, 2, 1, 0, 2, 2, 1, 2, 0, 2, 0, 2, 0, 0, 1, 2, 1, 2, 2, 0, 1,
      0, 1, 0, 2, 0, 1, 1, 2, 1] = [5, 3, 5, 6, 5, 5, 4] := by
  decide +kernel

/-- The runs of a list: the maximal blocks in which each value is related to the next by `r`.
With `r = (· < ·)` these are the runs up, and with `r = (· > ·)` the runs down. -/
def runsBy (r : ℕ → ℕ → Bool) : List ℕ → List (List ℕ)
  | [] => []
  | a :: l =>
    match runsBy r l with
    | (b :: g) :: gs => if r a b then (a :: b :: g) :: gs else [a] :: (b :: g) :: gs
    | gs => [a] :: gs

/-- The runs up of the example (9). -/
theorem runsUp_example :
    runsBy (fun a b => decide (a < b)) [1, 2, 9, 8, 5, 3, 6, 7, 0, 4] =
      [[1, 2, 9], [8], [5], [3, 6, 7], [0, 4]] := by
  decide +kernel

/-- Exercise 11: the runs down of the example (9) are `1 | 2 | 9 8 5 3 | 6 | 7 0 | 4`. -/
theorem runsDown_example :
    runsBy (fun a b => decide (b < a)) [1, 2, 9, 8, 5, 3, 6, 7, 0, 4] =
      [[1], [2], [9, 8, 5, 3], [6], [7, 0], [4]] := by
  decide +kernel

/-- Steps P2 and P3 of Algorithm P on `U_1, ..., U_r` held as a list: the number `s - 1`, where
`U_s` is the largest value, and the list `U_1, ..., U_{r-1}` left after the exchange
`U_s ↔ U_r`. -/
def algPStep (l : List ℕ) : ℕ × List ℕ :=
  let s := l.idxOf (l.foldr max 0)
  (s, (l.set s (l.getLast?.getD 0)).dropLast)

/-- The loop of Algorithm P, with fuel: steps P2 to P4 while more than one value is left. -/
def algPLoop : ℕ → List ℕ → ℕ → ℕ
  | 0, _, f => f
  | fuel + 1, l, f =>
    if l.length ≤ 1 then f
    else algPLoop fuel (algPStep l).2 (l.length * f + (algPStep l).1)

/-- Algorithm P: the number `f(U_1, ..., U_t)` of the relative order of `t` distinct values. -/
def algP (l : List ℕ) : ℕ := algPLoop l.length l 0

/-- Exercise 21: Algorithm P gives `f = 886862` for `(1, 2, 9, 8, 5, 3, 6, 7, 0, 4)`. -/
theorem algP_ex21 : algP [1, 2, 9, 8, 5, 3, 6, 7, 0, 4] = 886862 := by
  decide +kernel

/-- Exercise 22: Algorithm P gives `f = 1024` for `(9, 6, 5, 2, 3, 4, 0, 1, 7, 8)`. -/
theorem algP_ex22 : algP [9, 6, 5, 2, 3, 4, 0, 1, 7, 8] = 1024 := by
  decide +kernel

end Algorithms

/-! ## The simple run test, and the maximum-of-`t` test again -/

section SimpleRuns

variable {β : Type*} [LinearOrder β]

/-- Exercise 14: a run that starts afresh has length exactly `r` (the first `r` values go up and
the first `r + 1` do not) in `r n! / (r + 1)!` of the `n!` orderings, so with probability
`1/r! - 1/(r + 1)!`. -/
theorem card_run_exact {n r : ℕ} (h : r + 1 ≤ n) :
    (r + 1).factorial * (univ.filter fun π : Equiv.Perm (Fin n) =>
      Inc (⇑π) 0 r ∧ ¬ Inc (⇑π) 0 (r + 1)).card = r * n.factorial := by
  have hA := card_inc (i := 0) (p := r) (n := n) (by omega)
  have hB := card_inc (i := 0) (p := r + 1) (n := n) (by omega)
  have split := card_filter_add_card_filter_not
    (s := univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) 0 r)
    (fun π : Equiv.Perm (Fin n) => Inc (⇑π) 0 (r + 1))
  have sub : (univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) 0 r).filter
      (fun π : Equiv.Perm (Fin n) => Inc (⇑π) 0 (r + 1)) =
        univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) 0 (r + 1) := by
    rw [filter_filter]
    exact filter_congr fun π _ => ⟨fun h' => h'.2,
      fun h' => ⟨fun a b ha hab hb => h' a b ha hab (by omega), h'⟩⟩
  rw [sub, filter_filter] at split
  rw [Nat.factorial_succ] at hB ⊢
  set A := (univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) 0 r).card
  set B := (univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) 0 (r + 1)).card
  set C := (univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) 0 r ∧ ¬ Inc (⇑π) 0 (r + 1)).card
  have hA' : (r.factorial * A : ℤ) = n.factorial := by exact_mod_cast hA
  have hB' : ((r + 1) * r.factorial * B : ℤ) = n.factorial := by exact_mod_cast hB
  have split' : (B + C : ℤ) = A := by exact_mod_cast split
  have : ((r + 1) * r.factorial * C : ℤ) = r * n.factorial := by
    linear_combination (r + 1 : ℤ) * hA' - hB' + (r + 1) * (r.factorial : ℤ) * split'
  exact_mod_cast this

/-- The largest of `U_j, ..., U_{j+t}`, which is `Z_{j,t+1}` of exercise 16. -/
def windowMax (U : ℕ → β) (j t : ℕ) : β :=
  (range (t + 1)).sup' ⟨0, mem_range.2 (Nat.succ_pos t)⟩ fun k => U (j + k)

/-- Exercise 16(a): a window of `t + 2` values is the union of two overlapping windows of
`t + 1` values, so `Z_{j,t} = max(Z_{j,t-1}, Z_{j+1,t-1})`. -/
theorem windowMax_succ (U : ℕ → β) (j t : ℕ) :
    windowMax U j (t + 1) = max (windowMax U j t) (windowMax U (j + 1) t) := by
  unfold windowMax
  apply le_antisymm
  · refine (sup'_le_iff _ _).2 fun k hk => ?_
    rw [mem_range] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · exact le_max_of_le_left (le_sup' (fun k => U (j + k)) (mem_range.2 h))
    · refine le_max_of_le_right ?_
      have : j + k = j + 1 + t := by omega
      rw [this]
      exact le_sup' (fun k => U (j + 1 + k)) (mem_range.2 (Nat.lt_succ_self t))
  · refine max_le ((sup'_le_iff _ _).2 fun k hk => ?_) ((sup'_le_iff _ _).2 fun k hk => ?_)
    · rw [mem_range] at hk
      exact le_sup' (fun k => U (j + k)) (mem_range.2 (by omega))
    · rw [mem_range] at hk
      have : j + 1 + k = j + (k + 1) := by omega
      rw [this]
      exact le_sup' (fun k => U (j + k)) (mem_range.2 (by omega))

/-- Exercise 15: with `V` the largest of `t = s + 1` independent uniform numbers on `[0, 1]`,
`V ^ t ≤ y` holds on a part of the cube of volume `y`, so `V ^ t` is uniform on `[0, 1]`. -/
theorem volume_max_pow_le (s : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    MeasureTheory.volume {u : Fin (s + 1) → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧
      univ.sup' univ_nonempty u ^ (s + 1) ≤ y} = ENNReal.ofReal y := by
  have hz : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  have hx0 : 0 ≤ y ^ (((s + 1 : ℕ) : ℝ))⁻¹ := Real.rpow_nonneg hy0 _
  have hx1 : y ^ (((s + 1 : ℕ) : ℝ))⁻¹ ≤ 1 := Real.rpow_le_one hy0 hy1 (by positivity)
  have key : ∀ u : Fin (s + 1) → ℝ, (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
      (univ.sup' univ_nonempty u ^ (s + 1) ≤ y ↔ ∀ i, u i ≤ y ^ (((s + 1 : ℕ) : ℝ))⁻¹) := by
    intro u hu
    have hm : 0 ≤ univ.sup' univ_nonempty u := (hu 0).1.trans (le_sup' u (mem_univ 0))
    rw [← Real.rpow_natCast, ← Real.le_rpow_inv_iff_of_pos hm hy0 hz, sup'_le_iff]
    simp
  have e : {u : Fin (s + 1) → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧
      univ.sup' univ_nonempty u ^ (s + 1) ≤ y} =
      {u : Fin (s + 1) → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ i, u i ≤ y ^ (((s + 1 : ℕ) : ℝ))⁻¹} := by
    ext u
    simp only [Set.mem_setOf_eq]
    exact ⟨fun h => ⟨h.1, (key u h.1).1 h.2⟩, fun h => ⟨h.1, (key u h.1).2 h.2⟩⟩
  rw [e, volume_max_le _ hx0 hx1, ← ENNReal.ofReal_pow hx0,
    Real.rpow_inv_natCast_pow hy0 (Nat.succ_ne_zero s)]

end SimpleRuns

/-! ## Correlation coefficients -/

section Correlation

/-- The numerator of the serial correlation coefficient (23); the successor of `U_{n-1}` is
`U_0`. -/
noncomputable def serialNum {n : ℕ} (U : Fin n → ℝ) : ℝ :=
  n * ∑ j, U j * U (finRotate n j) - (∑ j, U j) ^ 2

/-- The denominator of the serial correlation coefficient (23). -/
noncomputable def serialDen {n : ℕ} (U : Fin n → ℝ) : ℝ :=
  n * ∑ j, U j ^ 2 - (∑ j, U j) ^ 2

/-- The serial correlation coefficient (23). -/
noncomputable def serialCorr {n : ℕ} (U : Fin n → ℝ) : ℝ := serialNum U / serialDen U

/-- The denominator of (23) is half the sum of `(U_j - U_k) ^ 2` over all ordered pairs. -/
theorem two_mul_serialDen {n : ℕ} (U : Fin n → ℝ) :
    2 * serialDen U = ∑ j, ∑ k, (U j - U k) ^ 2 := by
  have e : ∀ j k, (U j - U k) ^ 2 = U j ^ 2 + U k ^ 2 - 2 * (U j * U k) := fun j k => by ring
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, serialDen]
  ring

/-- Exercise 18(c): the denominator of (23) vanishes exactly when all the `U_j` are equal. -/
theorem serialDen_eq_zero_iff {n : ℕ} (U : Fin n → ℝ) :
    serialDen U = 0 ↔ ∀ j k, U j = U k := by
  have h := two_mul_serialDen U
  constructor
  · intro h0 j k
    rw [h0, mul_zero, eq_comm] at h
    have h1 := (sum_eq_zero_iff_of_nonneg fun j _ => sum_nonneg fun k _ =>
      sq_nonneg (U j - U k)).1 h j (mem_univ j)
    have h2 := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (U j - U k)).1 h1 k (mem_univ k)
    exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
  · intro hU
    have : ∑ j, ∑ k, (U j - U k) ^ 2 = 0 :=
      sum_eq_zero fun j _ => sum_eq_zero fun k _ => by rw [hU j k]; ring
    linarith

/-- Exercise 18(a): for `n = 2` the serial correlation coefficient is `-1`. -/
theorem serialCorr_two (U : Fin 2 → ℝ) (h : serialDen U ≠ 0) : serialCorr U = -1 := by
  have h0 : finRotate 2 0 = 1 := by decide
  have h1 : finRotate 2 1 = 0 := by decide
  have hn : serialNum U = -serialDen U := by
    simp only [serialNum, serialDen, Fin.sum_univ_two, h0, h1]
    push_cast
    ring
  rw [serialCorr, hn, neg_div, div_self h]

/-- Exercise 18(b): for `n = 3` the serial correlation coefficient is `-1/2`. -/
theorem serialCorr_three (U : Fin 3 → ℝ) (h : serialDen U ≠ 0) : serialCorr U = -1 / 2 := by
  have h0 : finRotate 3 0 = 1 := by decide
  have h1 : finRotate 3 1 = 2 := by decide
  have h2 : finRotate 3 2 = 0 := by decide
  rw [serialCorr, div_eq_iff h]
  simp only [serialNum, serialDen, Fin.sum_univ_three, h0, h1, h2]
  push_cast
  ring

/-- The correlation coefficient (24) of `U_0, ..., U_{n-1}` and `V_0, ..., V_{n-1}`. -/
noncomputable def corr {n : ℕ} (U V : Fin n → ℝ) : ℝ :=
  (n * ∑ j, U j * V j - (∑ j, U j) * ∑ j, V j) /
    Real.sqrt ((n * ∑ j, U j ^ 2 - (∑ j, U j) ^ 2) * (n * ∑ j, V j ^ 2 - (∑ j, V j) ^ 2))

theorem sum_dev_mul {n : ℕ} (hn : n ≠ 0) (U V : Fin n → ℝ) :
    ∑ j, (U j - (∑ k, U k) / n) * (V j - (∑ k, V k) / n) =
      (n * ∑ j, U j * V j - (∑ j, U j) * ∑ j, V j) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Exercise 17(a): the coefficient (24) in terms of the deviations from the means. -/
theorem corr_eq_dev {n : ℕ} (U V : Fin n → ℝ) :
    corr U V = (∑ j, (U j - (∑ k, U k) / n) * (V j - (∑ k, V k) / n)) /
      Real.sqrt ((∑ j, (U j - (∑ k, U k) / n) ^ 2) * ∑ j, (V j - (∑ k, V k) / n) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [corr]
  have hn0 : n ≠ 0 := hn.ne'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : ∀ W : Fin n → ℝ, ∑ j, (W j - (∑ k, W k) / n) ^ 2 =
      (n * ∑ j, W j ^ 2 - (∑ j, W j) ^ 2) / n := fun W => by
    simpa only [pow_two] using sum_dev_mul hn0 W W
  rw [sum_dev_mul hn0, hsq U, hsq V, div_mul_div_comm, Real.sqrt_div' _ (by positivity),
    Real.sqrt_mul_self hn'.le, div_div_div_cancel_right₀ hn'.ne']
  rfl

/-- Lagrange's identity, which gives exercise 17(b). -/
theorem lagrange {n : ℕ} (a b : Fin n → ℝ) :
    (∑ j, a j ^ 2) * (∑ j, b j ^ 2) - (∑ j, a j * b j) ^ 2 =
      1 / 2 * ∑ j, ∑ k, (a k * b j - a j * b k) ^ 2 := by
  have e : ∀ j k, (a k * b j - a j * b k) ^ 2 =
      a k ^ 2 * b j ^ 2 + a j ^ 2 * b k ^ 2 - 2 * ((a j * b j) * (a k * b k)) := fun j k => by
    ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

/-- The step of exercise 17(c): if `N / √(A B) = ±1`, where `N = ∑ a_j b_j`, `A = ∑ a_j ^ 2` and
`B = ∑ b_j ^ 2`, then `A ≠ 0` and `A b_k = N a_k` for every `k`. -/
theorem collinear_of_corr {n : ℕ} (a b : Fin n → ℝ)
    (h : (∑ j, a j * b j) / Real.sqrt ((∑ j, a j ^ 2) * ∑ j, b j ^ 2) = 1 ∨
      (∑ j, a j * b j) / Real.sqrt ((∑ j, a j ^ 2) * ∑ j, b j ^ 2) = -1) :
    (∑ j, a j ^ 2) ≠ 0 ∧ ∀ k, (∑ j, a j ^ 2) * b k = (∑ j, a j * b j) * a k := by
  set A := ∑ j, a j ^ 2 with hA
  set B := ∑ j, b j ^ 2 with hB
  set N := ∑ j, a j * b j with hN
  have hA0 : 0 ≤ A := sum_nonneg fun j _ => sq_nonneg _
  have hB0 : 0 ≤ B := sum_nonneg fun j _ => sq_nonneg _
  have hS : Real.sqrt (A * B) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at h
    norm_num at h
  have hN2 : N ^ 2 = A * B := by
    have : N = Real.sqrt (A * B) ∨ N = -Real.sqrt (A * B) := by
      rcases h with h | h
      · exact Or.inl ((div_eq_one_iff_eq hS).1 h)
      · right
        rw [div_eq_iff hS] at h
        linarith
    rw [← Real.sq_sqrt (mul_nonneg hA0 hB0)]
    rcases this with h' | h'
    · rw [h']
    · rw [h']
      ring
  have hAne : A ≠ 0 := by
    intro h0
    apply hS
    rw [h0, zero_mul, Real.sqrt_zero]
  refine ⟨hAne, fun k => ?_⟩
  have e : ∀ k, (A * b k - N * a k) ^ 2 = A ^ 2 * b k ^ 2 - 2 * (A * N) * (a k * b k) +
      N ^ 2 * a k ^ 2 := fun k => by ring
  have hsum : ∑ k, (A * b k - N * a k) ^ 2 = 0 := by
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [← hA, ← hB, ← hN]
    linear_combination (-A) * hN2
  have hk := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (A * b k - N * a k)).1 hsum k
    (mem_univ k)
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hk)

end Correlation

/-! ## The number of values examined in the gap test -/

section Waiting

theorem choose_step (m k : ℕ) :
    (m + 1 + k) * (m + k).choose k = (m + 1) * (m + 1 + k).choose k := by
  have h1 := Nat.add_choose_mul_factorial_mul_factorial m k
  have h2 := Nat.add_choose_mul_factorial_mul_factorial (m + 1) k
  have hp : 0 < m.factorial * k.factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [Nat.factorial_succ] at h2
  have h3 : (m + 1 + k).factorial = (m + 1 + k) * (m + k).factorial := by
    rw [show m + 1 + k = (m + k) + 1 by omega, Nat.factorial_succ]
  calc (m + 1 + k) * (m + k).choose k * (m.factorial * k.factorial)
      = (m + 1 + k) * ((m + k).choose k * m.factorial * k.factorial) := by ring
    _ = (m + 1 + k).factorial := by rw [h1, h3]
    _ = (m + 1) * (m + 1 + k).choose k * (m.factorial * k.factorial) := by rw [← h2]; ring

/-- The negative binomial series `∑ C(j + k, k) (1 - p) ^ k = 1 / p ^ (j + 1)`. -/
theorem hasSum_nb (j : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun k => ((j + k).choose k : ℝ) * (1 - p) ^ k) (1 / p ^ (j + 1)) := by
  have hr : ‖1 - p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have h := hasSum_choose_mul_geometric_of_norm_lt_one j hr
  rw [sub_sub_cancel] at h
  convert h using 1
  funext k
  rw [add_comm j k, Nat.choose_symm_add]

/-- In the gap test with probability `p` of a value in the range, the `m + 1`st value in the
range is the value number `m + 1 + k` with probability `C(m + k, k) p ^ (m + 1) (1 - p) ^ k`:
the last value is in the range, and `m` of the `m + k` values before it are. -/
noncomputable def waitProb (m : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ((m + k).choose k : ℝ) * p ^ (m + 1) * (1 - p) ^ k

theorem waitProb_hasSum (m : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (waitProb m p) 1 := by
  have h := (hasSum_nb m hp0 hp1).mul_left (p ^ (m + 1))
  rw [mul_one_div, div_self (pow_ne_zero _ hp0.ne')] at h
  convert h using 1
  funext k
  unfold waitProb
  ring

theorem waitProb_mean (m : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun k => ((m : ℝ) + 1 + k) * waitProb m p k) ((m + 1) / p) := by
  have h := (hasSum_nb (m + 1) hp0 hp1).mul_left (((m : ℝ) + 1) * p ^ (m + 1))
  have e : ((m : ℝ) + 1) * p ^ (m + 1) * (1 / p ^ (m + 1 + 1)) = (m + 1) / p := by
    field_simp
    ring
  rw [e] at h
  convert h using 1
  funext k
  unfold waitProb
  have c : ((m : ℝ) + 1 + k) * ((m + k).choose k : ℝ) = (m + 1) * ((m + 1 + k).choose k : ℝ) := by
    exact_mod_cast choose_step m k
  linear_combination p ^ (m + 1) * (1 - p) ^ k * c

theorem waitProb_second (m : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun k => ((m : ℝ) + 1 + k) * ((m : ℝ) + 2 + k) * waitProb m p k)
      ((m + 1) * (m + 2) / p ^ 2) := by
  have h := (hasSum_nb (m + 2) hp0 hp1).mul_left (((m : ℝ) + 1) * (m + 2) * p ^ (m + 1))
  have e : ((m : ℝ) + 1) * (m + 2) * p ^ (m + 1) * (1 / p ^ (m + 2 + 1)) =
      (m + 1) * (m + 2) / p ^ 2 := by
    field_simp
    ring
  rw [e] at h
  convert h using 1
  funext k
  unfold waitProb
  have c1 : ((m : ℝ) + 1 + k) * ((m + k).choose k : ℝ) =
      (m + 1) * ((m + 1 + k).choose k : ℝ) := by
    exact_mod_cast choose_step m k
  have c2 : ((m : ℝ) + 2 + k) * ((m + 1 + k).choose k : ℝ) =
      (m + 2) * ((m + 2 + k).choose k : ℝ) := by
    have := choose_step (m + 1) k
    rw [show m + 1 + 1 + k = m + 2 + k by omega, show m + 1 + 1 = m + 2 by omega] at this
    exact_mod_cast this
  linear_combination p ^ (m + 1) * (1 - p) ^ k * (((m : ℝ) + 2 + k) * c1 + (m + 1) * c2)

theorem waitProb_var (m : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun k => ((m : ℝ) + 1 + k - (m + 1) / p) ^ 2 * waitProb m p k)
      ((m + 1) * (1 - p) / p ^ 2) := by
  have h0 := waitProb_hasSum m hp0 hp1
  have h1 := waitProb_mean m hp0 hp1
  have h2 := waitProb_second m hp0 hp1
  have h := (h2.sub (h1.mul_left (2 * (((m : ℝ) + 1) / p) + 1))).add
    (h0.mul_left ((((m : ℝ) + 1) / p) ^ 2))
  convert h using 1
  · funext k
    ring
  · field_simp
    ring

end Waiting

end TAOCP.S3_3_2
