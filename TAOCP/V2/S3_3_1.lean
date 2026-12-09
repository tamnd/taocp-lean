/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 3.3.1: General test procedures for studying random data

The section introduces the two tests that every later test of Chapter 3 feeds: the chi-square test on counts in `k` categories, and the Kolmogorov-Smirnov test on a sample of real numbers with a continuous distribution function. This file proves the exact facts behind both.

* The chi-square statistic (6) `V = ∑ (Y_s - n p_s)² / (n p_s)` (`chiSquare`) and the form (8) `V = (1/n) ∑ Y_s² / p_s - n` (`chiSquare_eq`), the normalized deviations (18) with `V = ∑ Z_s²` (`chiSquare_eq_sum_sq`) and the linear relation (19) (`sum_sqrt_mul_zScore`), and the effect of counting every observation twice (`chiSquare_two_mul`, exercise 10).
* The dice example: the probabilities (1) from the 36 pairs (`diceProb_eq`), the value `7 7/48` of (5) for the data (2) by both formulas (`chiSquare_diceObs`, `chiSquare_diceObs'`), and the values `29 59/120` and `1 17/120` for the experiments (9) (`chiSquare_exp1`, `chiSquare_exp2`), all checked by `decide +kernel`. For two categories with probabilities `1/4` and `3/4` and `n = 20`, `V = 4 r² / 15` (`chiSquare_two_cat`), and the exact percentage points `64/15` and `20/3` at 95 and 99 percent (`pct95_two_cat`, `pct99_two_cat`).
* The finite model of `n` independent observations with a distribution `p` on a finite type: the probability `C(n, s) q^s (1 - q)^(n - s)` that exactly `s` observations fall in a set of probability `q` (`prob_countIn_eq`), the mean `n q` and the variance `n q (1 - q)` of the count (`mean_countIn`, `var_countIn`), so `E Y_s = n p_s` and `var Y_s = n p_s (1 - p_s)` (`mean_count`, `var_count`).
* The empirical distribution function (10) and the statistics `K_n^+` and `K_n^-` by their definitions (11) with a supremum (`ksPlusSup`, `ksMinusSup`) and by the formulas (13) on the sorted sample (`ksPlus`, `ksMinus`). For a monotone `F` with values in `[0, 1]`, the supremum in `K_n^+` is attained at a sample point (`isGreatest_ksPlusMax`); if `F` is also continuous, the supremum in `K_n^-` is the maximum in (13) (`isLUB_ksMinusMax`). Hence (11) and (13) agree on sorted samples (`ksPlusSup_eq`, `ksMinusSup_eq`, exercise 13) and on any sample after sorting (`ksPlusSup_eq_sort`, `ksMinusSup_eq_sort`).
* The bounds `0 ≤ K_n^± ≤ √n` (`ksPlusMax_nonneg`, `ksPlusMax_le_one` and the like, exercise 7), the effect of using every observation twice (`ksPlusSup_append`, `ksMinusSup_append`, exercise 11), the property of the maximizing index in exercise 23(a) (`ksPlusMax_bucket`), and the values `K_20^+ = √20 · 0.258` and `K_20^- = √20 · 0.048` for the uniform distribution and the data of exercise 5 (`ksPlusSup_ex5`, `ksMinusSup_ex5`).

Left out: the chi-square distribution (22) and the derivation of (21), the asymptotic formulas of Tables 1 and 2, the exact distribution (25) and (26) of `K_n^+` with Smirnov's asymptotic formula (27), and the measure-theoretic statements about independent real random variables, which this file replaces with the finite weighted model.
-/

open Finset Filter Topology

namespace TAOCP.S3_3_1

/-! ## The chi-square statistic -/

section ChiSquare

variable {ι K : Type*} [Fintype ι] [Field K]

/-- The chi-square statistic (6): the sum over the categories `s` of `(Y s - n p s)² / (n p s)`, for `n`
observations with the counts `Y s` and the probabilities `p s`. -/
def chiSquare (n : K) (p Y : ι → K) : K :=
  ∑ s, (Y s - n * p s) ^ 2 / (n * p s)

/-- Formula (8): when the counts add up to `n` and the probabilities add up to `1`, the statistic is
`(1/n) ∑ Y_s² / p_s - n`. -/
theorem chiSquare_eq {n : K} {p Y : ι → K} (hn : n ≠ 0) (hp : ∀ s, p s ≠ 0)
    (hY : ∑ s, Y s = n) (hp1 : ∑ s, p s = 1) :
    chiSquare n p Y = 1 / n * ∑ s, Y s ^ 2 / p s - n := by
  have h : ∀ s, (Y s - n * p s) ^ 2 / (n * p s) =
      1 / n * (Y s ^ 2 / p s) - 2 * Y s + n * p s := by
    intro s
    have := hp s
    field_simp
    ring
  rw [chiSquare, Finset.sum_congr rfl fun s _ => h s, sum_add_distrib, sum_sub_distrib]
  simp only [← mul_sum, hY, hp1]
  ring

/-- Exercise 10: if every observation is counted twice, the counts and `n` double and `V` doubles. -/
theorem chiSquare_two_mul [CharZero K] (n : K) (p Y : ι → K) :
    chiSquare (2 * n) p (fun s => 2 * Y s) = 2 * chiSquare n p Y := by
  rw [chiSquare, chiSquare, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rcases eq_or_ne (n * p s) 0 with h | h
  · simp [mul_assoc, h]
  · have h2 : (2 : K) ≠ 0 := two_ne_zero
    field_simp

end ChiSquare

section ZScore

variable {ι : Type*} [Fintype ι]

/-- The normalized deviation (18) of the category `s`: `(Y s - n p s) / √(n p s)`. -/
noncomputable def zScore (n : ℝ) (p Y : ι → ℝ) (s : ι) : ℝ :=
  (Y s - n * p s) / √(n * p s)

/-- The chi-square statistic is the sum of the squares of the normalized deviations. -/
theorem chiSquare_eq_sum_sq {n : ℝ} {p Y : ι → ℝ} (h : ∀ s, 0 ≤ n * p s) :
    chiSquare n p Y = ∑ s, zScore n p Y s ^ 2 := by
  refine sum_congr rfl fun s _ => ?_
  rw [zScore, div_pow, Real.sq_sqrt (h s)]

/-- The relation (19): the condition `∑ Y_s = n` makes `∑ √p_s Z_s` vanish. -/
theorem sum_sqrt_mul_zScore {n : ℝ} {p Y : ι → ℝ} (hn : 0 < n) (hp : ∀ s, 0 < p s)
    (hY : ∑ s, Y s = n) (hp1 : ∑ s, p s = 1) :
    ∑ s, √(p s) * zScore n p Y s = 0 := by
  have h : ∀ s, √(p s) * zScore n p Y s = (Y s - n * p s) / √n := by
    intro s
    have h1 : 0 < √(p s) := Real.sqrt_pos.2 (hp s)
    have h2 : 0 < √n := Real.sqrt_pos.2 hn
    rw [zScore, Real.sqrt_mul hn.le]
    field_simp
  rw [Finset.sum_congr rfl fun s _ => h s, ← sum_div, sum_sub_distrib, ← mul_sum, hY, hp1]
  simp

end ZScore

/-! ## The dice example -/

/-- The probabilities (1) of the totals `2, ..., 12` of two fair dice; the total `s + 2` is at
index `s`. -/
def diceProb : Fin 11 → ℚ :=
  ![1/36, 2/36, 3/36, 4/36, 5/36, 6/36, 5/36, 4/36, 3/36, 2/36, 1/36]

/-- The probabilities (1) count the pairs of faces of two dice with the given total, out of 36.
Faces `0, ..., 5` stand for `1, ..., 6`. -/
theorem diceProb_eq : ∀ s : Fin 11,
    diceProb s = ((univ.filter fun x : Fin 6 × Fin 6 => x.1.val + x.2.val = s.val).card : ℚ) / 36 := by
  decide +kernel

/-- The observed counts (2) of the totals `2, ..., 12` in 144 throws. -/
def diceObs : Fin 11 → ℚ := ![2, 4, 10, 12, 22, 29, 21, 15, 14, 9, 6]

theorem sum_diceObs : ∑ s, diceObs s = 144 := by decide +kernel

/-- The value (5): `V = 7 7/48` for the data (2). -/
theorem chiSquare_diceObs : chiSquare 144 diceProb diceObs = 7 + 7 / 48 := by decide +kernel

/-- The same value by formula (8). -/
theorem chiSquare_diceObs' : 1 / 144 * ∑ s, diceObs s ^ 2 / diceProb s - 144 = 7 + 7 / 48 := by
  decide +kernel

/-- Experiment 1 of (9). -/
def exp1 : Fin 11 → ℚ := ![4, 10, 10, 13, 20, 18, 18, 11, 13, 14, 13]

/-- Experiment 2 of (9). -/
def exp2 : Fin 11 → ℚ := ![3, 7, 11, 15, 19, 24, 21, 17, 13, 9, 5]

/-- `V_1 = 29 59/120` for experiment 1. -/
theorem chiSquare_exp1 : chiSquare 144 diceProb exp1 = 29 + 59 / 120 := by decide +kernel

/-- `V_2 = 1 17/120` for experiment 2. -/
theorem chiSquare_exp2 : chiSquare 144 diceProb exp2 = 1 + 17 / 120 := by decide +kernel

/-- Two categories with the probabilities `1/4` and `3/4` and `n = 20`: with `Y_1 = 5 + r`, the
statistic is `4 r² / 15`. -/
theorem chiSquare_two_cat (r : ℚ) :
    chiSquare 20 ![1/4, 3/4] ![5 + r, 15 - r] = 4 / 15 * r ^ 2 := by
  simp only [chiSquare, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The exact probability, for `20` observations in two categories with the probabilities `1/4`
and `3/4`, that the chi-square statistic `v` satisfies `P v`. The first count `y` has the binomial
probability `C(20, y) (1/4)^y (3/4)^(20 - y)`; the subtraction `20 - y` does not truncate, since
`y < 21`. -/
def twoCatProb (P : ℚ → Bool) : ℚ :=
  ∑ y ∈ range 21, if P (chiSquare 20 ![1/4, 3/4] ![(y : ℚ), 20 - y]) then
    (Nat.choose 20 y : ℚ) * (1/4) ^ y * (3/4) ^ (20 - y) else 0

/-- The 95 percent point of the exact distribution for `n = 20` is `64/15`, which the text rounds
to `4.27`: the statistic is below it with probability at most `0.95` and above it with probability
at most `0.05`. It reaches `64/15` with probability more than `0.065`. -/
theorem pct95_two_cat :
    twoCatProb (fun v => decide (v < 64 / 15)) ≤ 95 / 100 ∧
    twoCatProb (fun v => decide (64 / 15 < v)) ≤ 5 / 100 ∧
    65 / 1000 < twoCatProb (fun v => decide (64 / 15 ≤ v)) := by
  decide +kernel

/-- The 99 percent point of the exact distribution for `n = 20` is `20/3`, which the text rounds
to `6.67`. -/
theorem pct99_two_cat :
    twoCatProb (fun v => decide (v < 20 / 3)) ≤ 99 / 100 ∧
    twoCatProb (fun v => decide (20 / 3 < v)) ≤ 1 / 100 := by
  decide +kernel

/-! ## Independent observations with a finite distribution -/

section Model

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The probability of the outcomes `ω 0, ..., ω (n - 1)` of `n` independent observations, each
with the distribution `p`. -/
def weight (p : α → ℝ) {n : ℕ} (ω : Fin n → α) : ℝ := ∏ i, p (ω i)

/-- The number of observations that fall in the set `A`. -/
def countIn (A : Finset α) {n : ℕ} (ω : Fin n → α) : ℕ := (univ.filter fun i => ω i ∈ A).card

omit [DecidableEq α] in
theorem sum_cons {M : Type*} [AddCommMonoid M] {k : ℕ} (G : (Fin (k + 1) → α) → M) :
    ∑ y, G y = ∑ v : α, ∑ g : Fin k → α, G (Fin.cons v g) := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  rfl

omit [Fintype α] [DecidableEq α] in
theorem weight_cons (p : α → ℝ) {n : ℕ} (v : α) (g : Fin n → α) :
    weight p (Fin.cons v g : Fin (n + 1) → α) = p v * weight p g := by
  simp [weight, Fin.prod_univ_succ]

omit [Fintype α] in
theorem countIn_cons (A : Finset α) {n : ℕ} (v : α) (g : Fin n → α) :
    countIn A (Fin.cons v g : Fin (n + 1) → α) = (if v ∈ A then 1 else 0) + countIn A g := by
  simp only [countIn, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

variable {p : α → ℝ}

theorem sum_ite_mem (A : Finset α) : ∑ v, (if v ∈ A then p v else 0) = ∑ v ∈ A, p v := by
  rw [← sum_filter]
  congr 1
  ext
  simp

theorem sum_ite_not_mem (hp : ∑ a, p a = 1) (A : Finset α) :
    ∑ v, (if v ∈ A then 0 else p v) = 1 - ∑ v ∈ A, p v := by
  rw [← hp, ← sum_ite_mem A, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

omit [DecidableEq α] in
/-- The probabilities of all outcomes add up to `1`. -/
theorem sum_weight (hp : ∑ a, p a = 1) : ∀ n : ℕ, ∑ ω : Fin n → α, weight p ω = 1
  | 0 => by simp [weight]
  | n + 1 => by
    rw [sum_cons]
    simp only [weight_cons, ← mul_sum, sum_weight hp n, mul_one, hp]

/-- The mean number of observations in `A` is `n q`, where `q` is the probability of `A`. -/
theorem mean_countIn (hp : ∑ a, p a = 1) (A : Finset α) :
    ∀ n : ℕ, ∑ ω : Fin n → α, (countIn A ω : ℝ) * weight p ω = n * ∑ a ∈ A, p a
  | 0 => by simp [countIn]
  | n + 1 => by
    rw [sum_cons]
    have hv : ∀ v, ∑ g : Fin n → α, (countIn A (Fin.cons v g : Fin (n + 1) → α) : ℝ) *
        weight p (Fin.cons v g : Fin (n + 1) → α) =
        (if v ∈ A then p v else 0) + p v * (n * ∑ a ∈ A, p a) := by
      intro v
      rw [← mean_countIn hp A n]
      calc _ = (if v ∈ A then p v else 0) * ∑ g : Fin n → α, weight p g +
            p v * ∑ g : Fin n → α, (countIn A g : ℝ) * weight p g := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun g _ => ?_
            rw [countIn_cons, weight_cons]
            push_cast
            split_ifs <;> ring
        _ = _ := by rw [sum_weight hp, mul_one]
    rw [sum_congr rfl fun v _ => hv v, sum_add_distrib, ← sum_mul, hp, sum_ite_mem]
    push_cast
    ring

/-- The mean square of the number of observations in `A` is `n q + n (n - 1) q²`. -/
theorem meanSq_countIn (hp : ∑ a, p a = 1) (A : Finset α) :
    ∀ n : ℕ, ∑ ω : Fin n → α, (countIn A ω : ℝ) ^ 2 * weight p ω =
      n * ∑ a ∈ A, p a + n * (n - 1) * (∑ a ∈ A, p a) ^ 2
  | 0 => by simp [countIn]
  | n + 1 => by
    rw [sum_cons]
    have hv : ∀ v, ∑ g : Fin n → α, (countIn A (Fin.cons v g : Fin (n + 1) → α) : ℝ) ^ 2 *
        weight p (Fin.cons v g : Fin (n + 1) → α) =
        (if v ∈ A then p v else 0) * (1 + 2 * (n * ∑ a ∈ A, p a)) +
          p v * (n * ∑ a ∈ A, p a + n * (n - 1) * (∑ a ∈ A, p a) ^ 2) := by
      intro v
      have e : ∀ g : Fin n → α, (countIn A (Fin.cons v g : Fin (n + 1) → α) : ℝ) ^ 2 *
          weight p (Fin.cons v g : Fin (n + 1) → α) =
          (if v ∈ A then p v else 0) * (weight p g + 2 * ((countIn A g : ℝ) * weight p g)) +
            p v * ((countIn A g : ℝ) ^ 2 * weight p g) := by
        intro g
        rw [countIn_cons, weight_cons]
        push_cast
        split_ifs <;> ring
      rw [sum_congr rfl fun g _ => e g, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib,
        ← mul_sum, sum_weight hp n, mean_countIn hp A n, meanSq_countIn hp A n]
    rw [sum_congr rfl fun v _ => hv v, sum_add_distrib, ← sum_mul, ← sum_mul, hp, sum_ite_mem]
    push_cast
    ring

/-- The variance of the number of observations in `A` is `n q (1 - q)`. -/
theorem var_countIn (hp : ∑ a, p a = 1) (A : Finset α) (n : ℕ) :
    ∑ ω : Fin n → α, ((countIn A ω : ℝ) - n * ∑ a ∈ A, p a) ^ 2 * weight p ω =
      n * (∑ a ∈ A, p a) * (1 - ∑ a ∈ A, p a) := by
  have h : ∀ ω : Fin n → α, ((countIn A ω : ℝ) - n * ∑ a ∈ A, p a) ^ 2 * weight p ω =
      (countIn A ω : ℝ) ^ 2 * weight p ω - 2 * (n * ∑ a ∈ A, p a) * ((countIn A ω : ℝ) *
        weight p ω) + (n * ∑ a ∈ A, p a) ^ 2 * weight p ω := by
    intro ω
    ring
  rw [sum_congr rfl fun ω _ => h ω, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    meanSq_countIn hp A, mean_countIn hp A, sum_weight hp]
  ring

/-- The number of observations in `A` has the binomial distribution: it is `s` with probability
`C(n, s) q^s (1 - q)^(n - s)`. If `s > n`, the binomial coefficient is `0`, so the truncated
subtraction `n - s` does not matter. -/
theorem prob_countIn_eq (hp : ∑ a, p a = 1) (A : Finset α) :
    ∀ (n s : ℕ), ∑ ω : Fin n → α, (if countIn A ω = s then weight p ω else 0) =
      n.choose s * (∑ a ∈ A, p a) ^ s * (1 - ∑ a ∈ A, p a) ^ (n - s)
  | 0, s => by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp [countIn, weight]
    · simp [countIn, Nat.choose_eq_zero_of_lt hs, hs.ne]
  | n + 1, 0 => by
    rw [sum_cons]
    have hv : ∀ v, ∑ g : Fin n → α, (if countIn A (Fin.cons v g : Fin (n + 1) → α) = 0 then
        weight p (Fin.cons v g : Fin (n + 1) → α) else 0) =
        (if v ∈ A then 0 else p v) * ((n.choose 0) * (∑ a ∈ A, p a) ^ 0 *
          (1 - ∑ a ∈ A, p a) ^ (n - 0)) := by
      intro v
      rw [← prob_countIn_eq hp A n 0, mul_sum]
      refine sum_congr rfl fun g _ => ?_
      rw [countIn_cons, weight_cons]
      by_cases hv : v ∈ A <;> simp [hv]
    rw [sum_congr rfl fun v _ => hv v, ← sum_mul, sum_ite_not_mem hp]
    simp [pow_succ]
    ring
  | n + 1, s + 1 => by
    rw [sum_cons]
    have hv : ∀ v, ∑ g : Fin n → α, (if countIn A (Fin.cons v g : Fin (n + 1) → α) = s + 1 then
        weight p (Fin.cons v g : Fin (n + 1) → α) else 0) =
        (if v ∈ A then p v else 0) * (n.choose s * (∑ a ∈ A, p a) ^ s *
          (1 - ∑ a ∈ A, p a) ^ (n - s)) +
        (if v ∈ A then 0 else p v) * (n.choose (s + 1) * (∑ a ∈ A, p a) ^ (s + 1) *
          (1 - ∑ a ∈ A, p a) ^ (n - (s + 1))) := by
      intro v
      rw [← prob_countIn_eq hp A n s, ← prob_countIn_eq hp A n (s + 1), mul_sum, mul_sum,
        ← sum_add_distrib]
      refine sum_congr rfl fun g _ => ?_
      rw [countIn_cons, weight_cons]
      by_cases hv : v ∈ A
      · simp only [hv, ite_true]
        by_cases hg : countIn A g = s
        · simp [hg, add_comm]
        · have : 1 + countIn A g ≠ s + 1 := by omega
          simp [hg, this]
      · simp [hv]
    rw [sum_congr rfl fun v _ => hv v, sum_add_distrib, ← sum_mul, ← sum_mul, sum_ite_mem,
      sum_ite_not_mem hp]
    set q := ∑ a ∈ A, p a
    rcases Nat.lt_or_ge n (s + 1) with h | h
    · rw [Nat.choose_eq_zero_of_lt h]
      rcases Nat.lt_or_ge n s with h' | h'
      · rw [Nat.choose_eq_zero_of_lt h', Nat.choose_eq_zero_of_lt (by omega : n + 1 < s + 1)]
        simp
      · have hs : n = s := by omega
        subst hs
        simp
        ring
    · obtain ⟨k, rfl⟩ : ∃ k, n = s + 1 + k := ⟨n - (s + 1), by omega⟩
      rw [show s + 1 + k + 1 - (s + 1) = k + 1 by omega, show s + 1 + k - s = k + 1 by omega,
        show s + 1 + k - (s + 1) = k by omega, Nat.choose_succ_succ']
      push_cast
      ring

/-- The count `Y_s` of the category `s` has mean `n p_s`. -/
theorem mean_count (hp : ∑ a, p a = 1) (s : α) (n : ℕ) :
    ∑ ω : Fin n → α, (countIn {s} ω : ℝ) * weight p ω = n * p s := by
  rw [mean_countIn hp, sum_singleton]

/-- The count `Y_s` of the category `s` has variance `n p_s (1 - p_s)`. -/
theorem var_count (hp : ∑ a, p a = 1) (s : α) (n : ℕ) :
    ∑ ω : Fin n → α, ((countIn {s} ω : ℝ) - n * p s) ^ 2 * weight p ω =
      n * p s * (1 - p s) := by
  have := var_countIn hp {s} n
  rwa [sum_singleton] at this

end Model

/-! ## The Kolmogorov-Smirnov statistics -/

section KS

variable {n m : ℕ}

/-- The empirical distribution function (10) of the sample `x`: the fraction of the observations
that are at most `t`. -/
noncomputable def empirical (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ((univ.filter fun i => x i ≤ t).card : ℝ) / n

/-- The statistic `K_n^+` by its definition (11). -/
noncomputable def ksPlusSup (F : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  √n * ⨆ t, (empirical x t - F t)

/-- The statistic `K_n^-` by its definition (11). -/
noncomputable def ksMinusSup (F : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  √n * ⨆ t, (F t - empirical x t)

/-- The maximum in the first formula (13), for the values `u j = F (X_j)` at a sorted sample of
size `m + 1`; the index `j` stands for `j + 1` of the book. -/
noncomputable def ksPlusMax (u : Fin (m + 1) → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun j : Fin (m + 1) => (((j : ℕ) : ℝ) + 1) / (m + 1) - u j

/-- The maximum in the second formula (13). -/
noncomputable def ksMinusMax (u : Fin (m + 1) → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun j : Fin (m + 1) => u j - ((j : ℕ) : ℝ) / (m + 1)

/-- The statistic `K_n^+` by formula (13), for a sorted sample of size `n = m + 1`. -/
noncomputable def ksPlus (F : ℝ → ℝ) (x : Fin (m + 1) → ℝ) : ℝ :=
  √(m + 1) * ksPlusMax (F ∘ x)

/-- The statistic `K_n^-` by formula (13), for a sorted sample of size `n = m + 1`. -/
noncomputable def ksMinus (F : ℝ → ℝ) (x : Fin (m + 1) → ℝ) : ℝ :=
  √(m + 1) * ksMinusMax (F ∘ x)

/-- In a sorted sample, `x j ≤ t` exactly when more than `j` observations are at most `t`. -/
theorem le_iff_lt_card {x : Fin (m + 1) → ℝ} (hx : Monotone x) (t : ℝ) (j : Fin (m + 1)) :
    x j ≤ t ↔ (j : ℕ) < (univ.filter fun i => x i ≤ t).card := by
  constructor
  · intro h
    have hsub : Iic j ⊆ univ.filter fun i => x i ≤ t := fun i hi => by
      simp only [mem_filter, mem_univ, true_and]
      exact (hx (mem_Iic.1 hi)).trans h
    have := card_le_card hsub
    simp only [Fin.card_Iic] at this
    omega
  · intro h
    by_contra h'
    push Not at h'
    have hsub : (univ.filter fun i => x i ≤ t) ⊆ Iio j := fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi
      rw [mem_Iio]
      by_contra hij
      push Not at hij
      exact absurd (h'.trans_le (hx hij)) (not_lt.2 hi)
    have := card_le_card hsub
    simp only [Fin.card_Iio] at this
    omega

theorem card_le (x : Fin (m + 1) → ℝ) (t : ℝ) : (univ.filter fun i => x i ≤ t).card ≤ m + 1 := by
  simpa using card_le_univ (univ.filter fun i => x i ≤ t)

/-- For a monotone `F` with values in `[0, 1]` and a sorted sample, the supremum in the definition
(11) of `K_n^+` is attained, and it is the maximum in (13). -/
theorem isGreatest_ksPlusMax {F : ℝ → ℝ} {x : Fin (m + 1) → ℝ} (hx : Monotone x)
    (hF : Monotone F) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1) :
    IsGreatest (Set.range fun t => empirical x t - F t) (ksPlusMax (F ∘ x)) := by
  have hn : (0 : ℝ) < m + 1 := by positivity
  have ub : ∀ t, empirical x t - F t ≤ ksPlusMax (F ∘ x) := by
    intro t
    unfold ksPlusMax
    set c := (univ.filter fun i => x i ≤ t).card with hc
    have hcle : c ≤ m + 1 := card_le x t
    rcases Nat.eq_zero_or_pos c with h | h
    · have he : empirical x t = 0 := by simp [empirical, ← hc, h]
      rw [he]
      refine le_trans ?_ ((le_sup'_iff _).2 ⟨Fin.last m, mem_univ _, le_rfl⟩)
      simp only [Fin.val_last, Function.comp_apply]
      rw [div_self hn.ne']
      linarith [h1 (x (Fin.last m)), h0 t]
    · set j : Fin (m + 1) := ⟨c - 1, by omega⟩
      have hj : x j ≤ t := (le_iff_lt_card hx t j).2 (by simp only [j]; omega)
      refine le_trans ?_ ((le_sup'_iff _).2 ⟨j, mem_univ _, le_rfl⟩)
      have hjc : ((j : ℕ) : ℝ) + 1 = c := by
        have : (j : ℕ) + 1 = c := by simp only [j]; omega
        exact_mod_cast this
      simp only [Function.comp_apply, empirical, ← hc]
      rw [hjc]
      push_cast
      linarith [hF hj]
  obtain ⟨j, -, hj⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin (m + 1)))
    fun j => (((j : ℕ) : ℝ) + 1) / (m + 1) - (F ∘ x) j
  refine ⟨⟨x j, le_antisymm (ub _) ?_⟩, ?_⟩
  · rw [ksPlusMax, hj]
    have hc := (le_iff_lt_card hx (x j) j).1 le_rfl
    have hc' : ((j : ℕ) : ℝ) + 1 ≤ ((univ.filter fun i => x i ≤ x j).card : ℝ) := by
      exact_mod_cast hc
    simp only [Function.comp_apply, empirical]
    push_cast
    have := div_le_div_of_nonneg_right hc' hn.le
    linarith
  · rintro _ ⟨t, rfl⟩
    exact ub t

/-- For a monotone continuous `F` with values in `[0, 1]` and a sorted sample, the maximum in (13)
is the least upper bound of the values in the definition (11) of `K_n^-`. -/
theorem isLUB_ksMinusMax {F : ℝ → ℝ} {x : Fin (m + 1) → ℝ} (hx : Monotone x)
    (hF : Monotone F) (hc : Continuous F) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1) :
    IsLUB (Set.range fun t => F t - empirical x t) (ksMinusMax (F ∘ x)) := by
  have hn : (0 : ℝ) < m + 1 := by positivity
  refine ⟨?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    unfold ksMinusMax
    set c := (univ.filter fun i => x i ≤ t).card with hcdef
    have hcle : c ≤ m + 1 := card_le x t
    by_cases h : c = m + 1
    · have he : empirical x t = 1 := by
        simp only [empirical, ← hcdef, h]
        push_cast
        exact div_self hn.ne'
      simp only [he]
      refine le_trans ?_ ((le_sup'_iff _).2 ⟨0, mem_univ _, le_rfl⟩)
      simp only [Fin.val_zero, Nat.cast_zero, zero_div, sub_zero, Function.comp_apply]
      linarith [h1 t, h0 (x 0)]
    · set j : Fin (m + 1) := ⟨c, by omega⟩
      have hj : t < x j := by
        by_contra hle
        push Not at hle
        have := (le_iff_lt_card hx t j).1 hle
        simp only [j, ← hcdef] at this
        omega
      refine le_trans ?_ ((le_sup'_iff _).2 ⟨j, mem_univ _, le_rfl⟩)
      simp only [Function.comp_apply, empirical, ← hcdef]
      push_cast
      have : ((j : ℕ) : ℝ) = c := rfl
      rw [this]
      linarith [hF hj.le]
  · intro b hb
    obtain ⟨j, -, hj⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin (m + 1)))
      fun j => (F ∘ x) j - ((j : ℕ) : ℝ) / (m + 1)
    rw [ksMinusMax, hj]
    have key : ∀ t ∈ Set.Iio (x j), F t - ((j : ℕ) : ℝ) / (m + 1) ≤ b := by
      intro t ht
      have hcj : (univ.filter fun i => x i ≤ t).card ≤ (j : ℕ) := by
        by_contra hlt
        push Not at hlt
        exact absurd ((le_iff_lt_card hx t j).2 hlt) (not_le.2 ht)
      refine le_trans ?_ (hb ⟨t, rfl⟩)
      simp only [empirical]
      push_cast
      have : ((univ.filter fun i => x i ≤ t).card : ℝ) ≤ (j : ℕ) := by exact_mod_cast hcj
      have := div_le_div_of_nonneg_right this hn.le
      linarith
    have hlim : Tendsto (fun t => F t - ((j : ℕ) : ℝ) / (m + 1)) (𝓝[<] (x j))
        (𝓝 (F (x j) - ((j : ℕ) : ℝ) / (m + 1))) :=
      ((hc.tendsto (x j)).mono_left nhdsWithin_le_nhds).sub_const _
    exact le_of_tendsto hlim (mem_of_superset self_mem_nhdsWithin key)

/-- Exercise 13, first half: on a sorted sample, the definition (11) of `K_n^+` agrees with the
formula (13). -/
theorem ksPlusSup_eq {F : ℝ → ℝ} {x : Fin (m + 1) → ℝ} (hx : Monotone x) (hF : Monotone F)
    (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1) : ksPlusSup F x = ksPlus F x := by
  rw [ksPlusSup, ksPlus, (isGreatest_ksPlusMax hx hF h0 h1).isLUB.ciSup_eq]
  push_cast
  rfl

/-- Exercise 13, second half: for a continuous `F`, on a sorted sample, the definition (11) of
`K_n^-` agrees with the formula (13). -/
theorem ksMinusSup_eq {F : ℝ → ℝ} {x : Fin (m + 1) → ℝ} (hx : Monotone x) (hF : Monotone F)
    (hc : Continuous F) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1) :
    ksMinusSup F x = ksMinus F x := by
  rw [ksMinusSup, ksMinus, (isLUB_ksMinusMax hx hF hc h0 h1).ciSup_eq]
  push_cast
  rfl

/-- The empirical distribution function does not depend on the order of the sample. -/
theorem empirical_comp_perm (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    empirical (x ∘ σ) = empirical x := by
  funext t
  simp only [empirical]
  congr 2
  exact card_equiv σ (by simp)

/-- Step 2 of the procedure: `K_n^+` of any sample is given by (13) on the sorted sample. -/
theorem ksPlusSup_eq_sort {F : ℝ → ℝ} (hF : Monotone F) (h0 : ∀ t, 0 ≤ F t)
    (h1 : ∀ t, F t ≤ 1) (x : Fin (m + 1) → ℝ) :
    ksPlusSup F x = ksPlus F (x ∘ Tuple.sort x) := by
  rw [← ksPlusSup_eq (Tuple.monotone_sort x) hF h0 h1, ksPlusSup, ksPlusSup,
    empirical_comp_perm]

/-- Step 2 of the procedure: `K_n^-` of any sample is given by (13) on the sorted sample. -/
theorem ksMinusSup_eq_sort {F : ℝ → ℝ} (hF : Monotone F) (hc : Continuous F)
    (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1) (x : Fin (m + 1) → ℝ) :
    ksMinusSup F x = ksMinus F (x ∘ Tuple.sort x) := by
  rw [← ksMinusSup_eq (Tuple.monotone_sort x) hF hc h0 h1, ksMinusSup, ksMinusSup,
    empirical_comp_perm]

/-- Exercise 7: the term `j = n` of (13) shows `K_n^+ ≥ 0`. -/
theorem ksPlusMax_nonneg {u : Fin (m + 1) → ℝ} (h1 : ∀ j, u j ≤ 1) : 0 ≤ ksPlusMax u := by
  unfold ksPlusMax
  refine le_trans ?_ ((le_sup'_iff _).2 ⟨Fin.last m, mem_univ _, le_rfl⟩)
  have hn : (0 : ℝ) < m + 1 := by positivity
  simp only [Fin.val_last]
  rw [div_self hn.ne']
  linarith [h1 (Fin.last m)]

/-- Exercise 7: the term `j = 1` of (13) shows `K_n^- ≥ 0`. -/
theorem ksMinusMax_nonneg {u : Fin (m + 1) → ℝ} (h0 : ∀ j, 0 ≤ u j) : 0 ≤ ksMinusMax u := by
  unfold ksMinusMax
  refine le_trans ?_ ((le_sup'_iff _).2 ⟨0, mem_univ _, le_rfl⟩)
  simp only [Fin.val_zero, Nat.cast_zero, zero_div, sub_zero]
  exact h0 0

/-- Exercise 7: `K_n^+ ≤ √n`. -/
theorem ksPlusMax_le_one {u : Fin (m + 1) → ℝ} (h0 : ∀ j, 0 ≤ u j) : ksPlusMax u ≤ 1 := by
  unfold ksPlusMax
  refine sup'_le _ _ fun j _ => ?_
  have hn : (0 : ℝ) < m + 1 := by positivity
  have hj : ((j : ℕ) : ℝ) + 1 ≤ m + 1 := by
    have := j.isLt
    exact_mod_cast this
  have : (((j : ℕ) : ℝ) + 1) / (m + 1) ≤ 1 := (div_le_one hn).2 hj
  linarith [h0 j]

/-- `K_n^- ≤ √n`. -/
theorem ksMinusMax_le_one {u : Fin (m + 1) → ℝ} (h1 : ∀ j, u j ≤ 1) : ksMinusMax u ≤ 1 := by
  unfold ksMinusMax
  refine sup'_le _ _ fun j _ => ?_
  have : 0 ≤ ((j : ℕ) : ℝ) / (m + 1) := by positivity
  linarith [h1 j]

/-- Using every observation twice leaves the empirical distribution function unchanged. -/
theorem empirical_append (x : Fin n → ℝ) : empirical (Fin.append x x) = empirical x := by
  funext t
  simp only [empirical, card_filter]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  push_cast
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (n : ℝ) ≠ 0 := by positivity
    field_simp

/-- Exercise 11: using every observation twice multiplies `K_n^+` by `√2`. -/
theorem ksPlusSup_append (F : ℝ → ℝ) (x : Fin n → ℝ) :
    ksPlusSup F (Fin.append x x) = √2 * ksPlusSup F x := by
  rw [ksPlusSup, ksPlusSup, empirical_append, ← mul_assoc, ← Real.sqrt_mul zero_le_two]
  congr 2
  push_cast
  ring

/-- Exercise 11: using every observation twice multiplies `K_n^-` by `√2`. -/
theorem ksMinusSup_append (F : ℝ → ℝ) (x : Fin n → ℝ) :
    ksMinusSup F (Fin.append x x) = √2 * ksMinusSup F x := by
  rw [ksMinusSup, ksMinusSup, empirical_append, ← mul_assoc, ← Real.sqrt_mul zero_le_two]
  congr 2
  push_cast
  ring

/-- Exercise 23(a): if the maximum in the first formula (13) is attained at the index `j`, then
`u j = F (X_j)` is the largest of the values `u i` with the same `⌊n u i⌋`. -/
theorem ksPlusMax_bucket {u : Fin (m + 1) → ℝ} (hu : Monotone u) {j : Fin (m + 1)}
    (hj : ksPlusMax u = (((j : ℕ) : ℝ) + 1) / (m + 1) - u j) {i : Fin (m + 1)}
    (hij : ⌊(m + 1 : ℝ) * u i⌋ = ⌊(m + 1 : ℝ) * u j⌋) : u i ≤ u j := by
  by_contra h
  push Not at h
  have hn : (0 : ℝ) < m + 1 := by positivity
  have hji : j < i := by
    by_contra h'
    push Not at h'
    exact absurd (hu h') (not_le.2 h)
  have hji' : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hji
  have hlt : (m + 1 : ℝ) * u i - (m + 1) * u j < 1 :=
    (abs_lt.1 (Int.abs_sub_lt_one_of_floor_eq_floor hij)).2
  have hle : (((i : ℕ) : ℝ) + 1) / (m + 1) - u i ≤ ksPlusMax u := by
    unfold ksPlusMax; exact (le_sup'_iff _).2 ⟨i, mem_univ _, le_rfl⟩
  rw [hj, div_sub' hn.ne', div_sub' hn.ne', div_le_div_iff_of_pos_right hn] at hle
  nlinarith

/-- A value of the first maximum (13) is found by bounding every term and exhibiting one term
equal to the bound. -/
theorem ksPlusMax_eq {u : Fin (m + 1) → ℝ} {v : ℝ}
    (hle : ∀ j : Fin (m + 1), (((j : ℕ) : ℝ) + 1) / (m + 1) - u j ≤ v) (j₀ : Fin (m + 1))
    (h : (((j₀ : ℕ) : ℝ) + 1) / (m + 1) - u j₀ = v) : ksPlusMax u = v := by
  unfold ksPlusMax
  refine le_antisymm (sup'_le _ _ fun j _ => hle j) ?_
  rw [← h]
  exact le_sup' (fun j : Fin (m + 1) => (((j : ℕ) : ℝ) + 1) / (m + 1) - u j) (mem_univ j₀)

/-- A value of the second maximum (13), found in the same way. -/
theorem ksMinusMax_eq {u : Fin (m + 1) → ℝ} {v : ℝ}
    (hle : ∀ j : Fin (m + 1), u j - ((j : ℕ) : ℝ) / (m + 1) ≤ v) (j₀ : Fin (m + 1))
    (h : u j₀ - ((j₀ : ℕ) : ℝ) / (m + 1) = v) : ksMinusMax u = v := by
  unfold ksMinusMax
  refine le_antisymm (sup'_le _ _ fun j _ => hle j) ?_
  rw [← h]
  exact le_sup' (fun j : Fin (m + 1) => u j - ((j : ℕ) : ℝ) / (m + 1)) (mem_univ j₀)

/-- The first maximum (13) of rational values, computed in `ℚ`. -/
theorem ksPlusMax_ratCast {r : Fin (m + 1) → ℚ} {v : ℚ}
    (hle : ∀ j : Fin (m + 1), (((j : ℕ) : ℚ) + 1) / (m + 1) - r j ≤ v) (j₀ : Fin (m + 1))
    (h : (((j₀ : ℕ) : ℚ) + 1) / (m + 1) - r j₀ = v) :
    ksPlusMax (fun j => (r j : ℝ)) = v := by
  refine ksPlusMax_eq (fun j => ?_) j₀ ?_
  · have := (Rat.cast_le (K := ℝ)).2 (hle j)
    push_cast at this
    exact_mod_cast this
  · have := congrArg (Rat.cast : ℚ → ℝ) h
    push_cast at this
    exact_mod_cast this

/-- The second maximum (13) of rational values, computed in `ℚ`. -/
theorem ksMinusMax_ratCast {r : Fin (m + 1) → ℚ} {v : ℚ}
    (hle : ∀ j : Fin (m + 1), r j - ((j : ℕ) : ℚ) / (m + 1) ≤ v) (j₀ : Fin (m + 1))
    (h : r j₀ - ((j₀ : ℕ) : ℚ) / (m + 1) = v) :
    ksMinusMax (fun j => (r j : ℝ)) = v := by
  refine ksMinusMax_eq (fun j => ?_) j₀ ?_
  · have := (Rat.cast_le (K := ℝ)).2 (hle j)
    push_cast at this
    exact_mod_cast this
  · have := congrArg (Rat.cast : ℚ → ℝ) h
    push_cast at this
    exact_mod_cast this

/-- The statistics (11) of a sample are the same after any reordering of the sample. -/
theorem ksPlusSup_comp_perm (F : ℝ → ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ksPlusSup F (x ∘ σ) = ksPlusSup F x := by
  rw [ksPlusSup, ksPlusSup, empirical_comp_perm]

theorem ksMinusSup_comp_perm (F : ℝ → ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ksMinusSup F (x ∘ σ) = ksMinusSup F x := by
  rw [ksMinusSup, ksMinusSup, empirical_comp_perm]

end KS

/-! ## The uniform distribution and the data of exercise 5 -/

/-- The uniform distribution function on `[0, 1]`, Fig. 3(b). -/
noncomputable def uniformCDF (t : ℝ) : ℝ := max 0 (min t 1)

theorem uniformCDF_monotone : Monotone uniformCDF :=
  fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

theorem uniformCDF_continuous : Continuous uniformCDF :=
  continuous_const.max (continuous_id.min continuous_const)

theorem uniformCDF_nonneg (t : ℝ) : 0 ≤ uniformCDF t := le_max_left _ _

theorem uniformCDF_le_one (t : ℝ) : uniformCDF t ≤ 1 :=
  max_le zero_le_one (min_le_right _ _)

theorem uniformCDF_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : uniformCDF t = t := by
  rw [uniformCDF, min_eq_left h1, max_eq_right h0]

/-- The twenty observations of exercise 5. -/
def ex5Sample : Fin 20 → ℚ :=
  ![0.414, 0.732, 0.236, 0.162, 0.259, 0.442, 0.189, 0.693, 0.098, 0.302,
    0.442, 0.434, 0.141, 0.017, 0.318, 0.869, 0.772, 0.678, 0.354, 0.718]

/-- The order that sorts the observations of exercise 5. -/
def ex5Order : Fin 20 → Fin 20 :=
  ![13, 8, 12, 3, 6, 2, 4, 9, 14, 18, 0, 11, 5, 10, 17, 7, 19, 1, 16, 15]

theorem ex5Order_bijective : Function.Bijective ex5Order := by decide +kernel

theorem ex5Sample_mem : ∀ i, 0 ≤ ex5Sample i ∧ ex5Sample i ≤ 1 := by decide +kernel

theorem ex5_sorted : Monotone fun j : Fin 20 => (ex5Sample (ex5Order j) : ℝ) := by
  have hq : ∀ i : Fin 19, ex5Sample (ex5Order (Fin.castSucc i)) ≤ ex5Sample (ex5Order i.succ) := by
    decide +kernel
  exact Fin.monotone_iff_le_succ.2 fun i => by exact_mod_cast hq i

theorem ex5_uniform :
    uniformCDF ∘ (fun j : Fin 20 => (ex5Sample (ex5Order j) : ℝ)) =
      fun j => (ex5Sample (ex5Order j) : ℝ) := by
  funext j
  have h := ex5Sample_mem (ex5Order j)
  have h0 : (0 : ℝ) ≤ ex5Sample (ex5Order j) := by exact_mod_cast h.1
  have h1 : (ex5Sample (ex5Order j) : ℝ) ≤ 1 := by exact_mod_cast h.2
  exact uniformCDF_of_mem h0 h1

theorem ex5_perm :
    (fun i => (ex5Sample i : ℝ)) ∘ (Equiv.ofBijective ex5Order ex5Order_bijective) =
      fun j => (ex5Sample (ex5Order j) : ℝ) := rfl

/-- Exercise 5: `K_20^+ = √20 · 0.258` for the data of the exercise. -/
theorem ksPlusSup_ex5 :
    ksPlusSup uniformCDF (fun i => (ex5Sample i : ℝ)) = √20 * (258 / 1000) := by
  rw [← ksPlusSup_comp_perm uniformCDF _ (Equiv.ofBijective ex5Order ex5Order_bijective),
    ex5_perm, ksPlusSup_eq ex5_sorted uniformCDF_monotone uniformCDF_nonneg uniformCDF_le_one,
    ksPlus, ex5_uniform]
  have hK : ksPlusMax (fun j : Fin 20 => (ex5Sample (ex5Order j) : ℝ)) = ((258 / 1000 : ℚ) : ℝ) :=
    ksPlusMax_ratCast (by decide +kernel) 13 (by decide +kernel)
  rw [hK]
  push_cast
  norm_num

/-- Exercise 5: `K_20^- = √20 · 0.048` for the data of the exercise. -/
theorem ksMinusSup_ex5 :
    ksMinusSup uniformCDF (fun i => (ex5Sample i : ℝ)) = √20 * (48 / 1000) := by
  rw [← ksMinusSup_comp_perm uniformCDF _ (Equiv.ofBijective ex5Order ex5Order_bijective),
    ex5_perm, ksMinusSup_eq ex5_sorted uniformCDF_monotone uniformCDF_continuous
      uniformCDF_nonneg uniformCDF_le_one, ksMinus, ex5_uniform]
  have hK : ksMinusMax (fun j : Fin 20 => (ex5Sample (ex5Order j) : ℝ)) = ((48 / 1000 : ℚ) : ℝ) :=
    ksMinusMax_ratCast (by decide +kernel) 1 (by decide +kernel)
  rw [hK]
  push_cast
  norm_num

end TAOCP.S3_3_1
