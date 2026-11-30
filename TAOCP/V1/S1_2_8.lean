/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic
import TAOCP.Notation.Fibonacci

/-!
# Section 1.2.8: Fibonacci numbers

The numbers `F_n` are `Nat.fib n` of Mathlib. The golden ratio `φ` and its conjugate `φ̂ = 1 - φ` are `Real.goldenRatio` and `Real.goldenConj`. This file states the numbered equations of the section as theorems about these objects. Where the book writes `F_{n-1}` or `F_{m-1}` for a positive index, the statement shifts the index by one, so no subtraction on `ℕ` occurs.
-/

open Real

namespace TAOCP.S1_2_8

theorem fib_rec (n : ℕ) : Nat.fib (n + 2) = Nat.fib (n + 1) + Nat.fib n := by
  rw [Nat.fib_add_two]; ring

/-- Eq. (2) of Section 1.2.8: the start values and the recurrence of the Fibonacci numbers. -/
theorem eq2 :
    Nat.fib 0 = 0 ∧ Nat.fib 1 = 1 ∧ ∀ n : ℕ, Nat.fib (n + 2) = Nat.fib (n + 1) + Nat.fib n :=
  ⟨Nat.fib_zero, Nat.fib_one, fun n => fib_rec n⟩

/-- Eq. (1) of Section 1.2.8: the first ten Fibonacci numbers. -/
theorem eq1 : (List.range 10).map Nat.fib = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34] := by decide

/-- Eq. (3) of Section 1.2.8: the golden ratio is `(1 + √5) / 2`. -/
theorem eq3 : goldenRatio = (1 + √5) / 2 := rfl

/-- The golden ratio satisfies `φ^2 = φ + 1`. -/
theorem phi_sq : goldenRatio ^ 2 = goldenRatio + 1 := goldenRatio_sq

/-- Section 1.2.1 and Section 1.2.8: `φ^(n-2) ≤ F_n ≤ φ^(n-1)` for `n ≥ 1`, with the index shifted by two. -/
theorem fib_bounds (n : ℕ) :
    goldenRatio ^ n ≤ (Nat.fib (n + 2) : ℝ) ∧ (Nat.fib (n + 2) : ℝ) ≤ goldenRatio ^ (n + 1) := by
  have hg : goldenRatio ^ 2 = goldenRatio + 1 := goldenRatio_sq
  have key : ∀ n : ℕ, (goldenRatio ^ n ≤ (Nat.fib (n + 2) : ℝ) ∧
      (Nat.fib (n + 2) : ℝ) ≤ goldenRatio ^ (n + 1)) ∧
      (goldenRatio ^ (n + 1) ≤ (Nat.fib (n + 3) : ℝ) ∧
      (Nat.fib (n + 3) : ℝ) ≤ goldenRatio ^ (n + 2)) := by
    intro n
    induction n with
    | zero =>
      have h1 := one_lt_goldenRatio
      have h2 := goldenRatio_lt_two
      have f2 : Nat.fib 2 = 1 := by decide
      have f3 : Nat.fib 3 = 2 := by decide
      simp only [zero_add, f2, f3, pow_zero, pow_one]
      push_cast
      refine ⟨⟨le_rfl, h1.le⟩, ⟨h2.le, by nlinarith⟩⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e : Nat.fib (k + 1 + 3) = Nat.fib (k + 3) + Nat.fib (k + 2) := fib_rec _
      have e2 : goldenRatio ^ (k + 1 + 1) = goldenRatio ^ k * (goldenRatio + 1) := by
        rw [← hg]; ring
      have e3 : goldenRatio ^ (k + 1 + 2) = goldenRatio ^ (k + 1) * (goldenRatio + 1) := by
        rw [← hg]; ring
      push_cast [e]
      constructor
      · rw [e2]; nlinarith [ih.1.1, ih.2.1, pow_succ goldenRatio k]
      · rw [e3]; nlinarith [ih.1.2, ih.2.2, pow_succ goldenRatio (k + 1)]
  exact (key n).1

/-- Eq. (4) of Section 1.2.8, Cassini's identity: `F_{n+1} F_{n-1} - F_n^2 = (-1)^n` for `n ≥ 1`. The index is shifted, so `n + 1` stands for the book's `n`. -/
theorem eq4 (n : ℕ) :
    (Nat.fib (n + 2) : ℤ) * Nat.fib n - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have e : Nat.fib (k + 3) = Nat.fib (k + 2) + Nat.fib (k + 1) := fib_rec _
    have e' : Nat.fib (k + 2) = Nat.fib (k + 1) + Nat.fib k := fib_rec _
    rw [e, e', pow_succ (-1 : ℤ) (k + 1)]
    have e'' : (Nat.fib (k + 2) : ℤ) = Nat.fib (k + 1) + Nat.fib k := by exact_mod_cast e'
    push_cast at ih ⊢
    rw [e''] at ih
    linear_combination (-1) * ih

/-- Eq. (5) of Section 1.2.8: the matrix form, with the exponent `n + 1` for the book's `n`. -/
theorem eq5 (n : ℕ) :
    (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℕ) ^ (n + 1) =
      !![Nat.fib (n + 2), Nat.fib (n + 1); Nat.fib (n + 1), Nat.fib n] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two] <;> ring

/-- Eq. (6) of Section 1.2.8: `F_{n+m} = F_m F_{n+1} + F_{m-1} F_n` for `m ≥ 1`, with `m + 1` for the book's `m`. -/
theorem eq6 (n m : ℕ) :
    Nat.fib (n + (m + 1)) = Nat.fib (m + 1) * Nat.fib (n + 1) + Nat.fib m * Nat.fib n := by
  rw [← add_assoc, Nat.fib_add]; ring

/-- Eq. (7) of Section 1.2.8, Lucas's theorem: `gcd (F_m, F_n) = F_(gcd m n)`. -/
theorem eq7 (m n : ℕ) : Nat.gcd (Nat.fib m) (Nat.fib n) = Nat.fib (Nat.gcd m n) :=
  (Nat.fib_gcd m n).symm

/-- Theorem A of Section 1.2.8: a number divides both `F_m` and `F_n` if and only if it divides `F_(gcd m n)`. -/
theorem theoremA (d m n : ℕ) :
    (d ∣ Nat.fib m ∧ d ∣ Nat.fib n) ↔ d ∣ Nat.fib (Nat.gcd m n) := by
  rw [Nat.fib_gcd, Nat.dvd_gcd_iff]

/-- Eq. (8) of Section 1.2.8: `d` divides `F_m` and `F_n` if and only if it divides `F_{m+n}` and `F_n`. -/
theorem eq8 (d m n : ℕ) :
    (d ∣ Nat.fib m ∧ d ∣ Nat.fib n) ↔ (d ∣ Nat.fib (m + n) ∧ d ∣ Nat.fib n) := by
  rw [theoremA, theoremA]
  simp [Nat.gcd_add_self_left]

/-- Eq. (9) of Section 1.2.8: `d` divides `F_(m mod n)` and `F_n` if and only if it divides `F_m` and `F_n`. -/
theorem eq9 (d m n : ℕ) :
    (d ∣ Nat.fib (m % n) ∧ d ∣ Nat.fib n) ↔ (d ∣ Nat.fib m ∧ d ∣ Nat.fib n) := by
  rw [theoremA, theoremA]
  have : Nat.gcd (m % n) n = Nat.gcd m n := by
    rw [Nat.gcd_comm m n, Nat.gcd_rec n m]
  rw [this]

/-- Eq. (10) and Eq. (11) of Section 1.2.8: the generating function `G(z) = ∑ F_n z^n` satisfies `(1 - z - z^2) G(z) = z`, so `G(z) = z / (1 - z - z^2)`. -/
theorem eq11 :
    (PowerSeries.mk fun n => (Nat.fib n : ℚ)) * (1 - PowerSeries.X - PowerSeries.X ^ 2) =
      PowerSeries.X := by
  ext n
  have : (PowerSeries.mk fun n => (Nat.fib n : ℚ)) * (1 - PowerSeries.X - PowerSeries.X ^ 2) =
      (PowerSeries.mk fun n => (Nat.fib n : ℚ)) -
        (PowerSeries.mk fun n => (Nat.fib n : ℚ)) * PowerSeries.X ^ 1 -
        (PowerSeries.mk fun n => (Nat.fib n : ℚ)) * PowerSeries.X ^ 2 := by ring
  rw [this]
  simp only [map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk, PowerSeries.coeff_X]
  rcases n with _ | _ | n
  · simp
  · simp
  ·     simp [fib_rec n]

/-- Eq. (13) of Section 1.2.8: `φ̂ = 1 - φ = (1 - √5) / 2`. -/
theorem eq13 : goldenConj = 1 - goldenRatio ∧ goldenConj = (1 - √5) / 2 := by
  refine ⟨?_, rfl⟩
  rw [goldenRatio, goldenConj]; ring

/-- Eq. (14) of Section 1.2.8: `F_n = (φ^n - φ̂^n) / √5`. -/
theorem eq14 (n : ℕ) : (Nat.fib n : ℝ) = (goldenRatio ^ n - goldenConj ^ n) / √5 :=
  Real.coe_fib_eq n

/-- Eq. (15) of Section 1.2.8: `F_n` is `φ^n / √5` rounded to the nearest integer. -/
theorem eq15 (n : ℕ) : round (goldenRatio ^ n / √5) = Nat.fib n := by
  rw [round_eq_iff]
  have h5 : (2 : ℝ) < √5 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : (0 : ℝ) < √5 := by linarith
  have hx : goldenRatio ^ n / √5 = Nat.fib n + goldenConj ^ n / √5 := by
    rw [eq14]; field_simp; ring
  have hab : |goldenConj ^ n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨by linarith [neg_one_lt_goldenConj], by linarith [goldenConj_neg]⟩)
  have h1 := (abs_le.1 hab)
  rw [hx]
  push_cast
  have h6 : |goldenConj ^ n / √5| < 1 / 2 := by
    rw [abs_div, abs_of_pos hpos, div_lt_div_iff₀ hpos (by norm_num)]
    nlinarith
  have := abs_lt.1 h6
  constructor <;> linarith [this.1, this.2]

/-- The sum of `φ^k φ̂^(n-k)` for `k` from `0` to `n` is `F_{n+1}`. -/
theorem sum_phi_mul_conj (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), goldenRatio ^ k * goldenConj ^ (n - k) = Nat.fib (n + 1) := by
  have g := geom_sum₂_mul goldenRatio goldenConj (n + 1)
  have h5 : goldenRatio - goldenConj = √5 := goldenRatio_sub_goldenConj
  have hpos : (0 : ℝ) < √5 := Real.sqrt_pos.2 (by norm_num)
  simp only [Nat.add_sub_cancel] at g
  rw [h5] at g
  rw [eq14 (n + 1), eq_div_iff hpos.ne']
  exact g

/-- Eq. (17) of Section 1.2.8: the convolution of the Fibonacci numbers, in terms of `φ`. The index `n - k` is a natural subtraction with `k ≤ n`, so it does not truncate. -/
theorem eq17 (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.fib k : ℝ) * Nat.fib (n - k) =
      ((n + 1) * (goldenRatio ^ n + goldenConj ^ n) - 2 * Nat.fib (n + 1)) / 5 := by
  have hs : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < √5 := Real.sqrt_pos.2 (by norm_num)
  have g1 := sum_phi_mul_conj n
  have g2 : ∑ k ∈ Finset.range (n + 1), goldenConj ^ k * goldenRatio ^ (n - k) =
      Nat.fib (n + 1) := by
    rw [← g1, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have := Finset.mem_range.1 hk
    rw [mul_comm]
    congr 2
    omega
  have term : ∀ k ∈ Finset.range (n + 1), (Nat.fib k : ℝ) * Nat.fib (n - k) =
      (goldenRatio ^ n + goldenConj ^ n - goldenRatio ^ k * goldenConj ^ (n - k) -
        goldenConj ^ k * goldenRatio ^ (n - k)) / 5 := by
    intro k hk
    have hk' : k ≤ n := by have := Finset.mem_range.1 hk; omega
    have e1 : goldenRatio ^ n = goldenRatio ^ k * goldenRatio ^ (n - k) := by
      rw [← pow_add]; congr 1; omega
    have e2 : goldenConj ^ n = goldenConj ^ k * goldenConj ^ (n - k) := by
      rw [← pow_add]; congr 1; omega
    rw [eq14 k, eq14 (n - k), e1, e2]
    field_simp
    rw [hs]
    ring
  rw [Finset.sum_congr rfl term, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    g1, g2]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

end TAOCP.S1_2_8
