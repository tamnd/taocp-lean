/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Solutions.S1_2_6.Ex47
import TAOCP.Problems.S1_2_6.Ex53

/-! # Exercise 1.2.6-53: a solution -/

namespace TAOCP.S1_2_6.Ex53

open Finset

/-- The rule `(i + 1) C(s, i + 1) = (s - i) C(s, i)` for natural `i`. -/
theorem succ_mul_binom (s : ℝ) (i : ℕ) :
    ((i : ℝ) + 1) * binom s ((i : ℤ) + 1) = (s - i) * binom s i := by
  have e : ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, binom_eq_fallingPow_div, binom_eq_fallingPow_div, fallingPow_succ, Nat.factorial_succ]
  have h : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have h2 : (i : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp <;> ring

/-- The rule `j C(s, j) = (s - j + 1) C(s, j - 1)` for every integer `j`. -/
theorem int_mul_binom (s : ℝ) (j : ℤ) :
    (j : ℝ) * binom s j = (s - j + 1) * binom s (j - 1) := by
  rcases lt_trichotomy j 0 with hj | hj | hj
  · rw [binom_of_neg _ hj, binom_of_neg _ (by omega : j - 1 < 0)]; simp
  · subst hj; rw [binom_of_neg _ (by omega : (0 : ℤ) - 1 < 0)]; simp
  · obtain ⟨i, hi⟩ : ∃ i : ℕ, j = (i : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
    subst hi
    have h := succ_mul_binom s i
    rw [show (i : ℤ) + 1 - 1 = i by ring]
    push_cast
    rw [h]
    ring

namespace a

/-- The solution of exercise 1.2.6-53, part (a). -/
theorem solved : statement := by
  intro r s n m
  induction m with
  | zero =>
    have h1 := succ_mul_binom r 0
    simp only [Nat.cast_zero, zero_add, sub_zero, binom_zero_right, mul_one, one_mul] at h1
    simp [h1] <;> ring
  | succ m ih =>
    rw [sum_range_succ, ih]
    have A := int_mul_binom s (n - m)
    rw [show n - (m : ℤ) - 1 = n - ((m : ℤ) + 1) by ring] at A
    have B := succ_mul_binom r (m + 1)
    push_cast at A B ⊢
    linear_combination ((m : ℝ) + 1) * binom r ((m : ℤ) + 1) * A -
      ((n : ℝ) - m - 1) * binom s (n - ((m : ℤ) + 1)) * B

end a

/-- The falling power peeled from the front: `x^(j+1 falling) = x (x - 1)^(j falling)`. -/
theorem fallingPow_succ' (x : ℝ) (j : ℕ) : fallingPow x (j + 1) = x * fallingPow (x - 1) j := by
  induction j with
  | zero => rw [fallingPow_succ]; simp
  | succ j ih =>
    rw [fallingPow_succ, ih, fallingPow_succ]
    push_cast
    ring

/-- `C(1/2, j) (1 - 2j) = C(-1/2, j)` for natural `j`. -/
theorem binom_half (j : ℕ) : binom (1 / 2 : ℝ) j * (1 - 2 * j) = binom (-1 / 2 : ℝ) j := by
  rw [binom_eq_fallingPow_div, binom_eq_fallingPow_div]
  have h := fallingPow_succ' (1 / 2 : ℝ) j
  rw [fallingPow_succ, show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num] at h
  rw [div_mul_eq_mul_div]
  congr 1
  linear_combination 2 * h

/-- `C(2j, j)` as a real binomial coefficient. -/
theorem central (j : ℕ) : binom (2 * (j : ℝ)) (j : ℤ) = ((2 * j).choose j : ℝ) := by
  rw [show 2 * (j : ℝ) = ((2 * j : ℕ) : ℝ) by push_cast; ring, binom_natCast]

/-- `C(-1/2, j) = (-1/4) ^ j C(2j, j)`, from exercise 47. -/
theorem neg_half (j : ℕ) : binom (-1 / 2 : ℝ) j = (-1 / 4) ^ j * ((2 * j).choose j : ℝ) := by
  have h := Ex47.solved.2 j
  rw [Ex47.answer, zpow_natCast, Int.cast_natCast, central] at h
  exact h

/-- `C(2j, j) = (-4) ^ j C(-1/2, j)` for every integer `j`. -/
theorem central_eq (j : ℤ) : binom (2 * (j : ℝ)) j = (-4 : ℝ) ^ j * binom (-1 / 2 : ℝ) j := by
  rcases lt_or_ge j 0 with hj | hj
  · rw [binom_of_neg _ hj, binom_of_neg _ hj, mul_zero]
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    rw [Int.cast_natCast, central, neg_half, zpow_natCast, ← mul_assoc, ← mul_pow]
    norm_num

/-- `C(2k - 1, k) = C(2k, k) / 2` for `k ≥ 1`. -/
theorem odd_half (k : ℕ) (hk : 1 ≤ k) : binom (2 * (k : ℝ) - 1) k = ((2 * k).choose k : ℝ) / 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * ((j + 1 : ℕ) : ℝ) - 1 = ((2 * j + 1 : ℕ) : ℝ) by push_cast; ring, binom_natCast,
    show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.choose_succ_succ (2 * j + 1) j,
    Nat.choose_symm_half]
  push_cast
  ring

namespace b

/-- The solution of exercise 1.2.6-53, part (b), from part (a) with `r = 1/2` and `s = -1/2`. -/
theorem solved : statement := by
  intro n m hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hterm : ∀ k ∈ range (m + 1),
      binom (2 * (k : ℝ) - 1) k * binom (2 * (n : ℝ) - 2 * k) ((n : ℤ) - k) * (-1 / (2 * (k : ℝ) - 1)) =
        1 / 2 * (-4 : ℝ) ^ (n : ℤ) * (binom (1 / 2 : ℝ) k * binom (-1 / 2 : ℝ) ((n : ℤ) - k)) +
          if k = 0 then ((2 * n).choose n : ℝ) / 2 else 0 := by
    intro k _
    have hG := central_eq ((n : ℤ) - k)
    rw [show 2 * ((((n : ℤ) - k : ℤ)) : ℝ) = 2 * (n : ℝ) - 2 * k by push_cast; ring] at hG
    rw [hG]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [if_pos rfl]
      simp only [Nat.cast_zero, mul_zero, zero_sub, sub_zero, binom_zero_right]
      rw [neg_half, zpow_natCast]
      have h4 : (-4 : ℝ) ^ n * (-1 / 4) ^ n = 1 := by rw [← mul_pow]; norm_num
      linear_combination (((2 * n).choose n : ℝ) / 2) * h4
    · rw [if_neg (show k ≠ 0 by omega), add_zero, odd_half k hk]
      have e1 : (-4 : ℝ) ^ (n : ℤ) = (-4) ^ k * (-4) ^ ((n : ℤ) - k) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
        congr 1
        ring
      have hc : ((2 * k).choose k : ℝ) = (-4) ^ k * binom (1 / 2 : ℝ) k * (1 - 2 * k) := by
        rw [mul_assoc, binom_half, neg_half, ← mul_assoc, ← mul_pow]
        norm_num
      have hk2 : (2 * (k : ℝ) - 1) ≠ 0 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        intro h
        linarith
      rw [hc, e1]
      field_simp
      ring
  have hS : ∑ k ∈ range (m + 1), binom (1 / 2 : ℝ) k * binom (-1 / 2 : ℝ) ((n : ℤ) - k) =
      2 / n * (((m : ℝ) + 1) * ((n : ℝ) - m) * binom (1 / 2 : ℝ) ((m : ℤ) + 1) *
        binom (-1 / 2 : ℝ) ((n : ℤ) - m)) := by
    have ha := a.solved (1 / 2) (-1 / 2) n m
    rw [Int.cast_natCast] at ha
    have e : ∀ k ∈ range (m + 1),
        binom (1 / 2 : ℝ) k * binom (-1 / 2 : ℝ) ((n : ℤ) - k) * ((n : ℝ) * (1 / 2) - (1 / 2 + -1 / 2) * k) =
          (n / 2) * (binom (1 / 2 : ℝ) k * binom (-1 / 2 : ℝ) ((n : ℤ) - k)) := fun k _ => by ring
    rw [sum_congr rfl e, ← mul_sum] at ha
    rw [← ha, ← mul_assoc, show (2 : ℝ) / n * (n / 2) = 1 by field_simp, one_mul]
  have hB1 : binom (1 / 2 : ℝ) ((m : ℤ) + 1) * (-4) ^ (m + 1) * ((m : ℝ) + 1) =
      -2 * ((2 * m).choose m : ℝ) := by
    have h1 := binom_half (m + 1)
    rw [neg_half] at h1
    push_cast at h1
    have h2 := Nat.succ_mul_centralBinom_succ m
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h2
    have h2' : ((m : ℝ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℝ) =
        2 * (2 * m + 1) * ((2 * m).choose m : ℝ) := by exact_mod_cast h2
    have h3 : (-4 : ℝ) ^ (m + 1) * (-1 / 4) ^ (m + 1) = 1 := by rw [← mul_pow]; norm_num
    have hm1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have key : (2 * (m : ℝ) + 1) * (binom (1 / 2 : ℝ) ((m : ℤ) + 1) * (-4) ^ (m + 1) * ((m : ℝ) + 1) -
        -2 * ((2 * m).choose m : ℝ)) = 0 := by
      linear_combination (-((-4 : ℝ) ^ (m + 1) * ((m : ℝ) + 1))) * h1 -
        (((m : ℝ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℝ)) * h3 - h2'
    exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hm1)
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, sum_ite_eq', if_pos (mem_range.2 (Nat.succ_pos m)), hS,
    central m, central n,
    show 2 * (n : ℝ) - 2 * m = 2 * ((((n : ℤ) - m : ℤ)) : ℝ) by push_cast; ring, central_eq]
  have e2 : (-4 : ℝ) ^ (n : ℤ) = (-4) ^ (m + 1) * (-4) ^ ((n : ℤ) - m - 1) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1
    push_cast
    ring
  have e3 : (-4 : ℝ) ^ ((n : ℤ) - m) = (-4) ^ ((n : ℤ) - m - 1) * (-4) := by
    rw [← zpow_add_one₀ (by norm_num)]
    congr 1
    ring
  rw [e2, e3]
  linear_combination (((n : ℝ) - m) * (-4 : ℝ) ^ ((n : ℤ) - m - 1) * binom (-1 / 2 : ℝ) ((n : ℤ) - m) / n) * hB1

end b

end TAOCP.S1_2_6.Ex53
