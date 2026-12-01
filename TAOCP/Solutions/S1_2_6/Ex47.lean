/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex47

/-! # Exercise 1.2.6-47: a solution -/

namespace TAOCP.S1_2_6.Ex47

open Finset

theorem falling_add (x : ℝ) (a b : ℕ) :
    fallingPow x (a + b) = fallingPow x a * fallingPow (x - a) b := by
  induction b with
  | zero => simp [fallingPow_zero]
  | succ b ih =>
    rw [← add_assoc, fallingPow_succ, ih, fallingPow_succ]
    push_cast
    ring

theorem falling_double (r : ℝ) (n : ℕ) :
    fallingPow (2 * r) (2 * n) = 4 ^ n * (fallingPow r n * fallingPow (r - 1 / 2) n) := by
  induction n with
  | zero => simp [fallingPow_zero]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, fallingPow_succ, fallingPow_succ, ih,
      fallingPow_succ, fallingPow_succ]
    push_cast
    ring

theorem nat_case (r : ℝ) (n : ℕ) :
    binom r n * binom (r - 1 / 2) n = binom (2 * r) n * binom (2 * r - n) n / 4 ^ n ∧
      binom (2 * r) n * binom (2 * r - n) n / 4 ^ n =
        binom (2 * r) ((2 * n : ℕ) : ℤ) * binom (2 * (n : ℝ)) n / 4 ^ n := by
  have hf : ∀ (x : ℝ) (m : ℕ), binom x m = fallingPow x m / m.factorial :=
    fun x m => binom_eq_fallingPow_div x m
  have key : fallingPow (2 * r) n * fallingPow (2 * r - n) n =
      4 ^ n * (fallingPow r n * fallingPow (r - 1 / 2) n) := by
    rw [← falling_add, ← two_mul, falling_double]
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn2 : ((2 * n).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  constructor
  · rw [hf, hf, hf, hf, div_mul_div_comm, div_mul_div_comm, key]
    field_simp
  · congr 1
    have hc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at hc
    have hc' : ((2 * n).choose n : ℝ) * n.factorial * n.factorial = (2 * n).factorial := by
      exact_mod_cast hc
    have hC : ((2 * n).choose n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : n ≤ 2 * n)).ne'
    have h2n : binom (2 * (n : ℝ)) n = ((2 * n).choose n : ℝ) := by
      rw [show 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring, binom_natCast]
    have hfa : fallingPow (2 * r) (2 * n) = fallingPow (2 * r) n * fallingPow (2 * r - n) n := by
      have := falling_add (2 * r) n n
      rwa [← two_mul] at this
    rw [hf (2 * r) n, hf (2 * r - n) n, hf (2 * r) (2 * n), h2n, hfa, ← hc']
    field_simp

/-- The solution of exercise 1.2.6-47. -/
theorem solved : statement := by
  have main : ∀ (r : ℝ) (k : ℤ),
      binom r k * binom (r - 1 / 2) k = binom (2 * r) k * binom (2 * r - k) k / 4 ^ k ∧
        binom (2 * r) k * binom (2 * r - k) k / 4 ^ k =
          binom (2 * r) (2 * k) * binom (2 * (k : ℝ)) k / 4 ^ k := by
    intro r k
    rcases lt_or_ge k 0 with hk | hk
    · have h2 : 2 * k < 0 := by omega
      simp [binom_of_neg, hk, h2]
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      have h := nat_case r n
      simp only [Int.cast_natCast, zpow_natCast]
      rw [show (2 : ℤ) * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring]
      exact h
  refine ⟨main, ?_⟩
  intro k
  have h := (main (-1 / 2) k)
  rw [h.1, h.2]
  rw [show 2 * (-1 / 2 : ℝ) = -1 by norm_num, answer]
  rcases lt_or_ge k 0 with hk | hk
  · rw [binom_of_neg _ (by omega : 2 * k < 0), binom_of_neg _ hk]
    simp
  · have h1 : binom (-1 : ℝ) (2 * k) = 1 := by
      rw [eq17 (-1 : ℝ) (2 * k)]
      have e : (((2 * k : ℤ) : ℝ) - -1 - 1) = ((2 * k : ℤ) : ℝ) := by ring
      rw [e]
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ 2 * k)
      rw [hn, Int.cast_natCast, binom_natCast, Nat.choose_self, zpow_natCast, Even.neg_one_pow]
      · simp
      · have : (n : ℤ) = 2 * k := hn.symm
        exact ⟨k.toNat, by omega⟩
    rw [h1]
    simp
