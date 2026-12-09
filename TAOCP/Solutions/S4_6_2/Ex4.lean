/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_6_2
import TAOCP.Problems.S4_6_2.Ex4

/-!
# Solution of Exercise 4.6.2-4

Since `x ^ (p ^ n) - x` is the product of the monic irreducibles whose degree divides `n`,
comparing degrees gives `∑_{d ∣ n} d a_{dp} = p ^ n` (`sum_divisors_mul_numIrred`), and Möbius
inversion gives the coefficient formula (`mul_numIrred_eq`).

For the limit, the same identity gives `n a_{np} ≤ p ^ n`, and the proper divisors `d` of `n`
satisfy `d ≤ n / 2`, so `p ^ n - n a_{np} ≤ ∑_{d ≤ n/2} p ^ d ≤ 2 p ^ (n / 2) ≤ 2 p ^ n / p`.
Hence `|a_{np} / p ^ n - 1 / n| ≤ 2 / p`, which tends to `0`.
-/

namespace TAOCP.S4_6_2.Ex4

open Polynomial TAOCP.S4_6_2

/-- For `p ≥ 2`, `1 + p + ... + p ^ m ≤ 2 p ^ m`. -/
theorem sum_range_pow_le {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    ∑ d ∈ Finset.range (m + 1), p ^ d ≤ 2 * p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [Nat.one_le_pow m p (by omega)]

/-- A proper divisor of `n` is at most `n / 2`. -/
theorem le_half_of_mem_properDivisors {n d : ℕ} (hd : d ∈ n.properDivisors) : d ≤ n / 2 := by
  rw [Nat.mem_properDivisors] at hd
  obtain ⟨⟨k, hk⟩, hlt⟩ := hd
  rw [Nat.le_div_iff_mul_le two_pos]
  rcases k with _ | _ | k
  · omega
  · omega
  · rw [hk]
    nlinarith

/-- The two bounds `n a_n ≤ p ^ n ≤ n a_n + 2 p ^ (n / 2)`. -/
theorem bounds {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    n * numIrred p n ≤ p ^ n ∧ p ^ n ≤ n * numIrred p n + 2 * p ^ (n / 2) := by
  have hle : ∀ d, 0 < d → d * numIrred p d ≤ p ^ d := by
    intro d hd
    rw [← sum_divisors_mul_numIrred (p := p) hd]
    exact Finset.single_le_sum (f := fun e => e * numIrred p e) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self d hd.ne')
  refine ⟨hle n hn, ?_⟩
  have hsum := sum_divisors_mul_numIrred (p := p) hn
  rw [← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons] at hsum
  have hprop : ∑ d ∈ n.properDivisors, d * numIrred p d ≤ 2 * p ^ (n / 2) := by
    calc ∑ d ∈ n.properDivisors, d * numIrred p d
        ≤ ∑ d ∈ n.properDivisors, p ^ d :=
          Finset.sum_le_sum fun d hd => hle d (Nat.pos_of_mem_properDivisors hd)
      _ ≤ ∑ d ∈ Finset.range (n / 2 + 1), p ^ d := by
          apply Finset.sum_le_sum_of_subset
          intro d hd
          exact Finset.mem_range.2 (Nat.lt_succ_of_le (le_half_of_mem_properDivisors hd))
      _ ≤ 2 * p ^ (n / 2) := sum_range_pow_le (Fact.out : p.Prime).two_le _
  omega

theorem solved : statement := by
  refine ⟨fun p n hp hn => ?_, fun n hn ε hε => ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    exact mul_numIrred_eq hn
  · refine ⟨⌈2 / ε⌉₊ + 1, fun p hp hP => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨h1, h2⟩ := bounds (p := p) hn
    have h3 : p ^ (n / 2) * p ≤ p ^ n := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right hp.pos (by omega)
    have ha : a n p = numIrred p n := rfl
    rw [ha]
    set A := numIrred p n
    have r1 : (n : ℝ) * A ≤ (p : ℝ) ^ n := by exact_mod_cast h1
    have r2 : (p : ℝ) ^ n ≤ n * A + 2 * (p : ℝ) ^ (n / 2) := by exact_mod_cast h2
    have r3 : (p : ℝ) ^ (n / 2) * p ≤ (p : ℝ) ^ n := by exact_mod_cast h3
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hpn : (0 : ℝ) < (p : ℝ) ^ n := by positivity
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hP' : 2 / ε < p := by
      have := Nat.le_ceil (2 / ε)
      have hPp : ((⌈2 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hP
      push_cast at hPp
      linarith
    have h2p : 2 / (p : ℝ) < ε := by
      rw [div_lt_iff₀ hp0]
      rw [div_lt_iff₀ hε] at hP'
      linarith
    rw [abs_sub_lt_iff]
    constructor
    · have : (A : ℝ) / (p : ℝ) ^ n ≤ 1 / n := by
        rw [div_le_div_iff₀ hpn hn0]
        linarith
      linarith
    · have key : 1 / (n : ℝ) - A / (p : ℝ) ^ n ≤ 2 / p := by
        rw [div_sub_div _ _ hn0.ne' hpn.ne', div_le_div_iff₀ (by positivity) hp0]
        nlinarith [mul_le_mul_of_nonneg_right r2 hp0.le, mul_le_mul_of_nonneg_right hn1 hpn.le]
      linarith

end TAOCP.S4_6_2.Ex4
