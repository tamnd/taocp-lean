/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex20

/-! # Exercise 1.2.6-20: a solution -/

namespace TAOCP.S1_2_6.Ex20

theorem sum_choose_succ (s n : ℕ) (h : s ≤ n) : Nat.choose s n = Nat.choose (s + 1) (n + 1) := by
  rcases h.lt_or_eq with h | rfl
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
  · simp

theorem hockey (s n : ℕ) (h : s ≤ n) : ∀ N : ℕ,
    ∑ k ∈ Finset.range (N + 1), Nat.choose (s + k) n = Nat.choose (s + N + 1) (n + 1)
  | 0 => by simpa using sum_choose_succ s n h
  | N + 1 => by
    rw [Finset.sum_range_succ, hockey s n h N]
    show _ + Nat.choose (s + N + 1) n = Nat.choose (s + N + 1 + 1) (n + 1)
    rw [Nat.choose_succ_succ (s + N + 1) n, add_comm]

theorem nat25 (s n : ℕ) (h : s ≤ n) : ∀ (r m : ℕ),
    ∑ k ∈ Finset.range (r + 1), Nat.choose (r - k) m * Nat.choose (s + k) n =
      Nat.choose (r + s + 1) (m + n + 1)
  | r, 0 => by
    simp only [Nat.choose_zero_right, one_mul, zero_add]
    rw [hockey s n h r]
    ring_nf
  | 0, m + 1 => by
    simp only [zero_add, Finset.sum_range_one, Nat.sub_zero, Nat.choose_zero_succ, zero_mul]
    rw [Nat.choose_eq_zero_of_lt (by omega)]
  | r + 1, m + 1 => by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.choose_zero_succ, zero_mul, add_zero]
    have e : ∀ k ∈ Finset.range (r + 1), Nat.choose (r + 1 - k) (m + 1) * Nat.choose (s + k) n =
        Nat.choose (r - k) m * Nat.choose (s + k) n + Nat.choose (r - k) (m + 1) * Nat.choose (s + k) n := by
      intro k hk
      have : r + 1 - k = (r - k) + 1 := by have := Finset.mem_range.1 hk; omega
      rw [this, Nat.choose_succ_succ, add_mul]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, nat25 s n h r m, nat25 s n h r (m + 1)]
    rw [show r + 1 + s + 1 = (r + s + 1) + 1 by ring, show m + 1 + n + 1 = (m + n + 1) + 1 by ring,
      Nat.choose_succ_succ (r + s + 1) (m + n + 1)]

namespace b'

theorem solved : b.statement := by
  intro r m n s hs
  have e : ∀ k ∈ Finset.range (r + 1),
      binom ((r : ℝ) - k) (m : ℤ) * binom ((s : ℝ) + k) (n : ℤ) =
        ((Nat.choose (r - k) m * Nat.choose (s + k) n : ℕ) : ℝ) := by
    intro k hk
    have hk' : k ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have e1 : (r : ℝ) - k = ((r - k : ℕ) : ℝ) := by rw [Nat.cast_sub hk']
    have e2 : (s : ℝ) + k = ((s + k : ℕ) : ℝ) := by push_cast; ring
    rw [e1, e2, binom_natCast, binom_natCast]
    push_cast
    ring
  rw [Finset.sum_congr rfl e, ← Nat.cast_sum, nat25 s n hs r m]
  have e3 : (r : ℝ) + s + 1 = ((r + s + 1 : ℕ) : ℝ) := by push_cast; ring
  have e4 : (m : ℤ) + n + 1 = ((m + n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e3, e4, binom_natCast]

end b'

end TAOCP.S1_2_6.Ex20
