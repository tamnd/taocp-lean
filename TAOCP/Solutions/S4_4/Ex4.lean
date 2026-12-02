/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_4.Ex4

/-! # Exercise 4.4-4: a solution -/

namespace TAOCP.S4_4.Ex4

/-- The solution of exercise 4.4-4. -/
theorem solved : statement := by
  refine ⟨fun a k => ⟨a * 5 ^ k, k, ?_⟩, ?_⟩
  · push_cast
    rw [show (10 : ℚ) ^ k = 2 ^ k * 5 ^ k by rw [← mul_pow]; norm_num]
    field_simp
  intro b B hb hB
  have hbq : (b : ℚ) ≠ 0 := by positivity
  have hBq : (B : ℚ) ≠ 0 := by positivity
  constructor
  · intro h p hp hpb
    obtain ⟨a', j, e⟩ := h 1 1
    have hj : (B : ℚ) ^ j = a' * b := by
      field_simp at e
      push_cast at e
      linear_combination e
    have hj' : ((B ^ j : ℕ) : ℤ) = a' * b := by exact_mod_cast hj
    have hdvd : p ∣ B ^ j := by
      have : (b : ℤ) ∣ ((B ^ j : ℕ) : ℤ) := ⟨a', by rw [hj']; ring⟩
      exact dvd_trans hpb (by exact_mod_cast this)
    exact hp.dvd_of_dvd_pow hdvd
  · intro h
    have key : ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → p ∣ n → p ∣ B) → ∃ c, n ∣ B ^ c := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn hp
        by_cases h1 : n = 1
        · exact ⟨0, by simp [h1]⟩
        · have hmf := Nat.minFac_prime h1
          obtain ⟨n', hn'⟩ := Nat.minFac_dvd n
          have hn'pos : 0 < n' := by
            rcases Nat.eq_zero_or_pos n' with h0 | h0
            · simp [h0] at hn'; omega
            · exact h0
          have hlt : n' < n := by
            have := hmf.two_le
            nlinarith
          obtain ⟨c, hc⟩ := ih n' hlt hn'pos (fun p hpp hpd =>
            hp p hpp (hn' ▸ Dvd.dvd.mul_left hpd _))
          refine ⟨c + 1, ?_⟩
          rw [pow_succ, hn', mul_comm (Nat.minFac n)]
          exact mul_dvd_mul hc (hp _ hmf (Nat.minFac_dvd n))
    obtain ⟨c, q, hq⟩ := key b (by omega) h
    intro a k
    refine ⟨a * (q : ℤ) ^ k, c * k, ?_⟩
    have hq' : (B : ℚ) ^ c = b * q := by exact_mod_cast hq
    have hq0 : (q : ℚ) ≠ 0 := by
      rintro h0
      rw [h0, mul_zero] at hq'
      exact pow_ne_zero c hBq hq'
    push_cast
    rw [pow_mul, hq', mul_pow]
    field_simp

end TAOCP.S4_4.Ex4
