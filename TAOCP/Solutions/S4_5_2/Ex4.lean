/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_5_2.Ex4

/-! # Exercise 4.5.2-4: a solution -/

namespace TAOCP.S4_5_2.Ex4

/-- The induction removes one common prime at a time and puts it into the divisor of `u` or of `v`
that does not already share it with the other. -/
theorem split_lcm (u : ℕ) : ∀ v : ℕ, 0 < u → 0 < v →
    ∃ u' v' : ℕ, u' ∣ u ∧ v' ∣ v ∧ Nat.Coprime u' v' ∧ u' * v' = Nat.lcm u v := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro v hu hv
    by_cases hg : Nat.gcd u v = 1
    · exact ⟨u, v, dvd_rfl, dvd_rfl, hg, (Nat.Coprime.lcm_eq_mul hg).symm⟩
    · obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
      obtain ⟨a, rfl⟩ := (Nat.dvd_gcd_iff.1 hpg).1
      obtain ⟨b, rfl⟩ := (Nat.dvd_gcd_iff.1 hpg).2
      have hp0 := hp.pos
      have ha : 0 < a := Nat.pos_of_mul_pos_left hu
      have hb : 0 < b := Nat.pos_of_mul_pos_left hv
      have hlt : a < p * a := by nlinarith [hp.two_le]
      obtain ⟨a', b', ha', hb', hc, he⟩ := ih a hlt b ha hb
      rw [Nat.lcm_mul_left]
      by_cases hpb : p ∣ b'
      · have hpa : ¬ p ∣ a' := fun h => hp.one_lt.ne' (Nat.eq_one_of_dvd_one
          (hc.gcd_eq_one ▸ Nat.dvd_gcd h hpb))
        refine ⟨a', p * b', ha'.trans (Dvd.intro_left _ rfl), mul_dvd_mul_left p hb', ?_, ?_⟩
        · exact Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd hp).2 hpa).symm hc
        · rw [← he]; ring
      · refine ⟨p * a', b', mul_dvd_mul_left p ha', hb'.trans (Dvd.intro_left _ rfl), ?_, ?_⟩
        · exact Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hp).2 hpb) hc
        · rw [← he]; ring

/-- The solution of exercise 4.5.2-4. -/
theorem solved : statement := fun u v hu hv => split_lcm u v hu hv

end TAOCP.S4_5_2.Ex4
