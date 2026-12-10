/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.V2.S4_5_4
import TAOCP.Problems.S4_5_4.Ex10

/-! # Exercise 4.5.4-10: a solution

Each `x_p` is a unit modulo `n`, and its order is divided by the full power
of `p` in `n - 1` (`pow_factorization_dvd_orderOf`). These orders divide
`φ(n)`, so `n - 1 ∣ φ(n)`. As `φ(n) < n`, this forces `φ(n) = n - 1`, which
holds only for primes.
-/

namespace TAOCP.S4_5_4.Ex10

/-- The solution of exercise 4.5.4-10. -/
theorem solved : statement := by
  intro n h
  by_cases hn : n ≤ 1
  · obtain ⟨x, h1, h2⟩ := h 2 Nat.prime_two (by rw [Nat.sub_eq_zero_of_le hn]; exact dvd_zero 2)
    interval_cases n <;> simp_all
  rw [not_le] at hn
  have : NeZero n := ⟨by omega⟩
  have hpos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have hdvd : n - 1 ∣ n.totient := by
    apply TAOCP.S4_5_4.dvd_of_forall_prime_pow (by omega) hpos.ne'
    intro p hp hpm
    obtain ⟨x, h1, h2⟩ := h p hp hpm
    have hcop : Nat.Coprime x n := by
      have hg : Nat.gcd x n ∣ x ^ (n - 1) % n :=
        (Nat.dvd_mod_iff (Nat.gcd_dvd_right x n)).mpr
          (dvd_pow (Nat.gcd_dvd_left x n) (by omega))
      rw [h2] at hg
      exact Nat.dvd_one.mp hg
    set u := ZMod.unitOfCoprime x hcop
    have key : ∀ k, u ^ k = 1 ↔ x ^ k % n = 1 := by
      intro k
      rw [Units.ext_iff, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one,
        ← Nat.cast_pow, ← (Nat.cast_one (R := ZMod n)), ZMod.natCast_eq_natCast_iff',
        Nat.mod_eq_of_lt hn]
    have ho := TAOCP.S4_5_4.pow_factorization_dvd_orderOf hp hpm (by omega) ((key _).mpr h2)
      (fun hu => h1 ((key _).mp hu))
    refine ho.trans ((orderOf_dvd_card).trans ?_)
    rw [ZMod.card_units_eq_totient]
  have hle := Nat.le_of_dvd hpos hdvd
  have hlt := Nat.totient_lt n hn
  exact (Nat.totient_eq_iff_prime (by omega)).mp (by omega)

end TAOCP.S4_5_4.Ex10
