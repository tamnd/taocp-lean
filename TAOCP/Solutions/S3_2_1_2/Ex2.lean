/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_2_1_2.Ex2

/-! # Exercise 3.2.1.2-2: a solution -/

namespace TAOCP.S3_2_1_2.Ex2

/-- The solution of exercise 3.2.1.2-2. -/
theorem solved : statement := by
  intro e a c x₀ hx hc ha
  refine TAOCP.S3_2_1_2.lcgPeriod_eq_of_conditions _ _ _ _ (by positivity) hx ?_
  refine ⟨?_, ?_, ?_⟩
  · have h2 : Nat.Coprime 2 c := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
    exact Nat.Coprime.pow_right e h2.symm
  · intro p hp hpd
    have h : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hpd)
    subst h
    unfold Nat.ModEq
    omega
  · intro _
    unfold Nat.ModEq
    omega

end TAOCP.S3_2_1_2.Ex2
