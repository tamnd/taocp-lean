/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.V2.S4_5_4
import TAOCP.Problems.S4_5_4.Ex19

/-! # Exercise 4.5.4-19: a solution

Take `M = 2^D - 1`. For an odd prime `p` with `p - 1 ∣ D`, Fermat's theorem
gives `2^(p-1) ≡ 1`, hence `2^D ≡ 1` modulo `p`.
-/

namespace TAOCP.S4_5_4.Ex19

/-- The solution of exercise 4.5.4-19. -/
theorem solved : statement := by
  intro D hD
  refine ⟨?_, fun p hp hp2 hdvd => ?_⟩
  · have := Nat.one_lt_two_pow (show D ≠ 0 by omega)
    unfold answer
    omega
  · have h2 : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    have hf := fermat_little hp h2
    obtain ⟨k, rfl⟩ := hdvd
    apply Nat.dvd_of_mod_eq_zero
    apply Nat.sub_mod_eq_zero_of_mod_eq
    rw [pow_mul, Nat.pow_mod, hf, one_pow]

end TAOCP.S4_5_4.Ex19
