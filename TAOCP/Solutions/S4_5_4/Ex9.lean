/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S4_5_4.Ex9

/-! # Exercise 4.5.4-9: a solution

Since `λ(n) ∣ n - 1`, every `x` prime to `n` has `x^(n-1) ≡ 1`, and `n` is
not prime because `λ(p) = p - 1` for a prime `p`. So `n` is a Carmichael
number, and Mathlib's proof of Korselt's criterion shows that it is
squarefree with at least three prime factors.
-/

namespace TAOCP.S4_5_4.Ex9

open ArithmeticFunction

/-- The solution of exercise 4.5.4-9. -/
theorem solved : statement := by
  intro n _ hn hdvd hne
  have hc : n.IsCarmichael := by
    refine ⟨by omega, fun hp => hne (carmichael_of_prime hp), fun b hb => ?_⟩
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [Nat.coprime_zero_left] at hb
      omega
    obtain ⟨d, hd⟩ := hdvd
    rw [Nat.probablePrime_iff_zmod_one n hb0, ← ZMod.coe_unitOfCoprime b hb,
      ← Units.val_pow_eq_pow_val, hd, pow_mul, pow_carmichael, one_pow, Units.val_one]
  exact ⟨hc.squarefree, hc.three_le_card_primeFactors⟩

end TAOCP.S4_5_4.Ex9
