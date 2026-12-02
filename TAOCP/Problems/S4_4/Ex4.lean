/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.4-4 [M21]

Part (a): every number `a / 2 ^ k` with a terminating binary form has a terminating decimal form, that is, it is `a' / 10 ^ j` for integers `a'` and `j`. Part (b): for radices `b, B ≥ 2`, every terminating radix-`b` number is terminating in radix `B` exactly when every prime divisor of `b` divides `B`. A terminating radix-`b` number is `a / b ^ k` with `a` an integer.

Kind: K1 for each part.
-/

namespace TAOCP.S4_4.Ex4

def statement : Prop :=
  (∀ (a : ℤ) (k : ℕ), ∃ (a' : ℤ) (j : ℕ), (a : ℚ) / 2 ^ k = a' / 10 ^ j) ∧
  ∀ b B : ℕ, 2 ≤ b → 2 ≤ B →
    ((∀ (a : ℤ) (k : ℕ), ∃ (a' : ℤ) (j : ℕ), (a : ℚ) / (b : ℚ) ^ k = a' / (B : ℚ) ^ j) ↔
      ∀ p : ℕ, p.Prime → p ∣ b → p ∣ B)

end TAOCP.S4_4.Ex4
