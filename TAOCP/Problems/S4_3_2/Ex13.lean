/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.3.2-13 [M25]

An automorph of `n` digits is a number `x > 1` below `10^n` whose square ends in the `n` digits of
`x`, that is `x² mod 10^n = x`. Here an `n`-digit number may have leading zeros, so `0625` counts as
a `4`-digit number: with the reading `10^(n-1) ≤ x` part (b) would fail, since `25` lifts to
`625`.

(a) A number `1 < x < 10^n` is an automorph exactly when `x mod 5^n = 0` and `x mod 2^n = 1`, or
`x mod 5^n = 1` and `x mod 2^n = 0`.

(b) If `x` is an automorph of `n` digits, then `y = (3x² - 2x³) mod 10^(2n)` is an automorph of
`2n` digits. The polynomial is computed in the integers, where `mod` gives a value in
`[0, 10^(2n))`.

(c) If `c x ≡ 1 (modulo y)`, then `c' = 3c² - 2c³x`, a formula in `c` and `x` alone, satisfies
`c' x² ≡ 1 (modulo y²)`.

Kind: K1.
-/

namespace TAOCP.S4_3_2.Ex13

def statement : Prop :=
  (∀ n x : ℕ, 1 < x → x < 10 ^ n →
    (x ^ 2 % 10 ^ n = x ↔ (x % 5 ^ n = 0 ∧ x % 2 ^ n = 1) ∨ (x % 5 ^ n = 1 ∧ x % 2 ^ n = 0))) ∧
  (∀ n x : ℕ, 1 < x → x < 10 ^ n → x ^ 2 % 10 ^ n = x →
    ∀ y : ℤ, y = (3 * (x : ℤ) ^ 2 - 2 * (x : ℤ) ^ 3) % 10 ^ (2 * n) →
      1 < y ∧ y < 10 ^ (2 * n) ∧ y ^ 2 % 10 ^ (2 * n) = y) ∧
  (∀ c x y : ℤ, c * x ≡ 1 [ZMOD y] → (3 * c ^ 2 - 2 * c ^ 3 * x) * x ^ 2 ≡ 1 [ZMOD y ^ 2])

end TAOCP.S4_3_2.Ex13
