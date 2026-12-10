/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_3

/-!
# Exercise 3.3.3-5 [M21]

Derive Eq. (17): for `s(x) = (a x + c) mod m` with `a` prime to `m`, the serial correlation coefficient (14) over the full period is `C = (m σ(a, m, c) - 3 + 6(m - x' - c)) / (m² - 1)`, where `x'` is the value `0 ≤ x' < m` with `s(x') = 0`.

The formula needs `c ≠ 0`. For `c = 0` the term with `x = 0` changes: with `m = 3`, `a = 1`, `c = 0` the coefficient is `1` and the right side is `17/8`. The statement therefore takes `0 < c < m`, together with `m ≥ 2` so that `m² - 1 ≠ 0`. All arithmetic is in `ℚ`.

Kind: K1.
-/

namespace TAOCP.S3_3_3.Ex5

open TAOCP.S3_3_3

def statement : Prop :=
  ∀ m a c x' : ℕ, 2 ≤ m → Nat.Coprime a m → 0 < c → c < m → x' < m → (a * x' + c) % m = 0 →
    serialC m a c =
      ((m : ℚ) * sigma a m c - 3 + 6 * ((m : ℚ) - x' - c)) / ((m : ℚ) ^ 2 - 1)

end TAOCP.S3_3_3.Ex5
