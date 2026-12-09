/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.7-7 [M23]

Use Lagrange's formula (12) to find the coefficients `Wₙ` of the reversion `t = W(z)` of `z = t - t^m`, for an integer `m ≥ 2`. The answer: `Wₙ = 0` unless `n = (m - 1) j + 1` for some `j ≥ 0`, and then `Wₙ = C(m j, j) / ((m - 1) j + 1)` (the Fuss-Catalan numbers). The reversion is the series `W` with `W₀ = 0` and `W - W^m = z`. The subtraction `m - 1` is on `ℕ` with `m ≥ 2`, so it does not truncate.

Kind: K1.
-/

namespace TAOCP.S4_7.Ex7

open PowerSeries

def statement : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ W : ℚ⟦X⟧, constantCoeff W = 0 → W - W ^ m = X →
    (∀ j : ℕ, coeff ((m - 1) * j + 1) W = (Nat.choose (m * j) j : ℚ) / ((m - 1) * j + 1 : ℕ)) ∧
      ∀ n : ℕ, ¬ (m - 1) ∣ n → coeff (n + 1) W = 0

end TAOCP.S4_7.Ex7
