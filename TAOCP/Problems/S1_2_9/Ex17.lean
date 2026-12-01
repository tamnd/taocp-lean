/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.9-17 [M25]

What are the coefficients of `1 / (1 - z)^w` when it is expanded as a double power series in `z` and `w`? This is about formal power series. A series in `z` and `w` is a series in `z` whose coefficients are series in `w`. The function `1 / (1 - z)^w` is the binomial series of `(1 + u)^(-w)` with `u = -z`, so the coefficient of `z^n` is `C(-w, n) (-1)^n`, a series in `w`. The coefficient of `z^n w^m` is `[n, m] / n!`, with the Stirling numbers of the first kind.

Kind: K3.
-/

open PowerSeries

namespace TAOCP.S1_2_9.Ex17

/-- The double series `(1 - z)^(-w)`. The outer variable is `z` and the inner one is `w`. -/
noncomputable def series : ℚ⟦X⟧⟦X⟧ := rescale (-1 : ℚ⟦X⟧) (binomialSeries ℚ⟦X⟧ (-(X : ℚ⟦X⟧)))

/-- The coefficient of `z^n w^m`. -/
def answer (n m : ℕ) : ℚ := (stirling1 n m : ℚ) / n.factorial

def statement : Prop :=
  ∀ n m : ℕ, coeff m (coeff n series) = answer n m

end TAOCP.S1_2_9.Ex17
