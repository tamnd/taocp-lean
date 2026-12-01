/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation
import TAOCP.V1.S1_2_9

/-!
# Exercise 1.2.9-6 [HM15]

Find the generating function of the sequence `∑_{0<k<n} 1 / (k (n - k))`. Differentiate it and express the coefficients with harmonic numbers. This is about formal power series. The generating function is the square of `ln (1 / (1 - z))` (the series `lnInvOneSub` of the section file), and the coefficient of `z^(n+1)` is `2 H_n / (n + 1)`.

Kind: K3.
-/

open PowerSeries

namespace TAOCP.S1_2_9.Ex6

noncomputable def answer : ℚ⟦X⟧ := lnInvOneSub ^ 2

def statement : Prop :=
  ogf (fun n : ℕ => ∑ k ∈ Finset.Ioo 0 n, 1 / ((k : ℚ) * ((n : ℚ) - k))) = answer ∧
    ∀ n : ℕ, ∑ k ∈ Finset.Ioo 0 (n + 1), 1 / ((k : ℚ) * (((n + 1 : ℕ) : ℚ) - k)) =
      2 * harmonic n / ((n : ℚ) + 1)

end TAOCP.S1_2_9.Ex6
