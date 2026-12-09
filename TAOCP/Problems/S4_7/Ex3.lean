/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_7

/-!
# Exercise 4.7-3 [M15]

Does Euler's rule (9) give the right coefficients when `α = 0`, and when `α = 1`? The answer is yes in both cases: for every `V` with `V₀ = 1`, the rule `powL` gives the coefficients of `1` when `α = 0` and those of `V` itself when `α = 1`.

Kind: K1.
-/

namespace TAOCP.S4_7.Ex3

open PowerSeries

def statement : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (V : K⟦X⟧), constantCoeff V = 1 → ∀ n,
    TAOCP.S4_7.powL 0 n (TAOCP.S4_7.coeffs n V) = TAOCP.S4_7.coeffs n 1 ∧
      TAOCP.S4_7.powL 1 n (TAOCP.S4_7.coeffs n V) = TAOCP.S4_7.coeffs n V

end TAOCP.S4_7.Ex3
