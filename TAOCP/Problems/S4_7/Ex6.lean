/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.7-6 [M21]

(H. T. Kung.) Apply Newton's method to `f(x) = x⁻¹ - V(z)` to compute `W = 1 / V` when `V₀ ≠ 0`. The Newton step `x - f(x) / f'(x)` is `x (2 - V x)`, which uses no division. The answer: if `x` agrees with `1 / V` in its first `N` coefficients, then `x (2 - V x)` agrees with `1 / V` in its first `2N` coefficients; so, starting from `x = 1 / V₀`, after `k` steps the first `2^k` coefficients are right.

Kind: K1.
-/

namespace TAOCP.S4_7.Ex6

open PowerSeries

def statement : Prop :=
  ∀ (K : Type) [Field K] (V : K⟦X⟧), constantCoeff V ≠ 0 →
    (∀ (x : K⟦X⟧) (N : ℕ), X ^ N ∣ V⁻¹ - x → X ^ (2 * N) ∣ V⁻¹ - x * (2 - V * x)) ∧
      ∀ k : ℕ, X ^ (2 ^ k) ∣ V⁻¹ - (fun x => x * (2 - V * x))^[k] (C (constantCoeff V)⁻¹)

end TAOCP.S4_7.Ex6
