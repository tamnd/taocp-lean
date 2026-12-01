/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-20 [HM21]

Use the bound `0 ≤ e^(-t) - (1 - t/m)^m ≤ t^2 e^(-t) / m` for `0 ≤ t ≤ m` and exercise 19 to show that for `x > 0` the gamma function of Eq. (15) is `∫₀^∞ e^(-t) t^(x-1) dt`. The statement says that the limit `Γ_m(x)` as `m` tends to infinity is this integral. It does not use the Mathlib definition of `Γ` by the integral.

Kind: K1.
-/

open Filter Topology

namespace TAOCP.S1_2_5.Ex20

/-- `Γ_m(x) = m^x m! / (x (x+1) ... (x+m))`. -/
noncomputable def gammaSeq (m : ℕ) (x : ℝ) : ℝ :=
  (m : ℝ) ^ x * (m.factorial : ℝ) / ∏ j ∈ Finset.range (m + 1), (x + j)

def statement : Prop :=
  ∀ x : ℝ, 0 < x →
    Tendsto (fun m : ℕ => gammaSeq m x) atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (x - 1)))

end TAOCP.S1_2_5.Ex20
