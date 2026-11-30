/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-19 [HM22]

Let `Γ_m(x) = m^x m! / (x (x+1) ... (x+m))` be the quantity under the limit in Eq. (15). Show that for `x > 0` it equals `∫₀^m (1 - t/m)^m t^(x-1) dt`, and that this equals `m^x ∫₀^1 (1 - t)^m t^(x-1) dt`. The statement takes `m ≥ 1`, because for `m = 0` the integral over `[0, 0]` is 0.

Kind: K1.
-/

namespace TAOCP.S1_2_5.Ex19

/-- `Γ_m(x)` of the exercise. -/
noncomputable def gammaSeq (m : ℕ) (x : ℝ) : ℝ :=
  (m : ℝ) ^ x * (m.factorial : ℝ) / ∏ j ∈ Finset.range (m + 1), (x + j)

def statement : Prop :=
  ∀ x : ℝ, 0 < x → ∀ m : ℕ, 0 < m →
    gammaSeq m x = ∫ t in (0 : ℝ)..m, (1 - t / m) ^ m * t ^ (x - 1) ∧
      (∫ t in (0 : ℝ)..m, (1 - t / m) ^ m * t ^ (x - 1)) =
        (m : ℝ) ^ x * ∫ t in (0 : ℝ)..1, (1 - t) ^ m * t ^ (x - 1)

end TAOCP.S1_2_5.Ex19
