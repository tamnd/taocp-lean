/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_10

/-!
# Exercise 1.2.10-11 [M15]

What happens to the semi-invariants of a distribution when `G(z)` is replaced by `z^n G(z)`? The first one grows by `n` and the others do not change. The generating function `G` is taken positive and smooth on the positive reals, which holds for every probability generating function. The semi-invariants are those of Eq. (23).

Kind: K3.
-/

namespace TAOCP.S1_2_10.Ex11

open TAOCP.S1_2_10

/-- The amount added to `κ_j`. -/
def answer (n j : ℕ) : ℝ := if j = 1 then n else 0

def statement : Prop :=
  ∀ (G : ℝ → ℝ), (∀ x, 0 < x → 0 < G x) → ContDiffOn ℝ ⊤ G (Set.Ioi 0) →
    ∀ n j : ℕ, 1 ≤ j → kappa (fun z => z ^ n * G z) j = kappa G j + answer n j

end TAOCP.S1_2_10.Ex11
