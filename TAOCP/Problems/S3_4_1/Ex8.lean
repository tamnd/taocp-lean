/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_4_1

/-!
# Exercise 3.4.1-8 [M15]

The alias method (3) sets `K = ⌊k U⌋`, `V = k U - K`, and tests `V < P_K`. Show that new
thresholds `P'` allow the test `U < P'_K` on the original deviate instead. The answer is
`P'_j = (j + P_j) / k`. The statement says that for every table `P` some table `P'` makes the two
tests agree for every `u`.

Kind: K5.
-/

namespace TAOCP.S3_4_1.Ex8

def statement : Prop :=
  ∀ k : ℕ, 0 < k → ∀ P : ℕ → ℝ, ∃ P' : ℕ → ℝ, ∀ u : ℝ,
    ((k : ℝ) * u - ⌊(k : ℝ) * u⌋₊ < P ⌊(k : ℝ) * u⌋₊ ↔ u < P' ⌊(k : ℝ) * u⌋₊)

end TAOCP.S3_4_1.Ex8
