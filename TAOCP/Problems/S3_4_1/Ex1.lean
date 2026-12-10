/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_4_1

/-!
# Exercise 3.4.1-1 [10]

How can a real number uniformly distributed between `α` and `β`, with `α < β`, be obtained from a
uniform deviate `U`? The answer is `α + (β - α) U`. The uniform deviate is the Lebesgue measure on
`(0, 1)`, and the statement says that for every `x` the set of `u` with `α + (β - α) u ≤ x` has
measure `min ((x - α) / (β - α)) 1`, read as 0 when it is negative: the distribution function of
the uniform law on `(α, β)`.

Kind: K5.
-/

namespace TAOCP.S3_4_1.Ex1

open MeasureTheory

def statement : Prop :=
  ∀ α β : ℝ, α < β → ∀ x : ℝ,
    volume (Set.Ioo (0 : ℝ) 1 ∩ {u | α + (β - α) * u ≤ x}) =
      ENNReal.ofReal (min ((x - α) / (β - α)) 1)

end TAOCP.S3_4_1.Ex1
