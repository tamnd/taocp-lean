/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_2

/-!
# Exercise 3.3.2-15 [M10]

In the maximum-of-`t` test, why should the numbers `V_j' = V_j ^ t` be uniform on `[0, 1]`? The reason is that the largest `V` of `t` independent uniform numbers has distribution function `x ^ t`, so `V ^ t ≤ y` has probability `y`. The statement writes `t = s + 1` and models the `t` numbers as a point of the unit cube with its volume: for `0 ≤ y ≤ 1`, the points whose largest coordinate `V` has `V ^ t ≤ y` fill a part of volume `y`.

Kind: K3.
-/

open Finset

namespace TAOCP.S3_3_2.Ex15

def statement : Prop :=
  ∀ (s : ℕ) (y : ℝ), 0 ≤ y → y ≤ 1 →
    MeasureTheory.volume {u : Fin (s + 1) → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧
      univ.sup' univ_nonempty u ^ (s + 1) ≤ y} = ENNReal.ofReal y

end TAOCP.S3_3_2.Ex15
