/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.7-9 [11]

Find the numbers `Tₘₙ` that Algorithm T computes while it finds the first five coefficients of the reversion of `z = t - t²`. By relation (16) of the algorithm, `Tₘₙ = [zⁿ] t^m`, where `t = W(z)` is the reversion, the series with `W₀ = 0` and `W - W² = z`. The answer, row `m` and column `n` for `1 ≤ m, n ≤ 5` (zero below the diagonal): `1 1 2 5 14`, `0 1 2 5 14`, `0 0 1 3 9`, `0 0 0 1 4`, `0 0 0 0 1`.

Kind: K1.
-/

namespace TAOCP.S4_7.Ex9

open PowerSeries

def statement : Prop :=
  ∀ W : ℤ⟦X⟧, constantCoeff W = 0 → W - W ^ 2 = X →
    (List.range 5).map (fun m => (List.range 5).map fun n => coeff (n + 1) (W ^ (m + 1))) =
      [[1, 1, 2, 5, 14], [0, 1, 2, 5, 14], [0, 0, 1, 3, 9], [0, 0, 0, 1, 4], [0, 0, 0, 0, 1]]

end TAOCP.S4_7.Ex9
