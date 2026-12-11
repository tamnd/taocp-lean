/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_4

/-!
# Exercise 4.2.4-5 [M20]

Let `U` be uniform on `[0, 1)` (the measure `TAOCP.S4_2_4.unif`). How are the leading digits of
`U` distributed? For `1 ≤ r ≤ 10` the event `10 f_U < r` has probability `(r - 1) / 9`, so the
leading digit is uniform on `1, ..., 9`, not logarithmic.

Kind: K1.
-/

namespace TAOCP.S4_2_4.Ex5

open MeasureTheory Set

def statement : Prop :=
  ∀ r ∈ Icc (1 : ℝ) 10, unif.real {x | 10 * frac 10 x < r} = (r - 1) / 9

end TAOCP.S4_2_4.Ex5
