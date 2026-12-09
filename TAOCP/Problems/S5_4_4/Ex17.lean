/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_3

/-!
# Exercise 5.4.4-17 [28]

A read-backward cascade merge gives an ascending result when the number of passes is even.
(a) Rewrite the table 5.4.3-(1) of perfect cascade distributions for six tapes so that it shows
only the distributions needing an even number of passes. A distribution of level `L` needs `L`
passes, so these are the levels `2 n`; the answer gives their first rows and the recurrence that
takes level `2 n` to level `2 n + 2`. Part (b), the design of a distribution scheme between these
levels, is not stated here.

Kind: K3.
-/

namespace TAOCP.S5_4_4.Ex17

open TAOCP.S5_4_3 in
def statement : Prop :=
  [0, 2, 4, 6].map (clev 5) =
      [[1, 0, 0, 0, 0], [5, 4, 3, 2, 1], [55, 50, 41, 29, 15], [671, 616, 511, 365, 190]] ∧
    ∀ n : ℕ,
      let a := cdist 5 (2 * n) 0
      let b := cdist 5 (2 * n) 1
      let c := cdist 5 (2 * n) 2
      let d := cdist 5 (2 * n) 3
      let e := cdist 5 (2 * n) 4
      clev 5 (2 * n + 2) = [5 * a + 4 * b + 3 * c + 2 * d + e, 4 * a + 4 * b + 3 * c + 2 * d + e,
        3 * a + 3 * b + 3 * c + 2 * d + e, 2 * a + 2 * b + 2 * c + 2 * d + e, a + b + c + d + e]

end TAOCP.S5_4_4.Ex17
