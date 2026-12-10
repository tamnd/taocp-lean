/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_5_4

/-!
# Exercise 4.5.4-22 [M30]

Rabin's bound. For odd `n ≥ 3`, let `p_n` be the probability that Algorithm P
gives the wrong answer about `n` when the base `x` is chosen uniformly with
`1 < x < n`. Show that `p_n < 1/4`. With `wrong n` the number of such bases
that give a wrong answer, `p_n = wrong n / (n - 2)`, so the claim reads
`4 · wrong n < n - 2`, written `4 · wrong n + 2 < n`. The case `n < 100` is
`wrong_lt_of_lt_100` in the section file.

Kind: K1.
-/

namespace TAOCP.S4_5_4.Ex22

open TAOCP.S4_5_4

def statement : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n → 4 * wrong n + 2 < n

end TAOCP.S4_5_4.Ex22
