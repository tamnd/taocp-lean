/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_2_1

/-!
# Exercise 6.2.1-20(a) [M22]

A search compares first with the key at fraction `p` of the table, then continues in the smaller block, so that the mean number of comparisons satisfies `C(1) = 0` and `C(N) = 1 + p C(p N) + q C(q N)` with `p + q = 1`. Show that `C(N) = log_b N` satisfies the relations exactly for a suitable `b`. The statement says that with `b = p^(-p) q^(-q)`, written as `exp (-(p log p + q log q))`, the base satisfies `1 < b`, the value at `1` is `0`, and the recurrence holds for every real `N > 0`. Part (b), the flaw in a plausible argument about the average division of the interval, is not stated.

Kind: K3.
-/

namespace TAOCP.S6_2_1.Ex20

def statement : Prop :=
  ∀ p q : ℝ, 0 < p → 0 < q → p + q = 1 →
    let b := Real.exp (-(p * Real.log p + q * Real.log q))
    1 < b ∧ Real.logb b 1 = 0 ∧ ∀ N : ℝ, 0 < N →
      Real.logb b N = 1 + p * Real.logb b (p * N) + q * Real.logb b (q * N)

end TAOCP.S6_2_1.Ex20
