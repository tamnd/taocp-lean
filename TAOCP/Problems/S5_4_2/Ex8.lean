/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_2

/-!
# Exercise 5.4.2-8 [M20]

Let `N_m^(p)` be the number of ordered sums of integers from `{1, ..., p}` that add up to `m`. For example, `p = 3` and `m = 5` give 13 sums. Show that `N_m^(p)` is a generalized Fibonacci number. The statement says that the number of lists of parts between `1` and `p` with sum `m` is `F^(p)` at index `m + p - 1`, for `p ≥ 1`. The subtraction `p - 1` cannot truncate because `p ≥ 1`.

Kind: K1.
-/

namespace TAOCP.S5_4_2.Ex8

def statement : Prop :=
  ∀ p m : ℕ, 1 ≤ p →
    Nat.card {l : List ℕ // (∀ x ∈ l, 1 ≤ x ∧ x ≤ p) ∧ l.sum = m} =
      TAOCP.S5_4_2.gfib p (m + (p - 1))

end TAOCP.S5_4_2.Ex8
