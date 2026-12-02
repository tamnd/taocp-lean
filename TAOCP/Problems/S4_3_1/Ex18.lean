/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_3_1

/-!
# Exercise 4.3.1-18 [M20]

In the setting of Fig. 6 of the section, show that `⌊(u_n b + u_(n-1)) / (v_(n-1) + 1)⌋ ≤ q`. Here `u` is the number with the leading digits `u_n, u_(n-1)` followed by a tail `ur` of `k` digits, so `u = (u_n b + u_(n-1)) b ^ k + ur`, and `v` is the number with leading digit `v_(n-1)` followed by a tail `vr` of `k` digits, with `k = n - 1`. The quotient `q` is the integer division `u / v` of `ℤ`, which is the floor because `v` is positive. The divisor is positive, as the setting requires.

Kind: K3.
-/

namespace TAOCP.S4_3_1.Ex18

open TAOCP.S4_3_1

def statement : Prop :=
  ∀ (b : ℤ) (k : ℕ) (un un1 ur vt vr : ℤ), 2 ≤ b → 0 ≤ un → 0 ≤ un1 → 0 ≤ ur →
    ur < b ^ k → 0 ≤ vt → 0 ≤ vr → vr < b ^ k → 0 < withTail b k vt vr →
    (un * b + un1) / (vt + 1) ≤ withTail b k (un * b + un1) ur / withTail b k vt vr

end TAOCP.S4_3_1.Ex18
