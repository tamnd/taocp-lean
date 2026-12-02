/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_3_1

/-!
# Exercise 4.3.1-19 [M21]

In the setting of Fig. 6 of the section, let `q̂` be any integer, let `r̂ = u_n b + u_(n-1) - q̂ v_(n-1)` and assume `v_(n-1) > 0`. Show that if `q̂ v_(n-2) > b r̂ + u_(n-2)`, then `q < q̂`. Here `n - 2 = j`. The number `u` has the leading digits `u_n, u_(n-1), u_(n-2)` followed by a tail `ur` of `j` digits, and `v` has the leading digits `v_(n-1), v_(n-2)` followed by a tail `vr` of `j` digits. The quotient `q` is the integer division `u / v` of `ℤ`, which is the floor because `v` is positive.

Kind: K3.
-/

namespace TAOCP.S4_3_1.Ex19

open TAOCP.S4_3_1

def statement : Prop :=
  ∀ (b : ℤ) (j : ℕ) (un un1 un2 ur vt vn2 vr qh : ℤ), 2 ≤ b → 0 ≤ un → 0 ≤ un1 → 0 ≤ un2 →
    0 ≤ ur → ur < b ^ j → 0 < vt → 0 ≤ vn2 → 0 ≤ vr → vr < b ^ j →
    b * (un * b + un1 - qh * vt) + un2 < qh * vn2 →
    withTail b j ((un * b + un1) * b + un2) ur / withTail b j (vt * b + vn2) vr < qh

end TAOCP.S4_3_1.Ex19
