/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_3_1

/-!
# Exercise 4.3.1-21 [M23]

In the setting of exercise 20, with `q̂` the quotient `⌊(u_n b + u_(n-1)) / v_(n-1)⌋` and `r̂` its remainder, assume `v_(n-1) ≥ ⌊b / 2⌋`, `q̂ < b` and `q̂ v_(n-2) ≤ b r̂ + u_(n-2)`. Show that if `q̂ ≠ q`, then `u mod v ≥ (1 - 2 / b) v`. The inequality is written without a fraction, as `(b - 2) v ≤ b (u mod v)`, which is the same because `b` is positive. Here `n - 2 = j`. The number `u` has the leading digits `u_n, u_(n-1), u_(n-2)` followed by a tail `ur` of `j` digits, and `v` has the leading digits `v_(n-1), v_(n-2)` followed by a tail `vr` of `j` digits. The quotient `q` is the integer division `u / v` of `ℤ`, which is the floor because `v` is positive.

Kind: K3.
-/

namespace TAOCP.S4_3_1.Ex21

open TAOCP.S4_3_1

def statement : Prop :=
  ∀ (b : ℤ) (j : ℕ) (un un1 un2 ur vt vn2 vr : ℤ), 2 ≤ b → 0 ≤ un → 0 ≤ un1 → 0 ≤ un2 →
    un2 < b → 0 ≤ ur → ur < b ^ j → b / 2 ≤ vt → 0 ≤ vn2 → vn2 < b → 0 ≤ vr → vr < b ^ j →
    withTail b j ((un * b + un1) * b + un2) ur < b * withTail b j (vt * b + vn2) vr →
    (un * b + un1) / vt < b →
    (un * b + un1) / vt * vn2 ≤ b * (un * b + un1 - (un * b + un1) / vt * vt) + un2 →
    (un * b + un1) / vt ≠
        withTail b j ((un * b + un1) * b + un2) ur / withTail b j (vt * b + vn2) vr →
    (b - 2) * withTail b j (vt * b + vn2) vr ≤
      b * (withTail b j ((un * b + un1) * b + un2) ur % withTail b j (vt * b + vn2) vr)

end TAOCP.S4_3_1.Ex21
