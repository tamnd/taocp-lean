/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_6_2
import TAOCP.Problems.S4_6_2.Ex7

/-!
# Solution of Exercise 4.6.2-7

This is `prod_gcd_eq`. The gcds `gcd(u, v - s)` for distinct `s` are relatively prime, since
`v - s` and `v - t` differ by a nonzero constant, so their product divides `u`. Conversely `u`
divides `v ^ p - v = ∏ₛ (v - s)` (Eq. (10)), hence divides `gcd(u, ∏ₛ (v - s))`, which divides
`∏ₛ gcd(u, v - s)`. Both sides are monic.
-/

namespace TAOCP.S4_6_2.Ex7

open Polynomial TAOCP.S4_6_2

theorem solved : statement := by
  intro p _ u v hu hv
  exact prod_gcd_eq hu ((mem_solutions).2 hv)

end TAOCP.S4_6_2.Ex7
