/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.6.2-7 [M22]

Prove Eq. (14): if `u` is monic modulo a prime `p` and `v ^ p ≡ v (mod u)`, then `u` is the
product of the monic greatest common divisors `gcd(u, v - s)` for `0 ≤ s < p`. In
`(ZMod p)[x]` the function `gcd` returns the monic greatest common divisor (or `0`).

Kind: K1.
-/

namespace TAOCP.S4_6_2.Ex7

open Polynomial

def statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (u v : (ZMod p)[X]), u.Monic → u ∣ v ^ p - v →
    ∏ s : ZMod p, gcd u (v - C s) = u

end TAOCP.S4_6_2.Ex7
