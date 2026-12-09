/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.6.2-33 [M18]

True or false: when `u ≠ 0` factors completely modulo `p` as `p_1 ^ e_1 ... p_r ^ e_r`, the
quotient `u / gcd(u, u')` equals `p_1 ... p_r`.

The claim is false, and the statement is its negation. It is put for monic `u` (so that the
leading coefficient plays no part) with `p_1, ..., p_r` the distinct monic irreducible factors
of `u`, that is the distinct members of `normalizedFactors u`. Division `/` is the polynomial
quotient, and `gcd` is the monic greatest common divisor.

Kind: K2.
-/

namespace TAOCP.S4_6_2.Ex33

open Polynomial UniqueFactorizationMonoid

def statement : Prop :=
  ¬ ∀ (p : ℕ) [Fact p.Prime] (u : (ZMod p)[X]), u.Monic →
    u / gcd u (derivative u) = ∏ q ∈ (normalizedFactors u).toFinset, q

end TAOCP.S4_6_2.Ex33
