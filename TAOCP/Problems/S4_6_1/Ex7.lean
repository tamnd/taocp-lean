/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.6.1-7 [M10]

What are the units of the domain of polynomials over a unique factorization domain `S`? The statement says that a polynomial is a unit exactly when it is a constant polynomial whose constant is a unit of `S`.

Kind: K3.
-/

namespace TAOCP.S4_6_1.Ex7

open Polynomial

def statement : Prop :=
  ∀ (S : Type) [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S] (p : S[X]),
    IsUnit p ↔ ∃ c : S, IsUnit c ∧ p = C c

end TAOCP.S4_6_1.Ex7
