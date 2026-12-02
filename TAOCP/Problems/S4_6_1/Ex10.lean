/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.6.1-10 [M28]

Prove that the polynomials over a unique factorization domain form a unique factorization domain.

Kind: K1.
-/

namespace TAOCP.S4_6_1.Ex10

open Polynomial

def statement : Prop :=
  ∀ (S : Type) [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S],
    UniqueFactorizationMonoid S[X]

end TAOCP.S4_6_1.Ex10
