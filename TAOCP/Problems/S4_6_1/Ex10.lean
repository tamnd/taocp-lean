/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.6.1-10 [M28]

If `S` is a domain in which every nonzero nonunit factors essentially uniquely into irreducibles, then the same holds for the ring `S[x]` of polynomials in one variable over `S`.

Kind: K1.
-/

namespace TAOCP.S4_6_1.Ex10

open Polynomial

def statement : Prop :=
  ∀ (S : Type) [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S],
    UniqueFactorizationMonoid S[X]

end TAOCP.S4_6_1.Ex10
