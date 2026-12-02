/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.6.1-8 [M22]

Show that a polynomial with integer coefficients that is irreducible over the integers is also irreducible when read as a polynomial over the rationals. The book's claim needs a polynomial of positive degree (a prime constant is irreducible over the integers and a unit over the rationals), so the statement assumes `0 < natDegree`.

Kind: K1.
-/

namespace TAOCP.S4_6_1.Ex8

open Polynomial

def statement : Prop :=
  ∀ u : ℤ[X], Irreducible u → 0 < u.natDegree → Irreducible (u.map (Int.castRingHom ℚ))

end TAOCP.S4_6_1.Ex8
