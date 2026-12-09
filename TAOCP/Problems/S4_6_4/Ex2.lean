/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_6_4

/-!
# Exercise 4.6.4-2 [20]

Horner's rule works in any ring. Run it in the ring of polynomials in x, with the number x replaced by x + x0 and each coefficient by a constant polynomial. The statement says that the result is the polynomial u(x + x0), whose coefficient list is the one produced by the repeated synthetic division of steps H1 and H2.

Kind: K5.
-/

namespace TAOCP.S4_6_4.Ex2

open TAOCP.S4_6_4

def statement : Prop :=
  ∀ (R : Type) [CommRing R] (x0 : R) (l : List R),
    horner (l.map Polynomial.C) (Polynomial.X + Polynomial.C x0) = ofList (taylor x0 l)

end TAOCP.S4_6_4.Ex2
