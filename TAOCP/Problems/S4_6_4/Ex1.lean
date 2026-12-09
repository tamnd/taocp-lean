/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_6_4

/-!
# Exercise 4.6.4-1 [15]

Evaluate a polynomial with only odd powers, from x to x^(2n+1). The scheme multiplies x by Horner's rule in x squared applied to the odd coefficients. The statement says that for every commutative ring, the scheme (with x squared stored beforehand) gives the value, with n + 1 multiplications and n additions besides the one multiplication that forms x squared.

Kind: K5.
-/

namespace TAOCP.S4_6_4.Ex1

open TAOCP.S4_6_4

def statement : Prop :=
  ∀ (R : Type) [CommSemiring R] (a : R) (w : List R) (x : R),
    (oddE (a :: w)).eval (env2 x) = horner (oddCoeffs (a :: w)) x ∧
    (oddE (a :: w)).muls + 1 = w.length + 2 ∧ (oddE (a :: w)).adds = w.length

end TAOCP.S4_6_4.Ex1
