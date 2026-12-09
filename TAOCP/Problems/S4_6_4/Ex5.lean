/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_6_4

/-!
# Exercise 4.6.4-5 [15]

Count the multiplications and additions of the second-order rule, which evaluates the even and the odd coefficients by two Horner evaluations in x squared and joins them. For a polynomial of degree n at least 1, the statement says that the rule gives the right value, and that it uses n multiplications besides the one that forms x squared, and n additions.

Kind: K7.
-/

namespace TAOCP.S4_6_4.Ex5

open TAOCP.S4_6_4

def statement : Prop :=
  ∀ (R : Type) [CommSemiring R] (a b : R) (l : List R) (n : ℕ), (a :: b :: l).length = n + 1 →
    ∀ x : R, (secondE (a :: b :: l)).eval (env2 x) = horner (a :: b :: l) x ∧
      (secondE (a :: b :: l)).muls = n ∧ (secondE (a :: b :: l)).adds = n

end TAOCP.S4_6_4.Ex5
