/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_6_2
import TAOCP.Problems.S4_6_2.Ex33

/-!
# Solution of Exercise 4.6.2-33

False. Modulo `2` take `u = x ^ 2`: its derivative `2x` is `0`, so `gcd(u, u') = u` and the
quotient is `1`, while the only irreducible factor is `x`. In general a factor `p_j` whose
exponent `e_j` is a multiple of `p` drops out of `u / gcd(u, u')`.
-/

namespace TAOCP.S4_6_2.Ex33

open Polynomial UniqueFactorizationMonoid

theorem solved : statement := by
  intro h
  have h2 := h 2 (X ^ 2) (monic_X_pow 2)
  have hd : derivative (X ^ 2 : (ZMod 2)[X]) = 0 := by
    rw [derivative_sq, show (2 : ZMod 2) = 0 by decide, C_0, zero_mul, zero_mul]
  rw [hd, gcd_zero_right, (monic_X_pow 2).normalize_eq_self,
    EuclideanDomain.div_self (pow_ne_zero 2 X_ne_zero), normalizedFactors_pow,
    normalizedFactors_irreducible irreducible_X, monic_X.normalize_eq_self,
    Multiset.toFinset_nsmul _ _ two_ne_zero, Multiset.toFinset_singleton,
    Finset.prod_singleton] at h2
  have := congrArg natDegree h2
  simp at this

end TAOCP.S4_6_2.Ex33
