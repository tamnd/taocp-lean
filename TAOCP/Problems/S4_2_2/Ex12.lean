/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_2

/-!
# Exercise 4.2.2-12 [M24]

Prove Theorem B and the relations (46) in the case `|e_u - e_v| ≥ p`. With `w = u ⊕ v`,
`u' = w ⊖ v` and `v'' = w ⊖ u'` as in (41), the relations (46) say that the three operations
`u ⊖ u'`, `v ⊖ v''` and `(u - u') ⊕ (v - v'')` are exact, and Theorem B is Eq. (45),
`u + v = (u ⊕ v) + ((u ⊖ u') ⊕ (v ⊖ v''))`.

Here `e_u` is the exponent `expo b u` of Section 4.2.1, with `b ^ (e_u - 1) ≤ |u| < b ^ e_u`
for `u ≠ 0`.

Kind: K1.
-/

namespace TAOCP.S4_2_2.Ex12

open TAOCP.S4_2_1

def statement : Prop :=
  ∀ b p : ℕ, 1 < b → 1 ≤ p → ∀ u v : ℝ, IsFP b p u → IsFP b p v →
    (p : ℤ) ≤ |expo b u - expo b v| →
    fsub b p u (fsub b p (fadd b p u v) v) = u - fsub b p (fadd b p u v) v ∧
      fsub b p v (fsub b p (fadd b p u v) (fsub b p (fadd b p u v) v)) =
        v - fsub b p (fadd b p u v) (fsub b p (fadd b p u v) v) ∧
      fadd b p (u - fsub b p (fadd b p u v) v)
          (v - fsub b p (fadd b p u v) (fsub b p (fadd b p u v) v)) =
        u - fsub b p (fadd b p u v) v +
          (v - fsub b p (fadd b p u v) (fsub b p (fadd b p u v) v)) ∧
      u + v = fadd b p u v + fadd b p (fsub b p u (fsub b p (fadd b p u v) v))
        (fsub b p v (fsub b p (fadd b p u v) (fsub b p (fadd b p u v) v)))

end TAOCP.S4_2_2.Ex12
