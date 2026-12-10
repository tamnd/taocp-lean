/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_1

/-!
# Exercise 4.2.1-5 [24]

Call two reals `x` and `y` equivalent with respect to the radix `b` when `⌊x / b⌋ = ⌊y / b⌋` and
their residues `x mod b` and `y mod b` lie in the same one of the five classes `0`, `(0, b/2)`,
`b/2`, `(b/2, b)`. Show that if, between steps A5 and A6 of Algorithm A, the shifted fraction
`f_v` is replaced by `b ^ (-p-2) F` for any `F` equivalent to `b ^ (p+2) f_v`, the algorithm gives
the same result. (For integer `F` and even `b`, this keeps `p + 2` digits of `f_v` and a flag
saying whether nonzero digits were dropped.)

In the statement `u` is the operand with the larger exponent, as after step A3, and
`e_u - e_v < p + 2`, since otherwise step A5 ignores `f_v`. The left side is Algorithm N applied
to the modified sum, the right side is Algorithm A.

Kind: K1.
-/

namespace TAOCP.S4_2_1.Ex5

/-- `x mod b` for a real `x`. -/
noncomputable def rmod (b : ℕ) (x : ℝ) : ℝ := x - b * ⌊x / b⌋

/-- The equivalence of the exercise. -/
def Equiv (b : ℕ) (x y : ℝ) : Prop :=
  ⌊x / b⌋ = ⌊y / b⌋ ∧
    (rmod b x = 0 ↔ rmod b y = 0) ∧
    (0 < rmod b x ∧ rmod b x < b / 2 ↔ 0 < rmod b y ∧ rmod b y < b / 2) ∧
    (rmod b x = b / 2 ↔ rmod b y = b / 2) ∧
    (b / 2 < rmod b x ∧ rmod b x < b ↔ b / 2 < rmod b y ∧ rmod b y < b)

def statement : Prop :=
  ∀ b p : ℕ, 1 < b → 1 ≤ p → ∀ u v : ℤ × ℝ, Normalized b p u.2 → Normalized b p v.2 →
    v.1 ≤ u.1 → u.1 - v.1 < p + 2 → ∀ F : ℝ,
      Equiv b F ((b : ℝ) ^ (p + 2) * (v.2 / (b : ℝ) ^ (u.1 - v.1))) →
        normalize b p (2 * p + 1) (u.1, u.2 + F / (b : ℝ) ^ (p + 2)) = addA b p u v

end TAOCP.S4_2_1.Ex5
