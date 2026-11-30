/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-7 [M23]

Start from the definition of `b^n` for an integer `n` in Eq. (4) of the section, and prove the laws of exponents `b^(x+y) = b^x b^y` and `(b^x)^y = b^(xy)` for integers `x` and `y`. Here `b` is a positive real number, as in the section.

Eq. (4) says `b^0 = 1`, `b^n = b^(n-1) b` for `n > 0`, and `b^n = b^(n+1) / b` for `n < 0`. The statement does not use the power of Mathlib. It defines `ipow` by these rules: `posPow b k` is `b^k` and `negPow b k` is `b^(-k)` for a natural number `k`.

Kind: K1.
-/

namespace TAOCP.S1_2_2.Ex7

/-- `b^k` for a natural `k`, by `b^0 = 1` and `b^(k+1) = b^k b`. -/
def posPow (b : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => posPow b k * b

/-- `b^(-k)` for a natural `k`, by `b^0 = 1` and `b^(-(k+1)) = b^(-k) / b`. -/
noncomputable def negPow (b : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => negPow b k / b

/-- `b^n` for an integer `n`, by Eq. (4). -/
noncomputable def ipow (b : ℝ) : ℤ → ℝ
  | .ofNat k => posPow b k
  | .negSucc k => negPow b (k + 1)

def statement : Prop :=
  ∀ b : ℝ, 0 < b → ∀ x y : ℤ,
    ipow b (x + y) = ipow b x * ipow b y ∧ ipow (ipow b x) y = ipow b (x * y)

end TAOCP.S1_2_2.Ex7
