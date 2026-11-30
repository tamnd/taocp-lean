/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-11 [M20]

Kummer's theorem. Let `p` be prime. If `p ^ n` divides `C(a + b, a)` but `p ^ (n + 1)` does not, then `n` is the number of carries when `a` is added to `b` in base `p`. A carry out of digit position `i` (counted from 0) happens exactly when `a mod p^(i+1) + b mod p^(i+1) ≥ p^(i+1)`. No carry can happen at a position `i > a + b`, so the count ranges over `i ≤ a + b`.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex11

/-- The number of carries in the base `p` addition of `a` and `b`. -/
def carries (p a b : ℕ) : ℕ :=
  ((Finset.range (a + b + 1)).filter fun i => p ^ (i + 1) ≤ a % p ^ (i + 1) + b % p ^ (i + 1)).card

def statement : Prop :=
  ∀ p a b : ℕ, p.Prime → padicValNat p (Nat.choose (a + b) a) = carries p a b

end TAOCP.S1_2_6.Ex11
