/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.4-19 [M25]

Pollard's `p - 1` method. Given `D > 0`, find a number `M > 0` that is
divisible by every odd prime `p` for which `p - 1` divides `D`. The answer is
`M` as a function of `D`. The rest of the exercise, which turns this into a
factoring method, is not formalized. The subtraction `p - 1` does not
truncate for a prime `p`.

Kind: K3.
-/

namespace TAOCP.S4_5_4.Ex19

def answer (D : ℕ) : ℕ := 2 ^ D - 1

def statement : Prop :=
  ∀ D : ℕ, 0 < D → 0 < answer D ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → p - 1 ∣ D → p ∣ answer D

end TAOCP.S4_5_4.Ex19
