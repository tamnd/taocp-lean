/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-27 [M15]

For a positive integer `n`, let `φ(n)` be the number of `k` in `{0, 1, ..., n - 1}` that are relatively prime to `n`. Show that `φ(p) = p - 1` for a prime `p`, and find `φ(p^e)` for a positive integer `e`.

Kinds: K1, K3.
-/

namespace TAOCP.S1_2_4.Ex27

/-- `φ(n)` of the exercise: the number of `k` in `{0, ..., n - 1}` that are relatively prime to `n`. -/
def phi (n : ℕ) : ℕ := ((Finset.range n).filter fun k => Nat.gcd k n = 1).card

def answer (p e : ℕ) : ℕ := p ^ e - p ^ (e - 1)

def statement : Prop :=
  ∀ p : ℕ, p.Prime → phi p = p - 1 ∧ ∀ e : ℕ, 1 ≤ e → phi (p ^ e) = answer p e

end TAOCP.S1_2_4.Ex27
