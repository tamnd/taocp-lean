/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-49 [M20]

Show that the identity `(1 + x) ^ r = (1 - x ^ 2) ^ r (1 - x) ^ (-r)` implies a relation on binomial coefficients. The relation is obtained by comparing coefficients of `x ^ n` in `(1 + x) ^ r (1 - x) ^ r = (1 - x ^ 2) ^ r`: `∑_k (-1) ^ k C(r, k) C(r, n - k)` is `(-1) ^ (n / 2) C(r, n / 2)` for even `n` and `0` for odd `n`. It is stated for real `r` and natural `n`.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex49

/-- The value of the alternating convolution. -/
noncomputable def answer (r : ℝ) (n : ℕ) : ℝ :=
  if Even n then (-1 : ℝ) ^ (n / 2) * binom r ((n / 2 : ℕ) : ℤ) else 0

def statement : Prop :=
  ∀ (r : ℝ) (n : ℕ),
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * binom r k * binom r ((n : ℤ) - k) = answer r n

end TAOCP.S1_2_6.Ex49
