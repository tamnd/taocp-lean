/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_3

/-!
# Exercise 3.3.3-11 [M30]

Two rules for the generalized Dedekind sum outside the case `h ⊥ k` with integer `c`.
(a) `σ(d h, d k, d c) = σ(h, k, c)` for every integer `d > 0`.
(b) If `h ⊥ k`, `h h' ≡ 1 (mod k)`, `c` is an integer and `0 < θ < 1`, then `σ(h, k, c + θ) = σ(h, k, c) + 6 ((h' c / k))`.
Part (b) uses `sigmaReal`, the same sum with a real shift.

Kind: K1 for each part.
-/

namespace TAOCP.S3_3_3.Ex11

open TAOCP.S3_3_3

def statement : Prop :=
  (∀ (d : ℕ) (h : ℤ) (k : ℕ) (c : ℤ), 0 < d → sigma (d * h) (d * k) (d * c) = sigma h k c) ∧
  ∀ (h : ℤ) (k : ℕ) (c h' : ℤ) (θ : ℝ), Int.gcd h k = 1 → h * h' ≡ 1 [ZMOD k] → 0 < θ → θ < 1 →
    sigmaReal h k (c + θ) = (sigma h k c : ℝ) + 6 * saw (((h' * c : ℤ) : ℝ) / k)

end TAOCP.S3_3_3.Ex11
