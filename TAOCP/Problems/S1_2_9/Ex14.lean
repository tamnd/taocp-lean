/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.9-14 [HM21]

Prove Eq. (13) of the section. The terms `a_n z^n` with `n mod m = r` are picked out by the roots of unity filter: `(1 / m) ∑_(0 ≤ k < m) ω^(-k r) G(ω^k z)` for `ω = exp(2 π i / m)`. This is about formal power series over the complex numbers.

Kind: K1.
-/

open PowerSeries

namespace TAOCP.S1_2_9.Ex14

def statement : Prop :=
  ∀ (m : ℕ), m ≠ 0 → ∀ (a : ℕ → ℂ) (r : ℕ), r < m →
    C (1 / (m : ℂ)) * ∑ k ∈ Finset.range m,
        C (((Complex.exp (2 * Real.pi * Complex.I / m)) ^ k) ^ r)⁻¹ *
          rescale ((Complex.exp (2 * Real.pi * Complex.I / m)) ^ k) (ogf a) =
      ogf (fun n => if n % m = r then a n else 0)

end TAOCP.S1_2_9.Ex14
