/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.9-3 [HM21]

Differentiate the generating function (18) of the harmonic numbers, and compare it with the generating function of the partial sums `∑_{k ≤ n} H_k`. What relation follows? This is about formal power series. The statement says that the derivative of `∑ H_n z^n` is the series of the partial sums plus the series `∑ (n + 1) z^n`, and that the relation is `∑_{k ≤ n} H_k = (n + 1) H_(n+1) - (n + 1)`.

Kind: K1.
-/

open PowerSeries

namespace TAOCP.S1_2_9.Ex3

def statement : Prop :=
  d⁄dX (ogf (fun n : ℕ => harmonic n)) =
      ogf (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), harmonic k) + ogf (fun n : ℕ => ((n : ℚ) + 1)) ∧
    ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), harmonic k = ((n : ℚ) + 1) * harmonic (n + 1) - ((n : ℚ) + 1)

end TAOCP.S1_2_9.Ex3
