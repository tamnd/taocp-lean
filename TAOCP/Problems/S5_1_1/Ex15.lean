/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 5.1.1-15 [M25]

Show that `1 / ((1 - z) (1 - z^2) ... (1 - z^n))` is the generating function of the partitions into at most `n` parts: the coefficient of `z^m` is the number of ways to write `m = p_1 + ... + p_n` with `p_1 ≥ p_2 ≥ ... ≥ p_n ≥ 0`. The statement says that the series of these numbers, multiplied by `(1 - z) (1 - z^2) ... (1 - z^n)`, is `1`. A partition of `m` with at most `n` parts is a `Nat.Partition m` with at most `n` entries.

Kind: K1.
-/

namespace TAOCP.S5_1_1.Ex15

open Finset PowerSeries

def statement : Prop :=
  ∀ n : ℕ,
    (∏ k ∈ Icc 1 n, ((1 : ℤ⟦X⟧) - X ^ k)) *
      PowerSeries.mk (fun m => (#(univ.filter fun p : m.Partition => p.parts.card ≤ n) : ℤ)) = 1

end TAOCP.S5_1_1.Ex15
