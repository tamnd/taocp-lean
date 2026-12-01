/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.9-2 [M13]

Prove Eq. (11) of the section: the product of the exponential generating functions of `a` and `b` is the exponential generating function of the binomial convolution `c_n = ∑ C(n, k) a_k b_(n-k)`. This is about formal power series.

Kind: K1.
-/

open PowerSeries

namespace TAOCP.S1_2_9.Ex2

def statement : Prop :=
  ∀ a b : ℕ → ℚ, egf a * egf b =
    egf (fun n => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (n.choose p.1 : ℚ) * a p.1 * b p.2)

end TAOCP.S1_2_9.Ex2
