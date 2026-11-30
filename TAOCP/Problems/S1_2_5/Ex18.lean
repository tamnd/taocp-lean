/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-18 [M20]

Wallis's product says that `π / 2` is the limit of `(2/1)(2/3)(4/3)(4/5)(6/5)(6/7) ...`. Group the factors in pairs: the partial product to `N` is the product over `1 ≤ n ≤ N` of `(2n)^2 / ((2n - 1)(2n + 1))`. Assume that this tends to `π / 2`, and show that `(1/2)! = √π / 2`, where `(1/2)! = Γ(3/2)`.

Kind: K1.
-/

open Filter Topology

namespace TAOCP.S1_2_5.Ex18

def statement : Prop :=
  Tendsto (fun N : ℕ => ∏ n ∈ Finset.Icc 1 N, ((2 * (n : ℝ)) ^ 2 / ((2 * n - 1) * (2 * n + 1))))
      atTop (𝓝 (Real.pi / 2)) →
    Real.Gamma (1 / 2 + 1) = Real.sqrt Real.pi / 2

end TAOCP.S1_2_5.Ex18
