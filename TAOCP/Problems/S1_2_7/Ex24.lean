/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-24 [HM21]

Show that `x e^(γ x) ∏_{k ≥ 1} ((1 + x/k) e^(-x/k)) = 1 / Γ(x)`. The product is the limit of the partial products. The statement is for all real `x`. At `x = 0` and at the negative integers, both sides are 0 in Mathlib, where `1 / Γ(x) = 1 / 0 = 0`.

Kind: K1.
-/

open Filter Topology

namespace TAOCP.S1_2_7.Ex24

def statement : Prop :=
  ∀ x : ℝ, Tendsto (fun N : ℕ => x * Real.exp (Real.eulerMascheroniConstant * x) *
      ∏ k ∈ Finset.Icc 1 N, ((1 + x / k) * Real.exp (-x / k))) atTop (𝓝 (1 / Real.Gamma x))

end TAOCP.S1_2_7.Ex24
