/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-8 [HM18]

Compare the sum `∑ H_k` of Eq. (8) with `∑ ln k`, for `k` from 1 to `n`, and estimate the difference as a function of `n`. The statement says that the difference minus `γ n + (1/2) ln n + (γ + 1/2 - (1/2) ln (2π))` tends to 0.

Kind: K3.
-/

open Filter Topology

namespace TAOCP.S1_2_7.Ex8

noncomputable def answer (n : ℕ) : ℝ :=
  Real.eulerMascheroniConstant * n + Real.log n / 2 +
    (Real.eulerMascheroniConstant + 1 / 2 - Real.log (2 * Real.pi) / 2)

def statement : Prop :=
  Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (((harmonic k : ℚ) : ℝ) - Real.log k) - answer n)
    atTop (𝓝 0)

end TAOCP.S1_2_7.Ex8
