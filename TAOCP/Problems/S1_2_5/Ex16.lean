/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-16 [HM15]

The series of Eq. (11) has terms `c_k n (n-1) ... (n-k+1)`, where `c_k = 1 - 1/1! + 1/2! - ... + (-1)^k / k!` and the first term is `c_0 = 1`. Show that for a real `n` that is not a nonnegative integer the series does not converge. The statement says that the partial sums have no limit.

Kind: K1.
-/

open Filter Topology

namespace TAOCP.S1_2_5.Ex16

/-- The coefficient `c_k = 1 - 1/1! + ... + (-1)^k / k!` of Eq. (11). -/
noncomputable def coeff (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), (-1) ^ j / (j.factorial : ℝ)

def statement : Prop :=
  ∀ x : ℝ, (¬ ∃ n : ℕ, x = n) →
    ¬ ∃ L : ℝ, Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, coeff k * fallingPow x k) atTop (𝓝 L)

end TAOCP.S1_2_5.Ex16
