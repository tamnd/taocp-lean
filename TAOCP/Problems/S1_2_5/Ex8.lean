/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-8 [HM15]

Show that the limit in Eq. (13), `m^n m! / ((n+1)(n+2) ... (n+m))` as `m` tends to infinity, equals `n!` when `n` is a nonnegative integer.

Kind: K1.
-/

open Filter Topology

namespace TAOCP.S1_2_5.Ex8

def statement : Prop :=
  ∀ n : ℕ, Tendsto (fun m : ℕ => (m : ℝ) ^ n * (m.factorial : ℝ) / ∏ j ∈ Finset.Icc 1 m, ((n : ℝ) + j))
    atTop (𝓝 (n.factorial : ℝ))

end TAOCP.S1_2_5.Ex8
