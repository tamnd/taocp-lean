/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_6_3

/-!
# Exercise 4.6.3-16 [HM15]

The length of the binary addition chain for `n`, divided by `λ n`, has no limit as `n` grows. The statement says that the sequence of real numbers `(length - 1) / λ n`, where `length - 1` is the number of steps of `binChain n` (the real subtraction is exact), does not converge to any real number.

Kind: K3.
-/

namespace TAOCP.S4_6_3.Ex16

open TAOCP.S4_6_3 Filter Topology

def statement : Prop :=
  ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => (((binChain n).length : ℝ) - 1) / (Nat.log 2 n : ℝ))
    atTop (𝓝 L)

end TAOCP.S4_6_3.Ex16
