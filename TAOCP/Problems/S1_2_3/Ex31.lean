/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-31 [M20]

Use Binet's identity of exercise 30 to write the sum of `(u_j - u_k)(v_j - v_k)` over `1 ≤ j < k ≤ n` with the three sums of `u_j v_j`, of `u_j` and of `v_j`. The answer is a function of `n` and of these three sums.

Kind: K3.
-/

namespace TAOCP.S1_2_3.Ex31

def answer (n : ℕ) (suv su sv : ℚ) : ℚ := n * suv - su * sv

def statement : Prop :=
  ∀ (n : ℕ) (u v : ℕ → ℚ),
    ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ioc j n, (u j - u k) * (v j - v k) =
      answer n (∑ j ∈ Finset.Icc 1 n, u j * v j) (∑ j ∈ Finset.Icc 1 n, u j) (∑ j ∈ Finset.Icc 1 n, v j)

end TAOCP.S1_2_3.Ex31
