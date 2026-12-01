/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.9-20 [M21]

For which coefficients `c_(mk)` is `∑_(n ≥ 0) n^m z^n = ∑_(0 ≤ k ≤ m) c_(mk) z^k / (1 - z)^(k+1)`? This is about formal power series. The coefficients are `c_(mk) = k! {m, k}`, with the Stirling numbers of the second kind. The series `1 / (1 - z)` is written as the series of ones.

Kind: K3.
-/

open PowerSeries

namespace TAOCP.S1_2_9.Ex20

def answer (m k : ℕ) : ℕ := k.factorial * stirling2 m k

def statement : Prop :=
  ∀ m : ℕ, ogf (fun n : ℕ => (n : ℚ) ^ m) =
    ∑ k ∈ Finset.range (m + 1),
      C (answer m k : ℚ) * X ^ k * ogf (fun _ : ℕ => (1 : ℚ)) ^ (k + 1)

end TAOCP.S1_2_9.Ex20
