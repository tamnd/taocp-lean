/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_4_2

/-!
# Exercise 3.4.2-7 [M25]

Prove that any given choice of `n` records from the `N` is obtained by Algorithm S with probability `1 / C(N, n)`, so the sample is unbiased. The probability is the sum of the weights of the decision sequences of Algorithm S that select the given set `S`, with the records numbered from `0`.

Kind: K1.
-/

namespace TAOCP.S3_4_2.Ex7

open TAOCP.S3_4_2

def statement : Prop :=
  ∀ (N n : ℕ) (S : Finset ℕ), S ⊆ Finset.range N → S.card = n →
    prob N n (fun T => T = S) = 1 / ((N.choose n : ℕ) : ℚ)

end TAOCP.S3_4_2.Ex7
