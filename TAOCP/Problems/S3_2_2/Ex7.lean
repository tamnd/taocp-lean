/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_2

/-!
# Exercise 3.2.2-7 [20]

Change the binary method so that the word `0` is followed by the mask `A`, and the word
`10...0` is followed by `0` instead of by `A` (`binStep'`). Show that the low-order bits then
form a complete sequence of length `2^k`: the program has period `2^k`, and each of the `2^k`
patterns of `k` adjacent bits occurs exactly once in a period.

The mask is assumed to come from a primitive polynomial modulo 2; in terms of the binary
method this means that every nonzero `k`-bit word has period `2^k - 1`, which is the hypothesis
used here (`2^k ≥ 1`, so `2^k - 1` does not truncate).

Kind: K1.
-/

namespace TAOCP.S3_2_2.Ex7

open Function

def statement : Prop :=
  ∀ k A : ℕ, 0 < k → A < 2 ^ k →
    (∀ x, 0 < x → x < 2 ^ k → minimalPeriod (binStep k A) x = 2 ^ k - 1) →
    minimalPeriod (binStep' k A) 0 = 2 ^ k ∧
      ∀ i < 2 ^ k, ∀ j < 2 ^ k, bitWindow k A i = bitWindow k A j → i = j

end TAOCP.S3_2_2.Ex7
