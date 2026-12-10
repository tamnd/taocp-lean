/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_4_1

/-!
# Exercise 3.4.1-25 [M35]

The bits of `X₁, ..., X₅` are independent and fair. What is the probability that a bit of
`X₁ | (X₂ & (X₃ | (X₄ & X₅)))` is 1, and what is the general rule? The answer is `21 / 32`, with
binary digits `.10101`. In general the chain `X₁ ∘ (X₂ ∘ (... ∘ X_{n+1}))` gives a 1 with the
probability whose binary digits are 1 for each `|` and 0 for each `&`, from left to right,
followed by a final 1. The chain is `TAOCP.S3_4_1.orAnd`, where `o i` says that the `i`-th
operation is `|`, and its probability is `TAOCP.S3_4_1.orAndProb`, the fraction of the
`2^(n + 1)` input patterns that give 1.

Kind: K3.
-/

namespace TAOCP.S3_4_1.Ex25

def statement : Prop :=
  orAndProb 4 ![true, false, true, false] = 21 / 32 ∧
  ∀ (n : ℕ) (o : Fin n → Bool),
    orAndProb n o = ∑ i : Fin n, (if o i then 1 / 2 ^ ((i : ℕ) + 1) else 0) + 1 / 2 ^ (n + 1)

end TAOCP.S3_4_1.Ex25
