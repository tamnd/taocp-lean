/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_4_2

/-!
# Exercise 3.4.2-5 [M24]

What is the average value of `t` when Algorithm S terminates, that is, how many of the `N` records are passed on the average before the sample is complete? The answer is `(N + 1) n / (n + 1)`. The statement is an exact identity: the expectation over the decision sequences of Algorithm S, each counted with its weight, of the number of records inspected equals `(N + 1) n / (n + 1)`, for `n ≤ N`.

Kind: K3.
-/

namespace TAOCP.S3_4_2.Ex5

open TAOCP.S3_4_2

def statement : Prop :=
  ∀ N n : ℕ, n ≤ N →
    expect N n (fun T => (inspected n (decisions N T) : ℚ)) = ((N : ℚ) + 1) * n / (n + 1)

end TAOCP.S3_4_2.Ex5
