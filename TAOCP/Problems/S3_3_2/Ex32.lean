/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_2

/-!
# Exercise 3.3.2-32 [M20]

Decide the claim below. Take two independent random variables `X`, `Y` with one common distribution whose mean is `0`, and suppose a draw is positive with larger probability than it is negative. Is the sum `X + Y` then also positive with larger probability than negative? The claim fails, and the statement is the denial of the claim for distributions with finite support `S ⊆ ℚ` and weights `w`: nonnegative weights adding up to `1`, mean `0`, more weight on the positive values than on the negative ones. The probabilities for `X + Y` are sums of `w x w y` over pairs. A counterexample among these distributions also refutes the general claim.

Kind: K2.
-/

namespace TAOCP.S3_3_2.Ex32

def statement : Prop :=
  ¬ ∀ (S : Finset ℚ) (w : ℚ → ℚ), (∀ x ∈ S, 0 ≤ w x) → ∑ x ∈ S, w x = 1 →
    ∑ x ∈ S, w x * x = 0 →
    ∑ x ∈ S.filter (fun x => x < 0), w x < ∑ x ∈ S.filter (fun x => 0 < x), w x →
    ∑ x ∈ S, ∑ y ∈ S.filter (fun y => x + y < 0), w x * w y <
      ∑ x ∈ S, ∑ y ∈ S.filter (fun y => 0 < x + y), w x * w y

end TAOCP.S3_3_2.Ex32
