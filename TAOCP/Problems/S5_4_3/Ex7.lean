/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_3

/-!
# Exercise 5.4.3-7 [M20]

A cascade merge starts from a perfect distribution of `a_{L+1}` initial runs (level `L`). Find the amount of processing saved when the one-way merges are suppressed. In the model of `TAOCP.S5_4_3.saved`, pass `q` copies `c_{P-1}(L - q)` runs of relative length `a_q`, and the saving is the sum of the products over the passes `q = 1, ..., L`. The claim is that for every number `P ≥ 2` of input tapes this sum equals `a_1 a_{L-2} + a_2 a_{L-3} + ... + a_{L-1} a_0`, where `a_n` is the first-tape count of level `n`. The subtraction `L - 1 - q` is exact because `q < L` in the sum.

Kind: K1.
-/

namespace TAOCP.S5_4_3.Ex7

open TAOCP.S5_4_3 in
def statement : Prop :=
  ∀ P : ℕ, 2 ≤ P → ∀ L : ℕ,
    saved P L = ∑ q ∈ Finset.Ico 1 L, cdist P q 0 * cdist P (L - 1 - q) 0

end TAOCP.S5_4_3.Ex7
