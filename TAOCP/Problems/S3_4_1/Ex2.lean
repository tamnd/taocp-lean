/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_4_1

/-!
# Exercise 3.4.1-2 [M16]

Let `m U` be a random integer `X` between 0 and `m - 1`, and let `0 ≤ r < k`. What is the exact
probability that `⌊k U⌋ = r`, and how does it compare with `1 / k`? The answer: the values of `X`
with `⌊k X / m⌋ = r` are those from `⌈m r / k⌉` to `⌈m (r + 1) / k⌉ - 1`, so the probability is
`(⌈m (r + 1) / k⌉ - ⌈m r / k⌉) / m`, which differs from `1 / k` by less than `1 / m`. The
statement gives the count and the bound.

Kind: K3.
-/

namespace TAOCP.S3_4_1.Ex2

open Finset

def statement : Prop :=
  ∀ m k r : ℕ, 0 < m → 0 < k → r < k →
    #{x ∈ range m | ⌊((k * x : ℕ) : ℚ) / m⌋₊ = r} =
      -- the ceiling is monotone and `m r ≤ m (r + 1)`, so the subtraction does not truncate
      ⌈(m * (r + 1) : ℚ) / k⌉₊ - ⌈(m * r : ℚ) / k⌉₊ ∧
    |(#{x ∈ range m | ⌊((k * x : ℕ) : ℚ) / m⌋₊ = r} : ℚ) / m - 1 / k| < 1 / m

end TAOCP.S3_4_1.Ex2
