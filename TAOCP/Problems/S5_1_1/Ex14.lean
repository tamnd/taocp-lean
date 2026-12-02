/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 5.1.1-14 [M24]

Let `f_k(n)` be the number of ways to write `n` as a sum of `k` distinct positive parts, with the order of the parts ignored. Show that the sum over `k` of `(-1)^k f_k(n)` is `0`, unless `n` is `(3 j^2 - j) / 2` or `(3 j^2 + j) / 2` for some `j ≥ 0`, and that it is `(-1)^j` in that case. This is Franklin's form of Euler's pentagonal number theorem. The statement writes the two forms without division, as `2 n + j = 3 j^2` and `2 n = 3 j^2 + j`. The number `j` is unique, because the numbers `(3 j^2 ± j) / 2` are all different. The parts are the entries of `Nat.Partition`, and a partition has at most `n` parts.

Kind: K1.
-/

namespace TAOCP.S5_1_1.Ex14

open Finset

/-- The number `f_k(n)` of partitions of `n` into `k` distinct parts. -/
def distinctParts (k n : ℕ) : ℕ :=
  #(univ.filter fun p : n.Partition => p.parts.Nodup ∧ p.parts.card = k)

def statement : Prop :=
  ∀ n : ℕ,
    ((∀ j : ℕ, ¬(2 * n + j = 3 * j ^ 2 ∨ 2 * n = 3 * j ^ 2 + j)) →
      ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * distinctParts k n = 0) ∧
    ∀ j : ℕ, (2 * n + j = 3 * j ^ 2 ∨ 2 * n = 3 * j ^ 2 + j) →
      ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * distinctParts k n = (-1) ^ j

end TAOCP.S5_1_1.Ex14
