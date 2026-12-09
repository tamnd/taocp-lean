/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_5

/-!
# Exercise 6.5-1 [M27]

Take `0 ≤ k ≤ n / 2` and the lattice paths of `n` steps up or down from the origin that never go below the axis and end at height `n - 2k` or more, that is with at most `k` down steps. Each path gives a permutation of `1, ..., n`: step `i` up puts `i` into a list `B`; step `i` down puts `i` into a list `A` and moves the largest element of `B` into a list `C`; the permutation is `A`, then `B`, then `C`, each sorted. The exercise asks to prove that there are `C(n, k)` such paths, that they give `C(n, k)` permutations, and that every subset of `t` elements with `t ≤ k` or `t ≥ n - k` is the set of the first `t` entries of one of them.

The statement uses `lumPaths` and `lumPerm` of the section file. A path is its list of steps, `true` for up. The subtraction `n - k` is exact because `2 k ≤ n`. The section file checks the example `n = 4`, `k = 2` as `lum_example`.

Kind: K1.
-/

namespace TAOCP.S6_5.Ex1

def statement : Prop :=
  ∀ n k : ℕ, 2 * k ≤ n →
    (lumPaths n k).card = n.choose k ∧ ((lumPaths n k).image lumPerm).card = n.choose k ∧
      (∀ w ∈ lumPaths n k, (lumPerm w).Perm (List.range' 1 n)) ∧
      ∀ S ∈ (Finset.Icc 1 n).powerset, (S.card ≤ k ∨ n - k ≤ S.card) →
        ∃ w ∈ lumPaths n k, ((lumPerm w).take S.card).toFinset = S

end TAOCP.S6_5.Ex1
