/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 6.4-20 [M25]

Algorithm D is changed so that no second hash function is needed: the step `c` starts at `0` and grows by `1` before each move, so the probes are `h`, `h - 1`, `h - 3`, `h - 6`, and so on, modulo `M`. The exercise asks to prove that for `M = 2^m` the first `M` probes, `h - t (t + 1) / 2` for `0 ≤ t < M`, are a permutation of the cells. The statement is this claim, for every `m` and every starting cell `h`, with the cells as `ZMod (2^m)`. The division by `2` is exact because `t (t + 1)` is even. The second question of the exercise, a timing comparison of MIX programs, is not formalized.

Kind: K1.
-/

namespace TAOCP.S6_4.Ex20

def statement : Prop :=
  ∀ (m : ℕ) (h : ZMod (2 ^ m)),
    Function.Bijective
      (fun t : Fin (2 ^ m) => h - (((t : ℕ) * ((t : ℕ) + 1) / 2 : ℕ) : ZMod (2 ^ m)))

end TAOCP.S6_4.Ex20
