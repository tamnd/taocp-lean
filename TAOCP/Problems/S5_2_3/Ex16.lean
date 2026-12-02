/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_2_3

/-!
# Exercise 5.2.3-16 [20]

Design an efficient algorithm that inserts a new key into a heap of `n` keys and gives a heap of `n + 1` keys. The formal core is the climbing algorithm `heapInsert`: the new key starts at the place `n + 1` and moves up while its parent is smaller. The statement says that for every heap of naturals at the places `1` to `n`, the result is a heap at the places `1` to `n + 1`, it is a rearrangement of the old keys together with the new key, and the key climbs at most `⌊lg (n + 1)⌋` levels.

Kind: K3.
-/

namespace TAOCP.S5_2_3.Ex16

def statement : Prop :=
  ∀ (a : ℕ → ℕ) (n x : ℕ), TAOCP.S5_2_3.IsHeap a n →
    TAOCP.S5_2_3.IsHeap (TAOCP.S5_2_3.heapInsert a n x) (n + 1) ∧
      TAOCP.S5_2_3.IsPermOn (n + 1) (Function.update a (n + 1) x)
        (TAOCP.S5_2_3.heapInsert a n x) ∧
      TAOCP.S5_2_3.heapInsertMoves a n x ≤ Nat.log 2 (n + 1)

end TAOCP.S5_2_3.Ex16
