/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_5

/-!
# Exercise 5.4.5-2 [24]

When `S` is not a power of `P`, Sobel's method can pretend that `S` is the next power `P ^ L`,
with dummy runs; for `S = 6` on five tapes this costs `18`, while stopping after Phase 3 of the
text and merging the six runs at once onto `T4` costs `16`. Modify the algorithm of exercise 1 so
that it gets an ending of this kind when `S` is not a power of `P`.

The modified algorithm is `TAOCP.S5_4_5.sobelE`: it follows Sobel's method for
`L = ⌈log_P S⌉` and, as soon as the input is exhausted and every tape holds at most one run of
positive length (at least two of them holding one), it does the final merge onto the last tape
that holds none. Its operations are a prefix of Sobel's followed by at most one final merge
(`TAOCP.S5_4_5.withEnd_prefix`). The statement says that it sorts the `S` runs, never costs more
than the padded method, and costs `16` in the example. It does not always cost less when `S` is
not a power of `P`: for `T = 5` and `S = 30` both cost `120`.

Kind: K5.
-/

namespace TAOCP.S5_4_5.Ex2

def statement : Prop :=
  (∀ P S : ℕ, 2 ≤ P → 1 ≤ S →
    ∃ s, exec (P + 1) (sobelE P S) (St.init S) = some s ∧ Sorted (P + 1) S s ∧
      s.cost ≤ (Nat.clog P S + 1) * S) ∧
  (exec 5 (sobelE 4 6) (St.init 6)).map St.cost = some 16

end TAOCP.S5_4_5.Ex2
