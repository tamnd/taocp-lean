/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_4

/-!
# Exercise 5.4.4-11 [20]

True or false: a read-backward merge pattern on `T` tapes that does only `(T - 1)`-way merges
needs the runs on every tape to alternate in direction; two adjacent runs of the same direction
make it fail. A pattern is a sequence of merges, each reading the top run of every tape but the
output tape, all of one direction, and writing a run of the other direction on the output tape
(`Merges`); it works when it ends with one run. The answer is true.

Kind: K2.
-/

namespace TAOCP.S5_4_4.Ex11

open TAOCP.S5_4_4 in
def statement : Prop :=
  ∀ (T : ℕ) (t t' : Fin T → List Dir) (os : List (Fin T)),
    Merges t os t' → tsize t' = 1 → ∀ j, Alt (t j)

end TAOCP.S5_4_4.Ex11
