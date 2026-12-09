/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_4

/-!
# Exercise 5.4.4-3 [20]

Six tapes hold a perfect distribution of table (1): level `n` with `n` not of the form `6k + 1`.
The runs on `T1` alternate in direction starting with an ascending run at the bottom, the runs on
`T2` to `T5` alternate starting with a descending run, and `T6` is empty (`rbStart 5 n`). Prove
that read-backward polyphase merging ends with an ascending run. Table (1) places the counts so
that the last merge writes on `T1`; the statement covers every pattern of five-way merges that
ends with a single run, and says that this run is ascending.

Kind: K1.
-/

namespace TAOCP.S5_4_4.Ex3

open TAOCP.S5_4_4 in
def statement : Prop :=
  ∀ n : ℕ, n % 6 ≠ 1 → ∀ (os : List (Fin 6)) (t' : Fin 6 → List Dir),
    Merges (rbStart 5 n) os t' → tsize t' = 1 → ∀ j, t' j ≠ [] → t' j = [Dir.A]

end TAOCP.S5_4_4.Ex3
