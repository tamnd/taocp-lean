/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_3

/-!
# Exercise 6.3-7 [M26]

The fifteen keys of exercise 6.3-6 can be inserted by Algorithm D in `15!` orders. Which order gives the largest internal path length? The statement says that the largest internal path length over all orders is `38` (the root has depth `0`; this is `53` with the root on level `1`), and that some order reaches it. Stated only: the proof is a case analysis over the classes of keys with the same first two bits, not a computation.

Kind: K5.
-/

namespace TAOCP.S6_3.Ex7

open TAOCP.S6_3

/-- The 4-bit key of the number `n`, most significant bit first. -/
def bits4 (n : ℕ) : List Bool :=
  [n / 8 % 2 == 1, n / 4 % 2 == 1, n / 2 % 2 == 1, n % 2 == 1]

/-- The fifteen keys. -/
def allKeys : List (List Bool) := (List.range 15).map fun i => bits4 (i + 1)

def statement : Prop :=
  (∃ l : List (List Bool), l.Perm allKeys ∧ Dst.ipl (Dst.ofList l) = 38) ∧
    ∀ l : List (List Bool), l.Perm allKeys → Dst.ipl (Dst.ofList l) ≤ 38

end TAOCP.S6_3.Ex7
