/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_5

/-!
# Exercise 6.5-7 [M24]

The exercise asks for the means `L(t)` of exercise 6 for two combinatorial hash functions given by patterns: (a) on three bits, `00* → 0`, `1*0 → 1`, `*11 → 2`, and `101`, `010 → 3`; (b) on four bits, `00** → 0`, `*1*0 → 1`, `*111` and `101* → 2`, and `*101` and `100* → 3`. The tables are `ex7a` and `ex7b` of the section file, with the lists `ex7aLoc` and `ex7bLoc`, and the hash is `tableHash`.

The answer: (a) `L(0), ..., L(3) = 4, 3, 7/4, 1`; (b) `L(0), ..., L(4) = 4, 13/4, 7/3, 25/16, 1`.

Kind: K3.
-/

namespace TAOCP.S6_5.Ex7

def statement : Prop :=
  (avgLocs (tableHash ex7a ex7aLoc) 0 = 4 ∧ avgLocs (tableHash ex7a ex7aLoc) 1 = 3 ∧
    avgLocs (tableHash ex7a ex7aLoc) 2 = 7 / 4 ∧ avgLocs (tableHash ex7a ex7aLoc) 3 = 1) ∧
  (avgLocs (tableHash ex7b ex7bLoc) 0 = 4 ∧ avgLocs (tableHash ex7b ex7bLoc) 1 = 13 / 4 ∧
    avgLocs (tableHash ex7b ex7bLoc) 2 = 7 / 3 ∧ avgLocs (tableHash ex7b ex7bLoc) 3 = 25 / 16 ∧
    avgLocs (tableHash ex7b ex7bLoc) 4 = 1)

end TAOCP.S6_5.Ex7
