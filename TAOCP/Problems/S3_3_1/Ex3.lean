/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_1

/-!
# Exercise 3.3.1-3 [23]

Dice loaded as in exercise 2 are thrown 144 times, and the totals `2, ..., 12` come up `2, 6, 10, 16, 18, 32, 20, 13, 16, 9, 2` times. Apply the chi-square test with the probabilities (1) of fair dice. Does the test find that the dice are loaded, and if not, why not? The statement gives the value `V = 7 173/240` of the statistic and places it between the 25 and 50 percent points `6.737` and `9.342` of Table 1 for `ν = 10`, so the test finds nothing wrong. The reasons (the loaded table is close to the fair one, and 144 throws are too few) are an explanation, which the handbook gives.

Kind: K3.
-/

namespace TAOCP.S3_3_1.Ex3

def statement : Prop :=
  chiSquare 144 diceProb ![2, 6, 10, 16, 18, 32, 20, 13, 16, 9, 2] = 7 + 173 / 240 ∧
    (6737 / 1000 : ℚ) < 7 + 173 / 240 ∧ (7 + 173 / 240 : ℚ) < 9342 / 1000

end TAOCP.S3_3_1.Ex3
