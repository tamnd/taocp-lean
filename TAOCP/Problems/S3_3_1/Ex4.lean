/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_1

/-!
# Exercise 3.3.1-4 [23]

One die is fair, and the other shows only the faces 1 and 6, each with probability `1/2`. Find the probabilities of the totals, and apply the chi-square test to experiment 1 of (9) with them. Faces `0, ..., 5` stand for `1, ..., 6`, and the total `s + 2` is at index `s`. Every total has the probability `1/12` except `7`, which has `1/6`. The statistic is `V = 33/2`, between the 75 and 95 percent points `12.55` and `18.31` of Table 1 for `ν = 10`, so experiment 1 agrees with dice loaded in this way.

Kind: K3.
-/

namespace TAOCP.S3_3_1.Ex4

/-- The probabilities of the totals in the answer. -/
def loadedProb : Fin 11 → ℚ :=
  ![1/12, 1/12, 1/12, 1/12, 1/12, 1/6, 1/12, 1/12, 1/12, 1/12, 1/12]

def statement : Prop :=
  (∀ s : Fin 11,
    ∑ x ∈ Finset.univ.filter (fun x : Fin 6 × Fin 6 => x.1.val + x.2.val = s.val),
      (1 / 6 : ℚ) * (![1/2, 0, 0, 0, 0, 1/2] : Fin 6 → ℚ) x.2 = loadedProb s) ∧
  chiSquare 144 loadedProb exp1 = 33 / 2 ∧
  (1255 / 100 : ℚ) < 33 / 2 ∧ (33 / 2 : ℚ) < 1831 / 100

end TAOCP.S3_3_1.Ex4
