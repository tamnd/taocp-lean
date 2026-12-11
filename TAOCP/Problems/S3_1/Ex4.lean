/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1

/-!
# Exercise 3.1-4 [20]

(a) Explain why `X` is never zero when step K11 of Algorithm K is reached, and what would go wrong
if it could be. (b) Use Table 1 to find the sequence of Algorithm K from `X = 3830951656`.

A pass of steps K2 to K12 is `TAOCP.S3_1.kPass`, and `TAOCP.S3_1.algK` is the whole algorithm.
Part (a) has three claims: when the second digit `Z` is at most 8 the pass runs the steps from
K(3 + Z) to K10 (the first 8 steps of `kSteps`, from position `Z` on) and then K11 and K12; the
value given to K11 is not zero; and from zero the loop of K11 never reaches `10 ^ 9`, so the step
would not end. When `Z = 9` the pass starts at K12 and skips K11. Part (b) is the sequence
`3830951656, 5870802097, 1226919902, 3172562687, 3319967479, 6065038420, 6065038420, ...`.

Kind: K1 for (a), K3 for (b).
-/

namespace TAOCP.S3_1.Ex4

open Function

def statement : Prop :=
  (∀ x : ℕ, x / 10 ^ 8 % 10 ≤ 8 →
      kPass x = k12 (k11 (((kSteps.take 8).drop (x / 10 ^ 8 % 10)).foldl (fun y g => g y) x)) ∧
      ((kSteps.take 8).drop (x / 10 ^ 8 % 10)).foldl (fun y g => g y) x ≠ 0) ∧
    (∀ j : ℕ, (fun y => 10 * y)^[j] 0 < 10 ^ 9) ∧
    algK 3830951656 = 5870802097 ∧ algK 5870802097 = 1226919902 ∧
    algK 1226919902 = 3172562687 ∧ algK 3172562687 = 3319967479 ∧
    algK 3319967479 = 6065038420 ∧ algK 6065038420 = 6065038420

end TAOCP.S3_1.Ex4
