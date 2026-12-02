/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_2_5

/-!
# Exercise 5.2.5-8 [20]

The radix sorts of the text take nonnegative keys. Say what changes when the keys are in two's complement or in ones' complement notation. The model is a key of `q + 1` digits in an even radix `M`, read as a bit pattern, with the pattern at least `M ^ (q + 1) / 2` negative. The change is on the last pass only: the piles are hooked starting from the pile `M / 2`, which is `TAOCP.S5_2_5.radixSigned`. The statement is that, for every even `M > 0`, the result lists the records in increasing order of the value of the key, for two's complement (`twosVal`) and for ones' complement (`onesVal`).

Kind: K5.
-/

namespace TAOCP.S5_2_5.Ex8

def statement : Prop :=
  ∀ (M q : ℕ), 0 < M → M % 2 = 0 → ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, x.1 < M ^ (q + 1)) →
    (TAOCP.S5_2_5.radixSigned M q Prod.fst l).Pairwise
        (fun a b => TAOCP.S5_2_5.twosVal M (q + 1) a.1 ≤ TAOCP.S5_2_5.twosVal M (q + 1) b.1) ∧
      (TAOCP.S5_2_5.radixSigned M q Prod.fst l).Pairwise
        (fun a b => TAOCP.S5_2_5.onesVal M (q + 1) a.1 ≤ TAOCP.S5_2_5.onesVal M (q + 1) b.1)

end TAOCP.S5_2_5.Ex8
