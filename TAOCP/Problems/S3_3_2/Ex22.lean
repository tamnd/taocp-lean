/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_2

/-!
# Exercise 3.3.2-22 [18]

For which ordering of `0, 1, ..., 9` does Algorithm P give `f = 1024`? The answer is `(9, 6, 5, 2, 3, 4, 0, 1, 7, 8)`. The statement says that among the orderings of `0, ..., 9`, as lists that are permutations of `List.range 10`, this is the only one with `algP l = 1024`. The section file checks the value for this ordering (`algP_ex22`).

Kind: K1.
-/

namespace TAOCP.S3_3_2.Ex22

def statement : Prop :=
  ∀ l : List ℕ, l.Perm (List.range 10) → (algP l = 1024 ↔ l = [9, 6, 5, 2, 3, 4, 0, 1, 7, 8])

end TAOCP.S3_3_2.Ex22
