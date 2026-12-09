/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_3_2.Ex32

namespace TAOCP.S3_3_2.Ex32

/-- The counterexample: `X = 1` with probability `2/3` and `X = -2` with probability `1/3`.
Then `X + Y` is `2`, `-1` or `-4` with probabilities `4/9`, `4/9` and `1/9`, so it is negative
with probability `5/9`. -/
theorem solved : statement := by
  intro h
  have := h {1, -2} (fun x => if x = 1 then 2 / 3 else 1 / 3)
    (by intro x _; split_ifs <;> norm_num)
    (by norm_num [Finset.sum_insert])
    (by norm_num [Finset.sum_insert])
    (by norm_num [Finset.sum_filter, Finset.sum_insert])
  norm_num [Finset.sum_filter, Finset.sum_insert] at this

end TAOCP.S3_3_2.Ex32
