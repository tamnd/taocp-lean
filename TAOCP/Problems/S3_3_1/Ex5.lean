/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_1

/-!
# Exercise 3.3.1-5 [22]

For the uniform distribution function of Fig. 3(b) and the twenty observations `ex5Sample` (`0.414, 0.732, ..., 0.718`), find `K_20^+` and `K_20^-` by the definitions (11), and decide whether they differ significantly from the expected behavior. The statement gives `K_20^+ = √20 · 0.258 ≈ 1.154` and `K_20^- = √20 · 0.048 ≈ 0.215`, and places them in Table 2 for `n = 20`: `K_20^+` lies between the 75 and 95 percent points `0.7975` and `1.1839`, and `K_20^-` between the 5 and 25 percent points `0.1298` and `0.3461`. Neither is outside the range from 5 to 95 percent.

Kind: K3.
-/

namespace TAOCP.S3_3_1.Ex5

def statement : Prop :=
  ksPlusSup uniformCDF (fun i => (ex5Sample i : ℝ)) = √20 * (258 / 1000) ∧
  ksMinusSup uniformCDF (fun i => (ex5Sample i : ℝ)) = √20 * (48 / 1000) ∧
  7975 / 10000 < √20 * (258 / 1000) ∧ √20 * (258 / 1000) < 11839 / 10000 ∧
  1298 / 10000 < √20 * (48 / 1000) ∧ √20 * (48 / 1000) < 3461 / 10000

end TAOCP.S3_3_1.Ex5
