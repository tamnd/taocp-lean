/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_2

/-!
# Exercise 3.3.2-14 [M15]

Suppose the value right after each run is thrown away, so that every run starts afresh and the run lengths are independent. What probabilities should the simple chi-square test on run lengths use? The answer is `p_r = 1/r! - 1/(r + 1)!` for a run of length exactly `r < t` and `p_t = 1/t!` for a run of length at least `t`. The statement counts over the `n!` orderings of `n` distinct values, as permutations of `Fin n`, for a run that starts at position `0`: it has length exactly `r` when the first `r` values go up (`Inc π 0 r`) and the first `r + 1` do not, and length at least `t` when the first `t` values go up. The run must fit, so `r + 1 ≤ n` and `t ≤ n`.

Kind: K1.
-/

open Finset

namespace TAOCP.S3_3_2.Ex14

def statement : Prop :=
  (∀ n r : ℕ, r + 1 ≤ n →
    ((univ.filter fun π : Equiv.Perm (Fin n) =>
        Inc (⇑π) 0 r ∧ ¬ Inc (⇑π) 0 (r + 1)).card : ℚ) / n.factorial =
      1 / r.factorial - 1 / (r + 1).factorial) ∧
  ∀ n t : ℕ, t ≤ n →
    ((univ.filter fun π : Equiv.Perm (Fin n) => Inc (⇑π) 0 t).card : ℚ) / n.factorial =
      1 / t.factorial

end TAOCP.S3_3_2.Ex14
