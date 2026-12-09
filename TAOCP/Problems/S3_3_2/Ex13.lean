/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_2

/-!
# Exercise 3.3.2-13 [M23]

Show that (16) counts the orderings of `p + q + 1` distinct values with the pattern (15): a descent, then an ascending run of length exactly `p`, then a descent, then an ascending stretch of `q` values. In the book (16) is `(p + q + 1) C(p + q, p) - C(p + q + 1, p + 1) - C(p + q + 1, 1) + 1`. The orderings are the permutations of `Fin (p + q + 1)`, positions count from `0`, and `Z u p i` says that position `i - 1` is above position `i` (or `i = 0`) and positions `i` to `i + p - 1` go up, so the pattern is `Z π p 1 ∧ Z π q (1 + p)`. The two subtracted terms are moved to the left side to avoid subtraction in `ℕ`. The statement takes `p, q ≥ 1`.

Kind: K3.
-/

open Finset

namespace TAOCP.S3_3_2.Ex13

def statement : Prop :=
  ∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
    (univ.filter fun π : Equiv.Perm (Fin (p + q + 1)) => Z (⇑π) p 1 ∧ Z (⇑π) q (1 + p)).card +
        (p + q + 1).choose (p + 1) + (p + q + 1).choose 1 =
      (p + q + 1) * (p + q).choose p + 1

end TAOCP.S3_3_2.Ex13
