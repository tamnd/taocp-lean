/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_2

/-!
# Exercise 3.3.2-4 [M12]

Prove the probabilities (4) of the gap test: a gap has length exactly `r` with probability `p (1 - p) ^ r`, and length at least `t` with probability `(1 - p) ^ t`. The statement uses the finite uniform model: the values lie in a finite type `Ω` with `d` elements, all `d ^ k` sequences of length `k` are equally likely, the range is a set `A` of `a` elements, and `p = a / d`. A gap of length exactly `r` is a sequence of `r + 1` values whose first `r` values miss `A` and whose last value is in `A`; a gap of length at least `t` means that the first `t` values all miss `A`.

Kind: K3.
-/

open Finset

namespace TAOCP.S3_3_2.Ex4

def statement : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (A : Finset Ω) (r t : ℕ),
    ((univ.filter fun u : Fin (r + 1) → Ω =>
        (∀ i : Fin r, u i.castSucc ∉ A) ∧ u (Fin.last r) ∈ A).card : ℚ) /
        (Fintype.card Ω : ℚ) ^ (r + 1) =
      (A.card / Fintype.card Ω : ℚ) * (1 - A.card / Fintype.card Ω) ^ r ∧
    ((univ.filter fun u : Fin t → Ω => ∀ i, u i ∉ A).card : ℚ) / (Fintype.card Ω : ℚ) ^ t =
      (1 - A.card / Fintype.card Ω : ℚ) ^ t

end TAOCP.S3_3_2.Ex4
