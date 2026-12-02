/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_4_2

/-!
# Exercise 3.4.2-17 [M22]

Floyd's method: start with the empty set `S` and, for `j = N - n + 1, ..., N` in this order, draw a number `k` from `1` to `j`, and add `k` to `S` if `k` is not in `S`, and `j` otherwise. Prove that this produces a random sample of `n` integers from `1` to `N`. The statement lists all the choice sequences (`Fout`, for the values `j = N - n + 1, ..., N`) and says that each `n`-subset of `{1, ..., N}` is the result of the fraction `1 / C(N, n)` of them. The subtraction `N - n` does not truncate, since `n ≤ N`.

Kind: K1.
-/

namespace TAOCP.S3_4_2.Ex17

open TAOCP.S3_4_2

def statement : Prop :=
  ∀ (N n : ℕ), n ≤ N → ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 N → T.card = n →
    ((Fout (N - n) n).countP (fun S => S = T) : ℚ) / (Multiset.card (Fout (N - n) n) : ℚ) =
      1 / ((N.choose n : ℕ) : ℚ)

end TAOCP.S3_4_2.Ex17
