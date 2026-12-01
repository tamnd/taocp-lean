/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_10

/-!
# Exercise 1.2.10-7 [M27]

Suppose the entries `X[1], ..., X[n]` of Algorithm M take exactly `m` distinct values and are otherwise random. Find the law of `A`. The values can be taken to be `0, ..., m - 1`, and the entries are then a surjection from `n` places onto `m` values, each surjection equally likely. The answer is that `A` has the same law as for `m` distinct entries in random order, namely `p_(m k)`. The statement gives the proportion of surjections with `A = k` for `1 ≤ m ≤ n`.

Kind: K3.
-/

namespace TAOCP.S1_2_10.Ex7

open TAOCP.S1_2_10

/-- The probability that `A = k`. -/
def answer (m k : ℕ) : ℚ := prob m k

def statement : Prop :=
  ∀ n m k : ℕ, 1 ≤ m → m ≤ n →
    ((Finset.univ.filter (fun f : Fin n → Fin m =>
        Function.Surjective f ∧ changes (List.ofFn (fun i => (f i : ℕ))) = k)).card : ℚ) /
      (Finset.univ.filter (fun f : Fin n → Fin m => Function.Surjective f)).card = answer m k

end TAOCP.S1_2_10.Ex7
