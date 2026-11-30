/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-21 [HM25]

Arbogast's formula for the `n`th derivative of a composite `w (u (x))`. It is a sum over `j` from 0 to `n` and over the tuples `(k₁, ..., k_n)` of nonnegative integers with `k₁ + ... + k_n = j` and `k₁ + 2 k₂ + ... + n k_n = n`. The term of a tuple is `n! / (k₁! (1!)^k₁ ... k_n! (n!)^k_n)` times `(D u)^k₁ ... (D^n u)^k_n` times `D^j w`, with `w` taken at `u (x)`. The statement asks for `n` times continuous differentiability of `w` and `u`, which is enough. The tuples are the functions `Fin n → ℕ`, each with entries at most `n`.

Kind: K1.
-/

namespace TAOCP.S1_2_5.Ex21

def statement : Prop :=
  ∀ (n : ℕ) (w u : ℝ → ℝ), ContDiff ℝ n w → ContDiff ℝ n u → ∀ x : ℝ,
    iteratedDeriv n (w ∘ u) x =
      ∑ j ∈ Finset.range (n + 1),
        ∑ k ∈ (Fintype.piFinset fun _ : Fin n => Finset.range (n + 1)).filter
            (fun k : Fin n → ℕ => ∑ i : Fin n, k i = j ∧ ∑ i : Fin n, ((i : ℕ) + 1) * k i = n),
          (n.factorial : ℝ) / (∏ i : Fin n, ((k i).factorial * (((i : ℕ) + 1).factorial : ℝ) ^ k i)) *
            (∏ i : Fin n, (iteratedDeriv ((i : ℕ) + 1) u x) ^ k i) * iteratedDeriv j w (u x)

end TAOCP.S1_2_5.Ex21
