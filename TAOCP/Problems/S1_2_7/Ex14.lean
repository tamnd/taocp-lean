/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-14 [M22]

Show that `∑_{k=1}^n H_k / k = (H_n² + H_n^(2)) / 2`, where `H_n^(2)` is the sum of `1/k²`, and evaluate `∑_{k=1}^n H_k / (k + 1)`. The second sum is `(H_(n+1)² - H_(n+1)^(2)) / 2`.

(a) The first identity.
(b) The second sum.

Kinds: (a) K1, (b) K3.
-/

namespace TAOCP.S1_2_7.Ex14

namespace a

def statement : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, harmonic k / (k : ℚ) = (harmonic n ^ 2 + harmonicPow 2 n) / 2

end a

namespace b

def answer (n : ℕ) : ℚ := (harmonic (n + 1) ^ 2 - harmonicPow 2 (n + 1)) / 2

def statement : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, harmonic k / ((k : ℚ) + 1) = answer n

end b

end TAOCP.S1_2_7.Ex14
