/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-11 [M15]

Write `n` in binary as a sum `2^(e₁) + ... + 2^(e_r)` of `r` distinct powers of 2. Show that `n!` is divisible by `2^(n - r)` and not by `2^(n - r + 1)`. The binary form is modelled by a finite set `s` of exponents with `n = ∑_{e ∈ s} 2^e`, and `r = s.card`. The subtraction `n - r` on `ℕ` does not truncate, because each power of 2 is at least 1, so `r ≤ n`.

Kind: K1.
-/

namespace TAOCP.S1_2_5.Ex11

def statement : Prop :=
  ∀ (n : ℕ) (s : Finset ℕ), n = ∑ e ∈ s, 2 ^ e →
    2 ^ (n - s.card) ∣ n.factorial ∧ ¬ 2 ^ (n - s.card + 1) ∣ n.factorial

end TAOCP.S1_2_5.Ex11
