/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.2-2 [M22]

Let `u` divide the product `v_1 v_2 ... v_n`. Show that `u` divides the product of the numbers `gcd(u, v_i)`, for `i` from `1` to `n`. The statement uses natural numbers, and the empty product is `1`.

Kind: K1.
-/

namespace TAOCP.S4_5_2.Ex2

def statement : Prop :=
  ∀ (n u : ℕ) (v : Fin n → ℕ), u ∣ ∏ i, v i → u ∣ ∏ i, Nat.gcd u (v i)

end TAOCP.S4_5_2.Ex2
