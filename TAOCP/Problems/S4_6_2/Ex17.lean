/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.6.2-17 [M23]

In a field `F` with `13 ^ 2` elements, how many elements have order `f`, for each `f` with
`1 ≤ f < 13 ^ 2`? The order of `a` is the least `m > 0` with `a ^ m = 1`.

The statement gives the answer: `φ(f)` elements when `f` divides `168 = 13 ^ 2 - 1`, and none
otherwise.

Kind: K3.
-/

namespace TAOCP.S4_6_2.Ex17

def statement : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 13 ^ 2 →
    ∀ f : ℕ, 1 ≤ f → f < 13 ^ 2 →
      Nat.card {a : F // orderOf a = f} = if f ∣ 168 then Nat.totient f else 0

end TAOCP.S4_6_2.Ex17
