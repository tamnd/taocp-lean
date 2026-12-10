/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_2

/-!
# Exercise 3.2.2-13 [M20]

Let `(X_n)` and `(Y_n)` be eventually periodic sequences of integers modulo `m`, with period
lengths `λ₁` and `λ₂`. If `λ₁` and `λ₂` are coprime, show that `Z_n = (X_n + Y_n) mod m` has
period length `λ₁ λ₂`.

Kind: K1.
-/

namespace TAOCP.S3_2_2.Ex13

def statement : Prop :=
  ∀ (m : ℕ) (X Y : ℕ → ZMod m), 0 < period X → 0 < period Y →
    Nat.Coprime (period X) (period Y) →
    period (fun n => X n + Y n) = period X * period Y

end TAOCP.S3_2_2.Ex13
