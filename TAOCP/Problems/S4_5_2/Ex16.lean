/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.2-16 [M22]

Divide `u` by `v` modulo `m`, for positive integers `u`, `v`, `m` with `v` prime to `m`. That is, find `w` with `0 ≤ w < m` and `u ≡ v w (mod m)`. The statement is that such a `w` exists and is unique. The solution gives the algorithm `TAOCP.S4_5_2.modDiv`, which uses the cofactor of the extended algorithm.

Kind: K1.
-/

namespace TAOCP.S4_5_2.Ex16

def statement : Prop :=
  ∀ u v m : ℕ, 0 < m → Nat.Coprime v m → ∃! w : ℕ, w < m ∧ u ≡ v * w [MOD m]

end TAOCP.S4_5_2.Ex16
