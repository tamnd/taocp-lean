/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 5.2.1-21 [M25]

Let `h` and `k` be relatively prime positive integers. An integer is generable when it is `x h + y k` for naturals `x` and `y`. Then `n` is generable if and only if `h k - h - k - n` is not generable. The largest ungenerable integer is therefore `h k - h - k`.

Kind: K3.
-/

namespace TAOCP.S5_2_1.Ex21

def statement : Prop :=
  ∀ h k : ℕ, 0 < h → 0 < k → Nat.Coprime h k → ∀ n : ℤ,
    (∃ x y : ℕ, n = x * h + y * k) ↔ ¬ ∃ x y : ℕ, (h : ℤ) * k - h - k - n = x * h + y * k

end TAOCP.S5_2_1.Ex21
