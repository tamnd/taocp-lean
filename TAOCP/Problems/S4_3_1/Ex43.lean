/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_3_1

/-!
# Exercise 4.3.1-43 [22]

Gray values are integers `u` in `[0, 255]` standing for the fraction `u / 255`. For two of them, the product `u v / 255` is wanted as the nearest integer `w`. Prove that `w` is obtained from `t = u v + 128` and `w = ⌊(t / 256 + t) / 256⌋`, where the inner division is exact. The statement says that this `w`, computed in `ℚ` and floored, is at least as close to `u v / 255` as every integer `z`; the distances are scaled by `255` to stay in `ℤ`.

Kind: K3.
-/

namespace TAOCP.S4_3_1.Ex43

open TAOCP.S4_3_1

def statement : Prop :=
  ∀ u v : ℕ, u ≤ 255 → v ≤ 255 → ∀ z : ℤ,
    |255 * ⌊(((u * v + 128 : ℕ) : ℚ) / 256 + ((u * v + 128 : ℕ) : ℚ)) / 256⌋ - (u * v : ℕ)| ≤
      |255 * z - (u * v : ℕ)|

end TAOCP.S4_3_1.Ex43
