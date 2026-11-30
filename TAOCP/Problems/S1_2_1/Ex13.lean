/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation
import TAOCP.V1.S1_2_1

/-!
# Exercise 1.2.1-13 [M23]

Add a clock `T` to the extended Algorithm E. `T` starts at 0, and each step adds 1 to `T` before it does its work. The exercise asks for assertions that give `T ≤ 3n` at every step label, so the algorithm stops after at most `3n` steps. The statement is the bound: for positive `m` and `n`, `T ≤ 3n` at every point of the computation. The assertions are the method of proof, and the handbook gives them.

The clock does not change when the computation is at `done`, because no step runs there.

Kind: K1.
-/

namespace TAOCP.S1_2_1.Ex13

/-- One step of the extended Algorithm E with the clock `T`. -/
def stepT : (Label × Store) × ℕ → (Label × Store) × ℕ
  | (x, t) => if x.1 = .done then (x, t) else (step x, t + 1)

def statement : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → ∀ k : ℕ, (stepT^[k] (start m n, 0)).2 ≤ 3 * n

end TAOCP.S1_2_1.Ex13
