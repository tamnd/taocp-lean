/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-22 [HM20]

Euler's heuristic: `(n + 1/2)! / n!` should be near `√n`, and `(n + 1/3)! / n!` near `n^(1/3)`. The natural hypothesis is that `(n + x)! / n!` is about `n^x` for large `n`, that is, the ratio of the two tends to 1. Part (a) says that the hypothesis holds for every real `x`, with `Γ(n + x + 1) / Γ(n + 1)` for `(n + x)! / n!`, so it holds in particular for every integer `x`. Part (b) is the case of a natural number `x` with the factorials of `ℕ`. Part (c) is what the hypothesis says about `x!` for other `x`. Take any function `F` with `F(0) = 1` and `F(y + 1) = (y + 1) F(y)` whenever `y` is not a negative integer, as a factorial should. If `F` meets the hypothesis at a point `x` that is not a negative integer, then `F(x)` is the limit of Eq. (13). So the hypothesis fixes `x!`, and it gives Euler's definition.

(a) Real `x`.
(b) Natural number `x`.
(c) The hypothesis gives Eq. (13).

Kind: K1 for each part.
-/

open Filter Topology

namespace TAOCP.S1_2_5.Ex22

namespace a

def statement : Prop :=
  ∀ x : ℝ, Tendsto (fun n : ℕ => Real.Gamma (n + x + 1) / Real.Gamma (n + 1) / (n : ℝ) ^ x) atTop (𝓝 1)

end a

namespace b

def statement : Prop :=
  ∀ x : ℕ, Tendsto (fun n : ℕ => ((n + x).factorial : ℝ) / (n.factorial : ℝ) / (n : ℝ) ^ x) atTop (𝓝 1)

end b

namespace c

def statement : Prop :=
  ∀ F : ℝ → ℝ, F 0 = 1 →
    (∀ y : ℝ, (∀ m : ℕ, y ≠ -((m : ℝ) + 1)) → F (y + 1) = (y + 1) * F y) →
    ∀ x : ℝ, (∀ m : ℕ, x ≠ -((m : ℝ) + 1)) →
      Tendsto (fun n : ℕ => F ((n : ℝ) + x) / F n / (n : ℝ) ^ x) atTop (𝓝 1) →
      Tendsto (fun m : ℕ => (m : ℝ) ^ x * (m.factorial : ℝ) / ∏ j ∈ Finset.Icc 1 m, (x + j))
        atTop (𝓝 (F x))

end c

end TAOCP.S1_2_5.Ex22
