/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-22 [HM20]

Euler's heuristic: `(n + 1/2)! / n!` should be near `√n`, and `(n + 1/3)! / n!` near `n^(1/3)`. The natural hypothesis is that `(n + x)! / n!` is about `n^x` for large `n`. The statement checks the hypothesis in two cases: (a) for every real `x`, with `Γ(n + x + 1) / Γ(n + 1)` for `(n + x)! / n!`; (b) for every natural number `x`, with the factorials of `ℕ`. The exercise also asks what the hypothesis says about `x!` for noninteger `x`. That discussion is not in the statement, and the handbook has it.

(a) Real `x`.
(b) Natural number `x`.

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

end TAOCP.S1_2_5.Ex22
