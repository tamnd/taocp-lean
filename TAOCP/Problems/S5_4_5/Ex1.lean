/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_5

/-!
# Exercise 5.4.5-1 [22]

Generalize Sobel's oscillating sort shown in the text for five tapes and sixteen runs: specify an
algorithm that sorts `S = P ^ L` initial runs on `T = P + 1 ≥ 3` tapes, as simply as possible.
Here an algorithm is a list of tape operations for each `P` and `L`. The statement asks that,
on the tape model of `TAOCP.S5_4_5`, it ends with one run of all `P ^ L` initial runs on one tape
and nothing on the others, in direction `A` flipped `L` times, at the cost of `L + 1` passes over
the data, and that for `P = 4, L = 2` it does the nine phases of the text. Simplicity is not
stated.

Kind: K5.
-/

namespace TAOCP.S5_4_5.Ex1

def statement : Prop :=
  ∃ alg : ℕ → ℕ → List Op,
    (∀ P L : ℕ, 2 ≤ P → ∃ j < P + 1,
      exec (P + 1) (alg P L) (St.init (P ^ L)) =
        some ⟨push (fun _ => []) j (TAOCP.S5_4_4.Dir.A.iter L, P ^ L), 0, (L + 1) * P ^ L⟩) ∧
    alg 4 2 = textPhases.flatten

end TAOCP.S5_4_5.Ex1
