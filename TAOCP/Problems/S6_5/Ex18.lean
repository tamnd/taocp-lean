/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_5

/-!
# Exercise 6.5-18 [M35]

An associative block design `ABD(m, n)` is a table of `2 ^ n` rows of length `m` over `0`, `1`, `*`, with `m - n` stars in each row and equally many stars in each column, such that any two rows mismatch (a `0` against a `1`) in some column. Table (13) is an `ABD(4, 3)` and table (15) is an `ABD(8, 5)`. The exercise asks to prove (a) that an `ABD(m, n)` needs `m` to divide `2 ^ (n - 1) n` and `n ^ 2 ≥ 2 m (1 - 2 ^ (-n))`; (b) that for each set of `m - n` columns the rows with their stars exactly there have as many with an odd number of `1`s as with an even number; (c) to find an `ABD(4, 3)` not obtained from (13) by permuting and complementing columns; (d) to construct an `ABD(16, 9)`; (e) to construct an `ABD(16, 10)`.

`IsABD m n D` of the section file is the definition, with `nspec` the number of specified columns. In (a), `2 ^ (n - 1)` only truncates for `n = 0`, where `2 ^ (n - 1) n = 0` as in the real formula. In (c), complementing column `i` is `xor (c i)` on its digit. The section file checks that the design `abd43` of the answer to (c) is an `ABD(4, 3)`, as `abd43_isABD`.

Kind: K1.
-/

namespace TAOCP.S6_5.Ex18

open Finset

def statement : Prop :=
  (∀ m n : ℕ, ∀ D : Fin (2 ^ n) → Query (Fin m), IsABD m n D →
    m ∣ 2 ^ (n - 1) * n ∧ (2 * m * (1 - (2 : ℝ)⁻¹ ^ n) ≤ (n : ℝ) ^ 2)) ∧
  (∀ m n : ℕ, ∀ D : Fin (2 ^ n) → Query (Fin m), IsABD m n D → ∀ C : Finset (Fin m),
    (univ.filter (fun r => specified (D r) = Cᶜ ∧
      Odd (univ.filter (fun i => D r i = some true)).card)).card =
    (univ.filter (fun r => specified (D r) = Cᶜ ∧
      Even (univ.filter (fun i => D r i = some true)).card)).card) ∧
  (∃ D : Fin (2 ^ 3) → Query (Fin 4), IsABD 4 3 D ∧
    ¬ ∃ (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → Bool),
      univ.image D = univ.image (fun r i => (rivest13 r (σ i)).map (xor (c i)))) ∧
  (∃ D : Fin (2 ^ 9) → Query (Fin 16), IsABD 16 9 D) ∧
  (∃ D : Fin (2 ^ 10) → Query (Fin 16), IsABD 16 10 D)

end TAOCP.S6_5.Ex18
