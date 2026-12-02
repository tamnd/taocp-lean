/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_3_3

/-!
# Exercise 4.3.3-3 [M22]

The table of Algorithm T has `q_k = 2^(Q_k)` and `r_k = 2^(R_k)`, with `Q_0 = Q_1 = 4`, `Q_(k+1) = Q_k + R_k` and `R_k = ⌊√Q_k⌋` for `k ≥ 1`. For every `k > 0` the table satisfies `2^(q_k + 1) (2 r_k)^(r_k) ≤ 2^(q_(k-1) + q_k)`. The index is shifted in the statement, so that `k + 1` stands for `k` and no natural subtraction occurs. The sequences are `TAOCP.S4_3_3.tq` and `TAOCP.S4_3_3.tr`, with `Q_0 = Q_1 = 4` as the PDF of the book prints (the OCR text of the table is wrong in the entry `r_4 = 2^3`).

Kind: K1.
-/

namespace TAOCP.S4_3_3.Ex3

open TAOCP.S4_3_3

def statement : Prop :=
  ∀ k : ℕ, 2 ^ (tq (k + 1) + 1) * (2 * tr (k + 1)) ^ tr (k + 1) ≤ 2 ^ (tq k + tq (k + 1))

end TAOCP.S4_3_3.Ex3
