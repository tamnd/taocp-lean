/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_2

/-!
# Exercise 4.2.2-8 [20]

Take `ε = 0.0001`. For each pair of eight-digit base `10`, excess `0` floating point numbers
below, decide which of `u ≺ v (ε)`, `u ∼ v (ε)`, `u ≻ v (ε)`, `u ≈ v (ε)` hold:
(a) `u = (1, +.31415927)`, `v = (1, +.31416000)`;
(b) `u = (0, +.99997000)`, `v = (1, +.10000039)`;
(c) `u = (24, +.60221400)`, `v = (27, +.00060221)`;
(d) `u = (24, +.60221400)`, `v = (31, +.00000006)`;
(e) `u = (24, +.60221400)`, `v = (28, +.00000000)`.

The answer: in every case `u ∼ v` holds and `u ≺ v`, `u ≻ v` do not; `u ≈ v` holds in cases
(a), (b), (c) and fails in cases (d), (e).

Kind: K3.
-/

namespace TAOCP.S4_2_2.Ex8

/-- The truth values `a`, `s`, `c`, `d` of `u ≺ v`, `u ∼ v`, `u ≻ v`, `u ≈ v` for `ε = 0.0001`,
base `10` and excess `0`. -/
def Verdict (u v : ℤ × ℚ) (a s c d : Prop) : Prop :=
  (Prec 10 0 (1 / 10000) u v ↔ a) ∧ (Sim 10 0 (1 / 10000) u v ↔ s) ∧
    (Succ 10 0 (1 / 10000) u v ↔ c) ∧ (Approx 10 0 (1 / 10000) u v ↔ d)

def statement : Prop :=
  Verdict (1, 31415927 / 10 ^ 8) (1, 31416000 / 10 ^ 8) False True False True ∧
    Verdict (0, 99997000 / 10 ^ 8) (1, 10000039 / 10 ^ 8) False True False True ∧
    Verdict (24, 60221400 / 10 ^ 8) (27, 60221 / 10 ^ 8) False True False True ∧
    Verdict (24, 60221400 / 10 ^ 8) (31, 6 / 10 ^ 8) False True False False ∧
    Verdict (24, 60221400 / 10 ^ 8) (28, 0) False True False False

end TAOCP.S4_2_2.Ex8
