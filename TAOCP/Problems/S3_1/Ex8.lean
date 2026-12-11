/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1

/-!
# Exercise 3.1-8 [23]

Study the middle-square method for two-digit decimal numbers (`TAOCP.S3_1.msq 10 1`) from every
start `00, ..., 99`. (a) How many starts end in the cycle `00, 00, ...`? (b) How many final cycles
are there, and how long is the longest? (c) Which starts give the most distinct values before
the sequence repeats?

The answers: (a) 62 starts. (b) The periodic values are `00, 10, 24, 50, 57, 60`; four are fixed
and `24, 57` form a cycle of length 2, so there are five cycles and the longest has length 2.
(c) The number of distinct values is `μ + λ`; it is at most 15, and exactly 15 for the starts
42 and 69.

Kind: K3.
-/

namespace TAOCP.S3_1.Ex8

open Function

def statement : Prop :=
  {x | x < 100 ∧ ∃ n, (msq 10 1)^[n] x = 0}.ncard = 62 ∧
    (∀ x, x < 100 →
      (x ∈ periodicPts (msq 10 1) ↔ x ∈ ({0, 10, 24, 50, 57, 60} : Finset ℕ))) ∧
    msq 10 1 0 = 0 ∧ msq 10 1 10 = 10 ∧ msq 10 1 50 = 50 ∧ msq 10 1 60 = 60 ∧
    msq 10 1 24 = 57 ∧ msq 10 1 57 = 24 ∧
    ∀ x, x < 100 → mu (msq 10 1) x + lam (msq 10 1) x ≤ 15 ∧
      (mu (msq 10 1) x + lam (msq 10 1) x = 15 ↔ x = 42 ∨ x = 69)

end TAOCP.S3_1.Ex8
