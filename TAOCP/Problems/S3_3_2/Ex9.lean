/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_2

/-!
# Exercise 3.3.2-9 [M21]

Change the coupon collector's test so that a segment ends as soon as it holds `w` distinct values, for a fixed `w` with `1 ≤ w ≤ d`. What probabilities replace (6)? The statement writes `w = v + 1` and counts in the finite uniform model with `d` values. A segment has length exactly `s + 1` in `d (d - 1) ... (d - w + 1) {s, w - 1}` of the `d ^ (s + 1)` cases (`StopsAt` says that the first `s` values hold fewer than `w` distinct values and all `s + 1` hold `w`). A segment is longer than `s` in the cases where the first `s` values hold fewer than `w` distinct values, and there are `∑_{j < w} d (d - 1) ... (d - j + 1) {s, j}` of these.

Kind: K1.
-/

open Finset

namespace TAOCP.S3_3_2.Ex9

def statement : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (s v : ℕ),
    (univ.filter fun y : Fin (s + 1) → α => StopsAt (v + 1) y).card =
      (Fintype.card α).descFactorial (v + 1) * stirling2 s v ∧
    (univ.filter fun y : Fin s → α => distinct y < v + 1).card =
      ∑ j ∈ range (v + 1), (Fintype.card α).descFactorial j * stirling2 s j

end TAOCP.S3_3_2.Ex9
