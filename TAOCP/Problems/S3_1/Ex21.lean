/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1

/-!
# Exercise 3.1-21 [40]

Prove or disprove: the map `X ↦ f(X)` of Algorithm K on ten-digit numbers has exactly five cycles,
of lengths 3178, 1606, 1024, 943 and 1. The claim is that there are five values on cycles of these
lengths whose cycles contain every periodic ten-digit value. The answer is no: Fluhrer's 3-cycle
`0225923640, 2811514413, 0590051662` is on none of them.

Kind: K2.
-/

namespace TAOCP.S3_1.Ex21

open Function

def answer : Bool := false

def statement : Prop :=
  (∃ c : Fin 5 → ℕ, (∀ i, c i < 10 ^ 10 ∧
      minimalPeriod algK (c i) = ![3178, 1606, 1024, 943, 1] i) ∧
    ∀ y, y < 10 ^ 10 → y ∈ periodicPts algK → ∃ i n, algK^[n] (c i) = y) ↔ answer = true

end TAOCP.S3_1.Ex21
