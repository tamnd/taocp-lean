/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_1

/-!
# Exercise 5.4.1-7 [17]

What does Algorithm R do when there is no input at all? It outputs nothing, and no run is made. The statement is that replacement selection of the empty file gives no run, for every memory size `P`.

Kind: K3.
-/

namespace TAOCP.S5_4_1.Ex7

def statement : Prop :=
  ∀ P : ℕ, TAOCP.S5_4_1.runs (id : ℕ → ℕ) P [] = []

end TAOCP.S5_4_1.Ex7
