/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.9-8 [M23]

Find the generating function of `p(n)`, the number of partitions of `n`. This is about formal power series. The generating function is the infinite product of `1 / (1 - z^k)` for `k ≥ 1`. The statement says that this product converges in the topology of coefficientwise convergence of power series, and that its value is the series of the numbers of partitions.

Kind: K3.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace TAOCP.S1_2_9.Ex8

noncomputable def answer (k : ℕ) : ℚ⟦X⟧ := (1 - X ^ k)⁻¹

def statement : Prop :=
  HasProd (fun i : ℕ => answer (i + 1)) (ogf (fun n => (Fintype.card (Nat.Partition n) : ℚ)))

end TAOCP.S1_2_9.Ex8
