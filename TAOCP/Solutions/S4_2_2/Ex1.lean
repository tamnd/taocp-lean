/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_2.Ex1

namespace TAOCP.S4_2_2.Ex1

theorem solved : statement := by
  intro S fa fs hneg h2 h3 h4 _ _ u hu v hv
  rw [h3 u hu v hv, h3 v hv u hu, h4 v hv (-u) (hneg u hu), neg_neg, h2 u hu (-v) (hneg v hv)]

end TAOCP.S4_2_2.Ex1
