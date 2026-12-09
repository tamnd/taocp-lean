/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_3_1.Ex13

namespace TAOCP.S3_3_1.Ex13

theorem solved : statement := fun _ _ _ hx hF hc hb =>
  ⟨ksPlusSup_eq hx hF (fun t => (hb t).1) (fun t => (hb t).2),
    ksMinusSup_eq hx hF hc (fun t => (hb t).1) (fun t => (hb t).2)⟩

end TAOCP.S3_3_1.Ex13
