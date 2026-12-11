/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1
import TAOCP.Problems.S3_1.Ex6

/-! # Exercise 3.1-6: a solution -/

namespace TAOCP.S3_1.Ex6

open Function

/-- The solution of exercise 3.1-6. -/
theorem solved : statement := by
  refine ⟨fun m g x hg hx => ?_, fun m hm => ?_, fun m g x hg hx => ?_⟩
  · obtain ⟨-, hr, hle⟩ := rho_of_lt hg hx
    exact ⟨hr, hle, fun μ l hr' => hr'.eq⟩
  · exact ⟨(rho_rotate hm).1, (rho_rotate hm).2, (rho_clamp m).1, (rho_clamp m).2⟩
  · obtain ⟨h, -, -⟩ := rho_of_lt hg hx
    obtain ⟨c, hc0, -, hcx⟩ := floyd_exists h
    exact ⟨⟨c, hc0, hcx⟩, fun n hn => floyd_least h hn,
      fun n r hn hr hnx hrx => floyd_unique h hn hr hnx hrx, fun N hN => floydMuLam_eq h hN⟩

end TAOCP.S3_1.Ex6
