/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1
import TAOCP.Problems.S3_1.Ex7

/-! # Exercise 3.1-7: a solution -/

namespace TAOCP.S3_1.Ex7

open Function

/-- The solution of exercise 3.1-7. -/
theorem solved : statement := fun m g x hg hx =>
  let h := (rho_of_lt hg hx).1
  ⟨brent_isLeast h, fun N hN => brentLam_eq h hN⟩

end TAOCP.S3_1.Ex7
