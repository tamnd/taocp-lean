/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_2

/-!
# Exercise 3.3.2-16 [15]

Part (a): with `Z_{j,t}` the largest of `U_j, ..., U_{j+t-1}`, how can the sequence of `Z_{j,t}` be obtained from the sequence of `Z_{j,t-1}` quickly and in place? The answer is `Z_{j,t} = max(Z_{j,t-1}, Z_{j+1,t-1})`. Here `windowMax U j t` is `Z_{j,t+1}`, the largest of `U_j, ..., U_{j+t}`, for values in any linear order, so the identity reads `windowMax U j (t + 1) = max (windowMax U j t) (windowMax U (j + 1) t)`. Part (b), which asks why the overlapping maxima spoil the chi-square test, is not stated.

Kind: K1.
-/

namespace TAOCP.S3_3_2.Ex16

def statement : Prop :=
  ∀ (β : Type) [LinearOrder β] (U : ℕ → β) (j t : ℕ),
    windowMax U j (t + 1) = max (windowMax U j t) (windowMax U (j + 1) t)

end TAOCP.S3_3_2.Ex16
