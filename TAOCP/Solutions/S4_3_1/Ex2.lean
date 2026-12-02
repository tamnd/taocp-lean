/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_3_1.Ex2

namespace TAOCP.S4_3_1.Ex2

theorem solved : statement := by
  intro b n us hm hmb h
  obtain ⟨h1, h2, h3, h4⟩ := TAOCP.S4_3_1.colAdd_spec (b := b) (by omega) n us 0 hm
    (fun u hu => (h u hu).1) (fun u hu => (h u hu).2) hm
  exact ⟨h1, h2, h3, by omega, by simpa using h4⟩

end TAOCP.S4_3_1.Ex2
