/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_1.Ex1

namespace TAOCP.S4_2_1.Ex1

theorem aux {e e0 : ℤ} {f f0 X : ℚ} (hf : Normalized 100 4 f) (hf0 : Normalized 100 4 f0)
    (hX : val 100 50 (e0, f0) = X) : val 100 50 (e, f) = X ↔ (e, f) = (e0, f0) := by
  constructor
  · intro h
    rw [← hX] at h
    simp only [val] at h
    obtain ⟨h1, h2⟩ := normalized_unique (by norm_num) hf hf0 h
    rw [h2, show e = e0 by omega]
  · intro h
    rw [h]
    exact hX

theorem solved : statement :=
  ⟨fun _ _ hf => aux hf
      (normalized_of_mul (by norm_num) (by norm_num) 60221400 (by norm_num) (by decide)
        (by decide))
      (by decide +kernel),
    fun _ _ hf => aux hf
      (normalized_of_mul (by norm_num) (by norm_num) 66261000 (by norm_num) (by decide)
        (by decide))
      (by decide +kernel)⟩

end TAOCP.S4_2_1.Ex1
