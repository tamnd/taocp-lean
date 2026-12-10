/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_3_2.Ex11

namespace TAOCP.S4_3_2.Ex11

/-- The method for a residue `s < q`, where `2 s mod q` is the residue of `2 s`. -/
theorem half_residue {q s : ℕ} (hq : q % 2 = 1) (hs : s < q) :
    s = if 2 * s % q % 2 = 0 then 2 * s % q / 2 else (2 * s % q + q) / 2 := by
  rcases Nat.lt_or_ge (2 * s) q with h | h
  · rw [Nat.mod_eq_of_lt h]
    split_ifs <;> omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show 2 * s - q < q by omega)]
    split_ifs <;> omega

/-- The method for one odd modulus `q`. -/
theorem half_mod {q u : ℕ} (hq : q % 2 = 1) (hu : u % 2 = 0) :
    (u / 2) % q = if u % q % 2 = 0 then u % q / 2 else (u % q + q) / 2 := by
  obtain ⟨w, rfl⟩ : ∃ w, u = 2 * w := ⟨u / 2, by omega⟩
  rw [show 2 * w / 2 = w by omega]
  have hq0 : 0 < q := by omega
  have e : 2 * w = 2 * (w % q) + q * (2 * (w / q)) := by
    conv_lhs => rw [← Nat.mod_add_div w q]
    ring
  rw [e, Nat.add_mul_mod_self_left]
  exact half_residue hq (Nat.mod_lt w hq0)

theorem solved : statement := fun _ _ _ hm hu j => half_mod (hm j) hu

end TAOCP.S4_3_2.Ex11
