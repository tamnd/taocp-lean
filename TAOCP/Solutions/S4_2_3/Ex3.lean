/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_3.Ex3

namespace TAOCP.S4_2_3.Ex3

/-- The high word of a product of a word and a word below `w` is at most the first word. -/
theorem div_le_of_lt {w m l : ℕ} (hl : l < w) : m * l / w ≤ m :=
  Nat.div_le_of_le_mul (by rw [mul_comm m l]; exact Nat.mul_le_mul_right m hl.le)

theorem solved : statement := by
  intro b hb m₁ l₁ m₂ l₂ e₁ e₂ hm₁ hl₁ hm₂ hl₂ he₁ he₂
  have hw : b ^ 5 = b * b ^ 4 := by ring
  have hw0 : 0 < b ^ 5 := by positivity
  have h2 : 2 * b ^ 4 ≤ b ^ 5 := by rw [hw]; exact Nat.mul_le_mul_right _ (by omega)
  have h3 : 3 * b ^ 4 ≤ b ^ 5 := by rw [hw]; exact Nat.mul_le_mul_right _ (by omega)
  have ha := div_le_of_lt (m := m₂) hl₁
  have ht := div_le_of_lt (m := m₁) hl₂
  have ha' : m₂ * l₁ / b ^ 5 / b < b ^ 4 := Nat.div_lt_of_lt_mul (by rw [← hw]; omega)
  have ht' : m₁ * l₂ / b ^ 5 / b < b ^ 4 := Nat.div_lt_of_lt_mul (by rw [← hw]; omega)
  have hL : m₁ * m₂ % b ^ 5 / b < b ^ 4 :=
    Nat.div_lt_of_lt_mul (by rw [← hw]; exact Nat.mod_lt _ hw0)
  refine ⟨?_, by omega, by omega, ?_⟩
  · have h1 : 2 ≤ b ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) b)
    have h5 : b ^ 2 * 2 ≤ b ^ 5 := by
      rw [show b ^ 5 = b ^ 2 * b ^ 3 by ring]
      exact Nat.mul_le_mul_left _ h1
    omega
  · -- Write `a`, `t` for the high words of the cross products and `m₁ m₂ = H w + L`.
    set w := b ^ 5 with hw5
    set a := m₂ * l₁ / w
    set t := m₁ * l₂ / w
    set L := m₁ * m₂ % w
    set H := m₁ * m₂ / w
    have hS : L / b + (a / b + t / b) ≤ (L + a + t) / b :=
      calc L / b + (a / b + t / b) ≤ L / b + (a + t) / b :=
            Nat.add_le_add_left (Nat.div_add_div_le_add_div (x := a) (y := t) (z := b)) _
        _ ≤ (L + (a + t)) / b := Nat.div_add_div_le_add_div
        _ = (L + a + t) / b := by rw [Nat.add_assoc]
    have hc : (L / b + (a / b + t / b)) / b ^ 4 ≤ (L + a + t) / w :=
      calc (L / b + (a / b + t / b)) / b ^ 4 ≤ (L + a + t) / b / b ^ 4 := Nat.div_le_div_right hS
        _ = (L + a + t) / w := by rw [Nat.div_div_eq_div_mul, ← hw]
    have hHL : w * H + L = m₁ * m₂ := Nat.div_add_mod _ _
    have hsum : H + (L + a + t) / w = (m₁ * m₂ + a + t) / w := by
      rw [← hHL, show w * H + L + a + t = (L + a + t) + H * w by ring,
        Nat.add_mul_div_right _ _ hw0]
      ring
    have hprod : (m₁ + 1) * (m₂ + 1) ≤ w * w := Nat.mul_le_mul hm₁ hm₂
    have hlt : m₁ * m₂ + a + t < w * w := by nlinarith
    have hfin : (m₁ * m₂ + a + t) / w < w := Nat.div_lt_of_lt_mul hlt
    omega

end TAOCP.S4_2_3.Ex3
