/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 4.5.1: fractions

A fraction is a pair of integers `(u, u')`, standing for `u / u'`. This file gives the reduction
to lowest terms, and multiplication and addition of fractions by formulas that divide out common
factors early. Each formula is proved equal to the operation of `ℚ`.
-/

namespace TAOCP.S4_5_1

/-- The pair `(u, v)` divided by the greatest common divisor of its entries. -/
def reduce (u v : ℤ) : ℤ × ℤ := (u / Int.gcd u v, v / Int.gcd u v)

/-- After division by the gcd the entries are relatively prime, unless both were `0`. -/
theorem reduce_coprime (u v : ℤ) (h : u ≠ 0 ∨ v ≠ 0) :
    Int.gcd (reduce u v).1 (reduce u v).2 = 1 :=
  Int.gcd_div_gcd_div_gcd (Int.gcd_pos_iff.2 h)

/-- The reduced fraction has the same value. -/
theorem reduce_value (u v : ℤ) (hv : v ≠ 0) :
    ((reduce u v).1 : ℚ) / ((reduce u v).2 : ℚ) = (u : ℚ) / (v : ℚ) := by
  have hg : (Int.gcd u v : ℤ) ≠ 0 := by
    exact_mod_cast (Int.gcd_pos_iff.2 (Or.inr hv)).ne'
  have h1 : (Int.gcd u v : ℤ) ∣ u := Int.gcd_dvd_left _ _
  have h2 : (Int.gcd u v : ℤ) ∣ v := Int.gcd_dvd_right _ _
  unfold reduce
  simp only
  generalize (Int.gcd u v : ℤ) = g at *
  obtain ⟨a, rfl⟩ := h1
  obtain ⟨b, rfl⟩ := h2
  rw [Int.mul_ediv_cancel_left _ hg, Int.mul_ediv_cancel_left _ hg]
  have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg
  push_cast
  rw [mul_div_mul_left _ _ hgq]

/-- Multiplication of `u / u'` and `v / v'`: the common factors of `u` with `v'` and of `u'` with
`v` are divided out before multiplying. -/
def mulF (u u' v v' : ℤ) : ℤ × ℤ :=
  (u / Int.gcd u v' * (v / Int.gcd u' v), u' / Int.gcd u' v * (v' / Int.gcd u v'))

/-- The product formula agrees with the product in `ℚ`. -/
theorem mulF_value (u u' v v' : ℤ) (hu : u' ≠ 0) (hv : v' ≠ 0) :
    ((mulF u u' v v').1 : ℚ) / ((mulF u u' v v').2 : ℚ) = ((u : ℚ) / u') * ((v : ℚ) / v') := by
  have g1 : (Int.gcd u v' : ℤ) ≠ 0 := by
    exact_mod_cast (Int.gcd_pos_iff.2 (Or.inr hv)).ne'
  have g2 : (Int.gcd u' v : ℤ) ≠ 0 := by
    exact_mod_cast (Int.gcd_pos_iff.2 (Or.inl hu)).ne'
  have h1 : (Int.gcd u v' : ℤ) ∣ u := Int.gcd_dvd_left _ _
  have h2 : (Int.gcd u v' : ℤ) ∣ v' := Int.gcd_dvd_right _ _
  have h3 : (Int.gcd u' v : ℤ) ∣ u' := Int.gcd_dvd_left _ _
  have h4 : (Int.gcd u' v : ℤ) ∣ v := Int.gcd_dvd_right _ _
  unfold mulF
  simp only
  generalize (Int.gcd u v' : ℤ) = d1 at *
  generalize (Int.gcd u' v : ℤ) = d2 at *
  obtain ⟨a, rfl⟩ := h1
  obtain ⟨b, rfl⟩ := h2
  obtain ⟨c, rfl⟩ := h3
  obtain ⟨e, rfl⟩ := h4
  rw [Int.mul_ediv_cancel_left _ g1, Int.mul_ediv_cancel_left _ g1,
    Int.mul_ediv_cancel_left _ g2, Int.mul_ediv_cancel_left _ g2]
  have hc : (c : ℚ) ≠ 0 := by
    intro h
    apply hu
    have : c = 0 := by exact_mod_cast h
    simp [this]
  have hb : (b : ℚ) ≠ 0 := by
    intro h
    apply hv
    have : b = 0 := by exact_mod_cast h
    simp [this]
  have hd1 : (d1 : ℚ) ≠ 0 := by exact_mod_cast g1
  have hd2 : (d2 : ℚ) ≠ 0 := by exact_mod_cast g2
  push_cast
  field_simp

/-- Addition of `u / u'` and `v / v'` through the gcd `d₁` of the denominators: with
`t = u * (v' / d₁) + v * (u' / d₁)` and `d₂ = gcd t d₁` the sum is
`(t / d₂) / ((u' / d₁) * (v' / d₂))`. -/
def addF (u u' v v' : ℤ) : ℤ × ℤ :=
  (((u * (v' / Int.gcd u' v') + v * (u' / Int.gcd u' v')) /
      Int.gcd (u * (v' / Int.gcd u' v') + v * (u' / Int.gcd u' v')) (Int.gcd u' v')),
    u' / Int.gcd u' v' * (v' / Int.gcd (u * (v' / Int.gcd u' v') + v * (u' / Int.gcd u' v'))
      (Int.gcd u' v')))

/-- The sum formula agrees with the sum in `ℚ`. -/
theorem addF_value (u u' v v' : ℤ) (hu : u' ≠ 0) (hv : v' ≠ 0) :
    ((addF u u' v v').1 : ℚ) / ((addF u u' v v').2 : ℚ) = (u : ℚ) / u' + (v : ℚ) / v' := by
  have g1 : (Int.gcd u' v' : ℤ) ≠ 0 := by
    exact_mod_cast (Int.gcd_pos_iff.2 (Or.inl hu)).ne'
  have h1 : (Int.gcd u' v' : ℤ) ∣ u' := Int.gcd_dvd_left _ _
  have h2 : (Int.gcd u' v' : ℤ) ∣ v' := Int.gcd_dvd_right _ _
  unfold addF
  simp only
  generalize (Int.gcd u' v' : ℤ) = g at *
  obtain ⟨a, rfl⟩ := h1
  obtain ⟨b, rfl⟩ := h2
  rw [Int.mul_ediv_cancel_left _ g1, Int.mul_ediv_cancel_left _ g1]
  have g2 : (Int.gcd (u * b + v * a) g : ℤ) ≠ 0 := by
    exact_mod_cast (Int.gcd_pos_iff.2 (Or.inr g1)).ne'
  have k1 : (Int.gcd (u * b + v * a) g : ℤ) ∣ u * b + v * a := Int.gcd_dvd_left _ _
  have k2 : (Int.gcd (u * b + v * a) g : ℤ) ∣ g := Int.gcd_dvd_right _ _
  generalize (Int.gcd (u * b + v * a) g : ℤ) = d at *
  obtain ⟨s, hs⟩ := k1
  obtain ⟨f, rfl⟩ := k2
  have e2 : d * f * b / d = f * b := by
    rw [mul_assoc]
    exact Int.mul_ediv_cancel_left _ g2
  rw [hs, Int.mul_ediv_cancel_left _ g2, e2]
  have hsq : (u : ℚ) * b + v * a = d * s := by exact_mod_cast hs
  have ha : (a : ℚ) ≠ 0 := by
    have : a ≠ 0 := fun h => hu (by simp [h])
    exact_mod_cast this
  have hb : (b : ℚ) ≠ 0 := by
    have : b ≠ 0 := fun h => hv (by simp [h])
    exact_mod_cast this
  have hf : (f : ℚ) ≠ 0 := by
    have : f ≠ 0 := fun h => hu (by simp [h])
    exact_mod_cast this
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast g2
  push_cast
  have n1 : (d : ℚ) * f * a ≠ 0 := mul_ne_zero (mul_ne_zero hd hf) ha
  have n2 : (d : ℚ) * f * b ≠ 0 := mul_ne_zero (mul_ne_zero hd hf) hb
  have n3 : (a : ℚ) * (f * b) ≠ 0 := mul_ne_zero ha (mul_ne_zero hf hb)
  rw [div_add_div _ _ n1 n2, div_eq_div_iff n3 (mul_ne_zero n1 n2)]
  linear_combination (-((d : ℚ) * f * (a * (f * b)))) * hsq

end TAOCP.S4_5_1
