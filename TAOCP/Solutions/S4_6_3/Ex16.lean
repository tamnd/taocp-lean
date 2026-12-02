/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_6_3.Ex16

/-! # Exercise 4.6.3-16: a solution -/

namespace TAOCP.S4_6_3.Ex16

open TAOCP.S4_6_3 Filter Topology

private theorem ratio_pow (k : ℕ) (hk : 1 ≤ k) :
    (((binChain (2 ^ k)).length : ℝ) - 1) / (Nat.log 2 (2 ^ k) : ℝ) = 1 := by
  have h := (binChain_spec (2 ^ k) (by positivity)).2.2
  rw [Nat.log_pow (by norm_num), nu_pow] at h
  rw [h, Nat.log_pow (by norm_num)]
  have : (k : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private theorem ratio_pred (k : ℕ) (hk : 1 ≤ k) :
    (((binChain (2 ^ (k + 1) - 1)).length : ℝ) - 1) / (Nat.log 2 (2 ^ (k + 1) - 1) : ℝ) = 2 := by
  have hpos : 0 < 2 ^ (k + 1) - 1 := by
    have : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hlog : Nat.log 2 (2 ^ (k + 1) - 1) = k := by
    rw [Nat.log_eq_iff (by omega)]
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have h3 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    refine ⟨?_, ?_⟩ <;> omega
  have h := (binChain_spec _ hpos).2.2
  rw [hlog, nu_pow_sub_one] at h
  rw [h, hlog]
  have : (k : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- The solution of exercise 4.6.3-16: along `2 ^ k` the ratio is `1`, along `2 ^ (k + 1) - 1`
it is `2`. -/
theorem solved : statement := by
  rintro ⟨L, hL⟩
  have hu : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.lt_two_pow_self (n := k)).le) tendsto_id
  have hv : Tendsto (fun k : ℕ => 2 ^ (k + 1) - 1) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_id
    have := Nat.lt_two_pow_self (n := k + 1)
    simp only [id]
    omega
  have h1 := hL.comp hu
  have h2 := hL.comp hv
  have e1 : (fun n : ℕ => (((binChain n).length : ℝ) - 1) / (Nat.log 2 n : ℝ)) ∘ (fun k => 2 ^ k)
      =ᶠ[atTop] fun _ => (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with k hk using ratio_pow k hk
  have e2 : (fun n : ℕ => (((binChain n).length : ℝ) - 1) / (Nat.log 2 n : ℝ)) ∘
      (fun k => 2 ^ (k + 1) - 1) =ᶠ[atTop] fun _ => (2 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with k hk using ratio_pred k hk
  have a1 : L = 1 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr' e1.symm)
  have a2 : L = 2 := tendsto_nhds_unique h2 (tendsto_const_nhds.congr' e2.symm)
  linarith

end TAOCP.S4_6_3.Ex16
