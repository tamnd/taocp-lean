/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.9-23 [M33]

L. Carlitz. (a) Show that for each `m ≥ 1` there are polynomials `f_m(z_1, ..., z_m)` and `g_m(z_1, ..., z_m)` such that the sum of `C(r, n - k_1) C(k_1, n - k_2) ... C(k_(m-1), n - k_m) z_1^(k_1) ... z_m^(k_m)` over all `k_1, ..., k_m ≥ 0` is `f_m^(n-r) g_m^r` for all integers `n ≥ r ≥ 0`. (b) Find a closed form for the cyclic sum `S_n(z_1, ..., z_m)` of `C(k_1, n - k_2) C(k_2, n - k_3) ... C(k_m, n - k_1) z_1^(k_1) ... z_m^(k_m)` in terms of `f_m` and `g_m`. This generalizes exercise 15. (c) Find a simple expression for `S_n(z, ..., z)`.

The statement is for complex `z_i` and writes `m + 1` for the number of variables, so that `m + 1 ≥ 1`. In both sums a term with some `k_i > n` is zero, so the sums run over `0 ≤ k_i ≤ n`.

(a) The polynomials are given by `f_0 = g_0 = 1` and the rule `f = z_1 g'`, `g = f' + z_1 g'`, where `f'` and `g'` are the polynomials of `z_2, ..., z_m`.

(b) Let `t = f(z_1, ..., z_(m-1), 0) + g(z_1, ..., z_m) - g(z_1, ..., z_(m-1), 0)` and `d = (-1)^m z_1 ... z_m`, and let `ρ` and `σ` be the roots of `x^2 - t x + d`. Then `S_n = (ρ^(n+1) - σ^(n+1)) / (ρ - σ)`, or `(n + 1) ρ^n` when `ρ = σ`.

(c) Let `U_N(z)` be the sum of `C(k, N - k) z^k` over `0 ≤ k ≤ N`. With `m` variables, `S_n(z, ..., z) = U_(m(n+1)-1)(z) / U_(m-1)(z)`. The statement says this without division.

Kind: K3.
-/

namespace TAOCP.S1_2_9.Ex23

/-- The pair `(f_m, g_m)` of part (a). -/
noncomputable def fg : (m : ℕ) → (Fin m → ℂ) → ℂ × ℂ
  | 0, _ => (1, 1)
  | m + 1, z => ((z 0) * (fg m (Fin.tail z)).2, (fg m (Fin.tail z)).1 + z 0 * (fg m (Fin.tail z)).2)

/-- The sum of part (a), with `m + 1` variables. The index `k` has `k 0 = r` and `k (i + 1) = k_(i+1)`. Each `k (i + 1)` is at most `n`, so `n - k (i + 1)` does not truncate. -/
def chain (m n r : ℕ) (z : Fin (m + 1) → ℂ) : ℂ :=
  ∑ k ∈ Fintype.piFinset (fun i : Fin (m + 2) => if i = 0 then {r} else Finset.range (n + 1)),
    ∏ i : Fin (m + 1), ((k i.castSucc).choose (n - k i.succ) : ℂ) * z i ^ k i.succ

/-- The cyclic sum `S_n` of part (b), with `m + 1` variables. The next index after the last one is the first one. Each `k i` is at most `n`, so `n - k _` does not truncate. -/
def cyc (m n : ℕ) (z : Fin (m + 1) → ℂ) : ℂ :=
  ∑ k ∈ Fintype.piFinset (fun _ : Fin (m + 1) => Finset.range (n + 1)),
    ∏ i : Fin (m + 1), ((k i).choose (n - k (finRotate (m + 1) i)) : ℂ) * z i ^ k i

/-- The trace `t` of part (b). -/
noncomputable def trace (m : ℕ) (z : Fin (m + 1) → ℂ) : ℂ :=
  (fg (m + 1) (Function.update z (Fin.last m) 0)).1 + (fg (m + 1) z).2 -
    (fg (m + 1) (Function.update z (Fin.last m) 0)).2

/-- The closed form of part (b), in terms of the roots `ρ` and `σ`. -/
noncomputable def answerB (n : ℕ) (ρ σ : ℂ) : ℂ :=
  if ρ = σ then ((n : ℂ) + 1) * ρ ^ n else (ρ ^ (n + 1) - σ ^ (n + 1)) / (ρ - σ)

/-- The sum `U_N(z)` of part (c). The index `k` is at most `N`, so `N - k` does not truncate. -/
def U (N : ℕ) (z : ℂ) : ℂ := ∑ k ∈ Finset.range (N + 1), (k.choose (N - k) : ℂ) * z ^ k

/-- In part (a), `r ≤ n`, so `n - r` does not truncate. In part (c) there are `m + 1` variables, and the index `(m + 1) (n + 1) - 1` is written `m n + m + n`. -/
def statement : Prop :=
  (∀ (m n r : ℕ) (z : Fin (m + 1) → ℂ), r ≤ n →
    chain m n r z = (fg (m + 1) z).1 ^ (n - r) * (fg (m + 1) z).2 ^ r) ∧
  (∀ (m n : ℕ) (z : Fin (m + 1) → ℂ) (ρ σ : ℂ), ρ + σ = trace m z →
    ρ * σ = (-1) ^ (m + 1) * ∏ i, z i → cyc m n z = answerB n ρ σ) ∧
  (∀ (m n : ℕ) (z : ℂ), cyc m n (fun _ => z) * U m z = U (m * n + m + n) z)

end TAOCP.S1_2_9.Ex23
