/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 4.5.2: the greatest common divisor

This file has three algorithms on natural numbers and their proofs.

* `euclid`, the remainder algorithm. It is proved equal to `Nat.gcd` (`euclid_eq_gcd`). `euclidSteps` counts the division steps. Lamé's bound (`fib_le_of_euclidSteps`) says that `k` steps force the smaller number to be at least `fib (k + 1)`, and `euclidSteps_fib` shows that consecutive Fibonacci numbers reach the bound.
* `binGcd`, the binary algorithm with shifts and subtractions only. It is proved equal to `Nat.gcd` (`binGcd_eq_gcd`). `binSteps` counts the recursive calls, and `binSteps_le` bounds them by the sum of the bit lengths of the two arguments.
* `extLoop`, the extended algorithm that carries two cofactors. Its first triple is Mathlib's `Nat.xgcdAux` (`extLoop_fst`), so it returns `Nat.gcd`, `Nat.gcdA` and `Nat.gcdB` (`extGcd_eq`). Its last triple has the cofactors of zero (`extLoop_snd`).

All the functions use `ℕ` and keep the divisor as the first argument, the order of Mathlib's `Nat.xgcdAux`. A subtraction on `ℕ` appears only in `binGcd`, behind the test `v ≤ u` or `u ≤ v`.

Not here: the analysis of the average number of steps (Theorem D, the limits of Brent) and the algorithms for large numbers (Lehmer, Gosper).
-/

namespace TAOCP.S4_5_2

/-! ### Euclid's algorithm -/

/-- The remainder algorithm: the divisor `u` is first. It stops when `u = 0` and returns `v`. -/
def euclid (u v : ℕ) : ℕ :=
  if u = 0 then v else euclid (v % u) u
termination_by u
decreasing_by exact Nat.mod_lt _ (by omega)

/-- The number of division steps that `euclid` performs. -/
def euclidSteps (u v : ℕ) : ℕ :=
  if u = 0 then 0 else euclidSteps (v % u) u + 1
termination_by u
decreasing_by exact Nat.mod_lt _ (by omega)

theorem euclid_zero (v : ℕ) : euclid 0 v = v := by
  rw [euclid]; simp

theorem euclid_pos (u v : ℕ) (h : u ≠ 0) : euclid u v = euclid (v % u) u := by
  rw [euclid]; simp [h]

theorem euclidSteps_zero (v : ℕ) : euclidSteps 0 v = 0 := by
  rw [euclidSteps]; simp

theorem euclidSteps_pos (u v : ℕ) (h : u ≠ 0) :
    euclidSteps u v = euclidSteps (v % u) u + 1 := by
  rw [euclidSteps]; simp [h]

/-- Euclid's algorithm computes the greatest common divisor. -/
theorem euclid_eq_gcd (u v : ℕ) : euclid u v = Nat.gcd u v := by
  induction u using Nat.strong_induction_on generalizing v with
  | _ u ih =>
    by_cases h : u = 0
    · simp [h, euclid_zero]
    · rw [euclid_pos u v h, ih _ (Nat.mod_lt _ (Nat.pos_of_ne_zero h)), ← Nat.gcd_rec]

/-- Lamé's bound. If `0 < u < v`, then the algorithm needs `k` steps only when `u` is at least
`fib (k + 1)` and `v` is at least `fib (k + 2)`. -/
theorem fib_le_of_euclidSteps (u v : ℕ) (h0 : 0 < u) (huv : u < v) :
    Nat.fib (euclidSteps u v + 1) ≤ u ∧ Nat.fib (euclidSteps u v + 2) ≤ v := by
  induction u using Nat.strong_induction_on generalizing v with
  | _ u ih =>
    rw [euclidSteps_pos u v h0.ne']
    by_cases hr : v % u = 0
    · rw [hr, euclidSteps_zero]
      refine ⟨?_, ?_⟩
      · simp; omega
      · simp [Nat.fib_add_two]
        omega
    · have hrpos : 0 < v % u := Nat.pos_of_ne_zero hr
      have hlt : v % u < u := Nat.mod_lt _ h0
      obtain ⟨h1, h2⟩ := ih (v % u) hlt u hrpos hlt
      have hv : u + v % u ≤ v := by
        have h3 := Nat.mod_add_div v u
        have hq : 1 ≤ v / u := by
          rw [Nat.one_le_div_iff h0]; exact huv.le
        have h4 := Nat.mul_le_mul_left u hq
        omega
      refine ⟨h2, ?_⟩
      generalize euclidSteps (v % u) u = k at h1 h2 ⊢
      rw [Nat.fib_add_two]
      show Nat.fib (k + 1) + Nat.fib (k + 2) ≤ v
      omega

/-- Consecutive Fibonacci numbers are the worst case: `fib (n + 3)` and `fib (n + 2)` need
exactly `n + 1` steps, when the divisor `fib (n + 2)` is first. -/
theorem euclidSteps_fib (n : ℕ) : euclidSteps (Nat.fib (n + 2)) (Nat.fib (n + 3)) = n + 1 := by
  induction n with
  | zero => simp [euclidSteps_pos, euclidSteps_zero, Nat.fib_add_two]
  | succ n ih =>
    have hpos : 0 < Nat.fib (n + 3) := Nat.fib_pos.2 (by omega)
    have hmod : Nat.fib (n + 4) % Nat.fib (n + 3) = Nat.fib (n + 2) := by
      rw [Nat.fib_add_two (n := n + 2)]
      have : Nat.fib (n + 2) < Nat.fib (n + 3) := Nat.fib_lt_fib_succ (by omega)
      rw [Nat.add_comm, Nat.add_mod_left, Nat.mod_eq_of_lt this]
    rw [euclidSteps_pos _ _ hpos.ne', hmod, ih]

/-- Few steps for small divisors: `u < fib (k + 1)` means fewer than `k` steps. -/
theorem euclidSteps_lt (u v k : ℕ) (h : 0 < u) (huv : u < v) (hu : u < Nat.fib (k + 1)) :
    euclidSteps u v < k := by
  have h1 := (fib_le_of_euclidSteps u v h huv).1
  by_contra hk
  have hmono : Nat.fib (k + 1) ≤ Nat.fib (euclidSteps u v + 1) :=
    Nat.fib_mono (by omega)
  omega
/-! ### The binary algorithm -/


/-- The binary algorithm for `gcd`. Both even: factor out `2`. One even: halve it. Both odd:
replace the larger by half of the difference. The subtractions are of the smaller from the larger. -/
def binGcd (u v : ℕ) : ℕ :=
  if hu : u = 0 then v
  else if hv : v = 0 then u
  else if hu2 : u % 2 = 0 then
    (if hv2 : v % 2 = 0 then 2 * binGcd (u / 2) (v / 2) else binGcd (u / 2) v)
  else if hv2 : v % 2 = 0 then binGcd u (v / 2)
  else if hle : v ≤ u then binGcd ((u - v) / 2) v
  else binGcd u ((v - u) / 2)
termination_by u + v
decreasing_by all_goals omega

/-- The number of recursive calls of `binGcd`. -/
def binSteps (u v : ℕ) : ℕ :=
  if hu : u = 0 then 0
  else if hv : v = 0 then 0
  else if hu2 : u % 2 = 0 then
    (if hv2 : v % 2 = 0 then binSteps (u / 2) (v / 2) + 1 else binSteps (u / 2) v + 1)
  else if hv2 : v % 2 = 0 then binSteps u (v / 2) + 1
  else if hle : v ≤ u then binSteps ((u - v) / 2) v + 1
  else binSteps u ((v - u) / 2) + 1
termination_by u + v
decreasing_by all_goals omega

/-- The binary algorithm computes the greatest common divisor. -/
theorem binGcd_eq_gcd (u v : ℕ) : binGcd u v = Nat.gcd u v := by
  induction' h : u + v using Nat.strong_induction_on with s ih generalizing u v
  rw [binGcd]
  by_cases hu : u = 0
  · simp [hu]
  simp only [hu, ↓reduceDIte]
  by_cases hv : v = 0
  · simp [hv]
  simp only [hv, ↓reduceDIte]
  by_cases hu2 : u % 2 = 0
  · simp only [hu2, ↓reduceDIte]
    obtain ⟨a, rfl⟩ : ∃ a, u = 2 * a := ⟨u / 2, by omega⟩
    by_cases hv2 : v % 2 = 0
    · simp only [hv2, ↓reduceDIte]
      obtain ⟨b, rfl⟩ : ∃ b, v = 2 * b := ⟨v / 2, by omega⟩
      have e1 : 2 * a / 2 = a := by omega
      have e2 : 2 * b / 2 = b := by omega
      rw [e1, e2, ih (a + b) (by omega) a b rfl, Nat.gcd_mul_left]
    · simp only [hv2, ↓reduceDIte]
      have e1 : 2 * a / 2 = a := by omega
      rw [e1, ih (a + v) (by omega) a v rfl]
      have hc : Nat.Coprime 2 v := by
        refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 ?_
        omega
      rw [Nat.Coprime.gcd_mul_left_cancel a hc]
  · simp only [hu2, ↓reduceDIte]
    by_cases hv2 : v % 2 = 0
    · simp only [hv2, ↓reduceDIte]
      obtain ⟨b, rfl⟩ : ∃ b, v = 2 * b := ⟨v / 2, by omega⟩
      have e2 : 2 * b / 2 = b := by omega
      rw [e2, ih (u + b) (by omega) u b rfl]
      have hc : Nat.Coprime 2 u := by
        refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 ?_
        omega
      rw [Nat.gcd_comm u (2 * b), Nat.Coprime.gcd_mul_left_cancel b hc, Nat.gcd_comm]
    · simp only [hv2, ↓reduceDIte]
      by_cases hle : v ≤ u
      · simp only [hle, ↓reduceDIte]
        obtain ⟨c, hc⟩ : ∃ c, u - v = 2 * c := ⟨(u - v) / 2, by omega⟩
        have e : (u - v) / 2 = c := by omega
        rw [e, ih (c + v) (by omega) c v rfl]
        have hcop : Nat.Coprime 2 v := by
          refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 ?_
          omega
        have hu' : u = 2 * c + v := by omega
        rw [hu', Nat.gcd_add_self_left, Nat.Coprime.gcd_mul_left_cancel c hcop]
      · simp only [hle, ↓reduceDIte]
        obtain ⟨c, hc⟩ : ∃ c, v - u = 2 * c := ⟨(v - u) / 2, by omega⟩
        have e : (v - u) / 2 = c := by omega
        rw [e, ih (u + c) (by omega) u c rfl]
        have hcop : Nat.Coprime 2 u := by
          refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 ?_
          omega
        have hv' : v = 2 * c + u := by omega
        rw [hv', Nat.gcd_add_self_right, Nat.gcd_comm u (2 * c),
          Nat.Coprime.gcd_mul_left_cancel c hcop, Nat.gcd_comm]

/-- The number of bits of `n`, as `Nat.size`: `size 0 = 0`. -/
private theorem size_le_of_le_half (m n : ℕ) (hn : 0 < n) (h : m ≤ n / 2) :
    Nat.size m + 1 ≤ Nat.size n := by
  have h1 : n < 2 ^ Nat.size n := Nat.lt_size_self n
  have h2 : 1 ≤ Nat.size n := by
    by_contra hc
    have : Nat.size n = 0 := by omega
    rw [this] at h1
    simp at h1
    omega
  have h3 : m < 2 ^ (Nat.size n - 1) := by
    have : n / 2 < 2 ^ (Nat.size n - 1) := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ]
      have : Nat.size n - 1 + 1 = Nat.size n := by omega
      rw [this]; exact h1
    omega
  have := Nat.size_le.2 h3
  omega

/-- The recursion depth of the binary algorithm is at most the sum of the bit lengths. Each call
removes a bit from one argument. -/
theorem binSteps_le (u v : ℕ) : binSteps u v ≤ Nat.size u + Nat.size v := by
  induction' h : u + v using Nat.strong_induction_on with s ih generalizing u v
  rw [binSteps]
  by_cases hu : u = 0
  · simp [hu]
  simp only [hu, ↓reduceDIte]
  by_cases hv : v = 0
  · simp [hv]
  simp only [hv, ↓reduceDIte]
  have hup : 0 < u := Nat.pos_of_ne_zero hu
  have hvp : 0 < v := Nat.pos_of_ne_zero hv
  by_cases hu2 : u % 2 = 0
  · simp only [hu2, ↓reduceDIte]
    have hs := size_le_of_le_half (u / 2) u hup le_rfl
    by_cases hv2 : v % 2 = 0
    · simp only [hv2, ↓reduceDIte]
      have hs2 := size_le_of_le_half (v / 2) v hvp le_rfl
      have := ih (u / 2 + v / 2) (by omega) (u / 2) (v / 2) rfl
      omega
    · simp only [hv2, ↓reduceDIte]
      have := ih (u / 2 + v) (by omega) (u / 2) v rfl
      omega
  · simp only [hu2, ↓reduceDIte]
    by_cases hv2 : v % 2 = 0
    · simp only [hv2, ↓reduceDIte]
      have hs2 := size_le_of_le_half (v / 2) v hvp le_rfl
      have := ih (u + v / 2) (by omega) u (v / 2) rfl
      omega
    · simp only [hv2, ↓reduceDIte]
      by_cases hle : v ≤ u
      · simp only [hle, ↓reduceDIte]
        have hs := size_le_of_le_half ((u - v) / 2) u hup (by omega)
        have := ih ((u - v) / 2 + v) (by omega) ((u - v) / 2) v rfl
        omega
      · simp only [hle, ↓reduceDIte]
        have hs2 := size_le_of_le_half ((v - u) / 2) v hvp (by omega)
        have := ih (u + (v - u) / 2) (by omega) u ((v - u) / 2) rfl
        omega

/-! ### The extended algorithm -/

/-- The extended algorithm. The state is two triples `(r, s, t)` with `s * u + t * v = r`, in the
order of Mathlib's `Nat.xgcdAux`: the first triple holds the divisor. When the remainder is `0` the
function returns both triples, the dividend triple first. -/
def extLoop (r : ℕ) (s t : ℤ) (r' : ℕ) (s' t' : ℤ) : (ℕ × ℤ × ℤ) × (ℕ × ℤ × ℤ) :=
  if r = 0 then ((r', s', t'), (0, s, t))
  else extLoop (r' % r) (s' - (r' / r : ℕ) * s) (t' - (r' / r : ℕ) * t) r s t
termination_by r
decreasing_by exact Nat.mod_lt _ (by omega)

theorem extLoop_unfold (r : ℕ) (s t : ℤ) (r' : ℕ) (s' t' : ℤ) :
    extLoop r s t r' s' t' = if r = 0 then ((r', s', t'), (0, s, t))
      else extLoop (r' % r) (s' - (r' / r : ℕ) * s) (t' - (r' / r : ℕ) * t) r s t := by
  rw [extLoop]

/-- The extended algorithm on `u` and `v`: the greatest common divisor and two cofactors. -/
def extGcd (u v : ℕ) : ℕ × ℤ × ℤ := (extLoop u 1 0 v 0 1).1

/-- The first triple of `extLoop` is Mathlib's `Nat.xgcdAux`. -/
theorem extLoop_fst (r : ℕ) (s t : ℤ) (r' : ℕ) (s' t' : ℤ) :
    (extLoop r s t r' s' t').1 = Nat.xgcdAux r s t r' s' t' := by
  induction r using Nat.strong_induction_on generalizing s t r' s' t' with
  | _ r ih =>
    rw [extLoop_unfold]
    by_cases h : r = 0
    · subst h; simp [Nat.xgcd_zero_left]
    · simp only [h, ↓reduceIte]
      rw [Nat.xgcdAux_rec (Nat.pos_of_ne_zero h)]
      exact ih _ (Nat.mod_lt _ (Nat.pos_of_ne_zero h)) _ _ _ _ _

/-- The extended algorithm returns `Nat.gcd`, `Nat.gcdA` and `Nat.gcdB`. -/
theorem extGcd_eq (u v : ℕ) : extGcd u v = (Nat.gcd u v, Nat.gcdA u v, Nat.gcdB u v) := by
  unfold extGcd
  rw [extLoop_fst, Nat.xgcdAux_val, Nat.xgcd_val]

/-- Bézout: the cofactors of the extended algorithm satisfy `u * x + v * y = gcd u v`. -/
theorem extGcd_bezout (u v : ℕ) :
    (u : ℤ) * (extGcd u v).2.1 + v * (extGcd u v).2.2 = (extGcd u v).1 := by
  rw [extGcd_eq]
  exact (Nat.gcd_eq_gcd_ab u v).symm

/-- The invariants of the loop. If both triples satisfy `s * u + t * v = r` and the determinant
`s' * t - t' * s` is `1` or `-1`, then the final dividend triple satisfies the same equation, the
final divisor triple is `(0, b1, b2)` with `b1 * u + b2 * v = 0`, and the determinant of the final
cofactors is again `1` or `-1`. -/
theorem extLoop_inv (u v : ℕ) (r : ℕ) (s t : ℤ) (r' : ℕ) (s' t' : ℤ)
    (h1 : s * u + t * v = r) (h2 : s' * u + t' * v = r')
    (hd : s' * t - t' * s = 1 ∨ s' * t - t' * s = -1) :
    (extLoop r s t r' s' t').2.1 = 0 ∧
      (extLoop r s t r' s' t').2.2.1 * u + (extLoop r s t r' s' t').2.2.2 * v = 0 ∧
      (extLoop r s t r' s' t').1.2.1 * u + (extLoop r s t r' s' t').1.2.2 * v =
        (extLoop r s t r' s' t').1.1 ∧
      ((extLoop r s t r' s' t').1.2.1 * (extLoop r s t r' s' t').2.2.2 -
        (extLoop r s t r' s' t').1.2.2 * (extLoop r s t r' s' t').2.2.1 = 1 ∨
      (extLoop r s t r' s' t').1.2.1 * (extLoop r s t r' s' t').2.2.2 -
        (extLoop r s t r' s' t').1.2.2 * (extLoop r s t r' s' t').2.2.1 = -1) := by
  induction r using Nat.strong_induction_on generalizing s t r' s' t' with
  | _ r ih =>
    rw [extLoop_unfold]
    by_cases h : r = 0
    · subst h
      simp only [↓reduceIte]
      refine ⟨trivial, ?_, ?_, ?_⟩
      · simpa using h1
      · simpa using h2
      · rcases hd with hd | hd
        · left; linarith
        · right; linarith
    · simp only [h, ↓reduceIte]
      have hr := Nat.pos_of_ne_zero h
      have hdiv : (r' : ℤ) = (r : ℤ) * ((r' / r : ℕ) : ℤ) + ((r' % r : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod r' r).symm
      refine ih (r' % r) (Nat.mod_lt _ hr) _ _ r s t ?_ h1 ?_
      · have e : ((s' - ((r' / r : ℕ) : ℤ) * s) * u + (t' - ((r' / r : ℕ) : ℤ) * t) * v : ℤ) =
            (s' * u + t' * v) - ((r' / r : ℕ) : ℤ) * (s * u + t * v) := by ring
        rw [e, h1, h2]
        linear_combination hdiv
      · rcases hd with hd | hd
        · right; linear_combination (-1 : ℤ) * hd
        · left; linear_combination (-1 : ℤ) * hd
/-- The last cofactors of the extended algorithm. For `u` and `v` that are not both zero, the
algorithm ends with `(b1, b2) = (-d * (v / g), d * (u / g))` where `g = gcd u v` and `d` is `1` or
`-1`. -/
theorem extLoop_last (u v : ℕ) (h : 0 < u ∨ 0 < v) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
      (extLoop u 1 0 v 0 1).2.2.1 = -d * ((v / Nat.gcd u v : ℕ) : ℤ) ∧
      (extLoop u 1 0 v 0 1).2.2.2 = d * ((u / Nat.gcd u v : ℕ) : ℤ) := by
  obtain ⟨_, hb, ha, hd⟩ := extLoop_inv u v u 1 0 v 0 1 (by simp) (by simp) (by right; norm_num)
  have hg : (extLoop u 1 0 v 0 1).1.1 = Nat.gcd u v := by
    rw [extLoop_fst]
    simp
  have hgpos : 0 < Nat.gcd u v := by
    rcases h with h | h
    · exact Nat.gcd_pos_of_pos_left v h
    · exact Nat.gcd_pos_of_pos_right u h
  have hgz : ((Nat.gcd u v : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
  have hvq : ((v / Nat.gcd u v : ℕ) : ℤ) * (Nat.gcd u v : ℕ) = v := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right u v)
  have huq : ((u / Nat.gcd u v : ℕ) : ℤ) * (Nat.gcd u v : ℕ) = u := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left u v)
  rw [hg] at ha
  generalize extLoop u 1 0 v 0 1 = L at *
  obtain ⟨⟨ga, a1, a2⟩, ⟨gb, b1, b2⟩⟩ := L
  dsimp only at *
  refine ⟨a1 * b2 - a2 * b1, hd, ?_, ?_⟩
  · apply mul_right_cancel₀ hgz
    have e : b1 * ((Nat.gcd u v : ℕ) : ℤ) = -(a1 * b2 - a2 * b1) * v := by
      rw [← ha]; linear_combination a1 * hb
    rw [e, mul_assoc, hvq]
  · apply mul_right_cancel₀ hgz
    have e : b2 * ((Nat.gcd u v : ℕ) : ℤ) = (a1 * b2 - a2 * b1) * u := by
      rw [← ha]; linear_combination a2 * hb
    rw [e, mul_assoc, huq]

/-! ### Division modulo `m` -/

/-- Divide `u` by `v` modulo `m`: multiply `u` by the first cofactor of the extended algorithm on
`v` and `m`, and reduce modulo `m`. It is correct when `v` is prime to `m`. -/
def modDiv (u v m : ℕ) : ℕ := (((u : ℤ) * (extGcd v m).2.1) % (m : ℤ)).toNat

/-- `modDiv` finds `w` with `0 ≤ w < m` and `u ≡ v * w (mod m)`. -/
theorem modDiv_spec (u v m : ℕ) (hm : 0 < m) (hc : Nat.Coprime v m) :
    modDiv u v m < m ∧ u ≡ v * modDiv u v m [MOD m] := by
  have hb := extGcd_bezout v m
  rw [extGcd_eq] at hb
  simp only [hc.gcd_eq_one] at hb
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have h0 : 0 ≤ ((u : ℤ) * (extGcd v m).2.1) % (m : ℤ) := Int.emod_nonneg _ hmz.ne'
  have h1 : ((u : ℤ) * (extGcd v m).2.1) % (m : ℤ) < m := Int.emod_lt_of_pos _ hmz
  have hw : ((modDiv u v m : ℕ) : ℤ) = ((u : ℤ) * (extGcd v m).2.1) % (m : ℤ) := by
    unfold modDiv
    exact Int.toNat_of_nonneg h0
  refine ⟨by omega, ?_⟩
  rw [Nat.modEq_iff_dvd]
  have hw' : ((modDiv u v m : ℕ) : ℤ) =
      (u : ℤ) * Nat.gcdA v m - (m : ℤ) * (((u : ℤ) * Nat.gcdA v m) / (m : ℤ)) := by
    rw [hw, Int.emod_def, extGcd_eq]
  refine ⟨-((u : ℤ) * Nat.gcdB v m + (v : ℤ) * (((u : ℤ) * Nat.gcdA v m) / (m : ℤ))), ?_⟩
  push_cast
  rw [hw']
  push_cast at hb
  linear_combination (u : ℤ) * hb

end TAOCP.S4_5_2
