/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-10 [M25]

Let `p` be a prime. Show:

(a) `C(n, p) ≡ ⌊n / p⌋ (mod p)`.
(b) `C(p, k) ≡ 0 (mod p)` for `1 ≤ k ≤ p - 1`.
(c) `C(p - 1, k) ≡ (-1) ^ k (mod p)` for `0 ≤ k ≤ p - 1`.
(d) `C(p + 1, k) ≡ 0 (mod p)` for `2 ≤ k ≤ p - 1`.
(e) Lucas's theorem: `C(n, k) ≡ C(⌊n / p⌋, ⌊k / p⌋) C(n mod p, k mod p) (mod p)`.
(f) If `n = a_r p^r + ... + a_0` and `k = b_r p^r + ... + b_0` with digits `a_i, b_i` in `[0, p)`, then `C(n, k) ≡ C(a_r, b_r) ... C(a_0, b_0) (mod p)`.

In (c), the index `p - 1` does not truncate, since `p ≥ 2`. The upper bounds `k ≤ p - 1` are written `k < p`. Part (c) is a congruence of integers.

Kind: all K1.
-/

namespace TAOCP.S1_2_6.Ex10

namespace a

def statement : Prop :=
  ∀ p n : ℕ, p.Prime → Nat.choose n p ≡ n / p [MOD p]

end a

namespace b

def statement : Prop :=
  ∀ p k : ℕ, p.Prime → 1 ≤ k → k < p → Nat.choose p k ≡ 0 [MOD p]

end b

namespace c

def statement : Prop :=
  ∀ p k : ℕ, p.Prime → k < p → (Nat.choose (p - 1) k : ℤ) ≡ (-1) ^ k [ZMOD p]

end c

namespace d

def statement : Prop :=
  ∀ p k : ℕ, p.Prime → 2 ≤ k → k < p → Nat.choose (p + 1) k ≡ 0 [MOD p]

end d

namespace e

def statement : Prop :=
  ∀ p n k : ℕ, p.Prime →
    Nat.choose n k ≡ Nat.choose (n / p) (k / p) * Nat.choose (n % p) (k % p) [MOD p]

end e

namespace f

/-- `a` and `b` are the digit sequences of `n` and `k` in base `p`, with digits `a i` and `b i` for `i ≤ r`. -/
def statement : Prop :=
  ∀ (p r : ℕ) (a b : ℕ → ℕ), p.Prime → (∀ i, a i < p) → (∀ i, b i < p) →
    ∀ n k : ℕ, n = ∑ i ∈ Finset.range (r + 1), a i * p ^ i →
      k = ∑ i ∈ Finset.range (r + 1), b i * p ^ i →
        Nat.choose n k ≡ ∏ i ∈ Finset.range (r + 1), Nat.choose (a i) (b i) [MOD p]

end f

end TAOCP.S1_2_6.Ex10
