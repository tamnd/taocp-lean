/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import TAOCP.MIX.Logic.Common
import TAOCP.MIX.Logic.Hoare

/-!
# The MIX program logic: a worked example

A small program of our own, not a listing of the book, proved correct with its exact running time by the rules of `TAOCP.MIX.Logic.Hoare`.

The program finds the largest of the words `X 1`, ..., `X n` in the cells 1001 to `1000 + n`. On entry rI1 holds `n`, with `1 ≤ n < 2000`. It scans from `X n` down to `X 1`. At the end rA holds the largest value and rI2 its place; when the largest value occurs more than once, rI2 is its last place. The code is in the cells 3000 to 3011:

| cell | instruction | time |
|---|---|---|
| 3000 | `ENT3 0,1` | 1 |
| 3001 | `ENT2 0,1` | 1 |
| 3002 | `LDA 1000,1` | 2 |
| 3003 | `DEC3 1` | 1 |
| 3004 | `J3Z 3011` | 1 |
| 3005 | `CMPA 1000,3` | 2 |
| 3006 | `JGE 3009` | 1 |
| 3007 | `ENT2 0,3` | 1 |
| 3008 | `LDA 1000,3` | 2 |
| 3009 | `DEC3 1` | 1 |
| 3010 | `JMP 3004` | 1 |
| 3011 | `HLT` | 1 |

From 3000 to the HLT at 3011 the time is `6 n + 3 A`, where `A` is the number of `k` with `1 ≤ k < n` such that `X k` is larger than each of `X (k + 1)`, ..., `X n` (`maxSpec`). With the HLT it is `6 n + 3 A + 1` (`maxHalts`). The proof is parametric in the byte size.
-/

namespace TAOCP.MIX.MaxExample

open Finset

variable {b : ℕ} [NeZero b] [ByteSize b]

/-! ### The program -/

/-- `ENT3 0,1` -/
def i3000 : Instr := ⟨.plus, 0, 1, 2, 51⟩
/-- `ENT2 0,1` -/
def i3001 : Instr := ⟨.plus, 0, 1, 2, 50⟩
/-- `LDA 1000,1` -/
def i3002 : Instr := ⟨.plus, 1000, 1, 5, 8⟩
/-- `DEC3 1`, at 3003 and at 3009. -/
def iDec : Instr := ⟨.plus, 1, 0, 1, 51⟩
/-- `J3Z 3011` -/
def i3004 : Instr := ⟨.plus, 3011, 0, 1, 43⟩
/-- `CMPA 1000,3` -/
def i3005 : Instr := ⟨.plus, 1000, 3, 5, 56⟩
/-- `JGE 3009` -/
def i3006 : Instr := ⟨.plus, 3009, 0, 7, 39⟩
/-- `ENT2 0,3` -/
def i3007 : Instr := ⟨.plus, 0, 3, 2, 50⟩
/-- `LDA 1000,3` -/
def i3008 : Instr := ⟨.plus, 1000, 3, 5, 8⟩
/-- `JMP 3004` -/
def i3010 : Instr := ⟨.plus, 3004, 0, 0, 39⟩
/-- `HLT` -/
def i3011 : Instr := ⟨.plus, 0, 0, 2, 5⟩

/-- The code of the program. -/
def code : Code :=
  [(3000, i3000), (3001, i3001), (3002, i3002), (3003, iDec), (3004, i3004), (3005, i3005),
    (3006, i3006), (3007, i3007), (3008, i3008), (3009, iDec), (3010, i3010), (3011, i3011)]

/-! ### The specification -/

/-- The word in the cell `k` of `m`, or zero when `k` is not a cell. -/
def cell (m : Mem b) (k : ℕ) : Word b := if h : k < memSize then m ⟨k, h⟩ else Word.zero

omit [ByteSize b] in
theorem cell_of_lt (m : Mem b) {k : ℕ} (h : k < memSize) : cell m k = m ⟨k, h⟩ := by
  simp [cell, h]

/-- The input `X 1`, ..., `X n` is in the cells 1001 to `1000 + n`. -/
def Data (n : ℕ) (X : ℕ → Word b) (m : Mem b) : Prop :=
  ∀ k, 1 ≤ k → k ≤ n → cell m (1000 + k) = X k

/-- `j` is the last place of the largest of `X (k + 1)`, ..., `X n`. -/
def Best (X : ℕ → Word b) (n k j : ℕ) : Prop :=
  k < j ∧ j ≤ n ∧ (∀ i, k < i → i ≤ n → (X i).value ≤ (X j).value) ∧
    (∀ i, j < i → i ≤ n → (X i).value < (X j).value)

/-- `X k` is larger than each of `X (k + 1)`, ..., `X n`: the scan changes its maximum at `k`. -/
def Change (X : ℕ → Word b) (n k : ℕ) : Prop := ∀ i ∈ Ioc k n, (X i).value < (X k).value

instance (X : ℕ → Word b) (n : ℕ) : DecidablePred (Change X n) := fun k => by
  unfold Change
  infer_instance

/-- The number of changes of the maximum: the `k` with `1 ≤ k < n` at which `Change` holds. -/
def changes (X : ℕ → Word b) (n : ℕ) : ℕ := ((Ico 1 n).filter (Change X n)).card

/-- The precondition: rI1 holds `n`, with `1 ≤ n < 2000`, and the input is in memory. -/
def Pre (n : ℕ) (X : ℕ → Word b) (s : State b) : Prop :=
  (1 ≤ n ∧ n < 2000) ∧ (s.i 0).value = n ∧ Data n X s.mem

/-- The postcondition: rI2 holds the last place `j` of the maximum and rA holds `X j`. -/
def Post (n : ℕ) (X : ℕ → Word b) (s : State b) : Prop :=
  ∃ j, Best X n 0 j ∧ (s.i 1).value = j ∧ s.a = X j ∧ Data n X s.mem

/-- The registers in the loop: rI3 holds `r3`, rI2 holds `r2` and rA holds `w`. -/
abbrev Regs (n : ℕ) (X : ℕ → Word b) (r3 r2 : ℕ) (w : Word b) (s : State b) : Prop :=
  (s.i 2).value = r3 ∧ (s.i 1).value = r2 ∧ s.a = w ∧ Data n X s.mem

/-- The loop invariant at 3004, with `k` iterations left. -/
def Inv (n : ℕ) (X : ℕ → Word b) (k : ℕ) (s : State b) : Prop :=
  ∃ j, Best X n k j ∧ Regs n X k j (X j) s

/-! ### Facts about the input -/

section facts

variable {X : ℕ → Word b} {n k j : ℕ}

omit [NeZero b] [ByteSize b] in
theorem best_init (m : ℕ) : Best X (m + 1) m (m + 1) := by
  refine ⟨by omega, le_rfl, fun i h1 h2 => ?_, fun i h1 h2 => by omega⟩
  obtain rfl : i = m + 1 := by omega
  exact le_rfl

omit [NeZero b] [ByteSize b] in
theorem best_keep (hb : Best X n (k + 1) j) (hc : ¬ Change X n (k + 1)) :
    Best X n k j ∧ (X (k + 1)).value ≤ (X j).value := by
  obtain ⟨h1, h2, h3, h4⟩ := hb
  have hle : (X (k + 1)).value ≤ (X j).value := by
    unfold Change at hc
    push Not at hc
    obtain ⟨i, hi, hi'⟩ := hc
    rw [mem_Ioc] at hi
    exact hi'.trans (h3 i hi.1 hi.2)
  refine ⟨⟨by omega, h2, fun i hi1 hi2 => ?_, h4⟩, hle⟩
  rcases Nat.lt_or_ge (k + 1) i with h | h
  · exact h3 i h hi2
  · obtain rfl : i = k + 1 := by omega
    exact hle

omit [NeZero b] [ByteSize b] in
theorem best_change (hb : Best X n (k + 1) j) (hc : Change X n (k + 1)) :
    Best X n k (k + 1) ∧ (X j).value < (X (k + 1)).value := by
  obtain ⟨h1, h2, h3, h4⟩ := hb
  have hlt : (X j).value < (X (k + 1)).value := hc j (mem_Ioc.mpr ⟨h1, h2⟩)
  refine ⟨⟨by omega, by omega, fun i hi1 hi2 => ?_, fun i hi1 hi2 => hc i (mem_Ioc.mpr ⟨hi1, hi2⟩)⟩,
    hlt⟩
  rcases Nat.lt_or_ge (k + 1) i with h | h
  · exact (hc i (mem_Ioc.mpr ⟨h, hi2⟩)).le
  · obtain rfl : i = k + 1 := by omega
    exact le_rfl

omit [NeZero b] [ByteSize b] in
/-- The sum of the times of the iterations. -/
theorem sum_body (m : ℕ) :
    ∑ k ∈ range m, (6 + 3 * if Change X (m + 1) (k + 1) then 1 else 0) =
      6 * m + 3 * changes X (m + 1) := by
  have h : ∑ k ∈ range m, (if Change X (m + 1) (k + 1) then 1 else 0) = changes X (m + 1) := by
    rw [changes, card_filter, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact sum_congr rfl fun k _ => by rw [Nat.add_comm 1 k]
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum, h]
  ring

end facts

/-! ### One instruction at a time -/

omit [NeZero b] in
theorem lt_sq {x : ℕ} (h : x < 4000) : x < b ^ 2 := by
  have hb : 64 ≤ b := ByteSize.ge
  nlinarith

omit [NeZero b] in
/-- The address of an instruction with sign plus, address `a` and the index register `rI(k+1)` that holds `v`. -/
theorem effAddr_at (s : State b) {ins : Instr} (k : Fin 6) {a v : ℕ} (hi : ins.i = k.val + 1)
    (hs : ins.sign = .plus) (ha : ins.aa = a) (hv : (s.i k).value = v) (hlt : a + v < 4000) :
    s.effAddr ins = .ok ((a + v : ℕ) : ℤ) := by
  have hadd : ins.addr + (s.i k).value = ((a + v : ℕ) : ℤ) := by
    simp [Instr.addr, hs, ha, hv, Sign.toInt]
  rw [State.effAddr_idx s k hi (by rw [hadd]; omega) (by rw [hadd]; omega), hadd]

variable {n : ℕ} {X : ℕ → Word b}

theorem t3000 :
    Triple code ∅ (fun s => (s.i 0).value = n ∧ Data n X s.mem ∧ n < 2000) 3000 1 3001
      (fun s => (s.i 0).value = n ∧ (s.i 2).value = n ∧ Data n X s.mem ∧ n < 2000) := by
  refine Triple.time_eq (Triple.instr_next (ins := i3000) (by simp [code]) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_) (by decide)
  rintro s - ⟨h1, hd, hn⟩
  have hm := effAddr_at (s.advance i3000) (ins := i3000) 0 (a := 0) (v := n) rfl rfl rfl
    (by simpa using h1) (by omega)
  have hb : (((0 + n : ℕ) : ℤ)).natAbs < b ^ 2 := by simpa using lt_sq (b := b) (x := n) (by omega)
  refine ⟨_, State.exec_ent_i _ 2 rfl rfl hm hb, ?_⟩
  refine ⟨?_, ?_, hd, hn⟩
  · rw [State.setI_i_other _ _ (by decide)]
    simpa using h1
  · rw [State.setI_i_same, Half.value_ofInt _ _ hb]
    simp

theorem t3001 :
    Triple code ∅ (fun s => (s.i 0).value = n ∧ (s.i 2).value = n ∧ Data n X s.mem ∧ n < 2000)
      3001 1 3002
      (fun s => (s.i 0).value = n ∧ (s.i 2).value = n ∧ (s.i 1).value = n ∧ Data n X s.mem ∧
        n < 2000) := by
  refine Triple.time_eq (Triple.instr_next (ins := i3001) (by simp [code]) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_) (by decide)
  rintro s - ⟨h1, h3, hd, hn⟩
  have hm := effAddr_at (s.advance i3001) (ins := i3001) 0 (a := 0) (v := n) rfl rfl rfl
    (by simpa using h1) (by omega)
  have hb : (((0 + n : ℕ) : ℤ)).natAbs < b ^ 2 := by simpa using lt_sq (b := b) (x := n) (by omega)
  refine ⟨_, State.exec_ent_i _ 1 rfl rfl hm hb, ?_⟩
  refine ⟨?_, ?_, ?_, hd, hn⟩
  · rw [State.setI_i_other _ _ (by decide)]
    simpa using h1
  · rw [State.setI_i_other _ _ (by decide)]
    simpa using h3
  · rw [State.setI_i_same, Half.value_ofInt _ _ hb]
    simp

theorem t3002 (hn1 : 1 ≤ n) :
    Triple code ∅
      (fun s => (s.i 0).value = n ∧ (s.i 2).value = n ∧ (s.i 1).value = n ∧ Data n X s.mem ∧
        n < 2000) 3002 2 3003 (Regs n X n n (X n)) := by
  refine Triple.time_eq (Triple.instr_next (ins := i3002) (by simp [code]) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_) (by decide)
  rintro s - ⟨h1, h3, h2, hd, hn⟩
  have hm := effAddr_at (s.advance i3002) (ins := i3002) 0 (a := 1000) (v := n) rfl rfl rfl
    (by simpa using h1) (by omega)
  have hk : 1000 + n < memSize := by unfold memSize; omega
  have hx : s.mem ⟨1000 + n, hk⟩ = X n := by
    rw [← cell_of_lt s.mem hk]
    exact hd n hn1 le_rfl
  refine ⟨_, State.exec_lda _ rfl rfl hm hk, h3, h2, ?_, hd⟩
  simpa using hx

/-- `DEC3 1`, at 3003 or at 3009. -/
theorem tDec {e : ℕ} (he : (e, iDec) ∈ code) (k r2 : ℕ) (w : Word b) (hk : k < 2000) :
    Triple code ∅ (Regs n X (k + 1) r2 w) e 1 (e + 1) (Regs n X k r2 w) := by
  refine Triple.time_eq (Triple.instr_next (ins := iDec) he (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_) (by decide)
  rintro s - ⟨h3, h2, ha, hd⟩
  have hm := State.effAddr_noidx (s.advance iDec) (ins := iDec) rfl (by decide) (by decide)
  have e3 : ((s.advance iDec).i 2).value + -iDec.addr = k := by
    simp only [State.advance_i, h3, iDec, Instr.addr, Sign.toInt]
    push_cast
    ring
  have hb : (((s.advance iDec).i 2).value + -iDec.addr).natAbs < b ^ 2 := by
    rw [e3]
    simpa using lt_sq (b := b) (x := k) (by omega)
  refine ⟨_, State.exec_dec_i _ 2 rfl rfl hm hb, ?_, ?_, ?_, hd⟩
  · rw [State.setI_i_same, Half.value_ofInt _ _ hb, e3]
  · rw [State.setI_i_other _ _ (by decide)]
    simpa using h2
  · simpa using ha

/-- `J3Z 3011` when rI3 is not zero. -/
theorem t3004n (k r2 : ℕ) (w : Word b) :
    Triple code ∅ (Regs n X (k + 1) r2 w) 3004 1 3005 (Regs n X (k + 1) r2 w) := by
  refine (Triple.regJump_not (ins := i3004) (.i 2) (by simp [code]) rfl (by decide) rfl rfl
    (by decide)).pre ?_
  rintro s ⟨h3, h2, ha, hd⟩
  refine ⟨?_, h3, h2, ha, hd⟩
  simp [regTest, i3004, h3]
  omega

/-- `J3Z 3011` when rI3 is zero: the exit of the loop. -/
theorem t3004t (r2 : ℕ) (w : Word b) :
    Triple code ∅ (Regs n X 0 r2 w) 3004 1 3011 (Regs n X 0 r2 w) := by
  refine (Triple.regJump_taken (ins := i3004) (.i 2) (by simp [code]) rfl (by decide) rfl rfl
    (by decide)).pre ?_
  rintro s ⟨h3, h2, ha, hd⟩
  refine ⟨?_, h3, h2, ha, hd⟩
  simp [regTest, i3004, h3]

/-- `CMPA 1000,3` -/
theorem t3005 (k r2 : ℕ) (w : Word b) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn : n < 2000) :
    Triple code ∅ (Regs n X k r2 w) 3005 2 3006
      (fun s => Regs n X k r2 w s ∧ s.cmp = compare w.value (X k).value) := by
  refine Triple.time_eq (Triple.instr_next (ins := i3005) (by simp [code]) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_) (by decide)
  rintro s - ⟨h3, h2, ha, hd⟩
  have hm := effAddr_at (s.advance i3005) (ins := i3005) 2 (a := 1000) (v := k) rfl rfl rfl
    (by simpa using h3) (by omega)
  have hk : 1000 + k < memSize := by unfold memSize; omega
  have hx : s.mem ⟨1000 + k, hk⟩ = X k := by
    rw [← cell_of_lt s.mem hk]
    exact hd k hk1 hkn
  refine ⟨_, State.exec_cmpa _ rfl rfl hm hk, ⟨h3, h2, ha, hd⟩, ?_⟩
  simp [hx, ha]

/-- `JGE 3009` when rA is at least the word compared. -/
theorem t3006t (k r2 : ℕ) (w : Word b) (o : Ordering) (ho : cmpTest 7 o = true) :
    Triple code ∅ (fun s => Regs n X k r2 w s ∧ s.cmp = o) 3006 1 3009 (Regs n X k r2 w) := by
  refine (Triple.cmpJump_taken (ins := i3006) (by simp [code]) rfl (by decide) (by decide) rfl
    rfl (by decide)).pre ?_
  rintro s ⟨⟨h3, h2, ha, hd⟩, hc⟩
  exact ⟨by rw [hc]; exact ho, h3, h2, ha, hd⟩

/-- `JGE 3009` when rA is less than the word compared. -/
theorem t3006n (k r2 : ℕ) (w : Word b) (o : Ordering) (ho : cmpTest 7 o = false) :
    Triple code ∅ (fun s => Regs n X k r2 w s ∧ s.cmp = o) 3006 1 3007 (Regs n X k r2 w) := by
  refine (Triple.cmpJump_not (ins := i3006) (by simp [code]) rfl (by decide) (by decide) rfl
    rfl (by decide)).pre ?_
  rintro s ⟨⟨h3, h2, ha, hd⟩, hc⟩
  exact ⟨by rw [hc]; exact ho, h3, h2, ha, hd⟩

/-- `ENT2 0,3` -/
theorem t3007 (k r2 : ℕ) (w : Word b) (hk : k < 2000) :
    Triple code ∅ (Regs n X k r2 w) 3007 1 3008 (Regs n X k k w) := by
  refine Triple.time_eq (Triple.instr_next (ins := i3007) (by simp [code]) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_) (by decide)
  rintro s - ⟨h3, h2, ha, hd⟩
  have hm := effAddr_at (s.advance i3007) (ins := i3007) 2 (a := 0) (v := k) rfl rfl rfl
    (by simpa using h3) (by omega)
  have hb : (((0 + k : ℕ) : ℤ)).natAbs < b ^ 2 := by simpa using lt_sq (b := b) (x := k) (by omega)
  refine ⟨_, State.exec_ent_i _ 1 rfl rfl hm hb, ?_, ?_, ?_, hd⟩
  · rw [State.setI_i_other _ _ (by decide)]
    simpa using h3
  · rw [State.setI_i_same, Half.value_ofInt _ _ hb]
    simp
  · simpa using ha

/-- `LDA 1000,3` -/
theorem t3008 (k r2 : ℕ) (w : Word b) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn : n < 2000) :
    Triple code ∅ (Regs n X k r2 w) 3008 2 3009 (Regs n X k r2 (X k)) := by
  refine Triple.time_eq (Triple.instr_next (ins := i3008) (by simp [code]) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_) (by decide)
  rintro s - ⟨h3, h2, ha, hd⟩
  have hm := effAddr_at (s.advance i3008) (ins := i3008) 2 (a := 1000) (v := k) rfl rfl rfl
    (by simpa using h3) (by omega)
  have hk : 1000 + k < memSize := by unfold memSize; omega
  have hx : s.mem ⟨1000 + k, hk⟩ = X k := by
    rw [← cell_of_lt s.mem hk]
    exact hd k hk1 hkn
  refine ⟨_, State.exec_lda _ rfl rfl hm hk, h3, h2, ?_, hd⟩
  simpa using hx

/-- `JMP 3004` -/
theorem t3010 (k r2 : ℕ) (w : Word b) :
    Triple code ∅ (Regs n X k r2 w) 3010 1 3004 (Regs n X k r2 w) :=
  (Triple.jmp (ins := i3010) (by simp [code]) rfl rfl rfl rfl (by decide)).pre fun _ h => h

/-! ### The program -/

/-- The part before the loop takes 5 units. -/
theorem init (m : ℕ) (hn : m + 1 < 2000) :
    Triple code ∅ (fun s => (s.i 0).value = (m + 1 : ℕ) ∧ Data (m + 1) X s.mem ∧ m + 1 < 2000)
      3000 5 3004 (Inv (m + 1) X m) :=
  ((((t3000.seq t3001).seq (t3002 (by omega))).seq
    (tDec (e := 3003) (by simp [code]) m (m + 1) (X (m + 1)) (by omega))).post
    fun _ h => ⟨m + 1, best_init m, h⟩).time_eq rfl

/-- One iteration of the loop: 6 units, and 3 more when the maximum changes. -/
theorem body (hn : n < 2000) (k : ℕ) :
    Triple code ∅ (Inv n X (k + 1)) 3004 (6 + 3 * if Change X n (k + 1) then 1 else 0) 3004
      (Inv n X k) := by
  refine Triple.exists (P := fun j s => Best X n (k + 1) j ∧ Regs n X (k + 1) j (X j) s)
    fun j => Triple.hyp fun hb => ?_
  have hkn : k + 1 ≤ n := by have := hb.1; have := hb.2.1; omega
  by_cases hc : Change X n (k + 1)
  · obtain ⟨hb', hlt⟩ := best_change hb hc
    have ho : cmpTest 7 (compare (X j).value (X (k + 1)).value) = false := by
      simp [cmpTest, compare_lt_iff_lt.mpr hlt]
    refine ((((((((t3004n k j (X j)).seq (t3005 (k + 1) j (X j) (by omega) hkn hn)).seq
      (t3006n (k + 1) j (X j) _ ho)).seq (t3007 (k + 1) j (X j) (by omega))).seq
      (t3008 (k + 1) (k + 1) (X j) (by omega) hkn hn)).seq
      (tDec (e := 3009) (by simp [code]) k (k + 1) (X (k + 1)) (by omega))).seq
      (t3010 k (k + 1) (X (k + 1)))).post fun _ h => ⟨k + 1, hb', h⟩).time_eq ?_
    simp [hc]
  · obtain ⟨hb', hle⟩ := best_keep hb hc
    have ho : cmpTest 7 (compare (X j).value (X (k + 1)).value) = true := by
      have : ¬ (X j).value < (X (k + 1)).value := not_lt.mpr hle
      simp [cmpTest, compare_lt_iff_lt, this]
    refine (((((t3004n k j (X j)).seq (t3005 (k + 1) j (X j) (by omega) hkn hn)).seq
      (t3006t (k + 1) j (X j) _ ho)).seq
      (tDec (e := 3009) (by simp [code]) k j (X j) (by omega))).seq
      (t3010 k j (X j))).post (fun _ h => ⟨j, hb', h⟩) |>.time_eq ?_
    simp [hc]

/-- The exit of the loop. -/
theorem exit : Triple code ∅ (Inv n X 0) 3004 1 3011 (Post n X) := by
  refine Triple.exists (P := fun j s => Best X n 0 j ∧ Regs n X 0 j (X j) s)
    fun j => Triple.hyp fun hb => ?_
  exact (t3004t j (X j)).post fun _ ⟨_, h2, ha, hd⟩ => ⟨j, hb, h2, ha, hd⟩

/-- The program is correct, and from 3000 to the HLT at 3011 it takes exactly `6 n + 3 A` units of time, where `A = changes X n` is the number of changes of the maximum. It writes no cell. -/
theorem maxSpec (n : ℕ) (X : ℕ → Word b) :
    Triple code ∅ (Pre n X) 3000 (6 * n + 3 * changes X n) 3011 (Post n X) := by
  refine Triple.pre (P := fun s => (1 ≤ n ∧ n < 2000) ∧ ((s.i 0).value = n ∧ Data n X s.mem))
    (Triple.hyp fun ⟨hn1, hn⟩ => ?_) fun _ h => h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hloop := Triple.loop (body (X := X) hn) exit m
  refine (((init (X := X) m hn).pre fun _ ⟨h1, hd⟩ => ⟨h1, hd, hn⟩).seq hloop).time_eq ?_
  rw [sum_body]
  ring

/-- The program halts after `6 n + 3 A + 1` units of time, with the answer in rI2 and rA. -/
theorem maxHalts (n : ℕ) (X : ℕ → Word b) (s : State b) (hs : s.Ready code 3000)
    (hP : Pre n X s) :
    ∃ N, (State.run N s).status = .halted ∧
      (State.run N s).time = s.time + (6 * n + 3 * changes X n + 1) ∧ Post n X (State.run N s) := by
  obtain ⟨N, s', hq, ht, -, hrun, -⟩ :=
    (maxSpec n X).halts (hlt := i3011) (by simp [code]) rfl rfl s hs hP
  refine ⟨N, by rw [hrun], by rw [hrun]; show s'.time + 1 = _; omega, ?_⟩
  rw [hrun]
  exact hq

end TAOCP.MIX.MaxExample
