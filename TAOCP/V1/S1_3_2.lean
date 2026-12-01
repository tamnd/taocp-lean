/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.MIX.Assembler.Syntax
import TAOCP.MIX.Logic.Example
import TAOCP.V1.S1_2_10

/-!
# Section 1.3.2: Program M

Program M of Section 1.3.2 is Algorithm 1.2.10M written for MIX. It is a subroutine. It finds the largest of the words `X 1`, ..., `X n` in the cells 1001 to `1000 + n`, and the largest index `j` at which this value occurs. The registers hold `n` in rI1, `j` in rI2, the index `k` of the scan in rI3, and the maximum `m` in rA. The scan goes from `X n` down to `X 1`, and the maximum changes only when a word is strictly larger than it. The code is in the cells 3000 to 3009:

| cell | line | instruction | times run |
|---|---|---|---|
| 3000 | `MAXIMUM STJ EXIT` | `+ 3009 0 2 32` | 1 |
| 3001 | `INIT ENT3 0,1` | `+ 0 1 2 51` | 1 |
| 3002 | `JMP CHANGEM` | `+ 3005 0 0 39` | 1 |
| 3003 | `LOOP CMPA X,3` | `+ 1000 3 5 56` | `n - 1` |
| 3004 | `JGE *+3` | `+ 3007 0 7 39` | `n - 1` |
| 3005 | `CHANGEM ENT2 0,3` | `+ 0 3 2 50` | `A + 1` |
| 3006 | `LDA X,3` | `+ 1000 3 5 8` | `A + 1` |
| 3007 | `DEC3 1` | `+ 1 0 1 51` | `n` |
| 3008 | `J3P LOOP` | `+ 3003 0 2 43` | `n` |
| 3009 | `EXIT JMP *` | `+ 3009 0 0 39` | 1 |

The caller jumps to 3000 with rJ holding the return address `L`. The first instruction stores `L` in the address part of the JMP at 3009, so the subroutine ends with a jump to `L`. The running time is `5 + 5 n + 3 A` units, where `A` is the number of changes of the maximum.

## Main results

* `programM`: the ten instructions of the book. `sourceM` is the same program as a MIXAL text, and `sourceM_loads_64` and `sourceM_loads_100` check that it assembles to `programM` for the byte sizes 64 and 100.
* `programM_correct`: from 3000 with `programM` loaded and rJ holding `L`, the subroutine reaches `L` after exactly `5 + 5 n + 3 A` units, with the maximum in rA and its largest index in rI2. It writes only the cell 3009.
* `programM_time`: the same statement for `State.run`.
* `programM_call`: a `JMP 3000` at `p` returns to `p + 1` after `6 + 5 n + 3 A` units.
* `timeTable`: the time is the sum over the lines of the time of the instruction times the number of times it runs.
* `changes_eq_chg`: `A` is the count `S1_2_10.changes` of Section 1.2.10 for the list of the values in the order of the scan.
* `programM_mean_time`: over the `n!` orders of `n` distinct values, the mean running time is `5 n + 2 + 3 H_n`.

All results hold for every byte size.
-/

namespace TAOCP.S1_3_2

open Finset TAOCP.MIX
open TAOCP.MIX.MaxExample (cell cell_of_lt Data Best Change changes Regs Inv best_init best_keep
  best_change lt_sq effAddr_at)

variable {b : ℕ} [NeZero b] [ByteSize b]

/-! ### The program -/

/-- `MAXIMUM STJ EXIT`: the return address goes to the address part of the cell 3009. -/
def i3000 : Instr := ⟨.plus, 3009, 0, 2, 32⟩
/-- `INIT ENT3 0,1`: the scan starts at `k = n`. -/
def i3001 : Instr := ⟨.plus, 0, 1, 2, 51⟩
/-- `JMP CHANGEM` -/
def i3002 : Instr := ⟨.plus, 3005, 0, 0, 39⟩
/-- `LOOP CMPA X,3`: compare `m` with `X k`. -/
def i3003 : Instr := ⟨.plus, 1000, 3, 5, 56⟩
/-- `JGE *+3`: keep `m` when `m ≥ X k`. -/
def i3004 : Instr := ⟨.plus, 3007, 0, 7, 39⟩
/-- `CHANGEM ENT2 0,3`: `j ← k`. -/
def i3005 : Instr := ⟨.plus, 0, 3, 2, 50⟩
/-- `LDA X,3`: `m ← X k`. -/
def i3006 : Instr := ⟨.plus, 1000, 3, 5, 8⟩
/-- `DEC3 1`: `k ← k - 1`. -/
def i3007 : Instr := ⟨.plus, 1, 0, 1, 51⟩
/-- `J3P LOOP`: go on while `k > 0`. -/
def i3008 : Instr := ⟨.plus, 3003, 0, 2, 43⟩
/-- `EXIT JMP *`: the exit, as assembled. The STJ at 3000 replaces its address. -/
def i3009 : Instr := ⟨.plus, 3009, 0, 0, 39⟩

/-- The cells 3000 to 3008, which the program does not change. -/
def fixedM : Code :=
  [(3000, i3000), (3001, i3001), (3002, i3002), (3003, i3003), (3004, i3004), (3005, i3005),
    (3006, i3006), (3007, i3007), (3008, i3008)]

/-- Program M of Section 1.3.2, instruction for instruction. -/
def programM : Code := fixedM ++ [(3009, i3009)]

/-- The exit after the STJ: a jump to the return address `L`. -/
def retJmp (L : ℕ) : Instr := ⟨.plus, L, 0, 0, 39⟩

/-- The program as it runs after the STJ, with the return address `L` in the cell 3009. -/
def linked (L : ℕ) : Code := fixedM ++ [(3009, retJmp L)]

/-! ### The specification -/

/-- The cell 3009 holds a JMP with no index, to any address. -/
def ExitReady (m : Mem b) : Prop :=
  (cell m 3009).decode.i = 0 ∧ (cell m 3009).decode.f = 0 ∧ (cell m 3009).decode.c = 39

/-- The precondition of the subroutine with return address `L`: rI1 holds `n`, with `1 ≤ n < 2000`, rJ holds `L`, and the input is in memory. -/
def Pre (n : ℕ) (X : ℕ → Word b) (L : ℕ) (s : State b) : Prop :=
  (1 ≤ n ∧ n < 2000 ∧ L < memSize) ∧ (s.i 0).value = n ∧ s.j.value = L ∧ Data n X s.mem

/-- The postcondition: rI2 holds the largest index `j` at which the maximum occurs, rA holds `X j`, and the input is unchanged. -/
def Post (n : ℕ) (X : ℕ → Word b) (s : State b) : Prop :=
  ∃ j, Best X n 0 j ∧ (s.i 1).value = j ∧ s.a = X j ∧ Data n X s.mem

omit [ByteSize b] in
/-- With `programM` loaded, the cell 3009 holds a JMP with no index. -/
theorem exitReady_of_loaded {m : Mem b} (h : programM.Loaded m) : ExitReady m := by
  obtain ⟨hk, hd⟩ := h (3009, i3009) (by simp [programM])
  rw [ExitReady, cell_of_lt m hk, hd]
  decide

/-! ### Facts about the input -/

omit [ByteSize b] in
theorem data_of_agree {n : ℕ} {X : ℕ → Word b} {W : Set ℕ} {m m' : Mem b} (hd : Data n X m)
    (ha : Mem.Agree W m m') (hW : ∀ k, 1 ≤ k → k ≤ n → 1000 + k ∉ W) : Data n X m' := by
  intro k h1 h2
  rw [← hd k h1 h2]
  unfold cell
  split_ifs with h
  · exact ha ⟨_, h⟩ (hW k h1 h2)
  · rfl

omit [NeZero b] [ByteSize b] in
/-- The sum of the times of the iterations of the loop. -/
theorem sum_body {X : ℕ → Word b} (m : ℕ) :
    ∑ k ∈ range m, (5 + 3 * if Change X (m + 1) (k + 1) then 1 else 0) =
      5 * m + 3 * changes X (m + 1) := by
  have h : ∑ k ∈ range m, (if Change X (m + 1) (k + 1) then 1 else 0) = changes X (m + 1) := by
    rw [changes, card_filter, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact sum_congr rfl fun k _ => by rw [Nat.add_comm 1 k]
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum, h]
  ring

/-! ### One instruction at a time -/

variable {n : ℕ} {X : ℕ → Word b} {L : ℕ}

/-- `STJ EXIT`. It writes the cell 3009, which then holds a jump to `L`. -/
theorem t3000 (hn : n < 2000) :
    Triple fixedM {3009}
      (fun s => (s.i 0).value = n ∧ s.j.value = L ∧ Data n X s.mem ∧ ExitReady s.mem) 3000 2 3001
      (fun s => (s.i 0).value = n ∧ Data n X s.mem ∧ (cell s.mem 3009).decode = retJmp L) := by
  refine Triple.time_eq (Triple.instr (ins := i3000) (by simp [fixedM]) ?_) (by decide)
  rintro s hs ⟨h1, hj, hd, he⟩
  have hk : 3009 < memSize := by decide
  have hm : (s.advance i3000).effAddr i3000 = .ok ((3009 : ℕ) : ℤ) :=
    State.effAddr_noidx _ rfl (by decide) (by decide)
  have hmag : (s.j.hi : ℕ) * b + s.j.lo = L := by
    have h := congrArg Int.natAbs hj
    rw [Half.value, Sign.natAbs_toInt_mul] at h
    simpa [Half.mag] using h
  have hfix : ∀ p ∈ fixedM, p.1 < 3009 := by decide
  have ha : Mem.Agree {3009} s.mem (s.mem.set ⟨3009, hk⟩ ⟨.plus, s.j.hi, s.j.lo,
      (s.mem ⟨3009, hk⟩).b3, (s.mem ⟨3009, hk⟩).b4, (s.mem ⟨3009, hk⟩).b5⟩) := by
    intro k hk'
    refine Mem.set_other _ _ fun h => hk' ?_
    rw [h]
    rfl
  refine ⟨_, State.exec_stj_addr _ rfl rfl hm hk, ⟨hs.1, by simp [hs.2.1], ?_⟩, ha, h1,
    data_of_agree hd ha fun k _ hk2 => by simp; omega, ?_⟩
  · exact hs.2.2.of_agree (fun p hp h => by have := hfix p hp; simp at h; omega) ha
  · obtain ⟨e3, e4, e5⟩ := he
    rw [cell_of_lt _ hk] at e3 e4 e5 ⊢
    simp only [Word.decode] at e3 e4 e5
    simp only [State.advance_mem, State.advance_j, Mem.set_same, Word.decode, e3, e4, e5, hmag,
      retJmp]

/-- `ENT3 0,1` -/
theorem t3001 (hn : n < 2000) :
    Triple (linked L) ∅ (fun s => (s.i 0).value = n ∧ Data n X s.mem) 3001 1 3002
      (fun s => (s.i 2).value = n ∧ Data n X s.mem) := by
  refine Triple.time_eq (Triple.instr_next (ins := i3001) (by simp [linked, fixedM]) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_) (by decide)
  rintro s - ⟨h1, hd⟩
  have hm := effAddr_at (s.advance i3001) (ins := i3001) 0 (a := 0) (v := n) rfl rfl rfl
    (by simpa using h1) (by omega)
  have hb : (((0 + n : ℕ) : ℤ)).natAbs < b ^ 2 := by simpa using lt_sq (b := b) (x := n) (by omega)
  refine ⟨_, State.exec_ent_i _ 2 rfl rfl hm hb, ?_, hd⟩
  rw [State.setI_i_same, Half.value_ofInt _ _ hb]
  simp

/-- `JMP CHANGEM` -/
theorem t3002 :
    Triple (linked L) ∅ (fun s => (s.i 2).value = n ∧ Data n X s.mem) 3002 1 3005
      (fun s => (s.i 2).value = n ∧ Data n X s.mem) :=
  (Triple.jmp (ins := i3002) (by simp [linked, fixedM]) rfl rfl rfl rfl (by decide)).pre
    fun _ h => h

/-- `CMPA X,3` -/
theorem t3003 (k r2 : ℕ) (w : Word b) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn : n < 2000) :
    Triple (linked L) ∅ (Regs n X k r2 w) 3003 2 3004
      (fun s => Regs n X k r2 w s ∧ s.cmp = compare w.value (X k).value) := by
  refine Triple.time_eq (Triple.instr_next (ins := i3003) (by simp [linked, fixedM]) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_) (by decide)
  rintro s - ⟨h3, h2, ha, hd⟩
  have hm := effAddr_at (s.advance i3003) (ins := i3003) 2 (a := 1000) (v := k) rfl rfl rfl
    (by simpa using h3) (by omega)
  have hk : 1000 + k < memSize := by unfold memSize; omega
  have hx : s.mem ⟨1000 + k, hk⟩ = X k := by
    rw [← cell_of_lt s.mem hk]
    exact hd k hk1 hkn
  refine ⟨_, State.exec_cmpa _ rfl rfl hm hk, ⟨h3, h2, ha, hd⟩, ?_⟩
  simp [hx, ha]

/-- `JGE *+3` when `m ≥ X k`. -/
theorem t3004t (k r2 : ℕ) (w : Word b) (o : Ordering) (ho : cmpTest 7 o = true) :
    Triple (linked L) ∅ (fun s => Regs n X k r2 w s ∧ s.cmp = o) 3004 1 3007
      (Regs n X k r2 w) := by
  refine (Triple.cmpJump_taken (ins := i3004) (by simp [linked, fixedM]) rfl (by decide)
    (by decide) rfl rfl (by decide)).pre ?_
  rintro s ⟨⟨h3, h2, ha, hd⟩, hc⟩
  exact ⟨by rw [hc]; exact ho, h3, h2, ha, hd⟩

/-- `JGE *+3` when `m < X k`. -/
theorem t3004n (k r2 : ℕ) (w : Word b) (o : Ordering) (ho : cmpTest 7 o = false) :
    Triple (linked L) ∅ (fun s => Regs n X k r2 w s ∧ s.cmp = o) 3004 1 3005
      (Regs n X k r2 w) := by
  refine (Triple.cmpJump_not (ins := i3004) (by simp [linked, fixedM]) rfl (by decide)
    (by decide) rfl rfl (by decide)).pre ?_
  rintro s ⟨⟨h3, h2, ha, hd⟩, hc⟩
  exact ⟨by rw [hc]; exact ho, h3, h2, ha, hd⟩

/-- `ENT2 0,3` -/
theorem t3005 (k : ℕ) (hk : k < 2000) :
    Triple (linked L) ∅ (fun s => (s.i 2).value = k ∧ Data n X s.mem) 3005 1 3006
      (fun s => (s.i 2).value = k ∧ (s.i 1).value = k ∧ Data n X s.mem) := by
  refine Triple.time_eq (Triple.instr_next (ins := i3005) (by simp [linked, fixedM]) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_) (by decide)
  rintro s - ⟨h3, hd⟩
  have hm := effAddr_at (s.advance i3005) (ins := i3005) 2 (a := 0) (v := k) rfl rfl rfl
    (by simpa using h3) (by omega)
  have hb : (((0 + k : ℕ) : ℤ)).natAbs < b ^ 2 := by simpa using lt_sq (b := b) (x := k) (by omega)
  refine ⟨_, State.exec_ent_i _ 1 rfl rfl hm hb, ?_, ?_, hd⟩
  · rw [State.setI_i_other _ _ (by decide)]
    simpa using h3
  · rw [State.setI_i_same, Half.value_ofInt _ _ hb]
    simp

/-- `LDA X,3` -/
theorem t3006 (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn : n < 2000) :
    Triple (linked L) ∅ (fun s => (s.i 2).value = k ∧ (s.i 1).value = k ∧ Data n X s.mem) 3006 2
      3007 (Regs n X k k (X k)) := by
  refine Triple.time_eq (Triple.instr_next (ins := i3006) (by simp [linked, fixedM]) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_) (by decide)
  rintro s - ⟨h3, h2, hd⟩
  have hm := effAddr_at (s.advance i3006) (ins := i3006) 2 (a := 1000) (v := k) rfl rfl rfl
    (by simpa using h3) (by omega)
  have hk : 1000 + k < memSize := by unfold memSize; omega
  have hx : s.mem ⟨1000 + k, hk⟩ = X k := by
    rw [← cell_of_lt s.mem hk]
    exact hd k hk1 hkn
  refine ⟨_, State.exec_lda _ rfl rfl hm hk, h3, h2, ?_, hd⟩
  simpa using hx

/-- `DEC3 1` -/
theorem t3007 (k r2 : ℕ) (w : Word b) (hk : k < 2000) :
    Triple (linked L) ∅ (Regs n X (k + 1) r2 w) 3007 1 3008 (Regs n X k r2 w) := by
  refine Triple.time_eq (Triple.instr_next (ins := i3007) (by simp [linked, fixedM]) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_) (by decide)
  rintro s - ⟨h3, h2, ha, hd⟩
  have hm := State.effAddr_noidx (s.advance i3007) (ins := i3007) rfl (by decide) (by decide)
  have e3 : ((s.advance i3007).i 2).value + -i3007.addr = k := by
    simp only [State.advance_i, h3, i3007, Instr.addr, Sign.toInt]
    push_cast
    ring
  have hb : (((s.advance i3007).i 2).value + -i3007.addr).natAbs < b ^ 2 := by
    rw [e3]
    simpa using lt_sq (b := b) (x := k) (by omega)
  refine ⟨_, State.exec_dec_i _ 2 rfl rfl hm hb, ?_, ?_, ?_, hd⟩
  · rw [State.setI_i_same, Half.value_ofInt _ _ hb, e3]
  · rw [State.setI_i_other _ _ (by decide)]
    simpa using h2
  · simpa using ha

/-- `J3P LOOP` when `k > 0`. -/
theorem t3008t (k r2 : ℕ) (w : Word b) :
    Triple (linked L) ∅ (Regs n X (k + 1) r2 w) 3008 1 3003 (Regs n X (k + 1) r2 w) := by
  refine (Triple.regJump_taken (ins := i3008) (.i 2) (by simp [linked, fixedM]) rfl (by decide)
    rfl rfl (by decide)).pre ?_
  rintro s ⟨h3, h2, ha, hd⟩
  refine ⟨?_, h3, h2, ha, hd⟩
  simp [regTest, i3008, h3]

/-- `J3P LOOP` when `k = 0`: the exit of the loop. -/
theorem t3008n (r2 : ℕ) (w : Word b) :
    Triple (linked L) ∅ (Regs n X 0 r2 w) 3008 1 3009 (Regs n X 0 r2 w) := by
  refine (Triple.regJump_not (ins := i3008) (.i 2) (by simp [linked, fixedM]) rfl (by decide)
    rfl rfl (by decide)).pre ?_
  rintro s ⟨h3, h2, ha, hd⟩
  refine ⟨?_, h3, h2, ha, hd⟩
  simp [regTest, i3008, h3]

/-- `EXIT JMP L`, after the STJ. -/
theorem t3009 (hL : L < memSize) :
    Triple (linked L) ∅ (Post n X) 3009 1 L (Post n X) :=
  (Triple.jmp (ins := retJmp L) (by simp [linked]) rfl rfl rfl
    (by simp [retJmp, Instr.addr, Sign.toInt]) hL).pre fun _ h => h

/-! ### The loop -/

/-- From 3001 to the head of the loop at 3008: 6 units. -/
theorem init (m : ℕ) (hn : m + 1 < 2000) :
    Triple (linked L) ∅ (fun s => (s.i 0).value = (m + 1 : ℕ) ∧ Data (m + 1) X s.mem) 3001 6 3008
      (Inv (m + 1) X m) :=
  (((((t3001 hn).seq t3002).seq (t3005 (m + 1) hn)).seq (t3006 (m + 1) (by omega) le_rfl hn)).seq
    (t3007 m (m + 1) (X (m + 1)) (by omega))).post fun _ h => ⟨m + 1, best_init m, h⟩

/-- One iteration from the head of the loop: 5 units, and 3 more when the maximum changes. -/
theorem body (hn : n < 2000) (k : ℕ) :
    Triple (linked L) ∅ (Inv n X (k + 1)) 3008 (5 + 3 * if Change X n (k + 1) then 1 else 0) 3008
      (Inv n X k) := by
  refine Triple.exists (P := fun j s => Best X n (k + 1) j ∧ Regs n X (k + 1) j (X j) s)
    fun j => Triple.hyp fun hb => ?_
  have hkn : k + 1 ≤ n := by have := hb.1; have := hb.2.1; omega
  by_cases hc : Change X n (k + 1)
  · obtain ⟨hb', hlt⟩ := best_change hb hc
    have ho : cmpTest 7 (compare (X j).value (X (k + 1)).value) = false := by
      simp [cmpTest, compare_lt_iff_lt.mpr hlt]
    refine (((((((t3008t k j (X j)).seq (t3003 (k + 1) j (X j) (by omega) hkn hn)).seq
      (t3004n (k + 1) j (X j) _ ho)).seq
      ((t3005 (k + 1) (by omega)).pre fun _ ⟨h3, _, _, hd⟩ => ⟨h3, hd⟩)).seq
      (t3006 (k + 1) (by omega) hkn hn)).seq
      (t3007 k (k + 1) (X (k + 1)) (by omega))).post fun _ h => ⟨k + 1, hb', h⟩).time_eq ?_
    simp [hc]
  · obtain ⟨hb', hle⟩ := best_keep hb hc
    have ho : cmpTest 7 (compare (X j).value (X (k + 1)).value) = true := by
      have : ¬ (X j).value < (X (k + 1)).value := not_lt.mpr hle
      simp [cmpTest, compare_lt_iff_lt, this]
    refine ((((t3008t k j (X j)).seq (t3003 (k + 1) j (X j) (by omega) hkn hn)).seq
      (t3004t (k + 1) j (X j) _ ho)).seq
      (t3007 k j (X j) (by omega))).post (fun _ h => ⟨j, hb', h⟩) |>.time_eq ?_
    simp [hc]

/-- The exit of the loop and the return: 2 units. -/
theorem exit (hL : L < memSize) : Triple (linked L) ∅ (Inv n X 0) 3008 2 L (Post n X) := by
  refine Triple.exists (P := fun j s => Best X n 0 j ∧ Regs n X 0 j (X j) s)
    fun j => Triple.hyp fun hb => ?_
  exact ((t3008n j (X j)).post fun _ ⟨_, h2, ha, hd⟩ => ⟨j, hb, h2, ha, hd⟩).seq (t3009 hL)

/-- From 3001 to the return, with the return jump in place: `3 + 5 n + 3 A` units. -/
theorem rest (hn1 : 1 ≤ n) (hn : n < 2000) (hL : L < memSize) :
    Triple (linked L) ∅ (fun s => (s.i 0).value = n ∧ Data n X s.mem) 3001
      (3 + 5 * n + 3 * changes X n) L (Post n X) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ((init (X := X) m hn).seq (Triple.loop (body (X := X) hn) (exit hL) m)).time_eq ?_
  rw [sum_body]
  ring

/-! ### The main results -/

/-- Program M is correct with its exact time, for any word in the cell 3009 that is a JMP with no index. From 3000, with rJ holding `L`, it reaches `L` after `5 + 5 n + 3 A` units, where `A = changes X n` is the number of changes of the maximum. It writes only the cell 3009. -/
theorem programM_spec (n : ℕ) (X : ℕ → Word b) (L : ℕ) :
    Triple fixedM {3009} (fun s => Pre n X L s ∧ ExitReady s.mem) 3000
      (5 + 5 * n + 3 * changes X n) L (Post n X) := by
  refine Triple.pre (P := fun s => (1 ≤ n ∧ n < 2000 ∧ L < memSize) ∧
    ((s.i 0).value = n ∧ s.j.value = L ∧ Data n X s.mem ∧ ExitReady s.mem))
    (Triple.hyp fun ⟨hn1, hn, hL⟩ => ?_) fun _ ⟨⟨h0, h1, h2, h3⟩, he⟩ => ⟨h0, h1, h2, h3, he⟩
  have h2 := (rest (X := X) hn1 hn hL).pre
    (P' := fun s => (s.i 0).value = n ∧ Data n X s.mem ∧ (cell s.mem 3009).decode = retJmp L)
    fun _ ⟨h1, hd, _⟩ => ⟨h1, hd⟩
  have h3 := h2.code_pre (c := fixedM) (fun p hp => List.mem_append_left _ hp) ?_
  · refine ((t3000 hn).seq (h3.conseq (fun _ h => h) (fun _ h => h) (Set.empty_subset _))).time_eq
      ?_
    ring
  · rintro s hl ⟨-, -, hdec⟩ p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hl p hp
    · rw [List.mem_singleton] at hp
      subst hp
      exact ⟨show 3009 < memSize by decide, by rw [← cell_of_lt s.mem]; exact hdec⟩

/-- Program M of Section 1.3.2 is correct, with its exact running time. Let `programM` be loaded, rI1 hold `n` with `1 ≤ n < 2000`, rJ hold the return address `L`, and the words `X 1`, ..., `X n` be in the cells 1001 to `1000 + n`. From 3000 the machine reaches `L` after exactly `5 + 5 n + 3 A` units of time, where `A = changes X n` is the number of changes of the maximum. Then rA holds the maximum `X j` and rI2 its largest index `j`. Only the cell 3009 is written, and the cells 3000 to 3008 stay loaded. -/
theorem programM_correct (n : ℕ) (X : ℕ → Word b) (L : ℕ) :
    Triple fixedM {3009} (fun s => programM.Loaded s.mem ∧ Pre n X L s) 3000
      (5 + 5 * n + 3 * changes X n) L (Post n X) :=
  (programM_spec n X L).pre fun _ ⟨hl, hp⟩ => ⟨hp, exitReady_of_loaded hl⟩

/-- The running time of Program M for `State.run`: from a running state at 3000 with `programM` loaded and the precondition, some number of steps gives a running state at `L`, exactly `5 + 5 n + 3 A` units later, with the result. -/
theorem programM_time (n : ℕ) (X : ℕ → Word b) (L : ℕ) (s : State b)
    (hs : s.Ready programM 3000) (hP : Pre n X L s) :
    ∃ N, (State.run N s).status = .running ∧ (State.run N s).pc = L ∧
      (State.run N s).time = s.time + (5 + 5 * n + 3 * changes X n) ∧ Post n X (State.run N s) := by
  have hs' : s.Ready fixedM 3000 :=
    ⟨hs.1, hs.2.1, fun p hp => hs.2.2 p (List.mem_append_left _ hp)⟩
  obtain ⟨N, hr, ht, -, hq⟩ := programM_correct n X L s hs' ⟨hs.2.2, hP⟩
  exact ⟨N, hr.1, hr.2.1, ht, hq⟩

/-- The calling sequence: `JMP 3000` at a cell `p` outside the program. -/
def callCode (p : ℕ) : Code := (p, ⟨.plus, 3000, 0, 0, 39⟩) :: fixedM

/-- A call of Program M by `JMP 3000` from the cell `p` returns to `p + 1` after `6 + 5 n + 3 A` units: 1 for the call and `5 + 5 n + 3 A` for the subroutine. -/
theorem programM_call (n : ℕ) (X : ℕ → Word b) (p : ℕ) (hp : p + 1 < memSize) (hp' : p ≠ 3009) :
    Triple (callCode p) {3009}
      (fun s => (1 ≤ n ∧ n < 2000) ∧ (s.i 0).value = n ∧ Data n X s.mem ∧ ExitReady s.mem) p
      (6 + 5 * n + 3 * changes X n) (p + 1) (Post n X) := by
  have hfix : ∀ q ∈ fixedM, q.1 < 3009 := by decide
  have hM := (programM_spec n X (p + 1)).code_mono (c' := callCode p)
    (fun q hq => List.mem_cons_of_mem _ hq) fun q hq h => by
      simp only [Set.mem_singleton_iff] at h
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp' h
      · have := hfix q hq
        omega
  have hJ := Triple.jmp (c := callCode p) (W := {3009}) (Q := fun s => Pre n X (p + 1) s ∧
    ExitReady s.mem) (ins := ⟨.plus, 3000, 0, 0, 39⟩) (e := p) (by simp [callCode]) rfl rfl rfl
    rfl (by decide)
  refine ((hJ.pre ?_).seq hM).time_eq (by ring)
  rintro s ⟨⟨hn1, hn⟩, h1, hd, he⟩
  have hb : p + 1 < b ^ 2 := lt_sq hp
  refine ⟨⟨⟨hn1, hn, hp⟩, h1, ?_, hd⟩, he⟩
  simp only [State.jumped, Half.value, Half.mag_ofMag_of_lt _ hb]
  simp [Sign.toInt, Half.ofMag]

/-! ### The time table of the book -/

/-- The number of times the line at the address `a` runs, for `n` inputs and `A` changes. -/
def freq (n A a : ℕ) : ℕ :=
  if a = 3003 ∨ a = 3004 then n - 1
  else if a = 3005 ∨ a = 3006 then A + 1
  else if a = 3007 ∨ a = 3008 then n
  else 1

/-- The time of Program M is the sum over its lines of the time of the instruction times the number of times it runs: `5 + 5 n + 3 A`. Here `n - 1` does not truncate, since `n ≥ 1`. -/
theorem timeTable (n A : ℕ) (hn : 1 ≤ n) :
    (programM.map fun p => p.2.time * freq n A p.1).sum = 5 + 5 * n + 3 * A := by
  simp [programM, fixedM, freq, Instr.time, i3000, i3001, i3002, i3003, i3004, i3005, i3006,
    i3007, i3008, i3009]
  omega

/-! ### The link with Section 1.2.10 -/

/-- The values `v n`, `v (n - 1)`, ..., `v 1` in the order in which Program M reads them. -/
def scanList (v : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).reverse.map fun i => v (i + 1)

theorem scanList_succ (v : ℕ → ℕ) (j : ℕ) : scanList v (j + 1) = v (j + 1) :: scanList v j := by
  simp [scanList, List.range_succ]

open Classical in
/-- The count of Algorithm 1.2.10M on the first `j` values read from the end, when the maximum so far is `M`. -/
theorem chgAux_scan (v : ℕ → ℕ) (n : ℕ) (j : ℕ) : ∀ M, j < n → (∀ i ∈ Ioc j n, v i ≤ M) →
    (∃ i ∈ Ioc j n, v i = M) →
    S1_2_10.chgAux M (scanList v j) =
      ∑ k ∈ range j, if ∀ i ∈ Finset.Ioc (k + 1) n, v i < v (k + 1) then 1 else 0 := by
  induction j with
  | zero => intro M _ _ _; simp [scanList, S1_2_10.chgAux]
  | succ j ih =>
    intro M hj hle hex
    rw [scanList_succ, sum_range_succ, S1_2_10.chgAux]
    by_cases h1 : v (j + 1) ≤ M
    · have hn : ¬ ∀ i ∈ Ioc (j + 1) n, v i < v (j + 1) := by
        intro h
        obtain ⟨i, hi, hiM⟩ := hex
        have := h i hi
        omega
      rw [ite_eq_left h1, ite_eq_right hn, add_zero]
      refine ih M (by omega) (fun i hi => ?_) ?_
      · rw [mem_Ioc] at hi
        by_cases hij : i = j + 1
        · rw [hij]; exact h1
        · exact hle i (mem_Ioc.mpr ⟨by omega, hi.2⟩)
      · obtain ⟨i, hi, hiM⟩ := hex
        rw [mem_Ioc] at hi
        exact ⟨i, mem_Ioc.mpr ⟨by omega, hi.2⟩, hiM⟩
    · have hy : ∀ i ∈ Ioc (j + 1) n, v i < v (j + 1) := fun i hi => by
        have := hle i hi
        omega
      rw [ite_eq_right h1, ite_eq_left hy]
      congr 1
      refine ih (v (j + 1)) (by omega) (fun i hi => ?_) ⟨j + 1, mem_Ioc.mpr ⟨by omega, by omega⟩, rfl⟩
      rw [mem_Ioc] at hi
      by_cases hij : i = j + 1
      · rw [hij]
      · have := hle i (mem_Ioc.mpr ⟨by omega, hi.2⟩)
        omega

omit [NeZero b] [ByteSize b] in
/-- The number `A` of changes of the maximum in Program M is the count `changes` of Section 1.2.10 for the list of the values in the order of the scan, `X n` first. So the analysis of Algorithm 1.2.10M, with the mean `H_n - 1`, applies to `A`. -/
theorem changes_eq_chg (n : ℕ) (X : ℕ → Word b) (v : ℕ → ℕ)
    (hv : ∀ k, 1 ≤ k → k ≤ n → (X k).value = v k) :
    changes X n = S1_2_10.changes (scanList v n) := by
  cases n with
  | zero => simp [changes, scanList, S1_2_10.changes]
  | succ m =>
    rw [scanList_succ, S1_2_10.changes, chgAux_scan v (m + 1) m (v (m + 1)) (by omega)
      (fun i hi => by rw [mem_Ioc] at hi; rw [show i = m + 1 by omega])
      ⟨m + 1, mem_Ioc.mpr ⟨by omega, le_rfl⟩, rfl⟩]
    rw [changes, card_filter, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine sum_congr rfl fun k hk => ?_
    rw [Nat.add_comm 1 k]
    have hk' : k < m := mem_range.mp hk
    have hiff : Change X (m + 1) (k + 1) ↔ ∀ i ∈ Finset.Ioc (k + 1) (m + 1), v i < v (k + 1) := by
      simp only [Change]
      constructor
      · intro h i hi
        have hi' := mem_Ioc.mp hi
        have := h i hi
        rw [hv i (by omega) hi'.2, hv (k + 1) (by omega) (by omega)] at this
        exact_mod_cast this
      · intro h i hi
        have hi' := mem_Ioc.mp hi
        rw [hv i (by omega) hi'.2, hv (k + 1) (by omega) (by omega)]
        exact_mod_cast h i hi
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl

/-- The input of Program M for a list `l` in the order of the scan: `X k` is the entry of `l` that is read `k`-th from the end, as a positive word. -/
def inputOf (l : List ℕ) : ℕ → Word b
  | 0 => Word.zero
  | k + 1 => Word.ofMag .plus (l.reverse.getD k 0)

omit [ByteSize b] in
/-- For a list `l` of `n` values below `b ^ 5`, the number of changes of the maximum in Program M on `inputOf l` is `S1_2_10.changes l`. -/
theorem changes_inputOf (l : List ℕ) (hl : ∀ x ∈ l, x < b ^ 5) :
    changes (inputOf (b := b) l) l.length = S1_2_10.changes l := by
  let v : ℕ → ℕ := fun k => match k with
    | 0 => 0
    | k + 1 => l.reverse.getD k 0
  have hv : ∀ k, 1 ≤ k → k ≤ l.length → (inputOf (b := b) l k).value = v k := by
    intro k h1 h2
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hx : l.reverse.getD k 0 < b ^ 5 := by
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      exact hl _ (List.mem_reverse.mp (List.getElem_mem _))
    simp only [inputOf, v, Word.value, Word.mag_ofMag_of_lt _ hx]
    simp [Sign.toInt]
  rw [changes_eq_chg _ _ v hv]
  congr 1
  have e1 : ∀ r : List ℕ, (List.range r.length).map (fun i => r.getD i 0) = r := by
    intro r
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [List.getElem?_eq_getElem h2]
  have e2 : (List.range l.length).map (fun i => v (i + 1)) = l.reverse := by
    have := e1 l.reverse
    rw [List.length_reverse] at this
    exact this
  show (List.range l.length).reverse.map (fun i => v (i + 1)) = l
  rw [List.map_reverse, e2, List.reverse_reverse]

theorem sum_affine (a c : ℚ) (f : List ℕ → ℕ) (P : List (List ℕ)) :
    (P.map fun l => a + c * (f l : ℚ)).sum = a * P.length + c * ((P.map f).map (Nat.cast)).sum := by
  induction P with
  | nil => simp
  | cons l P ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
    push_cast
    ring

/-- The sum of `changes` over the `n!` orders of `0, ..., n - 1` is `∑ k N_(nk)`. -/
theorem sum_changes (n : ℕ) (hn : 1 ≤ n) :
    (((List.range n).permutations'.map S1_2_10.changes).map (Nat.cast : ℕ → ℚ)).sum =
      ∑ k ∈ range n, (k : ℚ) * S1_2_10.N (List.range n) k := by
  set M := (List.range n).permutations'.map S1_2_10.changes
  rw [Finset.sum_list_map_count]
  have hsub : M.toFinset ⊆ range n := by
    intro k hk
    rw [List.mem_toFinset, List.mem_map] at hk
    obtain ⟨l, hl, rfl⟩ := hk
    have hp := ((S1_2_10.permutations'_range n).2 l).mp hl
    have hlen : l.length = n := by rw [hp.length_eq]; simp
    have hne : l ≠ [] := by
      rintro rfl
      simp at hlen
      omega
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hne
    have := S1_2_10.changes_lt y ys
    rw [mem_range]
    omega
  rw [Finset.sum_subset hsub]
  · refine sum_congr rfl fun k _ => ?_
    rw [nsmul_eq_mul, mul_comm]
    rfl
  · intro k _ hk
    rw [List.mem_toFinset] at hk
    rw [List.count_eq_zero_of_not_mem hk, zero_smul]

/-- The mean running time of Program M over the `n!` orders of `n` distinct values is `5 n + 2 + 3 H_n` units: Eq. (2) of Section 1.2.10 gives the mean `H_n - 1` of `A`. The values are `0`, ..., `n - 1`, and the list `l` gives the input `inputOf l`. -/
theorem programM_mean_time (n : ℕ) (hn1 : 1 ≤ n) (hn : n < 2000) :
    ((List.range n).permutations'.map fun l =>
        ((5 + 5 * n + 3 * changes (inputOf (b := b) l) n : ℕ) : ℚ)).sum / n.factorial =
      5 * n + 2 + 3 * harmonic n := by
  have hP : ∀ l ∈ (List.range n).permutations',
      changes (inputOf (b := b) l) n = S1_2_10.changes l := by
    intro l hl
    have hp := ((S1_2_10.permutations'_range n).2 l).mp hl
    have hlen : l.length = n := by rw [hp.length_eq]; simp
    have hb : n < b ^ 5 := by
      have : 64 ≤ b := ByteSize.ge
      have : 64 ^ 5 ≤ b ^ 5 := Nat.pow_le_pow_left this 5
      omega
    rw [← hlen]
    refine changes_inputOf l fun x hx => ?_
    have := List.mem_range.mp (hp.subset hx)
    omega
  rw [List.map_congr_left (fun l hl => by rw [hP l hl])]
  have e : ((List.range n).permutations'.map fun l =>
      ((5 + 5 * n + 3 * S1_2_10.changes l : ℕ) : ℚ)) =
      ((List.range n).permutations'.map fun l => (5 + 5 * n : ℚ) + 3 * (S1_2_10.changes l : ℚ)) := by
    refine List.map_congr_left fun l _ => ?_
    push_cast
    ring
  rw [e, sum_affine, sum_changes n hn1, S1_2_10.length_permutations'_range]
  have hM := S1_2_10.eq2_M n hn1
  simp only [S1_2_10.prob] at hM
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hs : ∑ k ∈ range n, (k : ℚ) * S1_2_10.N (List.range n) k =
      (harmonic n - 1) * n.factorial := by
    rw [← hM, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    field_simp
  rw [hs]
  field_simp
  ring

/-! ### The MIXAL text -/

/-- Program M as a MIXAL text. The `END` line is not part of the subroutine; the assembler needs it. -/
mixal sourceM where
X        EQU  1000
         ORIG 3000
MAXIMUM  STJ  EXIT
INIT     ENT3 0,1
         JMP  CHANGEM
LOOP     CMPA X,3
         JGE  *+3
CHANGEM  ENT2 0,3
         LDA  X,3
         DEC3 1
         J3P  LOOP
EXIT     JMP  *
         END  MAXIMUM

omit [ByteSize b] in
theorem loaded_of_check (m : Mem b) (c : Code)
    (h : c.all (fun p => decide (p.1 < memSize) && decide ((cell m p.1).decode = p.2)) = true) :
    c.Loaded m := by
  intro p hp
  have := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1, by rw [← cell_of_lt m this.1]; exact this.2⟩

/-- The MIXAL text assembles to `programM` for the byte size 64. -/
theorem sourceM_loads_64 : programM.Loaded (sourceM.program 64).image :=
  loaded_of_check _ _ (by decide +kernel)

/-- The MIXAL text assembles to `programM` for the byte size 100. -/
theorem sourceM_loads_100 : programM.Loaded (sourceM.program 100).image :=
  loaded_of_check _ _ (by decide +kernel)

end TAOCP.S1_3_2
