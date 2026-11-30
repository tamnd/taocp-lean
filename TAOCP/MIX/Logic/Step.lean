/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.MIX.Semantics

/-!
# The MIX program logic: one step

This file says what one step of the machine does, in a form that proofs about programs can use.

* `State.fetch` is the instruction at the program counter, and `State.advance` is the state after the fetch: the program counter on the next cell and the time of the instruction on the clock. The step runs the instruction on this state (`State.step_eq`, `State.step_of_exec`).
* For each class of instructions a lemma `State.exec_*` gives the function that runs it, from the operation code. Lemmas on the parts (`readCell`, `setReg`, `addReg`, `enterReg`, `jump`, the loads, stores and comparisons) give the new state.
* The value of a two byte register made from an integer is that integer, when it fits (`Half.value_ofInt`).

The frame lemmas are in `TAOCP.MIX.Logic.Frame`.
-/

namespace TAOCP.MIX

variable {b : ℕ} [NeZero b]

/-! ### Registers by number -/

/-- The offset of a register in the families of operation codes: 0 for rA, `k + 1` for rI(k+1), 7 for rX. The code of LDA is `8 + 0`, of LD3 it is `8 + 3`, of LDX it is `8 + 7`. -/
def Reg.offset : Reg → ℕ
  | .a => 0
  | .i k => k.val + 1
  | .x => 7

theorem Reg.offset_lt (r : Reg) : r.offset < 8 := by
  rcases r with _ | _ | ⟨k, hk⟩ <;> simp [Reg.offset]
  omega

theorem Reg.ofOffset_offset (r : Reg) : Reg.ofOffset r.offset = some r := by
  rcases r with _ | _ | ⟨k, hk⟩
  · rfl
  · rfl
  · match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl

/-- The division by 8 is the decoding of the class of an opcode; it is exact here because the offset is less than 8. -/
theorem Reg.div_eight {base : ℕ} (r : Reg) : (8 * base + r.offset) / 8 = base := by
  have := r.offset_lt
  omega

theorem Reg.mod_eight {base : ℕ} (r : Reg) : (8 * base + r.offset) % 8 = r.offset := by
  have := r.offset_lt
  omega

/-! ### Fetch -/

/-- The instruction at the program counter, or `none` if the program counter is not a cell. -/
def State.fetch (s : State b) : Option Instr :=
  if h : s.pc < memSize then some (s.mem ⟨s.pc, h⟩).decode else none

/-- The state after the fetch of `ins`: the program counter is on the next cell and the clock has the time of `ins`. The instruction runs on this state. -/
def State.advance (s : State b) (ins : Instr) : State b :=
  { s with pc := s.pc + 1, time := s.time + ins.time }

section advance

variable (s : State b) (ins : Instr)

omit [NeZero b] in
@[simp] theorem State.advance_a : (s.advance ins).a = s.a := rfl
omit [NeZero b] in
@[simp] theorem State.advance_x : (s.advance ins).x = s.x := rfl
omit [NeZero b] in
@[simp] theorem State.advance_i : (s.advance ins).i = s.i := rfl
omit [NeZero b] in
@[simp] theorem State.advance_j : (s.advance ins).j = s.j := rfl
omit [NeZero b] in
@[simp] theorem State.advance_ov : (s.advance ins).ov = s.ov := rfl
omit [NeZero b] in
@[simp] theorem State.advance_cmp : (s.advance ins).cmp = s.cmp := rfl
omit [NeZero b] in
@[simp] theorem State.advance_mem : (s.advance ins).mem = s.mem := rfl
omit [NeZero b] in
@[simp] theorem State.advance_pc : (s.advance ins).pc = s.pc + 1 := rfl
omit [NeZero b] in
@[simp] theorem State.advance_time : (s.advance ins).time = s.time + ins.time := rfl
omit [NeZero b] in
@[simp] theorem State.advance_status : (s.advance ins).status = s.status := rfl

end advance

omit [NeZero b] in
theorem State.fetch_eq {s : State b} {ins : Instr} (h : s.pc < memSize)
    (hd : (s.mem ⟨s.pc, h⟩).decode = ins) : s.fetch = some ins := by
  simp [State.fetch, h, hd]

/-- One step of a running machine runs the fetched instruction on the advanced state. -/
theorem State.step_eq {s : State b} {ins : Instr} (hs : s.status = .running)
    (hf : s.fetch = some ins) :
    s.step = match (s.advance ins).exec ins with
      | .ok s1 => s1
      | .error f => { s.advance ins with status := .fault f } := by
  unfold State.fetch at hf
  split_ifs at hf with h
  cases hf
  unfold State.step
  split
  · next h' => exact absurd hs h'
  · rfl

/-- When the instruction does not fault, the step gives its result. -/
theorem State.step_of_exec {s s' : State b} {ins : Instr} (hs : s.status = .running)
    (hf : s.fetch = some ins) (h : (s.advance ins).exec ins = .ok s') : s.step = s' := by
  rw [State.step_eq hs hf, h]

/-- When the instruction faults, the machine stops with the fault, after the fetch. -/
theorem State.step_of_exec_error {s : State b} {ins : Instr} {f : Fault} (hs : s.status = .running)
    (hf : s.fetch = some ins) (h : (s.advance ins).exec ins = .error f) :
    s.step = { s.advance ins with status := .fault f } := by
  rw [State.step_eq hs hf, h]

/-! ### The parts of an instruction -/

section parts

variable (s : State b)

omit [NeZero b] in
theorem State.indexValue_zero : s.indexValue 0 = some 0 := rfl

omit [NeZero b] in
/-- The value of the index register `rIi`. The subtraction `i - 1` does not truncate since `1 ≤ i`. -/
theorem State.indexValue_of {i : ℕ} (h1 : 1 ≤ i) (h6 : i ≤ 6) :
    s.indexValue i = some (s.i ⟨i - 1, by omega⟩).value := by
  have h0 : i ≠ 0 := by omega
  simp [State.indexValue, h0, h6]

omit [NeZero b] in
/-- The address `M` of an instruction, when the index sum fits in two bytes. -/
theorem State.effAddr_eq {ins : Instr} {v : ℤ} (hv : s.indexValue ins.i = some v)
    (h : (ins.addr + v).natAbs < b ^ 2) : s.effAddr ins = .ok (ins.addr + v) := by
  simp [State.effAddr, hv, h]

omit [NeZero b] in
/-- The address `M` of an instruction, when it is a cell. Then the index sum always fits. -/
theorem State.effAddr_of_cell [ByteSize b] {ins : Instr} {v : ℤ} (hv : s.indexValue ins.i = some v)
    (h0 : 0 ≤ ins.addr + v) (h1 : ins.addr + v < 4000) : s.effAddr ins = .ok (ins.addr + v) := by
  apply State.effAddr_eq s hv
  have hb : 64 ≤ b := ByteSize.ge
  have : (4000 : ℕ) < b ^ 2 := by nlinarith
  omega

omit [NeZero b] in
theorem State.readCell_of_lt {k : ℕ} (h : k < memSize) :
    s.readCell (k : ℤ) = .ok (s.mem ⟨k, h⟩) := by
  have h' : k < 4000 := h
  simp [State.readCell, h']

omit [NeZero b] in
theorem State.writeCell_of_lt {k : ℕ} (h : k < memSize) (w : Word b) :
    s.writeCell (k : ℤ) w = .ok { s with mem := s.mem.set ⟨k, h⟩ w } := by
  have h' : k < 4000 := h
  simp [State.writeCell, h']

theorem State.jump_of_lt {k : ℕ} (h : k < memSize) (saveJ : Bool) :
    s.jump (k : ℤ) saveJ =
      .ok { s with pc := k, j := if saveJ then Half.ofMag .plus s.pc else s.j } := by
  have h' : k < 4000 := h
  simp [State.jump, h']

theorem State.jumpIf_false (m : ℤ) : s.jumpIf m false = .ok s := rfl

theorem State.jumpIf_true (m : ℤ) : s.jumpIf m true = s.jump m true := rfl

omit [NeZero b] in
@[simp] theorem State.setReg_a (w : Word b) : s.setReg .a w = .ok { s with a := w } := rfl

omit [NeZero b] in
@[simp] theorem State.setReg_x (w : Word b) : s.setReg .x w = .ok { s with x := w } := rfl

omit [NeZero b] in
theorem State.setReg_i {k : Fin 6} {w : Word b} (h : w.fitsHalf = true) :
    s.setReg (.i k) w = .ok (s.setI k w.toHalf) := by
  simp [State.setReg, h]

@[simp] theorem State.addReg_a (v : ℤ) :
    s.addReg .a v = .ok { s with a := (s.a.addInt v).1, ov := s.ov || (s.a.addInt v).2 } := rfl

@[simp] theorem State.addReg_x (v : ℤ) :
    s.addReg .x v = .ok { s with x := (s.x.addInt v).1, ov := s.ov || (s.x.addInt v).2 } := rfl

theorem State.addReg_i {k : Fin 6} {v : ℤ} (h : ((s.i k).value + v).natAbs < b ^ 2) :
    s.addReg (.i k) v = .ok (s.setI k (Half.ofInt ((s.i k).value + v) (s.i k).sign)) := by
  simp [State.addReg, h]

@[simp] theorem State.enterReg_a (v : ℤ) (old : Sign) :
    s.enterReg .a v old = .ok { s with a := Word.ofInt v old } := rfl

@[simp] theorem State.enterReg_x (v : ℤ) (old : Sign) :
    s.enterReg .x v old = .ok { s with x := Word.ofInt v old } := rfl

theorem State.enterReg_i {k : Fin 6} {v : ℤ} (old : Sign) (h : v.natAbs < b ^ 2) :
    s.enterReg (.i k) v old = .ok (s.setI k (Half.ofInt v old)) := by
  simp [State.enterReg, h]

omit [NeZero b] in
@[simp] theorem State.setI_i_same (k : Fin 6) (h : Half b) : (s.setI k h).i k = h := by
  simp [State.setI]

omit [NeZero b] in
theorem State.setI_i_other {k l : Fin 6} (h : Half b) (hl : l ≠ k) : (s.setI k h).i l = s.i l := by
  simp [State.setI, hl]

omit [NeZero b] in
@[simp] theorem State.setI_a (k : Fin 6) (h : Half b) : (s.setI k h).a = s.a := rfl
omit [NeZero b] in
@[simp] theorem State.setI_x (k : Fin 6) (h : Half b) : (s.setI k h).x = s.x := rfl
omit [NeZero b] in
@[simp] theorem State.setI_j (k : Fin 6) (h : Half b) : (s.setI k h).j = s.j := rfl
omit [NeZero b] in
@[simp] theorem State.setI_ov (k : Fin 6) (h : Half b) : (s.setI k h).ov = s.ov := rfl
omit [NeZero b] in
@[simp] theorem State.setI_cmp (k : Fin 6) (h : Half b) : (s.setI k h).cmp = s.cmp := rfl
omit [NeZero b] in
@[simp] theorem State.setI_mem (k : Fin 6) (h : Half b) : (s.setI k h).mem = s.mem := rfl
omit [NeZero b] in
@[simp] theorem State.setI_pc (k : Fin 6) (h : Half b) : (s.setI k h).pc = s.pc := rfl
omit [NeZero b] in
@[simp] theorem State.setI_time (k : Fin 6) (h : Half b) : (s.setI k h).time = s.time := rfl
omit [NeZero b] in
@[simp] theorem State.setI_status (k : Fin 6) (h : Half b) : (s.setI k h).status = s.status := rfl

theorem Instr.field_of_decode {ins : Instr} {f : Field} (h : Field.decode ins.f = some f) :
    ins.field = .ok f := by
  simp [Instr.field, h]

theorem Field.decode_five : Field.decode 5 = some Field.whole := by decide

variable {ins : Instr} {m : ℤ} {f : Field} {w : Word b}

theorem State.execLoad_eq (r : Reg) (neg : Bool) (hf : ins.field = .ok f)
    (hw : s.readCell m = .ok w) :
    s.execLoad ins m r neg = s.setReg r (if neg then (w.load f).negate else w.load f) := by
  simp [State.execLoad, hf, hw, bind, Except.bind]

theorem State.execStore_eq (src : Word b) (hf : ins.field = .ok f) (hw : s.readCell m = .ok w) :
    s.execStore ins m src = s.writeCell m (src.store f w) := by
  simp [State.execStore, hf, hw, bind, Except.bind]

theorem State.execAdd_eq (sub : Bool) (hf : ins.field = .ok f) (hw : s.readCell m = .ok w) :
    s.execAdd ins m sub =
      .ok { s with
        a := (s.a.addInt (if sub then -(w.fieldValue f) else w.fieldValue f)).1,
        ov := s.ov || (s.a.addInt (if sub then -(w.fieldValue f) else w.fieldValue f)).2 } := by
  simp only [State.execAdd, hf, hw, bind, Except.bind, pure, Except.pure]

theorem State.execCmp_eq (r : Reg) (hf : ins.field = .ok f) (hw : s.readCell m = .ok w) :
    s.execCmp ins m r =
      .ok { s with cmp := compare ((s.getReg r).fieldValue f) (w.fieldValue f) } := by
  simp only [State.execCmp, hf, hw, bind, Except.bind, pure, Except.pure]

theorem State.execEnter_inc (r : Reg) (h : ins.f = 0) : s.execEnter ins m r = s.addReg r m := by
  simp [State.execEnter, h]

theorem State.execEnter_dec (r : Reg) (h : ins.f = 1) : s.execEnter ins m r = s.addReg r (-m) := by
  simp [State.execEnter, h]

theorem State.execEnter_ent (r : Reg) (h : ins.f = 2) :
    s.execEnter ins m r = s.enterReg r m ins.sign := by
  simp [State.execEnter, h]

theorem State.execEnter_enn (r : Reg) (h : ins.f = 3) :
    s.execEnter ins m r = s.enterReg r (-m) ins.sign.neg := by
  simp [State.execEnter, h]

@[simp] theorem State.getReg_a : s.getReg .a = s.a := rfl
@[simp] theorem State.getReg_x : s.getReg .x = s.x := rfl
@[simp] theorem State.getReg_i (k : Fin 6) : s.getReg (.i k) = (s.i k).toWord := rfl

end parts

/-! ### The instruction classes -/

section classes

variable (s : State b) {ins : Instr} {m : ℤ}

theorem State.exec_nop (hc : ins.c = 0) : s.exec ins = .ok s := by
  simp [State.exec, hc]

theorem State.exec_special (hc : ins.c = 5) : s.exec ins = s.execSpecial ins := by
  simp [State.exec, hc]

theorem State.exec_hlt (hc : ins.c = 5) (hf : ins.f = 2) :
    s.exec ins = .ok { s with status := .halted } := by
  simp [State.exec, State.execSpecial, hc, hf]

theorem State.exec_add (hc : ins.c = 1) (hm : s.effAddr ins = .ok m) :
    s.exec ins = s.execAdd ins m false := by
  simp only [State.exec, hc, hm, bind, Except.bind]
  rfl

theorem State.exec_sub (hc : ins.c = 2) (hm : s.effAddr ins = .ok m) :
    s.exec ins = s.execAdd ins m true := by
  simp only [State.exec, hc, hm, bind, Except.bind]
  rfl

theorem State.exec_mul (hc : ins.c = 3) (hm : s.effAddr ins = .ok m) :
    s.exec ins = s.execMul ins m := by
  simp only [State.exec, hc, hm, bind, Except.bind]
  rfl

theorem State.exec_div (hc : ins.c = 4) (hm : s.effAddr ins = .ok m) :
    s.exec ins = s.execDiv ins m := by
  simp only [State.exec, hc, hm, bind, Except.bind]
  rfl

theorem State.exec_shift (hc : ins.c = 6) (hm : s.effAddr ins = .ok m) :
    s.exec ins = s.execShift ins m := by
  simp only [State.exec, hc, hm, bind, Except.bind]
  rfl

theorem State.exec_move (hc : ins.c = 7) (hm : s.effAddr ins = .ok m) :
    s.exec ins = s.execMove ins m := by
  simp only [State.exec, hc, hm, bind, Except.bind]
  rfl

/-- The opcode `8 q + r.offset` of a register class. The division and remainder by 8 are those of `State.exec`. -/
theorem State.exec_group (r : Reg) {q : ℕ} (hc : ins.c = 8 * q + r.offset) (hq : 1 ≤ q) :
    ins.c ≠ 0 ∧ ins.c ≠ 5 ∧ ins.c / 8 = q ∧ Reg.ofOffset (ins.c % 8) = some r := by
  have := r.offset_lt
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [show ins.c % 8 = r.offset by omega]
  exact r.ofOffset_offset

theorem State.exec_load (r : Reg) (hc : ins.c = 8 + r.offset) (hm : s.effAddr ins = .ok m) :
    s.exec ins = s.execLoad ins m r false := by
  obtain ⟨h0, h5, hq, hr⟩ := State.exec_group (ins := ins) r (q := 1) (by omega) le_rfl
  simp only [State.exec, h0, h5, ↓reduceIte, hm, bind, Except.bind, hq, hr]

theorem State.exec_loadNeg (r : Reg) (hc : ins.c = 16 + r.offset) (hm : s.effAddr ins = .ok m) :
    s.exec ins = s.execLoad ins m r true := by
  obtain ⟨h0, h5, hq, hr⟩ := State.exec_group (ins := ins) r (q := 2) (by omega) (by omega)
  simp only [State.exec, h0, h5, ↓reduceIte, hm, bind, Except.bind, hq, hr]

theorem State.exec_store (r : Reg) (hc : ins.c = 24 + r.offset) (hm : s.effAddr ins = .ok m) :
    s.exec ins = s.execStore ins m (s.getReg r) := by
  obtain ⟨h0, h5, hq, hr⟩ := State.exec_group (ins := ins) r (q := 3) (by omega) (by omega)
  simp only [State.exec, h0, h5, ↓reduceIte, hm, bind, Except.bind, hq, hr]

theorem State.exec_regJump (r : Reg) (hc : ins.c = 40 + r.offset) (hm : s.effAddr ins = .ok m) :
    s.exec ins = s.execRegJump ins m r := by
  obtain ⟨h0, h5, hq, hr⟩ := State.exec_group (ins := ins) r (q := 5) (by omega) (by omega)
  simp only [State.exec, h0, h5, ↓reduceIte, hm, bind, Except.bind, hq, hr]

theorem State.exec_enter (r : Reg) (hc : ins.c = 48 + r.offset) (hm : s.effAddr ins = .ok m) :
    s.exec ins = s.execEnter ins m r := by
  obtain ⟨h0, h5, hq, hr⟩ := State.exec_group (ins := ins) r (q := 6) (by omega) (by omega)
  simp only [State.exec, h0, h5, ↓reduceIte, hm, bind, Except.bind, hq, hr]

theorem State.exec_cmp (r : Reg) (hc : ins.c = 56 + r.offset) (hm : s.effAddr ins = .ok m) :
    s.exec ins = s.execCmp ins m r := by
  obtain ⟨h0, h5, hq, hr⟩ := State.exec_group (ins := ins) r (q := 7) (by omega) (by omega)
  simp only [State.exec, h0, h5, ↓reduceIte, hm, bind, Except.bind, hq, hr]

theorem State.exec_stj (hc : ins.c = 32) (hm : s.effAddr ins = .ok m) :
    s.exec ins = s.execStore ins m { s.j with sign := .plus }.toWord := by
  simp only [State.exec, hc, hm, bind, Except.bind]
  rfl

theorem State.exec_stz (hc : ins.c = 33) (hm : s.effAddr ins = .ok m) :
    s.exec ins = s.execStore ins m Word.zero := by
  simp only [State.exec, hc, hm, bind, Except.bind]
  rfl

theorem State.exec_jump (hc : ins.c = 39) (hm : s.effAddr ins = .ok m) :
    s.exec ins = s.execJump ins m := by
  simp only [State.exec, hc, hm, bind, Except.bind]
  rfl

/-- An instruction whose address is not defined faults with that fault. -/
theorem State.exec_effAddr_error {e : Fault} (h0 : ins.c ≠ 0) (h5 : ins.c ≠ 5)
    (hm : s.effAddr ins = .error e) : s.exec ins = .error e := by
  simp [State.exec, h0, h5, hm, bind, Except.bind]

/-! ### Conditional jumps -/

/-- The test of a jump on the comparison indicator, for `F` from 4 to 9: JL, JE, JG, JGE, JNE, JLE. -/
def cmpTest (f : ℕ) (o : Ordering) : Bool :=
  match f with
  | 4 => o == .lt
  | 5 => o == .eq
  | 6 => o == .gt
  | 7 => o != .lt
  | 8 => o != .eq
  | 9 => o != .gt
  | _ => false

/-- The test of a jump on a register, for `F` from 0 to 5: negative, zero, positive, nonnegative, nonzero, nonpositive. -/
def regTest (f : ℕ) (v : ℤ) : Bool :=
  match f with
  | 0 => decide (v < 0)
  | 1 => decide (v = 0)
  | 2 => decide (0 < v)
  | 3 => decide (0 ≤ v)
  | 4 => decide (v ≠ 0)
  | 5 => decide (v ≤ 0)
  | _ => false

theorem State.execJump_jmp (h : ins.f = 0) : s.execJump ins m = s.jump m true := by
  simp [State.execJump, h]

theorem State.execJump_cmp (h4 : 4 ≤ ins.f) (h9 : ins.f ≤ 9) :
    s.execJump ins m = s.jumpIf m (cmpTest ins.f s.cmp) := by
  obtain ⟨sg, aa, i, f, c⟩ := ins
  simp only at h4 h9
  obtain rfl | rfl | rfl | rfl | rfl | rfl : f = 4 ∨ f = 5 ∨ f = 6 ∨ f = 7 ∨ f = 8 ∨ f = 9 := by
    omega
  all_goals rfl

theorem State.execRegJump_eq (r : Reg) (h5 : ins.f ≤ 5) :
    s.execRegJump ins m r = s.jumpIf m (regTest ins.f (s.getReg r).value) := by
  obtain ⟨sg, aa, i, f, c⟩ := ins
  simp only at h5
  obtain rfl | rfl | rfl | rfl | rfl | rfl : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 ∨ f = 5 := by
    omega
  all_goals rfl

theorem State.jumpIf_of_lt {k : ℕ} (h : k < memSize) (t : Bool) :
    s.jumpIf (k : ℤ) t =
      .ok (if t then { s with pc := k, j := Half.ofMag .plus s.pc } else s) := by
  cases t
  · rfl
  · rw [State.jumpIf_true, State.jump_of_lt s h]
    rfl

end classes

/-! ### Two byte registers -/

theorem Half.mag_ofMag_of_lt (s : Sign) {n : ℕ} (h : n < b ^ 2) :
    (Half.ofMag (b := b) s n).mag = n := by
  simp only [Half.mag, Half.ofMag, byteOf_val]
  have h1 : n / b < b := Nat.div_lt_of_lt_mul (by rw [← pow_two]; exact h)
  rw [Nat.mod_eq_of_lt h1]
  have := Nat.div_add_mod n b
  rw [Nat.mul_comm] at this
  exact this

/-- The value of the register of an integer is the integer, when it fits in two bytes. -/
theorem Half.value_ofInt (r : ℤ) (old : Sign) (h : r.natAbs < b ^ 2) :
    (Half.ofInt (b := b) r old).value = r := by
  unfold Half.ofInt Half.value
  rw [Half.mag_ofMag_of_lt _ h]
  show (Sign.ofInt r old).toInt * (r.natAbs : ℤ) = r
  unfold Sign.ofInt
  split_ifs with h1 h2
  · simp only [Sign.toInt]; omega
  · simp only [Sign.toInt]; omega
  · have : r = 0 := by omega
    subst this
    simp

/-- A two byte register seen as a word has the same value. -/
@[simp] theorem Half.value_toWord (h : Half b) : h.toWord.value = h.value := by
  simp [Half.toWord, Word.value, Word.mag, horner5, Half.value, Half.mag]

end TAOCP.MIX
