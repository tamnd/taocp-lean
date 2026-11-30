/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.MIX.Ops
import TAOCP.MIX.Timing

/-!
# The meaning of the MIX instructions (Section 1.3.1)

`State.step` runs one instruction: it fetches the word at the program counter, decodes it, adds its time from `Instr.time`, and does what the book says. The program counter first moves to the next cell, so a jump sees the address of the next instruction in `rJ`.

Undefined cases of the book are explicit. A case that has no defined result stops the machine with a `Fault` in the status:

* the address `M` of a memory instruction is not a cell, or the index sum does not fit in two bytes;
* the field `F` is not a field specification `(L:R)` where one is needed;
* a value does not fit in an index register (LDi, INCi, DECi, MOVE) and the register would be changed;
* a shift count is negative;
* the operation code, with its `F`, is not a MIX instruction;
* the floating point operations, with `F = 6` on ADD, SUB, MUL, DIV and CMPA. They stop with `Fault.field`, because the model does not run them;
* the input and output instructions, which are not modelled yet.

One undefined case does not stop the machine: DIV with a zero divisor or with `|rA| ≥ |V|`. The book turns the overflow toggle on and leaves rA and rX undefined. The model turns the toggle on and leaves rA and rX unchanged. This is a choice of the model, not a rule of the book, so a proof about a program must not use the values of rA and rX after such a DIV.

NUM sets the overflow toggle when the number does not fit in five bytes. The book says only that overflow is possible there. The model reads this as the toggle going on, as it does for ADD.
-/

namespace TAOCP.MIX

variable {b : ℕ} [NeZero b]

/-- A register that an instruction names: rA, rX, or rIi with `k = i - 1`. -/
inductive Reg where
  /-- Register A. -/
  | a
  /-- Register X. -/
  | x
  /-- Index register `k + 1`. -/
  | i (k : Fin 6)

/-- The register of an operation code `C` in the families whose codes run through
A, I1 to I6, X (offsets 0 to 7). -/
def Reg.ofOffset : ℕ → Option Reg
  | 0 => some .a
  | 1 => some (.i 0)
  | 2 => some (.i 1)
  | 3 => some (.i 2)
  | 4 => some (.i 3)
  | 5 => some (.i 4)
  | 6 => some (.i 5)
  | 7 => some .x
  | _ => none

/-- The contents of a register as a word. Bytes 1 to 3 of an index register are zero. -/
def State.getReg (s : State b) : Reg → Word b
  | .a => s.a
  | .x => s.x
  | .i k => (s.i k).toWord

/-- Put a word into a register. For an index register the bytes 1 to 3 must be zero. -/
def State.setReg (s : State b) : Reg → Word b → Except Fault (State b)
  | .a, w => .ok { s with a := w }
  | .x, w => .ok { s with x := w }
  | .i k, w => if w.fitsHalf then .ok (s.setI k w.toHalf) else .error .register

/-- The value of rIi, or `0` for `i = 0`, or `none` if `i` is more than 6. -/
def State.indexValue (s : State b) (i : ℕ) : Option ℤ :=
  if h0 : i = 0 then some 0
  else if h : i ≤ 6 then some (s.i ⟨i - 1, by omega⟩).value
  else none

/-- The address `M` of an instruction: `± AA` plus the index register named by `I`. -/
def State.effAddr (s : State b) (ins : Instr) : Except Fault ℤ :=
  match s.indexValue ins.i with
  | none => .error .index
  | some v => if (ins.addr + v).natAbs < b ^ 2 then .ok (ins.addr + v) else .error .index

/-- The word in the cell `m`. -/
def State.readCell (s : State b) (m : ℤ) : Except Fault (Word b) :=
  if h : 0 ≤ m ∧ m < 4000 then .ok (s.mem ⟨m.toNat, by unfold memSize; omega⟩)
  else .error .address

/-- Replace the word in the cell `m`. -/
def State.writeCell (s : State b) (m : ℤ) (w : Word b) : Except Fault (State b) :=
  if h : 0 ≤ m ∧ m < 4000 then
    .ok { s with mem := s.mem.set ⟨m.toNat, by unfold memSize; omega⟩ w }
  else .error .address

/-- Jump to `m`. The register J gets the address of the next instruction, which is the current
program counter, unless `saveJ` is false (JSJ). -/
def State.jump (s : State b) (m : ℤ) (saveJ : Bool) : Except Fault (State b) :=
  if _h : 0 ≤ m ∧ m < 4000 then
    .ok { s with pc := m.toNat, j := if saveJ then Half.ofMag .plus s.pc else s.j }
  else .error .address

/-- The field `F` of the instruction. -/
def Instr.field (ins : Instr) : Except Fault Field :=
  match Field.decode ins.f with
  | some f => .ok f
  | none => .error .field

/-- LDA, LDX, LDi and the negative forms. -/
def State.execLoad (s : State b) (ins : Instr) (m : ℤ) (r : Reg) (neg : Bool) :
    Except Fault (State b) := do
  let f ← ins.field
  let w ← s.readCell m
  let v := w.load f
  s.setReg r (if neg then v.negate else v)

/-- The stores: the word `src` goes into the field `F` of the cell `m`. -/
def State.execStore (s : State b) (ins : Instr) (m : ℤ) (src : Word b) :
    Except Fault (State b) := do
  let f ← ins.field
  let w ← s.readCell m
  s.writeCell m (src.store f w)

/-- ADD and SUB. -/
def State.execAdd (s : State b) (ins : Instr) (m : ℤ) (sub : Bool) : Except Fault (State b) := do
  let f ← ins.field
  let w ← s.readCell m
  let v := w.fieldValue f
  let (r, o) := s.a.addInt (if sub then -v else v)
  pure { s with a := r, ov := s.ov || o }

/-- MUL. -/
def State.execMul (s : State b) (ins : Instr) (m : ℤ) : Except Fault (State b) := do
  let f ← ins.field
  let w ← s.readCell m
  let (hi, lo) := Word.mul s.a (w.load f)
  pure { s with a := hi, x := lo }

/-- DIV. -/
def State.execDiv (s : State b) (ins : Instr) (m : ℤ) : Except Fault (State b) := do
  let f ← ins.field
  let w ← s.readCell m
  match Word.div s.a s.x (w.load f) with
  | none => pure { s with ov := true }
  | some (q, r) => pure { s with a := q, x := r }

/-- Add the integer `v` to a register, as INCA, INCX and INCi do. -/
def State.addReg (s : State b) (r : Reg) (v : ℤ) : Except Fault (State b) :=
  match r with
  | .a => let (w, o) := s.a.addInt v; .ok { s with a := w, ov := s.ov || o }
  | .x => let (w, o) := s.x.addInt v; .ok { s with x := w, ov := s.ov || o }
  | .i k =>
    let t := (s.i k).value + v
    if t.natAbs < b ^ 2 then .ok (s.setI k (Half.ofInt t (s.i k).sign)) else .error .register

/-- Put the integer `v` into a register, as ENTA, ENNA and the other forms do. A zero gets the
sign `old`. -/
def State.enterReg (s : State b) (r : Reg) (v : ℤ) (old : Sign) : Except Fault (State b) :=
  match r with
  | .a => .ok { s with a := Word.ofInt v old }
  | .x => .ok { s with x := Word.ofInt v old }
  | .i k =>
    if v.natAbs < b ^ 2 then .ok (s.setI k (Half.ofInt v old)) else .error .register

/-- INC, DEC, ENT and ENN for one register, chosen by `F` = 0, 1, 2, 3. -/
def State.execEnter (s : State b) (ins : Instr) (m : ℤ) (r : Reg) : Except Fault (State b) :=
  match ins.f with
  | 0 => s.addReg r m
  | 1 => s.addReg r (-m)
  | 2 => s.enterReg r m ins.sign
  | 3 => s.enterReg r (-m) ins.sign.neg
  | _ => .error .opcode

/-- CMPA, CMPX and CMPi. -/
def State.execCmp (s : State b) (ins : Instr) (m : ℤ) (r : Reg) : Except Fault (State b) := do
  let f ← ins.field
  let w ← s.readCell m
  pure { s with cmp := compare ((s.getReg r).fieldValue f) (w.fieldValue f) }

/-- Jump if `c` holds. -/
def State.jumpIf (s : State b) (m : ℤ) (c : Bool) : Except Fault (State b) :=
  if c then s.jump m true else .ok s

/-- The jumps with `C = 39`, chosen by `F`. -/
def State.execJump (s : State b) (ins : Instr) (m : ℤ) : Except Fault (State b) :=
  match ins.f with
  | 0 => s.jump m true
  | 1 => s.jump m false
  | 2 => if s.ov then { s with ov := false }.jump m true else .ok s
  | 3 => if s.ov then .ok { s with ov := false } else s.jump m true
  | 4 => s.jumpIf m (s.cmp == .lt)
  | 5 => s.jumpIf m (s.cmp == .eq)
  | 6 => s.jumpIf m (s.cmp == .gt)
  | 7 => s.jumpIf m (s.cmp != .lt)
  | 8 => s.jumpIf m (s.cmp != .eq)
  | 9 => s.jumpIf m (s.cmp != .gt)
  | _ => .error .opcode

/-- The jumps on a register: JAN to JANP, JXN to JXNP, JiN to JiNP. -/
def State.execRegJump (s : State b) (ins : Instr) (m : ℤ) (r : Reg) : Except Fault (State b) :=
  let v := (s.getReg r).value
  match ins.f with
  | 0 => s.jumpIf m (decide (v < 0))
  | 1 => s.jumpIf m (decide (v = 0))
  | 2 => s.jumpIf m (decide (0 < v))
  | 3 => s.jumpIf m (decide (0 ≤ v))
  | 4 => s.jumpIf m (decide (v ≠ 0))
  | 5 => s.jumpIf m (decide (v ≤ 0))
  | _ => .error .opcode

/-- The shifts with `C = 6`, chosen by `F`. The count `M` must not be negative. -/
def State.execShift (s : State b) (ins : Instr) (m : ℤ) : Except Fault (State b) :=
  if m < 0 then .error .shift
  else
    let k := m.toNat
    match ins.f with
    | 0 => .ok { s with a := s.a.shiftLeftA k }
    | 1 => .ok { s with a := s.a.shiftRightA k }
    | 2 => let (a, x) := Word.shiftLeftAX s.a s.x k; .ok { s with a := a, x := x }
    | 3 => let (a, x) := Word.shiftRightAX s.a s.x k; .ok { s with a := a, x := x }
    | 4 => let (a, x) := Word.rotateLeftAX s.a s.x k; .ok { s with a := a, x := x }
    | 5 => let (a, x) := Word.rotateRightAX s.a s.x k; .ok { s with a := a, x := x }
    | _ => .error .opcode

/-- Move `n` words, one at a time, from the cell `src` to the cell `dst`. -/
def State.moveWords (s : State b) (src dst : ℤ) : ℕ → Except Fault (State b)
  | 0 => .ok s
  | n + 1 => do
    let w ← s.readCell src
    let s' ← s.writeCell dst w
    s'.moveWords (src + 1) (dst + 1) n

/-- MOVE: `F` words from the cell `M` to the cells from rI1 on. Then rI1 grows by `F`. -/
def State.execMove (s : State b) (ins : Instr) (m : ℤ) : Except Fault (State b) := do
  let s' ← s.moveWords m (s.i 0).value ins.f
  s'.addReg (.i 0) ins.f

/-- NUM, CHAR and HLT, with `C = 5`. -/
def State.execSpecial (s : State b) (ins : Instr) : Except Fault (State b) :=
  match ins.f with
  | 0 => let (a, o) := Word.num s.a s.x; .ok { s with a := a, ov := s.ov || o }
  | 1 => let (a, x) := Word.char s.a s.x; .ok { s with a := a, x := x }
  | 2 => .ok { s with status := .halted }
  | _ => .error .opcode

/-- Run a decoded instruction on a state whose program counter and clock are already updated. -/
def State.exec (s : State b) (ins : Instr) : Except Fault (State b) :=
  if ins.c = 0 then .ok s
  else if ins.c = 5 then s.execSpecial ins
  else do
    let m ← s.effAddr ins
    let withReg (k : Reg → Except Fault (State b)) : Except Fault (State b) :=
      match Reg.ofOffset (ins.c % 8) with
      | some r => k r
      | none => .error .opcode
    match ins.c / 8 with
    | 0 =>
      match ins.c with
      | 1 => s.execAdd ins m false
      | 2 => s.execAdd ins m true
      | 3 => s.execMul ins m
      | 4 => s.execDiv ins m
      | 6 => s.execShift ins m
      | 7 => s.execMove ins m
      | _ => .error .opcode
    | 1 => withReg fun r => s.execLoad ins m r false
    | 2 => withReg fun r => s.execLoad ins m r true
    | 3 => withReg fun r => s.execStore ins m (s.getReg r)
    | 4 =>
      match ins.c with
      | 32 => s.execStore ins m { s.j with sign := .plus }.toWord
      | 33 => s.execStore ins m Word.zero
      | 39 => s.execJump ins m
      | _ => .error .io
    | 5 => withReg fun r => s.execRegJump ins m r
    | 6 => withReg fun r => s.execEnter ins m r
    | 7 => withReg fun r => s.execCmp ins m r
    | _ => .error .opcode

/-- One step of the machine. A machine that does not run does not change. Otherwise the word at
the program counter is run as an instruction. -/
def State.step (s : State b) : State b :=
  if s.status ≠ .running then s
  else if h : s.pc < memSize then
    let ins := (s.mem ⟨s.pc, h⟩).decode
    let s0 := { s with pc := s.pc + 1, time := s.time + ins.time }
    match s0.exec ins with
    | .ok s1 => s1
    | .error f => { s0 with status := .fault f }
  else { s with status := .fault .fetch }

/-- Run at most `n` steps. -/
def State.run : ℕ → State b → State b
  | 0, s => s
  | n + 1, s => State.run n s.step

/-- The state after `n` steps of the program from its start state. -/
def Program.run (p : Program b) (n : ℕ) : State b := State.run n p.init

/-- Restart a halted machine. As the book says, the restart acts like NOP. -/
def State.resume (s : State b) : State b :=
  if s.status = .halted then { s with status := .running } else s

/-- A machine that does not run stays as it is. -/
theorem State.step_of_ne_running (s : State b) (h : s.status ≠ .running) : s.step = s := by
  simp [State.step, h]

/-- Running `m` steps and then `n` steps is running `m + n` steps. -/
theorem State.run_add (m n : ℕ) (s : State b) : State.run (m + n) s = State.run n (State.run m s) := by
  induction m generalizing s with
  | zero => simp [State.run]
  | succ k ih =>
    rw [show k + 1 + n = (k + n) + 1 by omega]
    simp only [State.run]
    exact ih _

end TAOCP.MIX
