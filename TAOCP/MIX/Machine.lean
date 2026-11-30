/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.MIX.Field

/-!
# The state of the MIX machine (Section 1.3.1)

The state has the registers rA and rX (words), rI1 to rI6 (two bytes and a sign), rJ, the overflow toggle, the comparison indicator, 4000 words of memory, the location of the next instruction, and the running time in units of `u`. A status tells whether the machine runs, has halted, or has reached a case that the book leaves undefined.

The input and output units are not in the state yet. A later change will add them as streams of words next to this state. Until then the instructions IN, OUT, IOC, JRED and JBUS stop the machine with the status `Fault.io`.

A program is a memory image and a start address. This is the form that the MIXAL elaborator will produce.
-/

namespace TAOCP.MIX

variable {b : ℕ}

/-- The number of memory cells. -/
def memSize : ℕ := 4000

/-- The cases in which the book leaves the result of an instruction undefined, and the
instructions that the model does not run yet. The machine stops with one of these. -/
inductive Fault where
  /-- The address `M` of a memory cell is not between 0 and 3999. -/
  | address
  /-- The location of the next instruction is not between 0 and 3999. -/
  | fetch
  /-- The sum of the address and the index register does not fit in two bytes, or the index
  specification is more than 6. -/
  | index
  /-- The field specification `F` is not `(L:R)` with `L ≤ R ≤ 5` where one is needed. This
  includes `F = 6`, the floating point operations, which the model does not run. -/
  | field
  /-- The operation code with its `F` is not an instruction of MIX. -/
  | opcode
  /-- The value for an index register does not fit in two bytes (LDi, LDiN, INCi, DECi, and
  rI1 after MOVE). -/
  | register
  /-- A shift count is negative. -/
  | shift
  /-- An input or output instruction. These are not modelled yet. -/
  | io
  deriving DecidableEq, Repr

/-- Whether the machine runs, has halted by HLT, or has stopped at an undefined case. -/
inductive Status where
  /-- The machine runs. -/
  | running
  /-- The machine has executed HLT. -/
  | halted
  /-- The machine has reached an undefined case. -/
  | fault (f : Fault)
  deriving DecidableEq, Repr

/-- The memory: 4000 words. -/
abbrev Mem (b : ℕ) : Type := Fin memSize → Word b

/-- The memory with every cell `+ 0 0 0 0 0`. -/
def Mem.zero [NeZero b] : Mem b := fun _ => Word.zero

/-- The memory with the cell `k` replaced by `w`. -/
def Mem.set (m : Mem b) (k : Fin memSize) (w : Word b) : Mem b :=
  fun i => if i = k then w else m i

/-- The memory that has the words of the list `ws` from the cell `origin` on, and zeros elsewhere.
The subtraction `i - origin` is only used when `origin ≤ i`. -/
def Mem.ofList [NeZero b] (origin : ℕ) (ws : List (Word b)) : Mem b :=
  fun i => if origin ≤ i.val then ws.getD (i.val - origin) Word.zero else Word.zero

/-- The memory `m` with the words of `ws` written from the cell `origin` on. The subtraction
`i - origin` is only used when `origin ≤ i`. -/
def Mem.patch (m : Mem b) (origin : ℕ) (ws : List (Word b)) : Mem b :=
  fun i => if origin ≤ i.val ∧ i.val < origin + ws.length then ws.getD (i.val - origin) (m i) else m i

/-- A program: a memory image and the address of its first instruction. -/
structure Program (b : ℕ) where
  /-- The memory before the program runs. -/
  image : Mem b
  /-- The address of the first instruction. -/
  start : ℕ

/-- The state of a MIX machine. -/
structure State (b : ℕ) where
  /-- Register A. -/
  a : Word b
  /-- Register X. -/
  x : Word b
  /-- The index registers rI1 to rI6, at the places 0 to 5. -/
  i : Fin 6 → Half b
  /-- Register J. Its sign is always plus. -/
  j : Half b
  /-- The overflow toggle. -/
  ov : Bool
  /-- The comparison indicator. -/
  cmp : Ordering
  /-- The memory. -/
  mem : Mem b
  /-- The address of the next instruction. -/
  pc : ℕ
  /-- The time used so far, in units of `u`. -/
  time : ℕ
  /-- Running, halted or at an undefined case. -/
  status : Status

/-- The start state of a program: all registers are plus zero, the toggle is off, the indicator
is `EQUAL`, the clock is zero. The book does not give the initial state. This choice is only a
convention. A proof about a program should not use it. -/
def Program.init [NeZero b] (p : Program b) : State b where
  a := Word.zero
  x := Word.zero
  i := fun _ => Half.zero
  j := Half.zero
  ov := false
  cmp := .eq
  mem := p.image
  pc := p.start
  time := 0
  status := .running

/-- The value of rA. -/
def State.rA (s : State b) : ℤ := s.a.value

/-- The value of rX. -/
def State.rX (s : State b) : ℤ := s.x.value

/-- The value of rIk, for `k` from 0 to 5 (that is, rI1 to rI6). -/
def State.rI (s : State b) (k : Fin 6) : ℤ := (s.i k).value

/-- The value of rJ. -/
def State.rJ (s : State b) : ℤ := s.j.value

/-- The value of the memory cell `m`, or `0` if `m` is not a cell. -/
def State.cell [NeZero b] (s : State b) (m : ℕ) : ℤ :=
  if h : m < memSize then (s.mem ⟨m, h⟩).value else 0

/-- True when the machine still runs. -/
def State.isRunning (s : State b) : Bool := s.status == .running

/-- The index register `k` (0 to 5) is replaced by `h`. -/
def State.setI (s : State b) (k : Fin 6) (h : Half b) : State b :=
  { s with i := fun l => if l = k then h else s.i l }

/-- The cell `m` is replaced by `w`. The machine stops with `Fault.address` if `m` is not a cell. -/
def State.setCell (s : State b) (m : ℕ) (w : Word b) : State b :=
  if h : m < memSize then { s with mem := s.mem.set ⟨m, h⟩ w }
  else { s with status := .fault .address }

/-- The start state has no time used and runs. -/
theorem Program.init_time [NeZero b] (p : Program b) : p.init.time = 0 := rfl

theorem Program.init_status [NeZero b] (p : Program b) : p.init.status = .running := rfl

/-- The start state has the start address of the program. -/
theorem Program.init_pc [NeZero b] (p : Program b) : p.init.pc = p.start := rfl

theorem Mem.set_same (m : Mem b) (k : Fin memSize) (w : Word b) : (m.set k w) k = w := by
  simp [Mem.set]

theorem Mem.set_other (m : Mem b) {k l : Fin memSize} (w : Word b) (h : l ≠ k) :
    (m.set k w) l = m l := by
  simp [Mem.set, h]

/-- A store in a cell leaves the time and the registers alone. -/
theorem State.setCell_time (s : State b) (m : ℕ) (w : Word b) : (s.setCell m w).time = s.time := by
  unfold State.setCell
  split_ifs <;> rfl

example : (Program.init (b := 64) ⟨Mem.zero, 3000⟩).rA = 0 := by decide
example : (Program.init (b := 100) ⟨Mem.zero, 3000⟩).pc = 3000 := by decide
example : ((Program.init (b := 64) ⟨Mem.zero, 0⟩).setCell 5 ⟨.minus, 0, 0, 0, 0, 7⟩).cell 5 = -7 := by
  decide
example : ((Program.init (b := 100) ⟨Mem.ofList 10 [⟨.plus, 0, 0, 0, 0, 7⟩], 0⟩)).cell 10 = 7 := by
  decide

end TAOCP.MIX
