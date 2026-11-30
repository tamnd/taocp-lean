/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.MIX.Semantics

/-!
# Small MIX programs and instruction checks

Programs run with the byte sizes 64 and 100. The checks agree with the examples in the description of the machine in Section 1.3.1 and with its table of times.
-/

namespace TAOCP.MIX.Examples

variable {b : ℕ} [NeZero b]

/-- The word of the instruction `OP addr,i(f)` with operation code `c`. -/
def ins (addr : ℤ) (i f c : ℕ) : Word b := (Instr.mk' addr i f c).encode

/-- The word with value `v`. -/
def num (v : ℤ) : Word b := Word.ofInt v .plus

/-- Add the cells 1000 to 1002 and store the sum in the cell 1003. The code starts at 3000.

```
3000 ENTA 0
3001 ENT1 3
3002 ADD  999,1
3003 DEC1 1
3004 J1P  3002
3005 STA  1003
3006 HLT
```
-/
def sumProgram (x y z : ℤ) : Program b :=
  ⟨(Mem.zero.patch 1000 [num x, num y, num z]).patch 3000
    [ins 0 0 2 48, ins 3 0 2 49, ins 999 1 5 1, ins 1 0 1 49, ins 3002 0 2 41, ins 1003 0 5 24,
     ins 0 0 2 5], 3000⟩

/-- The sum program ends with the sum in rA and in the cell 1003, rI1 zero, and the time 17u:
two for the setup, three rounds of 4u, then 2u for STA and 1u for HLT. -/
example : let s := (sumProgram (b := 64) 5 7 (-2)).run 30
    s.rA = 10 ∧ s.rI 0 = 0 ∧ s.cell 1003 = 10 ∧ s.time = 17 ∧ s.status = .halted := by decide +kernel

example : let s := (sumProgram (b := 100) 5 7 (-2)).run 30
    s.rA = 10 ∧ s.rI 0 = 0 ∧ s.cell 1003 = 10 ∧ s.time = 17 ∧ s.status = .halted := by decide +kernel

/-- A machine that has halted stays halted and the clock stops. -/
example : let s := (sumProgram (b := 64) 5 7 (-2)).run 300
    s.time = 17 ∧ s.status = .halted := by decide +kernel

/-- The book's example `LDA 1000; INCA 1; STA 1000` takes 5u and adds one to the cell. -/
def incProgram : Program b :=
  ⟨Mem.zero.patch 1000 [num 41] |>.patch 3000 [ins 1000 0 5 8, ins 1 0 0 48, ins 1000 0 5 24], 3000⟩

example : let s := (incProgram (b := 64)).run 3
    s.time = 5 ∧ s.cell 1000 = 42 ∧ s.pc = 3003 := by decide +kernel

/-- Overflow: adding one to the largest word sets the toggle and leaves `+ 0 0 0 0 0`. -/
example : let s : State 64 := { (Program.init ⟨Mem.zero, 0⟩) with a := Word.ofMag .plus (64 ^ 5 - 1) }
    (match s.addReg .a 1 with
    | .ok s' => decide (s'.rA = 0 ∧ s'.ov = true)
    | .error _ => false) = true := by decide +kernel

/-- The undefined case of an address: `LDA 4000` stops the machine. -/
example : let p : Program 64 := ⟨Mem.zero.patch 0 [ins 4000 0 5 8], 0⟩
    (p.run 1).status = .fault .address := by decide +kernel

/-- MUL, the example `+ 1 1 1 1 1` times `+ 1 1 1 1 1`. -/
example : (Word.mul (⟨.plus, 1, 1, 1, 1, 1⟩ : Word 64) ⟨.plus, 1, 1, 1, 1, 1⟩)
    = (⟨.plus, 0, 1, 2, 3, 4⟩, ⟨.plus, 5, 4, 3, 2, 1⟩) := by decide

/-- DIV, the example `rAX = 17` divided by 3: quotient 5, remainder 2. -/
example : Word.div (Word.zero : Word 64) ⟨.plus, 0, 0, 0, 0, 17⟩ ⟨.plus, 0, 0, 0, 0, 3⟩
    = some (⟨.plus, 0, 0, 0, 0, 5⟩, ⟨.plus, 0, 0, 0, 0, 2⟩) := by decide

/-- DIV overflow: a zero divisor gives `none`. -/
example : Word.div (Word.zero : Word 64) Word.zero Word.zero = none := by decide

/-- The shift examples of the book, from `+ 1 2 3 4 5` and `- 6 7 8 9 10`. -/
def shiftA : Word 64 := ⟨.plus, 1, 2, 3, 4, 5⟩

/-- Register X of the shift examples. -/
def shiftX : Word 64 := ⟨.minus, 6, 7, 8, 9, 10⟩

example : Word.shiftRightAX shiftA shiftX 1
    = (⟨.plus, 0, 1, 2, 3, 4⟩, ⟨.minus, 5, 6, 7, 8, 9⟩) := by decide

example : Word.shiftLeftAX shiftA shiftX 1
    = (⟨.plus, 2, 3, 4, 5, 6⟩, ⟨.minus, 7, 8, 9, 10, 0⟩) := by decide

example : Word.rotateRightAX shiftA shiftX 4
    = (⟨.plus, 7, 8, 9, 10, 1⟩, ⟨.minus, 2, 3, 4, 5, 6⟩) := by decide

example : Word.rotateLeftAX shiftA shiftX 1
    = (⟨.plus, 2, 3, 4, 5, 6⟩, ⟨.minus, 7, 8, 9, 10, 1⟩) := by decide

/-- NUM and CHAR, the example of the book. -/
example : (Word.num (⟨.minus, 0, 0, 31, 32, 39⟩ : Word 64) ⟨.plus, 37, 57, 47, 30, 30⟩).1.value
    = -12977700 := by decide

example : Word.char (⟨.minus, 0, 0, 0, 0, 0⟩ : Word 64) ⟨.plus, 0, 0, 0, 0, 0⟩ |>.1.sign = .minus := by
  decide

example : Word.char (Word.ofInt (-12977699) .plus : Word 64) ⟨.plus, 37, 57, 47, 30, 30⟩
    = (⟨.minus, 30, 30, 31, 32, 39⟩, ⟨.plus, 37, 37, 36, 39, 39⟩) := by decide

end TAOCP.MIX.Examples
