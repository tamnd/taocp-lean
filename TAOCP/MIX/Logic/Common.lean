/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.MIX.Logic.Frame

/-!
# The MIX program logic: common instructions

Short forms of the result of the instructions that most programs use: the address with an index register, ENTi, INCi, DECi, LDA and CMPA on the whole word. Each lemma gives the state after the instruction as a record update, so that `simp` can read off the registers.
-/

namespace TAOCP.MIX

variable {b : ℕ} [NeZero b] [ByteSize b] (s : State b) {ins : Instr} {m : ℤ}

omit [NeZero b] in
/-- The address `M` of an instruction with the index register `rI(k+1)`, when it is a cell. -/
theorem State.effAddr_idx (k : Fin 6) (hi : ins.i = k.val + 1)
    (h0 : 0 ≤ ins.addr + (s.i k).value) (h1 : ins.addr + (s.i k).value < 4000) :
    s.effAddr ins = .ok (ins.addr + (s.i k).value) := by
  apply State.effAddr_of_cell s _ h0 h1
  have := k.isLt
  rw [hi, State.indexValue_of s (i := k.val + 1) (by omega) (by omega)]
  simp

omit [NeZero b] in
/-- The address `M` of an instruction without an index, when it is a cell. -/
theorem State.effAddr_noidx (hi : ins.i = 0) (h0 : 0 ≤ ins.addr) (h1 : ins.addr < 4000) :
    s.effAddr ins = .ok ins.addr := by
  have h := State.effAddr_of_cell s (ins := ins) (v := 0) (by rw [hi]; rfl) (by omega) (by omega)
  rw [h, add_zero]

omit [ByteSize b] in
/-- ENTi: the register `rI(k+1)` gets the address `M`. -/
theorem State.exec_ent_i (k : Fin 6) (hc : ins.c = 49 + k.val) (hf : ins.f = 2)
    (hm : s.effAddr ins = .ok m) (hb : m.natAbs < b ^ 2) :
    s.exec ins = .ok (s.setI k (Half.ofInt m ins.sign)) := by
  rw [State.exec_enter s (.i k) (by simp only [Reg.offset]; omega) hm,
    State.execEnter_ent s _ hf, State.enterReg_i s _ hb]

omit [ByteSize b] in
/-- INCi: the address `M` is added to the register `rI(k+1)`. -/
theorem State.exec_inc_i (k : Fin 6) (hc : ins.c = 49 + k.val) (hf : ins.f = 0)
    (hm : s.effAddr ins = .ok m) (hb : ((s.i k).value + m).natAbs < b ^ 2) :
    s.exec ins = .ok (s.setI k (Half.ofInt ((s.i k).value + m) (s.i k).sign)) := by
  rw [State.exec_enter s (.i k) (by simp only [Reg.offset]; omega) hm,
    State.execEnter_inc s _ hf, State.addReg_i s hb]

omit [ByteSize b] in
/-- DECi: the address `M` is subtracted from the register `rI(k+1)`. -/
theorem State.exec_dec_i (k : Fin 6) (hc : ins.c = 49 + k.val) (hf : ins.f = 1)
    (hm : s.effAddr ins = .ok m) (hb : ((s.i k).value + -m).natAbs < b ^ 2) :
    s.exec ins = .ok (s.setI k (Half.ofInt ((s.i k).value + -m) (s.i k).sign)) := by
  rw [State.exec_enter s (.i k) (by simp only [Reg.offset]; omega) hm,
    State.execEnter_dec s _ hf, State.addReg_i s hb]

/-- LDA with the field `(0:5)`: rA gets the word in the cell `M`. -/
theorem State.exec_lda {k : ℕ} (hc : ins.c = 8) (hf : ins.f = 5) (hm : s.effAddr ins = .ok k)
    (hk : k < memSize) : s.exec ins = .ok { s with a := s.mem ⟨k, hk⟩ } := by
  rw [State.exec_load s .a (by rw [hc]; rfl) hm,
    State.execLoad_eq s .a false (Instr.field_of_decode (by rw [hf]; exact Field.decode_five))
      (State.readCell_of_lt s hk)]
  simp [Word.load_whole]

/-- CMPA with the field `(0:5)`: the indicator gets the comparison of rA with the word in the cell `M`. -/
theorem State.exec_cmpa {k : ℕ} (hc : ins.c = 56) (hf : ins.f = 5) (hm : s.effAddr ins = .ok k)
    (hk : k < memSize) :
    s.exec ins = .ok { s with cmp := compare s.a.value (s.mem ⟨k, hk⟩).value } := by
  rw [State.exec_cmp s .a (by rw [hc]; rfl) hm,
    State.execCmp_eq s .a (Instr.field_of_decode (by rw [hf]; exact Field.decode_five))
      (State.readCell_of_lt s hk)]
  simp [Word.fieldValue_whole]

end TAOCP.MIX
