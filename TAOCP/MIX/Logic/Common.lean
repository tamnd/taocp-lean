/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.MIX.Logic.Frame

/-!
# The MIX program logic: common instructions

Short forms of the result of the instructions that most programs use: the address with an index register, ENTi, INCi, DECi, LDA and CMPA on the whole word, and STJ on the field `(0:2)`, which a subroutine uses to save its return address in the address part of a JMP. Each lemma gives the state after the instruction as a record update, so that `simp` can read off the registers.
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

omit [ByteSize b] in
/-- A store into the field `(0:2)` puts the sign and the last two bytes of the source in the sign and the first two bytes of the target, and keeps bytes 3 to 5 of the target. -/
theorem Word.store_zero_two (src dst : Word b) :
    src.store (Field.of 0 2) dst = ⟨src.sign, src.b4, src.b5, dst.b3, dst.b4, dst.b5⟩ := by
  set w : Word b := ⟨src.sign, src.b4, src.b5, dst.b3, dst.b4, dst.b5⟩
  have hs : (Field.of 0 2).shift = 3 := by decide
  have hl : (Field.of 0 2).len = 2 := by decide
  have h2 : src.b4.val * b + src.b5 < b ^ 2 :=
    horner_lt (k := 1) (by simp) src.b5.isLt
  have h3 : (dst.b3.val * b + dst.b4) * b + dst.b5 < b ^ 3 :=
    horner_lt (k := 2) (horner_lt (k := 1) (by simp) dst.b4.isLt) dst.b5.isLt
  have esrc : src.mag =
      (src.b4.val * b + src.b5) + ((src.b1.val * b + src.b2) * b + src.b3) * b ^ 2 := by
    unfold Word.mag horner5
    ring
  have edst : dst.mag =
      ((dst.b3.val * b + dst.b4) * b + dst.b5) + (dst.b1.val * b + dst.b2) * b ^ 3 := by
    unfold Word.mag horner5
    ring
  have ew : w.mag =
      (src.b4.val * b + src.b5) * b ^ 3 + ((dst.b3.val * b + dst.b4) * b + dst.b5) := by
    simp only [w, Word.mag, horner5]
    ring
  have hm : dst.mag / (b ^ 3 * b ^ 2) * (b ^ 3 * b ^ 2) + src.mag % b ^ 2 * b ^ 3 + dst.mag % b ^ 3
      = w.mag := by
    have h5 : dst.mag / (b ^ 3 * b ^ 2) = 0 := by
      rw [← pow_add]
      exact Nat.div_eq_of_lt dst.mag_lt
    rw [h5, ew, esrc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2, edst,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h3]
    ring
  rw [← Word.ofMag_mag w]
  unfold Word.store
  rw [hs, hl, hm]
  rfl

omit [ByteSize b] in
/-- STJ with the field `(0:2)`: the cell `M` gets rJ in its address part, with sign plus, and keeps its bytes 3 to 5. -/
theorem State.exec_stj_addr {k : ℕ} (hc : ins.c = 32) (hf : ins.f = 2)
    (hm : s.effAddr ins = .ok k) (hk : k < memSize) :
    s.exec ins = .ok { s with mem := (s.mem.set ⟨k, hk⟩
      ⟨.plus, s.j.hi, s.j.lo, (s.mem ⟨k, hk⟩).b3, (s.mem ⟨k, hk⟩).b4, (s.mem ⟨k, hk⟩).b5⟩) } := by
  have hF : ins.field = .ok (Field.of 0 2) :=
    Instr.field_of_decode (by rw [hf]; decide)
  rw [State.exec_stj s hc hm, State.execStore_eq s _ hF (State.readCell_of_lt s hk),
    Word.store_zero_two, State.writeCell_of_lt s hk]
  rfl

end TAOCP.MIX
