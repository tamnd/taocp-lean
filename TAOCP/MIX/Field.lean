/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.MIX.Word

/-!
# Fields of MIX words (Section 1.3.1)

A field specification `(L:R)` names the adjacent positions `L` to `R` of a word. Position 0 is the sign and positions 1 to 5 are the bytes. The machine keeps the pair as the number `F = 8 * L + R`.

Loading a field gives a word. The sign is the sign of the source when `L = 0`, and plus otherwise. The bytes of the field are moved to the right end. Storing a field is the opposite move: the right bytes of the source go into the field of the target, and the other bytes stay. The sign of the target changes only when `L = 0`.

Both moves are written with the magnitude of the word. A field that ends at position `R` and has `len` bytes is the number `(mag / b ^ (5 - R)) % b ^ len`.
-/

namespace TAOCP.MIX

variable {b : ℕ}

/-- A field specification `(L:R)` with `L ≤ R ≤ 5`. -/
structure Field where
  /-- The left end. Position 0 is the sign. -/
  L : ℕ
  /-- The right end. -/
  R : ℕ
  /-- The left end is not right of the right end. -/
  le : L ≤ R
  /-- The right end is at most position 5. -/
  le5 : R ≤ 5
  deriving DecidableEq, Repr

/-- The field `(L:R)`. The proof of `L ≤ R ∧ R ≤ 5` is found by `decide`. -/
def Field.of (L R : ℕ) (h : L ≤ R ∧ R ≤ 5 := by decide) : Field := ⟨L, R, h.1, h.2⟩

/-- The field `(0:5)`, the whole word. -/
def Field.whole : Field := Field.of 0 5

/-- The number `F = 8 * L + R` that stands for the field inside an instruction. -/
def Field.code (f : Field) : ℕ := 8 * f.L + f.R

/-- The field of a number `F`, if `F = 8 * L + R` with `L ≤ R ≤ 5`. -/
def Field.decode (c : ℕ) : Option Field :=
  if h : c / 8 ≤ c % 8 ∧ c % 8 ≤ 5 then some ⟨c / 8, c % 8, h.1, h.2⟩ else none

/-- Decoding the code of a field gives the field back. -/
theorem Field.decode_code (f : Field) : Field.decode f.code = some f := by
  have h1 := f.le
  have h2 := f.le5
  have e1 : (8 * f.L + f.R) / 8 = f.L := by omega
  have e2 : (8 * f.L + f.R) % 8 = f.R := by omega
  unfold Field.decode Field.code
  have hc : (8 * f.L + f.R) / 8 ≤ (8 * f.L + f.R) % 8 ∧ (8 * f.L + f.R) % 8 ≤ 5 := by omega
  simp only [hc, and_self, dite_true]
  congr 1
  cases f
  simp only [e1, e2]

/-- The code of a field is less than 64, so it fits in a byte. -/
theorem Field.code_lt (f : Field) : f.code < 64 := by
  have := f.le
  have := f.le5
  unfold Field.code
  omega

/-- The first byte position of the field. The sign, position 0, is not a byte. -/
def Field.first (f : Field) : ℕ := max f.L 1

/-- The number of bytes in the field. Truncation cannot occur, because `first ≤ R + 1`. -/
def Field.len (f : Field) : ℕ := f.R + 1 - f.first

/-- The number of byte places to the right of the field. Truncation cannot occur, because `R ≤ 5`. -/
def Field.shift (f : Field) : ℕ := 5 - f.R

theorem Field.len_add_shift_le (f : Field) : f.shift + f.len ≤ 5 := by
  have := f.le
  have := f.le5
  unfold Field.shift Field.len Field.first
  omega

/-- The magnitude of the bytes of the field `f` of the word `w`, moved to the right end. -/
def Word.fieldMag (f : Field) (w : Word b) : ℕ := w.mag / b ^ f.shift % b ^ f.len

/-- The sign that a load of the field `f` takes from `w`. It is the sign of `w` when the field
contains position 0, and plus otherwise. -/
def Word.fieldSign (f : Field) (w : Word b) : Sign := if f.L = 0 then w.sign else .plus

/-- The value of the field `f` of the word `w`: the number `V` of the book. -/
def Word.fieldValue (f : Field) (w : Word b) : ℤ := (w.fieldSign f).toInt * w.fieldMag f

/-- The word that a load of the field `f` of `w` makes, as in LDA. -/
def Word.load [NeZero b] (f : Field) (w : Word b) : Word b :=
  Word.ofMag (w.fieldSign f) (w.fieldMag f)

/-- The target `dst` after a store of the right end of `src` into its field `f`, as in STA. -/
def Word.store [NeZero b] (f : Field) (src dst : Word b) : Word b :=
  Word.ofMag (if f.L = 0 then src.sign else dst.sign)
    (dst.mag / (b ^ f.shift * b ^ f.len) * (b ^ f.shift * b ^ f.len)
      + src.mag % b ^ f.len * b ^ f.shift + dst.mag % b ^ f.shift)

theorem Field.whole_shift : Field.whole.shift = 0 := by decide

theorem Field.whole_len : Field.whole.len = 5 := by decide

theorem Field.whole_L : Field.whole.L = 0 := rfl

theorem Field.oneFive_L : (Field.of 1 5).L = 1 := rfl

theorem Field.oneFive_shift : (Field.of 1 5).shift = 0 := by decide

theorem Field.oneFive_len : (Field.of 1 5).len = 5 := by decide

section lemmas

variable [ByteSize b]

theorem Word.fieldMag_lt (f : Field) (w : Word b) : w.fieldMag f < b ^ f.len :=
  Nat.mod_lt _ (pow_pos ByteSize.pos _)

/-- The magnitude of a field is less than `b ^ 5`. -/
theorem Word.fieldMag_lt_pow (f : Field) (w : Word b) : w.fieldMag f < b ^ 5 := by
  refine lt_of_lt_of_le (w.fieldMag_lt f) (Nat.pow_le_pow_right ByteSize.pos ?_)
  have := f.len_add_shift_le
  omega

/-- The magnitude of a loaded field is the magnitude of the field. -/
theorem Word.mag_load (f : Field) (w : Word b) : (w.load f).mag = w.fieldMag f :=
  Word.mag_ofMag_of_lt _ (w.fieldMag_lt_pow f)

/-- The sign of a loaded field. -/
theorem Word.sign_load (f : Field) (w : Word b) : (w.load f).sign = w.fieldSign f := rfl

/-- The value of a loaded field is the value of the field. -/
theorem Word.value_load (f : Field) (w : Word b) : (w.load f).value = w.fieldValue f := by
  rw [Word.value, Word.fieldValue, Word.mag_load, Word.sign_load]

/-- The value of a field has absolute value less than `b ^ 5`. -/
theorem Word.abs_fieldValue_lt (f : Field) (w : Word b) : |w.fieldValue f| < (b : ℤ) ^ 5 := by
  rw [← Word.value_load]
  exact Word.abs_value_lt _

/-- The field `(0:5)` is the whole word, so a load of it is a copy. -/
theorem Word.load_whole (w : Word b) : w.load Field.whole = w := by
  have h : w.fieldMag Field.whole = w.mag := by
    simp [Word.fieldMag, Field.whole_shift, Field.whole_len, Nat.mod_eq_of_lt w.mag_lt]
  have hs : w.fieldSign Field.whole = w.sign := by simp [Word.fieldSign, Field.whole_L]
  rw [Word.load, h, hs, Word.ofMag_mag]

/-- The value of the field `(0:5)` is the value of the word. -/
theorem Word.fieldValue_whole (w : Word b) : w.fieldValue Field.whole = w.value := by
  rw [← Word.value_load, Word.load_whole]

omit [ByteSize b] in
/-- The field `(1:5)` has the magnitude of the word and the sign plus. -/
theorem Word.fieldValue_one_five (w : Word b) : w.fieldValue (Field.of 1 5) = w.mag := by
  have h : w.fieldMag (Field.of 1 5) = w.mag := by
    simp [Word.fieldMag, Field.oneFive_shift, Field.oneFive_len, Nat.mod_eq_of_lt w.mag_lt]
  have hs : w.fieldSign (Field.of 1 5) = .plus := by simp [Word.fieldSign, Field.oneFive_L]
  rw [Word.fieldValue, h, hs]
  simp [Sign.toInt]

theorem aux_lt {x g lo B c K : ℕ} (hg : g < c) (hlo : lo < B) (hx : x < K) :
    x * (B * c) + g * B + lo < B * c * K := by
  have h1 : g * B + lo < B * c := by
    calc g * B + lo < g * B + B := by omega
      _ = (g + 1) * B := by ring
      _ ≤ c * B := Nat.mul_le_mul_right _ hg
      _ = B * c := by ring
  have h2 : (x + 1) * (B * c) ≤ K * (B * c) := Nat.mul_le_mul_right _ hx
  have h3 : (x + 1) * (B * c) = x * (B * c) + B * c := by ring
  have h4 : K * (B * c) = B * c * K := by ring
  omega

theorem Word.store_mag_lt (f : Field) (src dst : Word b) :
    dst.mag / (b ^ f.shift * b ^ f.len) * (b ^ f.shift * b ^ f.len)
      + src.mag % b ^ f.len * b ^ f.shift + dst.mag % b ^ f.shift < b ^ 5 := by
  have hs := f.len_add_shift_le
  have hK : b ^ 5 = b ^ f.shift * b ^ f.len * b ^ (5 - (f.shift + f.len)) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hpos : 0 < b := ByteSize.pos
  rw [hK]
  apply aux_lt (Nat.mod_lt _ (pow_pos hpos _)) (Nat.mod_lt _ (pow_pos hpos _))
  apply Nat.div_lt_of_lt_mul
  have := dst.mag_lt
  rw [hK] at this
  linarith

/-- The magnitude of a stored field: the old high part, the new field, and the old low part. -/
theorem Word.mag_store (f : Field) (src dst : Word b) :
    (src.store f dst).mag = dst.mag / (b ^ f.shift * b ^ f.len) * (b ^ f.shift * b ^ f.len)
      + src.mag % b ^ f.len * b ^ f.shift + dst.mag % b ^ f.shift :=
  Word.mag_ofMag_of_lt _ (Word.store_mag_lt f src dst)

/-- The sign after a store. It changes only when the field contains position 0. -/
theorem Word.sign_store (f : Field) (src dst : Word b) :
    (src.store f dst).sign = if f.L = 0 then src.sign else dst.sign := rfl

/-- Store then load of the same field: the field of the result is the right end of the source,
cut to the length of the field. This is the round trip of STA and LDA. -/
theorem Word.fieldMag_store (f : Field) (src dst : Word b) :
    (src.store f dst).fieldMag f = src.mag % b ^ f.len := by
  have hpos : 0 < b := ByteSize.pos
  have hB : 0 < b ^ f.shift := pow_pos hpos _
  have hg : src.mag % b ^ f.len < b ^ f.len := Nat.mod_lt _ (pow_pos hpos _)
  have hlo : dst.mag % b ^ f.shift < b ^ f.shift := Nat.mod_lt _ hB
  have e : dst.mag / (b ^ f.shift * b ^ f.len) * (b ^ f.shift * b ^ f.len)
      + src.mag % b ^ f.len * b ^ f.shift + dst.mag % b ^ f.shift
      = (dst.mag / (b ^ f.shift * b ^ f.len) * b ^ f.len + src.mag % b ^ f.len) * b ^ f.shift
        + dst.mag % b ^ f.shift := by ring
  unfold Word.fieldMag
  rw [Word.mag_store, e, div_horner hlo, mod_horner hg]

/-- Store keeps the part of the target to the left of the field. -/
theorem Word.store_high (f : Field) (src dst : Word b) :
    (src.store f dst).mag / (b ^ f.shift * b ^ f.len) = dst.mag / (b ^ f.shift * b ^ f.len) := by
  have hpos : 0 < b := ByteSize.pos
  have hB : 0 < b ^ f.shift := pow_pos hpos _
  have hg : src.mag % b ^ f.len < b ^ f.len := Nat.mod_lt _ (pow_pos hpos _)
  have hlo : dst.mag % b ^ f.shift < b ^ f.shift := Nat.mod_lt _ hB
  have h1 : src.mag % b ^ f.len * b ^ f.shift + dst.mag % b ^ f.shift
      < b ^ f.shift * b ^ f.len := by
    calc _ < src.mag % b ^ f.len * b ^ f.shift + b ^ f.shift := by omega
      _ = (src.mag % b ^ f.len + 1) * b ^ f.shift := by ring
      _ ≤ b ^ f.len * b ^ f.shift := Nat.mul_le_mul_right _ hg
      _ = _ := by ring
  rw [Word.mag_store, add_assoc]
  exact div_horner h1

/-- Store keeps the part of the target to the right of the field. -/
theorem Word.store_low (f : Field) (src dst : Word b) :
    (src.store f dst).mag % b ^ f.shift = dst.mag % b ^ f.shift := by
  have hpos : 0 < b := ByteSize.pos
  have hlo : dst.mag % b ^ f.shift < b ^ f.shift := Nat.mod_lt _ (pow_pos hpos _)
  have e : dst.mag / (b ^ f.shift * b ^ f.len) * (b ^ f.shift * b ^ f.len)
      + src.mag % b ^ f.len * b ^ f.shift + dst.mag % b ^ f.shift
      = (dst.mag / (b ^ f.shift * b ^ f.len) * b ^ f.len + src.mag % b ^ f.len) * b ^ f.shift
        + dst.mag % b ^ f.shift := by ring
  rw [Word.mag_store, e]
  exact mod_horner hlo

/-- The sign of the field after a store and a load. -/
theorem Word.fieldSign_store (f : Field) (src dst : Word b) :
    (src.store f dst).fieldSign f = if f.L = 0 then src.sign else .plus := by
  unfold Word.fieldSign
  rw [Word.sign_store]
  split_ifs <;> rfl

/-- Store then load of one field gives the right end of the source in a word with the right sign. -/
theorem Word.load_store (f : Field) (src dst : Word b) :
    (src.store f dst).load f
      = Word.ofMag (if f.L = 0 then src.sign else .plus) (src.mag % b ^ f.len) := by
  rw [Word.load, Word.fieldMag_store, Word.fieldSign_store]

/-- A store into the field `(0:5)` replaces the whole word. -/
theorem Word.store_whole (src dst : Word b) : src.store Field.whole dst = src := by
  have hm : dst.mag / (b ^ Field.whole.shift * b ^ Field.whole.len)
      * (b ^ Field.whole.shift * b ^ Field.whole.len)
      + src.mag % b ^ Field.whole.len * b ^ Field.whole.shift + dst.mag % b ^ Field.whole.shift
      = src.mag := by
    simp [Field.whole_shift, Field.whole_len, Nat.mod_eq_of_lt src.mag_lt,
      Nat.div_eq_of_lt dst.mag_lt, Nat.mod_one]
  unfold Word.store
  rw [hm]
  have : (if Field.whole.L = 0 then src.sign else dst.sign) = src.sign := by
    simp [Field.whole_L]
  rw [this]
  exact Word.ofMag_mag src

end lemmas

/-! ### Small checks for byte sizes 64 and 100 -/

/-- The word `- 80 3 5 4`, where 80 fills bytes 1 and 2. -/
def exWord (b : ℕ) [NeZero b] : Word b := Word.ofMag .minus (80 * b ^ 3 + 3 * b ^ 2 + 5 * b + 4)

example : (exWord 64).load Field.whole = exWord 64 := by decide
example : (exWord 100).load Field.whole = exWord 100 := by decide
example : ((exWord 64).load (Field.of 3 5)).value = 3 * 64 ^ 2 + 5 * 64 + 4 := by decide
example : ((exWord 100).load (Field.of 3 5)).value = 3 * 100 ^ 2 + 5 * 100 + 4 := by decide
example : ((exWord 64).load (Field.of 0 3)).value = -(80 * 64 + 3) := by decide
example : ((exWord 100).load (Field.of 0 3)).value = -(80 * 100 + 3) := by decide
example : ((exWord 64).load (Field.of 4 4)).value = 5 := by decide
example : ((exWord 100).load (Field.of 4 4)).value = 5 := by decide
example : (exWord 64).load (Field.of 0 0) = ⟨.minus, 0, 0, 0, 0, 0⟩ := by decide
example : (exWord 100).load (Field.of 0 0) = ⟨.minus, 0, 0, 0, 0, 0⟩ := by decide
example : ((exWord 64).load (Field.of 1 5)).sign = .plus := by decide

/-- A store example: location `- 1 2 3 4 5`, register `+ 6 7 8 9 0`. -/
def exCell (b : ℕ) [NeZero b] : Word b := ⟨.minus, 1, 2, 3, 4, 5⟩

/-- The register of the store example. -/
def exReg (b : ℕ) [NeZero b] : Word b := ⟨.plus, 6, 7, 8, 9, 0⟩

example : (exReg 64).store (Field.of 5 5) (exCell 64) = ⟨.minus, 1, 2, 3, 4, 0⟩ := by decide
example : (exReg 100).store (Field.of 5 5) (exCell 100) = ⟨.minus, 1, 2, 3, 4, 0⟩ := by decide
example : (exReg 64).store (Field.of 2 3) (exCell 64) = ⟨.minus, 1, 9, 0, 4, 5⟩ := by decide
example : (exReg 100).store (Field.of 2 3) (exCell 100) = ⟨.minus, 1, 9, 0, 4, 5⟩ := by decide
example : (exReg 64).store (Field.of 0 1) (exCell 64) = ⟨.plus, 0, 2, 3, 4, 5⟩ := by decide
example : (exReg 100).store (Field.of 0 1) (exCell 100) = ⟨.plus, 0, 2, 3, 4, 5⟩ := by decide
example : (exReg 64).store (Field.of 1 5) (exCell 64) = ⟨.minus, 6, 7, 8, 9, 0⟩ := by decide
example : (exReg 100).store Field.whole (exCell 100) = exReg 100 := by decide

end TAOCP.MIX
