-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SbpfZkExec.Rel

/-!
# The word machine's decoder is trjitt's

* `read_fields`: the fields of a slot word are those of the reference machine's raw word.
* `decode_cases`: on a slot of the text the two decoders return corresponding instructions, or the
  word decoder returns nothing and the reference decoder refuses the slot or returns one of the two
  forms on which the reference machine halts (`callImm` past the last slot, `callReg 0xFF`).
  `decode_refines` and `decode_complete` are its two directions.
* `verifyDecodeLoop_spec`: what the verifier's decoding pass leaves in each slot.
* `progOk_of_verify`: a program the verifier accepts is `ProgOk`.
-/

namespace SolanaLift.SbpfZkExec

open PanZk.Zkvm
open Trjitt

set_option autoImplicit false

/-! ## Fields -/

theorem opc_bits (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (((b0.setWidth 32 ||| b1.setWidth 32 <<< 8 ||| b2.setWidth 32 <<< 16 |||
        b3.setWidth 32 <<< 24).setWidth 64 |||
      (b4.setWidth 32 ||| b5.setWidth 32 <<< 8 ||| b6.setWidth 32 <<< 16 |||
        b7.setWidth 32 <<< 24).setWidth 64 <<< 32 : BitVec 64).extractLsb' 0 8) = b0 := by
  ext j hj
  simp
  grind

theorem dst_bits (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (((b0.setWidth 32 ||| b1.setWidth 32 <<< 8 ||| b2.setWidth 32 <<< 16 |||
        b3.setWidth 32 <<< 24).setWidth 64 |||
      (b4.setWidth 32 ||| b5.setWidth 32 <<< 8 ||| b6.setWidth 32 <<< 16 |||
        b7.setWidth 32 <<< 24).setWidth 64 <<< 32 : BitVec 64).extractLsb' 8 4) =
      b1.extractLsb' 0 4 := by
  ext j hj
  simp
  grind

theorem src_bits (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (((b0.setWidth 32 ||| b1.setWidth 32 <<< 8 ||| b2.setWidth 32 <<< 16 |||
        b3.setWidth 32 <<< 24).setWidth 64 |||
      (b4.setWidth 32 ||| b5.setWidth 32 <<< 8 ||| b6.setWidth 32 <<< 16 |||
        b7.setWidth 32 <<< 24).setWidth 64 <<< 32 : BitVec 64).extractLsb' 12 4) =
      b1.extractLsb' 4 4 := by
  ext j hj
  simp
  grind

theorem off_bits (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (((b0.setWidth 32 ||| b1.setWidth 32 <<< 8 ||| b2.setWidth 32 <<< 16 |||
        b3.setWidth 32 <<< 24).setWidth 64 |||
      (b4.setWidth 32 ||| b5.setWidth 32 <<< 8 ||| b6.setWidth 32 <<< 16 |||
        b7.setWidth 32 <<< 24).setWidth 64 <<< 32 : BitVec 64).extractLsb' 16 16) =
      (b2.setWidth 16 ||| b3.setWidth 16 <<< 8) := by
  ext j hj
  simp
  grind

theorem imm_bits (x y : BitVec 32) :
    ((x.setWidth 64 ||| y.setWidth 64 <<< 32 : BitVec 64).extractLsb' 32 32) = y := by
  ext j hj
  simp
  grind

theorem nibble_lo (b : BitVec 8) : UInt8.ofBitVec b &&& 0x0F = reg (b.extractLsb' 0 4).toNat := by
  revert b; decide +kernel

theorem nibble_hi (b : BitVec 8) :
    (UInt8.ofBitVec b >>> 4) &&& 0x0F = reg (b.extractLsb' 4 4).toNat := by
  revert b; decide +kernel

/-- The fields of slot `pc`, as each decoder reads them. -/
theorem read_fields (text : ByteArray) (pc : Word) (h : pc.toNat * 8 + 8 ≤ text.size) :
    ∃ (opc : UInt8) (d s : Nat) (o : BitVec 16) (i : BitVec 32), d < 16 ∧ s < 16 ∧
      SbpfWordSem.fields (slotWord text pc) = ⟨opc.toNat, d, s, o, i⟩ ∧
      Sbpf.readRawWord text pc.toNat =
        some ⟨opc, reg d, reg s, Int16.ofBitVec o, UInt32.ofBitVec i⟩ := by
  let b (k : Nat) : BitVec 8 := (text.get! (pc.toNat * 8 + k)).toBitVec
  have hw : slotWord text pc =
      (((b 0).setWidth 32 ||| (b 1).setWidth 32 <<< 8 ||| (b 2).setWidth 32 <<< 16 |||
        (b 3).setWidth 32 <<< 24).setWidth 64 |||
      ((b 4).setWidth 32 ||| (b 5).setWidth 32 <<< 8 ||| (b 6).setWidth 32 <<< 16 |||
        (b 7).setWidth 32 <<< 24).setWidth 64 <<< 32 : BitVec 64) := rfl
  refine ⟨text.get! (pc.toNat * 8), ((b 1).extractLsb' 0 4).toNat, ((b 1).extractLsb' 4 4).toNat,
    (Sbpf.readU16LE text (pc.toNat * 8 + 2)).toBitVec,
    (Sbpf.readU32LE text (pc.toNat * 8 + 4)).toBitVec, BitVec.isLt _, BitVec.isLt _, ?_, ?_⟩
  · rw [SbpfWordSem.fields, hw, opc_bits, dst_bits, src_bits, off_bits, imm_bits]
    rfl
  · simp only [Sbpf.readRawWord, h, ↓reduceIte]
    rw [← nibble_lo, ← nibble_hi]
    rfl

/-! ## Opcode by opcode -/

/-- `P` holds of every byte below `n`. -/
def BytesBelow (P : UInt8 → Prop) : Nat → Prop
  | 0 => True
  | n + 1 => BytesBelow P n ∧ P (UInt8.ofNat n)

theorem BytesBelow.get {P : UInt8 → Prop} {n : Nat} (h : BytesBelow P n) :
    ∀ k, k < n → P (UInt8.ofNat k) := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | rfl
    · exact ih h.1 k h'
    · exact h.2

/-- The reference decoder's result where the word decoder's is the argument. -/
def liftDecode (pc : Nat) (opc : UInt8) :
    Option SbpfWordSem.Insn → Except Sbpf.VerifyError Sbpf.Insn
  | some i => .ok (insn i)
  | none => .error (.invalidOpcode pc opc)

/-- A one-slot instruction whose registers are among the slot's register fields. -/
def Plain (d s : Nat) : Option SbpfWordSem.Insn → Prop
  | none => True
  | some i => (insnRegs i = [d] ∨ insnRegs i = [d, s] ∨ insnRegs i = []) ∧ (insn i).slots = 1

theorem Plain.one {d s : Nat} {i : SbpfWordSem.Insn} (h : insnRegs i = [d])
    (h' : (insn i).slots = 1) : Plain d s (some i) := ⟨.inl h, h'⟩
theorem Plain.two {d s : Nat} {i : SbpfWordSem.Insn} (h : insnRegs i = [d, s])
    (h' : (insn i).slots = 1) : Plain d s (some i) := ⟨.inr (.inl h), h'⟩
theorem Plain.zero {d s : Nat} {i : SbpfWordSem.Insn} (h : insnRegs i = [])
    (h' : (insn i).slots = 1) : Plain d s (some i) := ⟨.inr (.inr h), h'⟩

/-- The opcodes whose decoding looks past the opcode byte and the version. -/
def special (opc : UInt8) : Bool :=
  opc == 0x18 || opc == 0x85 || opc == 0x8d || opc == 0xd4 || opc == 0xdc

/-- The two decoders agree on every slot with opcode byte `opc`. -/
def AgreeAt (opc : UInt8) : Prop :=
  ∀ (v : SbpfWordSem.Version) (numSlots pc raw raw2 : Word) (text : ByteArray) (d s : Nat)
    (o : BitVec 16) (i : BitVec 32) (p : Bool),
    SbpfWordSem.fields raw = ⟨opc.toNat, d, s, o, i⟩ →
    Sbpf.readRawWord text pc.toNat =
      some ⟨opc, reg d, reg s, Int16.ofBitVec o, UInt32.ofBitVec i⟩ →
    Sbpf.decodeAtWithMode (ver v) text pc.toNat p =
      liftDecode pc.toNat opc (SbpfWordSem.decode v numSlots pc raw raw2) ∧
    Plain d s (SbpfWordSem.decode v numSlots pc raw raw2)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem agree_bytes : BytesBelow (fun opc => special opc = true ∨ AgreeAt opc) 256 := by
  -- Rewrite the field reads once in the predicate shared by all 256 opcodes.
  conv =>
    enter [1, opc, 2]
    unfold AgreeAt
    ext v numSlots pc raw raw2 text d s o i p hf hr
    rw [Sbpf.decodeAtWithMode, SbpfWordSem.decode, hf, hr]
  repeat' apply And.intro
  all_goals first
    | exact trivial
    | exact Or.inl rfl
    | (refine Or.inr ?_
       intro v numSlots pc raw raw2 text d s o i p hf hr
       -- Invalid and unconditional opcodes agree for arbitrary versions.
       (first | refine ⟨rfl, ?_⟩ | cases v <;> refine ⟨rfl, ?_⟩) <;> first
         | exact trivial
         | exact Plain.one rfl rfl
         | exact Plain.two rfl rfl
         | exact Plain.zero rfl rfl)

theorem agree_of_not_special (opc : UInt8) (h : special opc = false) : AgreeAt opc := by
  have := agree_bytes.get opc.toNat opc.toNat_lt
  rw [UInt8.ofNat_toNat, h] at this
  exact this.resolve_left (by simp)

/-! ## The five opcodes that look further -/

theorem reg_field_toNat {s : Nat} (hs : s < 256) : (reg s).toNat = s := by
  simp only [reg, UInt8.toNat_ofNat']
  omega

theorem reg_beq {s : Nat} (hs : s < 256) (k : UInt8) : (reg s == k) = decide (s = k.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt8.toNat_inj, reg_field_toNat hs]

theorem lddw_bits (raw raw2 : Word) :
    (raw >>> 32) ||| (raw2 &&& 0xFFFFFFFF00000000#64) =
      (raw.extractLsb' 32 32).setWidth 64 ||| (raw2.extractLsb' 32 32).setWidth 64 <<< 32 := by
  have hm : ∀ j < 64, (0xFFFFFFFF00000000#64).getLsbD j = decide (32 ≤ j) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, hm j hj]
  simp
  grind

theorem lddwImm_eq (raw raw2 : Word) (i i2 : BitVec 32) (hi : (SbpfWordSem.fields raw).imm = i)
    (hi2 : (SbpfWordSem.fields raw2).imm = i2) :
    UInt64.ofBitVec (SbpfWordSem.lddwImm raw raw2) =
      (UInt32.ofBitVec i).toUInt64 ||| ((UInt32.ofBitVec i2).toUInt64 <<< 32) := by
  subst hi hi2
  rw [SbpfWordSem.lddwImm, lddw_bits]
  rfl

/-- The slot a call names, as a word and as an integer. -/
theorem call_target (pc n : Word) (i : BitVec 32) (hn : n.toNat < 2 ^ 32) (hpc : pc.toNat < n.toNat) :
    (pc + 1#64 + SbpfWordSem.sext32 i < n ↔
      0 ≤ (pc.toNat : Int) + 1 + i.toInt ∧ (pc.toNat : Int) + 1 + i.toInt < n.toNat) ∧
    (0 ≤ (pc.toNat : Int) + 1 + i.toInt →
      (pc + 1#64 + SbpfWordSem.sext32 i).toNat = ((pc.toNat : Int) + 1 + i.toInt).toNat) := by
  have h1 : (SbpfWordSem.sext32 i).toInt = i.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have h2 := BitVec.toInt_eq_toNat_cond (SbpfWordSem.sext32 i)
  have h3 := BitVec.le_toInt i
  have h4 := BitVec.toInt_lt (x := i)
  have h5 := (SbpfWordSem.sext32 i).isLt
  rw [h1] at h2
  rw [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  split at h2 <;> omega

/-- What `decode_cases` says of an instruction the word decoder returns. -/
structure Good (raw2 : Word) (i : SbpfWordSem.Insn) : Prop where
  regs : ∀ r ∈ insnRegs i, r < 16
  next : (insn i).slots ≠ 1 → (insn i).slots = 2 ∧ (SbpfWordSem.fields raw2).opc = 0

/-- The two decoders' results on one slot, in a text of `n` slots. -/
def Agree (n : Nat) (raw2 : Word) (w : Option SbpfWordSem.Insn)
    (t : Except Sbpf.VerifyError Sbpf.Insn) : Prop :=
  (∃ i, w = some i ∧ t = .ok (insn i) ∧ Good raw2 i) ∨
  (w = none ∧ ((∃ e, t = .error e) ∨ t = .ok (.callImm n) ∨ t = .ok (.callReg 0xFF)))

theorem Agree.some {n : Nat} {raw2 : Word} {i : SbpfWordSem.Insn} {j : Sbpf.Insn}
    (hj : j = insn i) (hr : ∀ r ∈ insnRegs i, r < 16) (hs : (insn i).slots = 1) :
    Agree n raw2 (some i) (.ok j) :=
  .inl ⟨i, rfl, by rw [hj], hr, fun h => absurd hs h⟩

theorem Agree.error {n : Nat} {raw2 : Word} {e : Sbpf.VerifyError} :
    Agree n raw2 none (.error e) := .inr ⟨rfl, .inl ⟨e, rfl⟩⟩

section Special

variable (v : SbpfWordSem.Version) (numSlots pc raw raw2 : Word) (text : ByteArray) (d s : Nat)
  (o : BitVec 16) (i : BitVec 32)

theorem agree_lddw (hd : d < 16) (hn : numSlots.toNat = text.size / 8)
    (hsmall : numSlots.toNat < 2 ^ 32) (hpc : pc.toNat < numSlots.toNat)
    (hraw2 : raw2 = slotWord text (pc + 1#64))
    (hf : SbpfWordSem.fields raw = ⟨(0x18 : UInt8).toNat, d, s, o, i⟩)
    (hr : Sbpf.readRawWord text pc.toNat =
      some ⟨0x18, reg d, reg s, Int16.ofBitVec o, UInt32.ofBitVec i⟩) :
    Agree (text.size / 8) raw2 (SbpfWordSem.decode v numSlots pc raw raw2)
      (Sbpf.decodeAtWithMode (ver v) text pc.toNat (ver v).staticSyscalls) := by
  have hp1 : (pc + 1#64).toNat = pc.toNat + 1 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hw : SbpfWordSem.decode v numSlots pc raw raw2 =
      if v.disableLddw then none
      else if pc + 1#64 < numSlots ∧ (SbpfWordSem.fields raw2).opc = 0 then
        some (.lddw d (SbpfWordSem.lddwImm raw raw2)) else none := by
    rw [SbpfWordSem.decode, hf]; rfl
  have ht : Sbpf.decodeAtWithMode (ver v) text pc.toNat (ver v).staticSyscalls =
      if v.disableLddw then .error (.invalidOpcode pc.toNat 0x18)
      else match Sbpf.readRawWord text (pc.toNat + 1) with
        | none => .error (.truncatedLddw pc.toNat)
        | some w2 => if w2.opc != 0 then .error (.invalidLddwSecondSlot pc.toNat)
          else .ok (.lddw (reg d) ((UInt32.ofBitVec i).toUInt64 ||| (w2.imm.toUInt64 <<< 32))) := by
    rw [Sbpf.decodeAtWithMode, hr]
    cases v <;> first
      | rfl
      | (cases Sbpf.readRawWord text (pc.toNat + 1) with
         | none => rfl
         | some w2 =>
           show _ = if (w2.opc != 0) = true then _ else _
           cases h : (w2.opc != 0) <;> simp [h, ver, Sbpf.Version.disableLddw] <;> rfl)
  rw [hw, ht]
  cases hv : v.disableLddw
  case true => exact Agree.error
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.lt_def, hp1]
  by_cases hlt : pc.toNat + 1 < numSlots.toNat
  · obtain ⟨opc2, d2, s2, o2, i2, -, -, hf2, hr2⟩ :=
      read_fields text (pc + 1#64) (by rw [hp1]; omega)
    rw [hp1] at hr2
    rw [hr2, hraw2, hf2]
    by_cases h0 : opc2 = 0
    · subst h0
      refine .inl ⟨.lddw d (SbpfWordSem.lddwImm raw (slotWord text (pc + 1#64))), ?_, ?_, ?_, ?_⟩
      · simp [hlt]
      · simp only [insn, lddwImm_eq raw _ i i2 (by rw [hf]) (by rw [hf2])]
        rfl
      · simpa [insnRegs] using hd
      · intro _; exact ⟨rfl, by rw [hf2]; rfl⟩
    · have h0' : opc2.toNat ≠ 0 := fun h => h0 (UInt8.toNat_inj.mp h)
      simp only [h0', and_false, ↓reduceIte, bne_iff_ne, ne_eq, h0, not_false_eq_true]
      exact Agree.error
  · have hnone : Sbpf.readRawWord text (pc.toNat + 1) = none := by
      simp only [Sbpf.readRawWord]
      rw [ite_eq_right (by omega)]
    simp only [hlt, false_and, ↓reduceIte, hnone]
    exact Agree.error

theorem agree_callx (hd : d < 16) (hs : s < 16)
    (hf : SbpfWordSem.fields raw = ⟨(0x8d : UInt8).toNat, d, s, o, i⟩)
    (hr : Sbpf.readRawWord text pc.toNat =
      some ⟨0x8d, reg d, reg s, Int16.ofBitVec o, UInt32.ofBitVec i⟩) :
    Agree (text.size / 8) raw2 (SbpfWordSem.decode v numSlots pc raw raw2)
      (Sbpf.decodeAtWithMode (ver v) text pc.toNat (ver v).staticSyscalls) := by
  have hw : SbpfWordSem.decode v numSlots pc raw raw2 =
      if v.callxUsesDst then some (.callReg d)
      else if v.callxUsesSrc then some (.callReg s)
      else if i < 16#32 then some (.callReg i.toNat) else none := by
    rw [SbpfWordSem.decode, hf]; rfl
  have ht : Sbpf.decodeAtWithMode (ver v) text pc.toNat (ver v).staticSyscalls =
      .ok (.callReg (if v.callxUsesDst then reg d else if v.callxUsesSrc then reg s
        else if UInt32.ofBitVec i < 16 then (UInt32.ofBitVec i).toUInt8 else 0xFF)) := by
    rw [Sbpf.decodeAtWithMode, hr]
    cases v <;> rfl
  rw [hw, ht]
  split
  · exact .some rfl (by simpa [insnRegs] using hd) rfl
  · split
    · exact .some rfl (by simpa [insnRegs] using hs) rfl
    · have he : (UInt32.ofBitVec i < 16) ↔ i < 16#32 := Iff.rfl
      by_cases h : i < 16#32
      · have h' : i.toNat < 16 := h
        simp only [he, h, ↓reduceIte]
        refine .some ?_ (by simpa [insnRegs] using h') rfl
        rfl
      · simp only [he, h, ↓reduceIte]
        exact .inr ⟨rfl, .inr (.inr rfl)⟩

theorem agree_endian (opc : UInt8) (hopc : opc = 0xd4 ∨ opc = 0xdc) (hd : d < 16)
    (hf : SbpfWordSem.fields raw = ⟨opc.toNat, d, s, o, i⟩)
    (hr : Sbpf.readRawWord text pc.toNat =
      some ⟨opc, reg d, reg s, Int16.ofBitVec o, UInt32.ofBitVec i⟩) :
    Agree (text.size / 8) raw2 (SbpfWordSem.decode v numSlots pc raw raw2)
      (Sbpf.decodeAtWithMode (ver v) text pc.toNat (ver v).staticSyscalls) := by
  have hok : ∀ k, ∀ r ∈ insnRegs (.endian k d), r < 16 := by
    intro k; simpa [insnRegs] using hd
  by_cases h16 : i = 16#32
  · subst h16
    rw [SbpfWordSem.decode, hf, Sbpf.decodeAtWithMode, hr]
    rcases hopc with rfl | rfl <;> cases v <;>
      first | exact Agree.error | exact .some rfl (hok _) rfl
  by_cases h32 : i = 32#32
  · subst h32
    rw [SbpfWordSem.decode, hf, Sbpf.decodeAtWithMode, hr]
    rcases hopc with rfl | rfl <;> cases v <;>
      first | exact Agree.error | exact .some rfl (hok _) rfl
  by_cases h64 : i = 64#32
  · subst h64
    rw [SbpfWordSem.decode, hf, Sbpf.decodeAtWithMode, hr]
    rcases hopc with rfl | rfl <;> cases v <;>
      first | exact Agree.error | exact .some rfl (hok _) rfl
  have hne : ∀ k : BitVec 32, i ≠ k → UInt32.ofBitVec i ≠ UInt32.ofBitVec k :=
    fun k h e => h (congrArg UInt32.toBitVec e)
  have hm : ∀ {α : Type} (a b c e : α), (match UInt32.ofBitVec i with
      | 16 => a | 32 => b | 64 => c | _ => e) = e := by
    intro α a b c e
    split
    · next h => exact absurd h (hne 16#32 h16)
    · next h => exact absurd h (hne 32#32 h32)
    · next h => exact absurd h (hne 64#32 h64)
    · rfl
  have hw : SbpfWordSem.decode v numSlots pc raw raw2 = none := by
    rw [SbpfWordSem.decode, hf]
    simp only [h16, h32, h64, ↓reduceIte]
    rcases hopc with rfl | rfl <;> cases v <;> rfl
  have ht : ∃ e, Sbpf.decodeAtWithMode (ver v) text pc.toNat (ver v).staticSyscalls = .error e := by
    rw [Sbpf.decodeAtWithMode, hr]
    rcases hopc with rfl | rfl <;> cases v <;>
      first | exact ⟨_, rfl⟩ | exact ⟨_, hm _ _ _ _⟩
  exact .inr ⟨hw, .inl ht⟩

theorem agree_call (hs : s < 16) (hn : numSlots.toNat = text.size / 8)
    (hsmall : numSlots.toNat < 2 ^ 32) (hpc : pc.toNat < numSlots.toNat)
    (hf : SbpfWordSem.fields raw = ⟨(0x85 : UInt8).toNat, d, s, o, i⟩)
    (hr : Sbpf.readRawWord text pc.toNat =
      some ⟨0x85, reg d, reg s, Int16.ofBitVec o, UInt32.ofBitVec i⟩) :
    Agree (text.size / 8) raw2 (SbpfWordSem.decode v numSlots pc raw raw2)
      (Sbpf.decodeAtWithMode (ver v) text pc.toNat (ver v).staticSyscalls) := by
  obtain ⟨hlt, htn⟩ := call_target pc numSlots i hsmall hpc
  have hw : SbpfWordSem.decode v numSlots pc raw raw2 =
      if s = 1 then
        if pc + 1#64 + SbpfWordSem.sext32 i < numSlots then
          some (.callImm (pc + 1#64 + SbpfWordSem.sext32 i)) else none
      else if s = 0 ∨ !v.staticSyscalls then some (.callSyscall i) else none := by
    rw [SbpfWordSem.decode, hf]; rfl
  let T : Int := (pc.toNat : Int) + 1 + i.toInt
  let bad : Bool := decide (T < 0) || decide (T ≥ ((text.size / 8 : Nat) : Int))
  have hbad : bad = !decide (pc + 1#64 + SbpfWordSem.sext32 i < numSlots) := by
    rw [Bool.eq_iff_iff]
    simp only [bad, Bool.or_eq_true, decide_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not,
      hlt, ← hn, T]
    omega
  have ht : Sbpf.decodeAtWithMode (ver v) text pc.toNat (ver v).staticSyscalls =
      if v.staticSyscalls then
        if reg s == 1 then
          if bad then .ok (.callImm (text.size / 8)) else .ok (.callImm T.toNat)
        else if reg s == 0 then .ok (.callSyscall (UInt32.ofBitVec i))
        else .ok (.callImm (text.size / 8))
      else if reg s == 1 then
        if bad then .error (.callOutOfBounds pc.toNat T) else .ok (.callImm T.toNat)
      else .ok (.callSyscall (UInt32.ofBitVec i)) := by
    rw [Sbpf.decodeAtWithMode, hr]
    cases v <;> rfl
  rw [hw, ht, hbad, reg_beq (by omega), reg_beq (by omega)]
  have e1 : (1 : UInt8).toNat = 1 := rfl
  have e0 : (0 : UInt8).toNat = 0 := rfl
  rw [e1, e0]
  by_cases h1 : s = 1
  · by_cases hl : pc + 1#64 + SbpfWordSem.sext32 i < numSlots
    · have : insn (.callImm (pc + 1#64 + SbpfWordSem.sext32 i)) = .callImm T.toNat := by
        rw [insn, htn (hlt.mp hl).1]
      cases v.staticSyscalls <;> simp only [h1, hl, decide_true, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true] <;> exact .some this.symm (by simp [insnRegs]) rfl
    · cases v.staticSyscalls <;> simp only [h1, hl, decide_true, decide_false, Bool.not_false,
        ↓reduceIte, Bool.false_eq_true]
      · exact Agree.error
      · exact .inr ⟨rfl, .inr (.inl rfl)⟩
  · by_cases h0 : s = 0
    · subst h0
      cases v.staticSyscalls <;> exact .some rfl (by simp [insnRegs]) rfl
    · cases v.staticSyscalls <;> simp only [h1, h0, decide_false, Bool.not_false, Bool.not_true,
        ↓reduceIte, Bool.false_eq_true, or_true, or_false]
      · exact .some rfl (by simp [insnRegs]) rfl
      · exact .inr ⟨rfl, .inr (.inl rfl)⟩

end Special

/-! ## The two decoders on a slot -/

theorem special_cases {opc : UInt8} (h : special opc = true) :
    opc = 0x18 ∨ opc = 0x85 ∨ opc = 0x8d ∨ opc = 0xd4 ∨ opc = 0xdc := by
  simpa [special, or_assoc] using h

theorem decode_cases (v : SbpfWordSem.Version) (text : ByteArray) (numSlots pc : Word)
    (hn : numSlots.toNat = text.size / 8) (hsmall : numSlots.toNat < 2 ^ 32)
    (hpc : pc.toNat < numSlots.toNat) :
    Agree (text.size / 8) (slotWord text (pc + 1#64))
      (SbpfWordSem.decode v numSlots pc (slotWord text pc) (slotWord text (pc + 1#64)))
      (Sbpf.decodeAtWithMode (ver v) text pc.toNat (ver v).staticSyscalls) := by
  obtain ⟨opc, d, s, o, i, hd, hs, hf, hr⟩ := read_fields text pc (by omega)
  cases hsp : special opc
  · obtain ⟨h1, h2⟩ := agree_of_not_special opc hsp v numSlots pc (slotWord text pc)
      (slotWord text (pc + 1#64)) text d s o i (ver v).staticSyscalls hf hr
    rw [h1]
    generalize SbpfWordSem.decode v numSlots pc (slotWord text pc) (slotWord text (pc + 1#64)) = w
      at h2
    cases w with
    | none => exact Agree.error
    | some j =>
      refine .some rfl ?_ h2.2
      rcases h2.1 with h | h | h <;> rw [h] <;> simp [hd, hs]
  · rcases special_cases hsp with rfl | rfl | rfl | h | h
    · exact agree_lddw v numSlots pc _ _ text d s o i hd hn hsmall hpc rfl hf hr
    · exact agree_call v numSlots pc _ _ text d s o i hs hn hsmall hpc hf hr
    · exact agree_callx v numSlots pc _ _ text d s o i hd hs hf hr
    · exact agree_endian v numSlots pc _ _ text d s o i opc (.inl h) hd hf hr
    · exact agree_endian v numSlots pc _ _ text d s o i opc (.inr h) hd hf hr

/-- An instruction the word decoder returns is the one the reference decoder returns. -/
theorem decode_refines (v : SbpfWordSem.Version) (text : ByteArray) (numSlots pc : Word)
    (i : SbpfWordSem.Insn) (hn : numSlots.toNat = text.size / 8)
    (hsmall : numSlots.toNat < 2 ^ 32) (hpc : pc.toNat < numSlots.toNat)
    (h : SbpfWordSem.decode v numSlots pc (slotWord text pc) (slotWord text (pc + 1#64)) = some i) :
    Sbpf.decodeAtWithMode (ver v) text pc.toNat (ver v).staticSyscalls = .ok (insn i) := by
  rcases decode_cases v text numSlots pc hn hsmall hpc with ⟨j, hj, ht, -⟩ | ⟨hw, -⟩
  · rw [h] at hj
    cases hj
    exact ht
  · rw [h] at hw
    cases hw

/-- An instruction the reference decoder returns is the one the word decoder returns, except the
two forms on which the reference machine halts. -/
theorem decode_complete (v : SbpfWordSem.Version) (text : ByteArray) (numSlots pc : Word)
    (j : Sbpf.Insn) (hn : numSlots.toNat = text.size / 8)
    (hsmall : numSlots.toNat < 2 ^ 32) (hpc : pc.toNat < numSlots.toNat)
    (h : Sbpf.decodeAtWithMode (ver v) text pc.toNat (ver v).staticSyscalls = .ok j)
    (hcall : j ≠ .callImm (text.size / 8)) (hcallx : j ≠ .callReg 0xFF) :
    ∃ i, SbpfWordSem.decode v numSlots pc (slotWord text pc) (slotWord text (pc + 1#64)) = some i ∧
      insn i = j := by
  rcases decode_cases v text numSlots pc hn hsmall hpc with
    ⟨i, hi, ht, -⟩ | ⟨-, ⟨e, ht⟩ | ht | ht⟩ <;> rw [h] at ht <;> cases ht
  · exact ⟨i, hi, rfl⟩
  · exact absurd rfl hcall
  · exact absurd rfl hcallx

theorem decode_zero (v : SbpfWordSem.Version) (numSlots pc raw raw2 : Word)
    (h : (SbpfWordSem.fields raw).opc = 0) :
    SbpfWordSem.decode v numSlots pc raw raw2 = none := by
  rw [SbpfWordSem.decode]
  generalize SbpfWordSem.fields raw = f at h
  cases f
  cases h
  rfl

/-- The slot after an instruction of two slots has opcode byte `0`, so the word decoder finds no
instruction there. -/
theorem decode_second_half (v : SbpfWordSem.Version) (text : ByteArray) (numSlots pc : Word)
    (j : Sbpf.Insn) (raw2 : Word) (hn : numSlots.toNat = text.size / 8)
    (hsmall : numSlots.toNat < 2 ^ 32) (hpc : pc.toNat < numSlots.toNat)
    (h : Sbpf.decodeAtWithMode (ver v) text pc.toNat (ver v).staticSyscalls = .ok j)
    (hj : j.slots ≠ 1) :
    j.slots = 2 ∧
      SbpfWordSem.decode v numSlots (pc + 1#64) (slotWord text (pc + 1#64)) raw2 = none := by
  rcases decode_cases v text numSlots pc hn hsmall hpc with
    ⟨i, -, ht, hg⟩ | ⟨-, ⟨e, ht⟩ | ht | ht⟩ <;> rw [h] at ht <;> cases ht
  · obtain ⟨h2, h0⟩ := hg.next hj
    refine ⟨h2, ?_⟩
    exact decode_zero v numSlots _ _ raw2 h0
  · exact absurd rfl hj
  · exact absurd rfl hj

/-! ## The verifier's decoding pass -/

/-- Slot `j` of the pass's output holds the instruction decoded there, which passed both checks. -/
def Visited (ver : Sbpf.Version) (text : ByteArray) (n : Nat) (p : Bool)
    (out : Array (Option Sbpf.Insn)) (j : Nat) : Prop :=
  ∃ x w, out[j]! = some x ∧ Sbpf.decodeAtWithMode ver text j p = .ok x ∧
    Sbpf.readRawWord text j = some w ∧ Sbpf.checkRegistersRaw ver j w x = .ok () ∧
    Sbpf.checkInsnStaticWithMode ver j n x p = .ok ()

/-- Slot `j` lies inside the instruction decoded at an earlier slot `k`. -/
def Inside (ver : Sbpf.Version) (text : ByteArray) (p : Bool) (j : Nat) : Prop :=
  ∃ k x, k < j ∧ j < k + x.slots ∧ Sbpf.decodeAtWithMode ver text k p = .ok x

theorem getElem!_set!_self {α : Type} [Inhabited α] (a : Array α) (i : Nat) (x : α)
    (h : i < a.size) : (a.set! i x)[i]! = x := by
  simp [h]

theorem getElem!_set!_ne {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (x : α)
    (h : i ≠ j) : (a.set! i x)[j]! = a[j]! := by
  simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, h]

theorem verifyDecodeLoop_spec (ver : Sbpf.Version) (text : ByteArray) (n : Nat) (p : Bool) :
    ∀ (m pc : Nat) (insns out : Array (Option Sbpf.Insn)), n - pc ≤ m → insns.size = n →
      Sbpf.verifyDecodeLoopWithMode ver text n pc insns p = .ok out →
      out.size = n ∧ (∀ j, j < pc → out[j]! = insns[j]!) ∧
      ∀ j, pc ≤ j → j < n →
        Visited ver text n p out j ∨ (Inside ver text p j ∧ out[j]! = insns[j]!) := by
  intro m
  induction m with
  | zero =>
    intro pc insns out hm hs h
    rw [Sbpf.verifyDecodeLoopWithMode, dite_eq_right (by omega)] at h
    cases h
    exact ⟨hs, fun _ _ => rfl, fun j _ _ => by omega⟩
  | succ m ih =>
    intro pc insns out hm hs h
    rw [Sbpf.verifyDecodeLoopWithMode] at h
    by_cases hlt : pc < n
    case neg =>
      rw [dite_eq_right hlt] at h
      cases h
      exact ⟨hs, fun _ _ => rfl, fun j _ _ => by omega⟩
    rw [dite_eq_left hlt] at h
    split at h
    · cases h
    next x hx =>
    split at h
    · cases h
    next w hw =>
    split at h
    · cases h
    next hreg =>
    split at h
    · cases h
    next hstat =>
    have hpos := x.slots_pos
    obtain ⟨h1, h2, h3⟩ := ih (pc + x.slots) (insns.set! pc (some x)) out (by omega)
      (by simpa using hs) h
    have hpcv : out[pc]! = some x := by
      rw [h2 pc (by omega), getElem!_set!_self _ _ _ (by omega)]
    refine ⟨h1, fun j hj => ?_, fun j hj hjn => ?_⟩
    · rw [h2 j (by omega), getElem!_set!_ne _ _ _ _ (by omega)]
    · by_cases he : j = pc
      · subst he
        exact .inl ⟨x, w, hpcv, hx, hw, hreg, hstat⟩
      · by_cases hin : j < pc + x.slots
        · refine .inr ⟨⟨pc, x, by omega, hin, hx⟩, ?_⟩
          rw [h2 j hin, getElem!_set!_ne _ _ _ _ (by omega)]
        · rcases h3 j (by omega) hjn with h | ⟨h, h'⟩
          · exact .inl h
          · refine .inr ⟨h, ?_⟩
            rw [h', getElem!_set!_ne _ _ _ _ (by omega)]

/-- What an accepted program is: its fields, and the decoding pass that filled its slots. -/
theorem verify_ok {v : Sbpf.Version} {text : ByteArray} {entryPc : Nat} {tcfg : Sbpf.AgaveConfig}
    {prog : Sbpf.VerifiedProgram}
    (hv : Sbpf.verifyProgramWithConfig v text entryPc tcfg = .ok prog) :
    text.size % 8 = 0 ∧ entryPc < text.size / 8 ∧ prog.version = v ∧ prog.entryPc = entryPc ∧
      prog.numSlots = text.size / 8 ∧ prog.cfg = tcfg ∧
      Sbpf.verifyDecodeLoopWithMode v text (text.size / 8) 0
        (Array.replicate (text.size / 8) none) v.staticSyscalls = .ok prog.insns := by
  simp only [Sbpf.verifyProgramWithConfig, bind, Except.bind, pure, Except.pure, throw,
    throwThe, MonadExceptOf.throw] at hv
  repeat' split at hv
  all_goals first
    | (cases hv; done)
    | (simp_all; done)
    | (cases hv; simp_all; done)
    | (cases hv; simp_all; omega)

theorem verify_facts {cfg : SbpfWordSem.Cfg} {text : ByteArray} {entryPc : Nat}
    {tcfg : Sbpf.AgaveConfig} {prog : Sbpf.VerifiedProgram}
    (hv : Sbpf.verifyProgramWithConfig (ver cfg.ver) text entryPc tcfg = .ok prog)
    (hn : cfg.numSlots.toNat = text.size / 8) :
    prog.version = ver cfg.ver ∧ prog.numSlots = cfg.numSlots.toNat ∧
      prog.insns.size = prog.numSlots ∧ prog.cfg = tcfg := by
  obtain ⟨-, -, h1, -, h2, h3, h4⟩ := verify_ok hv
  have := (verifyDecodeLoop_spec _ _ _ _ _ 0 _ _ (Nat.le_refl _) Array.size_replicate h4).1
  exact ⟨h1, by rw [h2, hn], by rw [this, h2], h3⟩

/-- A slot of an accepted program either holds the instruction decoded there, which passed the
checks, or is empty, and then the word decoder finds no instruction in it. -/
theorem verify_slot {cfg : SbpfWordSem.Cfg} {text : ByteArray} {entryPc : Nat}
    {tcfg : Sbpf.AgaveConfig} {prog : Sbpf.VerifiedProgram}
    (hv : Sbpf.verifyProgramWithConfig (ver cfg.ver) text entryPc tcfg = .ok prog)
    (hn : cfg.numSlots.toNat = text.size / 8) (hsmall : cfg.numSlots.toNat < 2 ^ 32)
    (pc : Word) (hpc : pc.toNat < prog.numSlots) :
    Visited (ver cfg.ver) text prog.numSlots (ver cfg.ver).staticSyscalls prog.insns pc.toNat ∨
    (prog.insns[pc.toNat]! = none ∧ ∀ raw2,
      SbpfWordSem.decode cfg.ver cfg.numSlots pc (slotWord text pc) raw2 = none) := by
  obtain ⟨-, -, -, -, h2, -, h4⟩ := verify_ok hv
  rw [h2] at hpc ⊢
  rcases (verifyDecodeLoop_spec _ _ _ _ _ 0 _ _ (Nat.le_refl _) Array.size_replicate h4).2.2
    pc.toNat (Nat.zero_le _) hpc with h | ⟨⟨k, x, hk, hk', hx⟩, h⟩
  · exact .inl h
  · refine .inr ⟨by rw [h]; simp [hpc], fun raw2 => ?_⟩
    have hkw : (BitVec.ofNat 64 k).toNat = k := by
      rw [BitVec.toNat_ofNat]; omega
    have hs := decode_second_half cfg.ver text cfg.numSlots (BitVec.ofNat 64 k) x raw2 hn hsmall
      (by omega) (by rw [hkw]; exact hx) (by omega)
    have hp : pc = BitVec.ofNat 64 k + 1#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hkw]
      simp only [BitVec.toNat_ofNat]
      omega
    rw [hp]
    exact hs.2

/-! ## What the static checks give -/

theorem static_regs {v : Sbpf.Version} {pc n : Nat} {p : Bool} {i : SbpfWordSem.Insn}
    (h : Sbpf.checkInsnStaticWithMode v pc n (insn i) p = .ok ())
    (h16 : ∀ r ∈ insnRegs i, r < 16) : ∀ r ∈ insnRegs i, r ≤ 10 := by
  have key : ∀ r, r < 16 → ¬ (reg r > 10) → r ≤ 10 := by
    intro r hr h
    rw [gt_iff_lt, UInt8.lt_iff_toNat_lt, reg_field_toNat (by omega)] at h
    exact Nat.le_of_not_lt h
  have key' : ∀ r, r < 16 → ¬ (reg r ≥ 10) → r ≤ 10 := by
    intro r hr h
    rw [ge_iff_le, UInt8.le_iff_toNat_le, reg_field_toNat (by omega)] at h
    have : (10 : UInt8).toNat = 10 := rfl
    omega
  have key10 : ∀ r, r < 16 → (reg r == 10) = true → r ≤ 10 := by
    intro r hr h
    rw [reg_beq (by omega), decide_eq_true_iff] at h
    exact Nat.le_of_eq h
  intro r hr
  have hr16 := h16 r hr
  by_cases hb : reg r > 10
  case neg => exact key r hr16 hb
  exfalso
  have hne : (reg r == 10) = false := by
    cases hc : (reg r == 10)
    · rfl
    · rw [beq_iff_eq] at hc
      rw [hc] at hb
      exact absurd hb (by decide)
  have hge : reg r ≥ 10 := UInt8.le_of_lt hb
  cases i <;> simp only [insnRegs, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
    first
    | exact hr
    | (subst hr
       simp [Sbpf.checkInsnStaticWithMode, insn, hb, hne, hge, bind, Except.bind, throw, throwThe,
         MonadExceptOf.throw] at h; done)
    | (rcases hr with rfl | rfl <;>
       simp [Sbpf.checkInsnStaticWithMode, insn, hb, bind, Except.bind, throw, throwThe,
         MonadExceptOf.throw] at h <;> split at h <;> simp_all; done)

theorem static_jump {v : Sbpf.Version} {pc n : Nat} {p : Bool} {i : SbpfWordSem.Insn}
    {o : BitVec 16} (h : Sbpf.checkInsnStaticWithMode v pc n (insn i) p = .ok ())
    (ho : jumpOff i = some o) :
    0 ≤ (pc : Int) + 1 + o.toInt ∧ (pc : Int) + 1 + o.toInt < n := by
  have hi : (Int16.ofBitVec o).toInt = o.toInt := rfl
  apply Classical.byContradiction
  intro hc
  have hb : (pc : Int) + 1 + o.toInt < 0 ∨ (n : Int) ≤ (pc : Int) + 1 + o.toInt := by omega
  cases i <;> simp only [jumpOff, Option.some.injEq, reduceCtorEq] at ho <;> subst ho <;>
    simp [Sbpf.checkInsnStaticWithMode, insn, hi, hb, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw] at h <;> (repeat' split at h) <;> simp_all

/-- Every program the verifier accepts is `ProgOk`. -/
theorem progOk_of_verify {cfg : SbpfWordSem.Cfg} {text : ByteArray} {entryPc : Nat}
    {tcfg : Sbpf.AgaveConfig} {prog : Sbpf.VerifiedProgram}
    (hv : Sbpf.verifyProgramWithConfig (ver cfg.ver) text entryPc tcfg = .ok prog)
    (hn : cfg.numSlots.toNat = text.size / 8) (hsmall : cfg.numSlots.toNat < 2 ^ 32) :
    ProgOk cfg (slotWord text) prog := by
  have hslots : prog.numSlots = cfg.numSlots.toNat := (verify_facts hv hn).2.1
  have key : ∀ (pc : Word) (i : SbpfWordSem.Insn), pc.toNat < prog.numSlots →
      SbpfWordSem.decode cfg.ver cfg.numSlots pc (slotWord text pc) (slotWord text (pc + 1#64)) =
        some i →
      prog.insns[pc.toNat]! = some (insn i) ∧ (∀ r ∈ insnRegs i, r < 16) ∧
        Sbpf.checkInsnStaticWithMode (ver cfg.ver) pc.toNat prog.numSlots (insn i)
          (ver cfg.ver).staticSyscalls = .ok () := by
    intro pc i hpc hi
    rcases verify_slot hv hn hsmall pc hpc with ⟨x, w, hx, hd, -, -, hst⟩ | ⟨-, h⟩
    · rcases decode_cases cfg.ver text cfg.numSlots pc hn hsmall (by omega) with
        ⟨j, hj, ht, hg⟩ | ⟨hw, -⟩
      · rw [hi] at hj
        cases hj
        rw [hd] at ht
        cases ht
        exact ⟨hx, hg.regs, hst⟩
      · rw [hi] at hw
        cases hw
    · rw [h] at hi
      cases hi
  exact
    { decode := fun pc i hpc hi => (key pc i hpc hi).1
      regs := fun pc i hpc hi => static_regs (key pc i hpc hi).2.2 (key pc i hpc hi).2.1
      jump := fun pc i o hpc hi ho => static_jump (key pc i hpc hi).2.2 ho }

end SolanaLift.SbpfZkExec
