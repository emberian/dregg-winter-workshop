import RvLift.Isa.Decode

/-!
# Decoding inverts encoding

`decode_encode`: for every instruction whose B or J offset is even (the only offsets
those formats can express), `decode (encode i) = some i`. With `encode` written field
by field after the manual's format tables (`encR`, `encI`, `encS`, `encB`, `encU`,
`encJ`), `decode` reads back each field `encode` wrote. Every instruction that `decode` gives is
such an instruction (`decode_encodable`). That `decode` is the architecture's
decoder is proved against Sail's in `rvlift/sail-bridge`.
-/

namespace RvLift.Isa

/-- Field equations, compared as numbers: every operand's value below its bound. -/
macro "fields_nat" : tactic => `(tactic| (
  simp only [opcode, rdF, funct3, rs1F, rs2F, funct7, immI, immS, immB, immU, immJ,
    BitVec.extractLsb'_toNat, BitVec.toNat_append_eq_mul_add, Nat.shiftRight_eq_div_pow,
    Nat.reducePow, Nat.div_one, Nat.pow_zero, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat,
    Nat.reduceMod] at *))

theorem fields_R (f7 : BitVec 7) (b c : BitVec 5) (f3 : BitVec 3) (d : BitVec 5) (o : BitVec 7) :
    opcode (f7 ++ b ++ c ++ f3 ++ d ++ o) = o ∧ rdF (f7 ++ b ++ c ++ f3 ++ d ++ o) = d ∧
    funct3 (f7 ++ b ++ c ++ f3 ++ d ++ o) = f3 ∧ rs1F (f7 ++ b ++ c ++ f3 ++ d ++ o) = c ∧
    rs2F (f7 ++ b ++ c ++ f3 ++ d ++ o) = b ∧ funct7 (f7 ++ b ++ c ++ f3 ++ d ++ o) = f7 := by
  have := f7.isLt; have := b.isLt; have := c.isLt; have := f3.isLt; have := d.isLt; have := o.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> fields_nat <;> omega

theorem fields_I (imm : BitVec 12) (c : BitVec 5) (f3 : BitVec 3) (d : BitVec 5) (o : BitVec 7) :
    opcode (imm ++ c ++ f3 ++ d ++ o) = o ∧ rdF (imm ++ c ++ f3 ++ d ++ o) = d ∧
    funct3 (imm ++ c ++ f3 ++ d ++ o) = f3 ∧ rs1F (imm ++ c ++ f3 ++ d ++ o) = c ∧
    immI (imm ++ c ++ f3 ++ d ++ o) = imm := by
  have := imm.isLt; have := c.isLt; have := f3.isLt; have := d.isLt; have := o.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> fields_nat <;> omega

theorem fields_S (imm : BitVec 12) (b c : BitVec 5) (f3 : BitVec 3) (o : BitVec 7) :
    let w := imm.extractLsb' 5 7 ++ b ++ c ++ f3 ++ imm.extractLsb' 0 5 ++ o
    opcode w = o ∧ funct3 w = f3 ∧ rs1F w = c ∧ rs2F w = b ∧ immS w = imm := by
  have := b.isLt; have := c.isLt; have := f3.isLt; have := o.isLt
  obtain ⟨q, r, hr, hq, e⟩ : ∃ q r, r < 32 ∧ q < 128 ∧ imm.toNat = 32 * q + r :=
    ⟨imm.toNat / 32, imm.toNat % 32, by omega, by omega, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> fields_nat <;> rw [e] at * <;> omega

/-- The B immediate reassembled from its four fields and a zero low bit. -/
theorem immB_parts (imm : BitVec 13) (h : imm.extractLsb' 0 1 = 0) :
    imm.extractLsb' 12 1 ++ imm.extractLsb' 11 1 ++ imm.extractLsb' 5 6 ++ imm.extractLsb' 1 4 ++
      (0 : BitVec 1) = imm := by
  have h' := congrArg BitVec.toNat h
  apply BitVec.eq_of_toNat_eq; fields_nat; omega

theorem fields_B (imm : BitVec 13) (b c : BitVec 5) (f3 : BitVec 3) (o : BitVec 7)
    (h : imm.extractLsb' 0 1 = 0) :
    let w := imm.extractLsb' 12 1 ++ imm.extractLsb' 5 6 ++ b ++ c ++ f3 ++ imm.extractLsb' 1 4 ++
      imm.extractLsb' 11 1 ++ o
    opcode w = o ∧ funct3 w = f3 ∧ rs1F w = c ∧ rs2F w = b ∧ immB w = imm := by
  have hp := immB_parts imm h
  generalize imm.extractLsb' 12 1 = A at *
  generalize imm.extractLsb' 11 1 = D at *
  generalize imm.extractLsb' 5 6 = B6 at *
  generalize imm.extractLsb' 1 4 = C4 at *
  subst hp
  have := A.isLt; have := D.isLt; have := B6.isLt; have := C4.isLt
  have := b.isLt; have := c.isLt; have := f3.isLt; have := o.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · simp only [immB]
    congr 1; congr 1; congr 1; congr 1
    all_goals apply BitVec.eq_of_toNat_eq; fields_nat; omega
  all_goals apply BitVec.eq_of_toNat_eq; fields_nat; omega

theorem fields_U (imm : BitVec 20) (d : BitVec 5) (o : BitVec 7) :
    opcode (imm ++ d ++ o) = o ∧ rdF (imm ++ d ++ o) = d ∧ immU (imm ++ d ++ o) = imm := by
  have := imm.isLt; have := d.isLt; have := o.isLt
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> fields_nat <;> omega

/-- The J immediate reassembled from its four fields and a zero low bit. -/
theorem immJ_parts (imm : BitVec 21) (h : imm.extractLsb' 0 1 = 0) :
    imm.extractLsb' 20 1 ++ imm.extractLsb' 12 8 ++ imm.extractLsb' 11 1 ++ imm.extractLsb' 1 10 ++
      (0 : BitVec 1) = imm := by
  have h' := congrArg BitVec.toNat h
  apply BitVec.eq_of_toNat_eq; fields_nat; omega

theorem fields_J (imm : BitVec 21) (d : BitVec 5) (o : BitVec 7) (h : imm.extractLsb' 0 1 = 0) :
    let w := imm.extractLsb' 20 1 ++ imm.extractLsb' 1 10 ++ imm.extractLsb' 11 1 ++
      imm.extractLsb' 12 8 ++ d ++ o
    opcode w = o ∧ rdF w = d ∧ immJ w = imm := by
  have hp := immJ_parts imm h
  generalize imm.extractLsb' 20 1 = A at *
  generalize imm.extractLsb' 12 8 = D8 at *
  generalize imm.extractLsb' 11 1 = C at *
  generalize imm.extractLsb' 1 10 = B10 at *
  subst hp
  have := A.isLt; have := D8.isLt; have := C.isLt; have := B10.isLt; have := d.isLt; have := o.isLt
  refine ⟨?_, ?_, ?_⟩
  rotate_left 2
  · simp only [immJ]
    congr 1; congr 1; congr 1; congr 1
    all_goals apply BitVec.eq_of_toNat_eq; fields_nat; omega
  all_goals apply BitVec.eq_of_toNat_eq; fields_nat; omega

theorem toFin_rbits (r : Reg) : (rbits r).toFin = r := rfl

theorem shift_fields (f6 : BitVec 6) (sh : BitVec 6) :
    (f6 ++ sh).extractLsb' 6 6 = f6 ∧ (f6 ++ sh).extractLsb' 0 6 = sh := by
  have := f6.isLt; have := sh.isLt
  refine ⟨?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> fields_nat <;> omega

theorem shiftw_fields (f6 : BitVec 6) (sh : BitVec 5) :
    (f6 ++ (0 : BitVec 1) ++ sh).extractLsb' 5 7 = f6 ++ (0 : BitVec 1) ∧
    (f6 ++ (0 : BitVec 1) ++ sh).extractLsb' 0 5 = sh := by
  have := f6.isLt; have := sh.isLt
  refine ⟨?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> fields_nat <;> omega

/-- An instruction `encode` can express: B and J offsets are even. -/
def Instr.Encodable : Instr → Prop
  | .branch _ _ _ imm => imm.extractLsb' 0 1 = 0
  | .jal _ imm => imm.extractLsb' 0 1 = 0
  | _ => True

theorem decode_encode (i : Instr) (h : i.Encodable) : decode (encode i) = some i := by
  cases i with
  | rtype op rd rs1 rs2 =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fields_R op.f7 (rbits rs2) (rbits rs1) op.f3 (rbits rd) 0x33
    simp only [encode, encR, decode, h1, h2, h3, h4, h5, h6, toFin_rbits]
    cases op <;> rfl
  | itype op rd rs1 imm =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := fields_I imm (rbits rs1) op.f3 (rbits rd) 0x13
    simp only [encode, encI, decode, h1, h2, h3, h4, h5, toFin_rbits]
    cases op <;> rfl
  | shiftiop op rd rs1 sh =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := fields_I (op.f6 ++ sh) (rbits rs1) op.f3 (rbits rd) 0x13
    obtain ⟨g1, g2⟩ := shift_fields op.f6 sh
    simp only [encode, encI, decode, h1, h2, h3, h4, h5, toFin_rbits, decodeOpImm, g1, g2]
    cases op <;> rfl
  | rtypew op rd rs1 rs2 =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fields_R op.f7 (rbits rs2) (rbits rs1) op.f3 (rbits rd) 0x3b
    simp only [encode, encR, decode, h1, h2, h3, h4, h5, h6, toFin_rbits]
    cases op <;> rfl
  | shiftiwop op rd rs1 sh =>
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      fields_I (op.f6 ++ (0 : BitVec 1) ++ sh) (rbits rs1) op.f3 (rbits rd) 0x1b
    obtain ⟨g1, g2⟩ := shiftw_fields op.f6 sh
    simp only [encode, encI, decode, h1, h2, h3, h4, h5, toFin_rbits, decodeOpImm32, g1, g2]
    cases op <;> rfl
  | addiw rd rs1 imm =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := fields_I imm (rbits rs1) 0 (rbits rd) 0x1b
    simp only [encode, encI, decode, h1, h2, h3, h4, h5, toFin_rbits]
    rfl
  | utype op rd imm =>
    cases op
    · obtain ⟨h1, h2, h3⟩ := fields_U imm (rbits rd) 0x37
      simp only [encode, encU, decode, h1, h2, h3, toFin_rbits]
      rfl
    · obtain ⟨h1, h2, h3⟩ := fields_U imm (rbits rd) 0x17
      simp only [encode, encU, decode, h1, h2, h3, toFin_rbits]
      rfl
  | jal rd imm =>
    obtain ⟨h1, h2, h3⟩ := fields_J imm (rbits rd) 0x6f h
    simp only [encode, encJ, decode, h1, h2, h3, toFin_rbits]
    rfl
  | jalr rd rs1 imm =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := fields_I imm (rbits rs1) 0 (rbits rd) 0x67
    simp only [encode, encI, decode, h1, h2, h3, h4, h5, toFin_rbits]
    rfl
  | branch op rs1 rs2 imm =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := fields_B imm (rbits rs2) (rbits rs1) op.f3 0x63 h
    simp only [encode, encB, decode, h1, h2, h3, h4, h5, toFin_rbits]
    cases op <;> rfl
  | load op rd rs1 imm =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := fields_I imm (rbits rs1) op.f3 (rbits rd) 0x03
    simp only [encode, encI, decode, h1, h2, h3, h4, h5, toFin_rbits]
    cases op <;> rfl
  | store op rs1 rs2 imm =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := fields_S imm (rbits rs2) (rbits rs1) op.f3 0x23
    simp only [encode, encS, decode, h1, h2, h3, h4, h5, toFin_rbits]
    cases op <;> rfl
  | mul op rd rs1 rs2 =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fields_R 1 (rbits rs2) (rbits rs1) op.f3 (rbits rd) 0x33
    simp only [encode, encR, decode, h1, h2, h3, h4, h5, h6, toFin_rbits]
    cases op <;> rfl
  | mulw op rd rs1 rs2 =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fields_R 1 (rbits rs2) (rbits rs1) op.f3 (rbits rd) 0x3b
    simp only [encode, encR, decode, h1, h2, h3, h4, h5, h6, toFin_rbits]
    cases op <;> rfl
  | fence => rfl
  | ecall => rfl
  | ebreak => rfl

/-- The low bit of a form that ends in a zero bit. -/
theorem low_zero {n : Nat} (x : BitVec n) : (x ++ (0 : BitVec 1)).extractLsb' 0 1 = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_append_eq_mul_add, Nat.shiftRight_zero,
    Nat.pow_one, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
  omega

/-- **Every decoded instruction is one `encode` can express**: `immB` and `immJ` end in a zero bit. -/
theorem decode_encodable {w : BitVec 32} {i : Instr} (h : decode w = some i) : i.Encodable := by
  simp only [decode] at h
  split at h
  case h_3 => cases h; exact low_zero _
  case h_5 =>
    obtain ⟨op, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact low_zero _
  all_goals
    first
    | (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, -, rfl⟩ := h; exact trivial)
    | (try simp only [decodeOp, decodeOp32, decodeOpImm, decodeOpImm32] at h
       repeat' split at h
       all_goals cases h
       all_goals exact trivial)

/-- Encoding a decoded instruction gives a word that decodes to it again. -/
theorem decode_encode_decode {w : BitVec 32} {i : Instr} (h : decode w = some i) :
    decode (encode i) = some i :=
  decode_encode i (decode_encodable h)

end RvLift.Isa
