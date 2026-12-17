import RvLift.Isa.Decode
import Std.Tactic.BVDecide

/-!
# Decoding inverts encoding

`decode_encode`: for every instruction whose B or J offset is even (the only offsets
those formats can express), `decode (encode i) = some i`. With `encode` written field
by field after the manual's format tables (`encR`, `encI`, `encS`, `encB`, `encU`,
`encJ`), this is the statement that `decode` reads each format's fields where the manual
puts them and maps each opcode/funct3/funct7 combination to the instruction the manual
names.
-/

namespace RvLift.Isa

theorem fields_R (f7 : BitVec 7) (b c : BitVec 5) (f3 : BitVec 3) (d : BitVec 5) (o : BitVec 7) :
    opcode (f7 ++ b ++ c ++ f3 ++ d ++ o) = o ∧ rdF (f7 ++ b ++ c ++ f3 ++ d ++ o) = d ∧
    funct3 (f7 ++ b ++ c ++ f3 ++ d ++ o) = f3 ∧ rs1F (f7 ++ b ++ c ++ f3 ++ d ++ o) = c ∧
    rs2F (f7 ++ b ++ c ++ f3 ++ d ++ o) = b ∧ funct7 (f7 ++ b ++ c ++ f3 ++ d ++ o) = f7 := by
  simp only [opcode, rdF, funct3, rs1F, rs2F, funct7]; bv_decide

theorem fields_I (imm : BitVec 12) (c : BitVec 5) (f3 : BitVec 3) (d : BitVec 5) (o : BitVec 7) :
    opcode (imm ++ c ++ f3 ++ d ++ o) = o ∧ rdF (imm ++ c ++ f3 ++ d ++ o) = d ∧
    funct3 (imm ++ c ++ f3 ++ d ++ o) = f3 ∧ rs1F (imm ++ c ++ f3 ++ d ++ o) = c ∧
    immI (imm ++ c ++ f3 ++ d ++ o) = imm := by
  simp only [opcode, rdF, funct3, rs1F, immI]; bv_decide

theorem fields_S (imm : BitVec 12) (b c : BitVec 5) (f3 : BitVec 3) (o : BitVec 7) :
    let w := imm.extractLsb' 5 7 ++ b ++ c ++ f3 ++ imm.extractLsb' 0 5 ++ o
    opcode w = o ∧ funct3 w = f3 ∧ rs1F w = c ∧ rs2F w = b ∧ immS w = imm := by
  simp only [opcode, funct3, rs1F, rs2F, immS]; bv_decide

theorem fields_B (imm : BitVec 13) (b c : BitVec 5) (f3 : BitVec 3) (o : BitVec 7)
    (h : imm.extractLsb' 0 1 = 0) :
    let w := imm.extractLsb' 12 1 ++ imm.extractLsb' 5 6 ++ b ++ c ++ f3 ++ imm.extractLsb' 1 4 ++
      imm.extractLsb' 11 1 ++ o
    opcode w = o ∧ funct3 w = f3 ∧ rs1F w = c ∧ rs2F w = b ∧ immB w = imm := by
  simp only [opcode, funct3, rs1F, rs2F, immB]; bv_decide

theorem fields_U (imm : BitVec 20) (d : BitVec 5) (o : BitVec 7) :
    opcode (imm ++ d ++ o) = o ∧ rdF (imm ++ d ++ o) = d ∧ immU (imm ++ d ++ o) = imm := by
  simp only [opcode, rdF, immU]; bv_decide

theorem fields_J (imm : BitVec 21) (d : BitVec 5) (o : BitVec 7) (h : imm.extractLsb' 0 1 = 0) :
    let w := imm.extractLsb' 20 1 ++ imm.extractLsb' 1 10 ++ imm.extractLsb' 11 1 ++
      imm.extractLsb' 12 8 ++ d ++ o
    opcode w = o ∧ rdF w = d ∧ immJ w = imm := by
  simp only [opcode, rdF, immJ]; bv_decide

theorem toFin_rbits (r : Reg) : (rbits r).toFin = r := rfl

theorem shift_fields (f6 : BitVec 6) (sh : BitVec 6) :
    (f6 ++ sh).extractLsb' 6 6 = f6 ∧ (f6 ++ sh).extractLsb' 0 6 = sh := by bv_decide

theorem shiftw_fields (f6 : BitVec 6) (sh : BitVec 5) :
    (f6 ++ (0 : BitVec 1) ++ sh).extractLsb' 5 7 = f6 ++ (0 : BitVec 1) ∧
    (f6 ++ (0 : BitVec 1) ++ sh).extractLsb' 0 5 = sh := by bv_decide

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

end RvLift.Isa
