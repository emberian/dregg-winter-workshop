import RvLift.Isa.Decode

/-!
# Decoding the compressed forms

`decode16 h` is the base instruction a 16-bit parcel stands for (the Zca forms of RV64: the C
extension without its floating-point loads and stores), or `none` for an illegal parcel. A
compressed form has no meaning of its own: Sail's `execute` of one is `ExecuteAs` its base form,
and the hart steps over 2 bytes. `decode16_sail` (`SailBridge.DecodeSail16`) proves `decode16` equal to
Sail's decoder followed by that expansion, with Zca enabled.

Quadrant 3 (`h[1:0] = 3`) is the first half of a 32-bit instruction, not a compressed form. The
hints of the manual decode as Sail decodes them: `c.nop` with an immediate, `c.lui`, `c.li`,
`c.slli`, `c.mv` and `c.add` to `x0` are the base instruction writing `x0`.
-/

namespace RvLift.Isa

namespace C

/-- A 3-bit register field: `x8 … x15`. -/
def creg (f : BitVec 3) : Reg := (((1 : BitVec 1) ++ f).setWidth 5).toFin

/-- `rd'` or `rs2'`, `h[4:2]`. -/
def rlo (h : BitVec 16) : Reg := creg (h.extractLsb' 2 3)
/-- `rs1'` or `rsd'`, `h[9:7]`. -/
def rhi (h : BitVec 16) : Reg := creg (h.extractLsb' 7 3)
/-- `rd` or `rs1`, `h[11:7]`. -/
def rd (h : BitVec 16) : Reg := (h.extractLsb' 7 5).toFin
/-- `rs2`, `h[6:2]`. -/
def rs2 (h : BitVec 16) : Reg := (h.extractLsb' 2 5).toFin

/-- The 6-bit immediate or shift amount, `h[12] h[6:2]`. -/
def imm6 (h : BitVec 16) : BitVec 6 := h.extractLsb' 12 1 ++ h.extractLsb' 2 5
/-- `c.addi4spn`: `nzuimm[9:2]`. -/
def uimm4spn (h : BitVec 16) : BitVec 8 :=
  h.extractLsb' 7 4 ++ h.extractLsb' 11 2 ++ h.extractLsb' 5 1 ++ h.extractLsb' 6 1
/-- `c.addi16sp`: `nzimm[9:4]`. -/
def imm16sp (h : BitVec 16) : BitVec 6 :=
  h.extractLsb' 12 1 ++ h.extractLsb' 3 2 ++ h.extractLsb' 5 1 ++ h.extractLsb' 2 1 ++ h.extractLsb' 6 1
/-- `c.lw`, `c.sw`: `uimm[6:2]`. -/
def uimmW (h : BitVec 16) : BitVec 5 := h.extractLsb' 5 1 ++ h.extractLsb' 10 3 ++ h.extractLsb' 6 1
/-- `c.ld`, `c.sd`: `uimm[7:3]`. -/
def uimmD (h : BitVec 16) : BitVec 5 := h.extractLsb' 5 2 ++ h.extractLsb' 10 3
/-- `c.lwsp`: `uimm[7:2]`. -/
def uimmLwsp (h : BitVec 16) : BitVec 6 := h.extractLsb' 2 2 ++ h.extractLsb' 12 1 ++ h.extractLsb' 4 3
/-- `c.ldsp`: `uimm[8:3]`. -/
def uimmLdsp (h : BitVec 16) : BitVec 6 := h.extractLsb' 2 3 ++ h.extractLsb' 12 1 ++ h.extractLsb' 5 2
/-- `c.swsp`: `uimm[7:2]`. -/
def uimmSwsp (h : BitVec 16) : BitVec 6 := h.extractLsb' 7 2 ++ h.extractLsb' 9 4
/-- `c.sdsp`: `uimm[8:3]`. -/
def uimmSdsp (h : BitVec 16) : BitVec 6 := h.extractLsb' 7 3 ++ h.extractLsb' 10 3
/-- `c.j`: `imm[11:1]`. -/
def immJ (h : BitVec 16) : BitVec 11 :=
  h.extractLsb' 12 1 ++ h.extractLsb' 8 1 ++ h.extractLsb' 9 2 ++ h.extractLsb' 6 1 ++ h.extractLsb' 7 1 ++
    h.extractLsb' 2 1 ++ h.extractLsb' 11 1 ++ h.extractLsb' 3 3
/-- `c.beqz`, `c.bnez`: `imm[8:1]`. -/
def immB (h : BitVec 16) : BitVec 8 :=
  h.extractLsb' 12 1 ++ h.extractLsb' 5 2 ++ h.extractLsb' 2 1 ++ h.extractLsb' 10 2 ++ h.extractLsb' 3 2

/-- An offset scaled by 4. -/
def off4 {n : Nat} (u : BitVec n) : BitVec 12 := (u ++ (0 : BitVec 2)).setWidth 12
/-- An offset scaled by 8. -/
def off8 {n : Nat} (u : BitVec n) : BitVec 12 := (u ++ (0 : BitVec 3)).setWidth 12

/-- Quadrant 0: `c.addi4spn` and the register-based loads and stores. -/
def quad0 (h : BitVec 16) : Option Instr :=
  match (h.extractLsb' 13 3).toNat with
  | 0 => if uimm4spn h = 0 then none
         else some (.itype .addi (rlo h) 2 ((0 : BitVec 2) ++ (uimm4spn h ++ (0 : BitVec 2))))
  | 2 => some (.load .lw (rlo h) (rhi h) (off4 (uimmW h)))
  | 3 => some (.load .ld (rlo h) (rhi h) (off8 (uimmD h)))
  | 6 => some (.store .sw (rhi h) (rlo h) (off4 (uimmW h)))
  | 7 => some (.store .sd (rhi h) (rlo h) (off8 (uimmD h)))
  | _ => none

/-- Quadrant 1, `funct3 = 4`: the register-register and immediate forms on `x8 … x15`. -/
def alu (h : BitVec 16) : Option Instr :=
  match (h.extractLsb' 10 2).toNat with
  | 0 => some (.shiftiop .srli (rhi h) (rhi h) (imm6 h))
  | 1 => some (.shiftiop .srai (rhi h) (rhi h) (imm6 h))
  | 2 => some (.itype .andi (rhi h) (rhi h) ((imm6 h).signExtend 12))
  | _ =>
    match (h.extractLsb' 12 1).toNat, (h.extractLsb' 5 2).toNat with
    | 0, 0 => some (.rtype .sub (rhi h) (rhi h) (rlo h))
    | 0, 1 => some (.rtype .xor (rhi h) (rhi h) (rlo h))
    | 0, 2 => some (.rtype .or (rhi h) (rhi h) (rlo h))
    | 0, 3 => some (.rtype .and (rhi h) (rhi h) (rlo h))
    | 1, 0 => some (.rtypew .subw (rhi h) (rhi h) (rlo h))
    | 1, 1 => some (.rtypew .addw (rhi h) (rhi h) (rlo h))
    | _, _ => none

/-- Quadrant 1: immediates, `c.lui` / `c.addi16sp`, `alu`, jumps and branches. -/
def quad1 (h : BitVec 16) : Option Instr :=
  match (h.extractLsb' 13 3).toNat with
  | 0 => some (.itype .addi (rd h) (rd h) ((imm6 h).signExtend 12))
  | 1 => if rd h = 0 then none else some (.addiw (rd h) (rd h) ((imm6 h).signExtend 12))
  | 2 => some (.itype .addi (rd h) 0 ((imm6 h).signExtend 12))
  | 3 =>
    if rd h = 2 then
      if imm16sp h = 0 then none
      else some (.itype .addi 2 2 ((imm16sp h ++ (0 : BitVec 4)).signExtend 12))
    else if imm6 h = 0 then none
    else some (.utype .lui (rd h) ((imm6 h).signExtend 20))
  | 4 => alu h
  | 5 => some (.jal 0 ((immJ h ++ (0 : BitVec 1)).signExtend 21))
  | 6 => some (.branch .beq (rhi h) 0 ((immB h ++ (0 : BitVec 1)).signExtend 13))
  | _ => some (.branch .bne (rhi h) 0 ((immB h ++ (0 : BitVec 1)).signExtend 13))

/-- Quadrant 2: `c.slli`, the stack-pointer loads and stores, and `funct3 = 4` (`c.jr`, `c.mv`,
`c.ebreak`, `c.jalr`, `c.add`). -/
def quad2 (h : BitVec 16) : Option Instr :=
  match (h.extractLsb' 13 3).toNat with
  | 0 => some (.shiftiop .slli (rd h) (rd h) (imm6 h))
  | 2 => if rd h = 0 then none else some (.load .lw (rd h) 2 (off4 (uimmLwsp h)))
  | 3 => if rd h = 0 then none else some (.load .ld (rd h) 2 (off8 (uimmLdsp h)))
  | 4 =>
    if (h.extractLsb' 12 1).toNat = 0 then
      if rs2 h = 0 then if rd h = 0 then none else some (.jalr 0 (rd h) 0)
      else some (.rtype .add (rd h) 0 (rs2 h))
    else
      if rs2 h = 0 then if rd h = 0 then some .ebreak else some (.jalr 1 (rd h) 0)
      else some (.rtype .add (rd h) (rd h) (rs2 h))
  | 6 => some (.store .sw 2 (rs2 h) (off4 (uimmSwsp h)))
  | 7 => some (.store .sd 2 (rs2 h) (off8 (uimmSdsp h)))
  | _ => none

end C

/-- The base instruction a 16-bit parcel stands for; `none` is an illegal parcel, and every
parcel of quadrant 3 (which starts a 32-bit instruction). -/
def decode16 (h : BitVec 16) : Option Instr :=
  match (h.extractLsb' 0 2).toNat with
  | 0 => C.quad0 h
  | 1 => C.quad1 h
  | 2 => C.quad2 h
  | _ => none

/-- The parcel starts a 32-bit instruction. -/
def isWide (h : BitVec 16) : Bool := h.extractLsb' 0 2 == 3

/-- Every 32-bit instruction's first parcel says so: the low two bits of a decodable word are 3. -/
theorem isWide_of_decode {w : BitVec 32} {i : Instr} (h : decode w = some i) :
    isWide (w.setWidth 16) = true := by
  have key : (opcode w).toNat % 4 = 3 := by
    unfold decode at h
    split at h <;> first | omega | exact absurd h (by simp)
  have e : ((w.setWidth 16).extractLsb' 0 2).toNat = 3 := by
    simp only [opcode, BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero, Nat.reducePow] at key ⊢
    omega
  simp only [isWide, beq_iff_eq]
  exact BitVec.eq_of_toNat_eq e

end RvLift.Isa
