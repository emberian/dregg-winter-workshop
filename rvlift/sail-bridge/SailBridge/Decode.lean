import SailBridge.Rtype
import LeanRV64D.DecodeExt

/-!
# The 32-bit decoder against Sail's

`decode_sail` (`SailBridge.DecodeSail`): a word `RvLift.Isa.decode` reads as an instruction `i` other than FENCE is decoded by
Sail's `ext_decode` to `sailOf i`, from every Sail state (M instructions need the M extension on:
`MEnabled`). `decode_fence` (same module): a word it reads as FENCE is Sail's `FENCE` or `FENCE_TSO`.

Sail's `encdec_backwards` is a sequence of fifty stages, `match ← (if test w then some form else none)`:
each stage's test reads the opcode and, for some, funct3, funct7 or a sub-field. The proof
follows our `decode`'s case split, which fixes those fields, and passes each stage with one lemma
(`stage_skip`, `stage_none`, `stage_take`), so no step normalises the rest of the decoder. This module has the forms (`sailOf`), the stage lemmas
and the leaf tactic; `SailBridge.DecodeOp` proves OP and OP-32.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

/-! ## One stage of the decoder -/

theorem stage_skip {α : Type} {c : Bool} {A B : SailM (Option instruction)}
    {f : Option instruction → SailM α} {σ : SState} {r} (h : c = false)
    (k : seq (B >>= f) σ = r) : seq ((if c = true then A else B) >>= f) σ = r := by
  subst h; exact k

theorem stage_none {α : Type} {f : Option instruction → SailM α} {σ : SState} {r}
    (k : seq (f none) σ = r) : seq ((pure none : SailM (Option instruction)) >>= f) σ = r := k

/-- The stage whose test holds: its action returns the form, and decoding ends. -/
theorem stage_take {c : Bool} {A B : SailM (Option instruction)}
    {f : Option instruction → SailM instruction} {σ : SState} {i : instruction} (h : c = true)
    (hA : seq A σ = .ok (some i) σ) (hf : f (some i) = pure i) :
    seq ((if c = true then A else B) >>= f) σ = .ok i σ := by
  subst h
  simp only [ite_true, bind, seq_freeBind, EStateM.bind, hA, hf]; rfl

/-! ## The forms -/

def sailR : ROp → rop
  | .add => .ADD | .sub => .SUB | .sll => .SLL | .slt => .SLT | .sltu => .SLTU
  | .xor => .XOR | .srl => .SRL | .sra => .SRA | .or => .OR | .and => .AND
def sailI : IOp → iop
  | .addi => .ADDI | .slti => .SLTI | .sltiu => .SLTIU | .xori => .XORI | .ori => .ORI | .andi => .ANDI
def sailS : SOp → sop | .slli => .SLLI | .srli => .SRLI | .srai => .SRAI
def sailSW : SOp → sopw | .slli => .SLLIW | .srli => .SRLIW | .srai => .SRAIW
def sailRW : RWOp → ropw
  | .addw => .ADDW | .subw => .SUBW | .sllw => .SLLW | .srlw => .SRLW | .sraw => .SRAW
def sailU : UOp → uop | .lui => .LUI | .auipc => .AUIPC
def sailB : BOp → bop
  | .beq => .BEQ | .bne => .BNE | .blt => .BLT | .bge => .BGE | .bltu => .BLTU | .bgeu => .BGEU
def loadUnsigned : LOp → Bool | .lbu | .lhu | .lwu => true | _ => false
def widthOf : SWidth → Int | .sb => 1 | .sh => 2 | .sw => 4 | .sd => 8
def mulOf : MOp → mul_op
  | .mulh => { result_part := .High, signed_rs1 := .Signed, signed_rs2 := .Signed }
  | .mulhsu => { result_part := .High, signed_rs1 := .Signed, signed_rs2 := .Unsigned }
  | .mulhu => { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }
  | _ => { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }

/-- Sail's register index. -/
abbrev rix (r : Reg) : regidx := .Regidx (rbits r)

/-- Sail's instruction for ours. FENCE's operands (which our decoder drops) are given as zero. -/
def sailOf : Instr → instruction
  | .rtype op rd rs1 rs2 => .RTYPE (rix rs2, rix rs1, rix rd, sailR op)
  | .itype op rd rs1 imm => .ITYPE (imm, rix rs1, rix rd, sailI op)
  | .shiftiop op rd rs1 sh => .SHIFTIOP (sh, rix rs1, rix rd, sailS op)
  | .rtypew op rd rs1 rs2 => .RTYPEW (rix rs2, rix rs1, rix rd, sailRW op)
  | .shiftiwop op rd rs1 sh => .SHIFTIWOP (sh, rix rs1, rix rd, sailSW op)
  | .addiw rd rs1 imm => .ADDIW (imm, rix rs1, rix rd)
  | .utype op rd imm => .UTYPE (imm, rix rd, sailU op)
  | .jal rd imm => .JAL (imm, rix rd)
  | .jalr rd rs1 imm => .JALR (imm, rix rs1, rix rd)
  | .branch op rs1 rs2 imm => .BTYPE (imm, rix rs2, rix rs1, sailB op)
  | .load op rd rs1 imm => .LOAD (imm, rix rs1, rix rd, loadUnsigned op, widthOf op.width)
  | .store op rs1 rs2 imm => .STORE (imm, rix rs2, rix rs1, widthOf op)
  | .mul .div rd rs1 rs2 => .DIV (rix rs2, rix rs1, rix rd, false)
  | .mul .divu rd rs1 rs2 => .DIV (rix rs2, rix rs1, rix rd, true)
  | .mul .rem rd rs1 rs2 => .REM (rix rs2, rix rs1, rix rd, false)
  | .mul .remu rd rs1 rs2 => .REM (rix rs2, rix rs1, rix rd, true)
  | .mul op rd rs1 rs2 => .MUL (rix rs2, rix rs1, rix rd, mulOf op)
  | .mulw .mulw rd rs1 rs2 => .MULW (rix rs2, rix rs1, rix rd)
  | .mulw .divw rd rs1 rs2 => .DIVW (rix rs2, rix rs1, rix rd, false)
  | .mulw .divuw rd rs1 rs2 => .DIVW (rix rs2, rix rs1, rix rd, true)
  | .mulw .remw rd rs1 rs2 => .REMW (rix rs2, rix rs1, rix rd, false)
  | .mulw .remuw rd rs1 rs2 => .REMW (rix rs2, rix rs1, rix rd, true)
  | .fence => .FENCE (0, 0, 0, rix 0, rix 0)
  | .ecall => .ECALL ()
  | .ebreak => .EBREAK ()

/-! ## Fields -/

theorem reg_matches (x : BitVec 5) : encdec_reg_backwards_matches x = true := by
  simp [encdec_reg_backwards_matches, Functions.base_E_enabled, LeanRV64D.not]

theorem reg_backwards (x : BitVec 5) : encdec_reg_backwards x = pure (.Regidx x) := by
  simp [encdec_reg_backwards, Functions.base_E_enabled, Functions.regidx_bit_width, LeanRV64D.not,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

/-- The M extension is on in `σ` (`misa.M = 1`). -/
def MEnabled (σ : SState) : Prop := seq (currentlyEnabled .Ext_M) σ = .ok true σ

/-- A field of a word as Sail reads it, when the whole word is `opc` in its low seven bits. -/
theorem field_sub {w : BitVec 32} {hi lo : Nat} {c : BitVec (hi - lo + 1)} (h : Sail.BitVec.extractLsb w hi lo = c)
    (a b : Nat) (hb : lo ≤ b) (hab : b ≤ a) (ha : a ≤ hi) :
    Sail.BitVec.extractLsb w a b = (Sail.BitVec.extractLsb c (a - lo) (b - lo)).setWidth (a - b + 1) := by
  subst h
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have : i < a - b + 1 := hi'
  simp [this, show i < a - lo - (b - lo) + 1 by omega, show b - lo + i < hi - lo + 1 by omega,
    show lo + (b - lo + i) = b + i by omega]

/-- A test on the low fifteen bits fails when it asks for another opcode. -/
theorem low15_ne {w : BitVec 32} {o : BitVec 7} (hop : Sail.BitVec.extractLsb w 6 0 = o)
    (c : BitVec 15) (hc : ¬ c.extractLsb' 0 7 = o) : (Sail.BitVec.extractLsb w 14 0 = c) = False := by
  refine eq_false fun h => hc ?_
  have := field_sub h 6 0 (by decide) (by decide) (by decide)
  rw [hop] at this; rw [this]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]; simp [hi]

theorem word_ne {w : BitVec 32} {o : BitVec 7} (hop : Sail.BitVec.extractLsb w 6 0 = o)
    (c : BitVec 32) (hc : ¬ Sail.BitVec.extractLsb c 6 0 = o) : (w = c) = False :=
  eq_false fun h => hc (h ▸ hop)

/-! ## The leaf tactic -/

/-- Decide one stage's test from the fields in `ts`. -/
macro "dtest" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (simp +decide [$ts,*, reg_matches, encdec_uop_backwards_matches, encdec_bop_backwards_matches,
      encdec_iop_backwards_matches, encdec_mul_op_backwards_matches, bool_bit_backwards_matches,
      width_enc_backwards_matches]; done))

/-- Pass the stages whose test fails. -/
macro "dskip" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  repeat (refine stage_skip ?_ ?_; (focus dtest [$ts,*]); try refine stage_none ?_))

/-- Pass the failing stages, then take the one that holds and read its operands. -/
macro "dleaf" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  unfold ext_decode encdec_backwards
  dskip [$ts,*]
  refine stage_take ?_ ?_ rfl
  · dtest [$ts,*]
  · simp [$ts,*, reg_backwards, encdec_uop_backwards, encdec_bop_backwards, encdec_iop_backwards,
      encdec_mul_op_backwards, bool_bit_backwards, width_enc_backwards, seq_freeBind, seq_pure, seq_ite, bind,
      EStateM.bind, pure, EStateM.pure, orM, andM, toBool, Sail.ArchSem.FreeM.bind, valid_load_encdec, Functions.xlen,
      sailOf, sailR, sailI, sailS, sailSW, sailRW, sailU, sailB, loadUnsigned, widthOf, LOp.width, mulOf]
    try first | rfl | exact ⟨rfl, rfl⟩ | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, rfl, rfl, rfl⟩))

theorem op_field {w : BitVec 32} {n : Nat} (h : (opcode w).toNat = n) (hn : n < 2 ^ 7) :
    Sail.BitVec.extractLsb w 6 0 = BitVec.ofNat 7 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact h
theorem f3_field {w : BitVec 32} {n : Nat} (h : (funct3 w).toNat = n) (hn : n < 2 ^ 3) :
    Sail.BitVec.extractLsb w 14 12 = BitVec.ofNat 3 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact h
theorem f7_field {w : BitVec 32} {n : Nat} (h : (funct7 w).toNat = n) (hn : n < 2 ^ 7) :
    Sail.BitVec.extractLsb w 31 25 = BitVec.ofNat 7 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact h

/-- The sub-fields of funct3 and funct7 that some stages test. -/
theorem f3_subs {w : BitVec 32} {c : BitVec 3} (h : Sail.BitVec.extractLsb w 14 12 = c) :
    Sail.BitVec.extractLsb w 14 14 = (Sail.BitVec.extractLsb c 2 2).setWidth 1 ∧
    Sail.BitVec.extractLsb w 14 13 = (Sail.BitVec.extractLsb c 2 1).setWidth 2 ∧
    Sail.BitVec.extractLsb w 13 12 = (Sail.BitVec.extractLsb c 1 0).setWidth 2 ∧
    Sail.BitVec.extractLsb w 12 12 = (Sail.BitVec.extractLsb c 0 0).setWidth 1 :=
  ⟨field_sub h 14 14 (by decide) (by decide) (by decide), field_sub h 14 13 (by decide) (by decide) (by decide),
   field_sub h 13 12 (by decide) (by decide) (by decide), field_sub h 12 12 (by decide) (by decide) (by decide)⟩

end RvLift.SailBridge
