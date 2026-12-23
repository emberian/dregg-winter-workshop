-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Slot
import PanZk.Zkvm.SbpfChipletSound.Budget
import PanZk.Zkvm.SbpfChipletSound.Alu
import PanZk.Zkvm.SbpfChipletSound.Shift
import PanZk.Zkvm.SbpfChipletSound.Mul
import PanZk.Zkvm.SbpfChipletSound.Endian
import PanZk.Zkvm.SbpfChipletSound.Branch
import PanZk.Zkvm.SbpfChipletSound.Mem
import PanZk.Zkvm.SbpfChipletSound.MemSplit

/-!
# `PanZk.Zkvm.SbpfChipletSound.Step`: a lane of the book is a step of the word machine

`book_step`: an execution of `callBook` that stands at a slot, from inputs that stand for a state `s`, decodes
the instruction there and performs `SbpfWordSem.exec`: it goes on, with less fuel, from inputs that stand for
the next state, or it ends with the record of the state an `exit` leaves.

The families' contracts are about one lane; `steps_to` turns the step a lane ends with into the next
execution. An unaligned or read-only access is two lanes, the second in `R_13` or `R_14`.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets (tick rAlu rShift rMul rDiv rBranch rCall rMem rEndian rSys rMemSplit rRodata aluProg
  shiftProg mulProg divProg branchProg callProg memProg endianProg memSplitProg rodataProg)
open PanZk.Zkvm.SbpfChipletDecode
open PanZk.Zkvm.SbpfSyscalls
open PanZk.Zkvm.SbpfCallRegions
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfZkExec (sbpfCfgCell)
open PanZk.Zkvm.SbpfWordSem

set_option autoImplicit false
set_option maxRecDepth 4000

/-! ## Lanes -/

variable {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {cfg : Cfg} {sc : SysCfg} {ro m₀ : Bytes}
  {tapeEnd ret : Word} {loc : Loc} {x : In} {s : SbpfWordSem.St} {tape : List CallRecord} {code : Word → Word}

/-- The state at the slot in cell `next`. -/
def nextIn (mem : Heap) (x : In) (next units : Word) (regs : Nat → Word) (opPtr frame : Word) : In :=
  { cell := next, units, regs, frame, opPtr, cfg := x.cfg, d := (mem next).1, imm := (mem next).2 }

/-- What `RunsTo.inv` says of a log. -/
abbrev LogOk (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (log : List (Query × Reply)) : Prop :=
  ∀ q ∈ log, EnvLogOk mem sponge (Enters b mem sponge K) q ∧ CallGood K q

/-- **The step a lane ends with is the next execution.** -/
theorem steps_to {next units : Word} {regs : Nat → Word} {opPtr frame : Word} {log : List (Query × Reply)}
    (hl : LogOk b mem sponge K log) (h : StepsTo x next units regs opPtr frame ret log) :
    RunsAt b mem sponge K (nextIn mem x next units regs opPtr frame) ret := by
  obtain ⟨pre, cell, r, fuel, rfl, hret⟩ := h
  have h1 : cell = [(mem next).1, (mem next).2] := (hl (.read next, cell) (by simp)).1.1
  subst h1
  obtain ⟨⟨_, h2⟩, _, h3⟩ := hl (.call _ _ _ _ _, r) (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h4 := h2 _ rfl
  rw [h3] at h4
  refine ⟨rfl, ?_⟩
  rw [hret]
  exact RunsTo.of_call h4

theorem hands_to {r : Nat} {log : List (Query × Reply)} (hx : mem x.cell = (x.d, x.imm))
    (hl : LogOk b mem sponge K log) (h : HandsTo x r ret log) :
    RunsTo b mem sponge K (BitVec.ofNat 64 r) x.cell x.units x.carry ret := by
  obtain ⟨pre, cell, rp, fuel, rfl, hret⟩ := h
  have h1 : cell = [(mem x.cell).1, (mem x.cell).2] := (hl (.read x.cell, cell) (by simp)).1.1
  subst h1
  obtain ⟨⟨_, h2⟩, _, h3⟩ := hl (.call _ _ _ _ _, rp) (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h4 := h2 _ rfl
  rw [h3] at h4
  rw [hret]
  have h5 := RunsTo.of_call h4
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h5
  rw [hx] at h5
  exact h5

/-- The lane of a family's region. -/
theorem lane_of {r : Nat} {name : String} {p : SemM (W .u64)} (hb : IsRegion b (SbpfChiplets.src r name p))
    (h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 r) x.cell x.units x.carry ret) :
    ∃ (fuel : Word) (rs : List Reply), (evalSrc (SbpfChiplets.src r name p) x.cell x.units fuel x.carry rs).ret = ret ∧
      (evalSrc (SbpfChiplets.src r name p) x.cell x.units fuel x.carry rs).status = 0#64 ∧
      LogOk b mem sponge K (evalSrc (SbpfChiplets.src r name p) x.cell x.units fuel x.carry rs).log := by
  rw [← (regionC_id r name SbpfChiplets.ncarry p).1] at h
  obtain ⟨_, fi, rs, _, h1, h2, h3⟩ := RunsTo.inv hb h
  exact ⟨fi, rs, h1, h2, h3⟩

theorem writes_run {r : Nat} {name : String} {p : SemM (W .u64)} {Res : In → Word → Prop}
    (hb : IsRegion b (SbpfChiplets.src r name p)) (hw : Writes (SbpfChiplets.src r name p) 6 Res)
    (h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 r) x.cell x.units x.carry ret) (h6 : x.idx 6 ≤ 10) (h10 : x.idx 10 ≤ 11) :
    ∃ v, Res x v ∧ RunsAt b mem sponge K
      (nextIn mem x (x.d >>> 32) (x.units + tick) (fun i => if i = x.idx 6 then v else x.regs i) x.opPtr x.frame) ret := by
  obtain ⟨fuel, rs, h1, h2, h3⟩ := lane_of hb h
  obtain ⟨v, hv, hst⟩ := hw x fuel rs (by omega) h10 h6 h2
  rw [h1] at hst
  exact ⟨v, hv, steps_to h3 hst⟩

/-! ## The regions of a book -/

/-- A book whose instructions run on the regions of `PanZk.Zkvm.SbpfChiplets`, `PanZk.Zkvm.SbpfSyscalls` and
`PanZk.Zkvm.SbpfCallRegions`. Its call region is `callProgOf cellOf`, and `Target mem x t p` what that region knows of the
cell `t` it finds for a CALLX to slot `p`. -/
class ExecBook (b : SemBook) where
  callName : String
  cellOf : SbpfChiplets.St → W .mask → W .u64 → W .u64 → SemM (W .u64)
  Target : Heap → In → Word → Word → Prop
  rule : ∀ (mem : Heap) (sponge : SpongeRel) (x : In), CellRule mem sponge x cellOf (Target mem x)
  alu : IsRegion b (SbpfChiplets.src rAlu "sbpf_alu" aluProg)
  shift : IsRegion b (SbpfChiplets.src rShift "sbpf_shift" shiftProg)
  call : IsRegion b (SbpfChiplets.src rCall callName (SbpfChiplets.callProgOf cellOf))
  mul : IsRegion b (SbpfChiplets.src rMul "sbpf_mul" mulProg)
  mem : IsRegion b (SbpfChiplets.src rMem "sbpf_mem" memProg)
  branch : IsRegion b (SbpfChiplets.src rBranch "sbpf_branch" branchProg)
  div : IsRegion b (SbpfChiplets.src rDiv "sbpf_div" divProg)
  endian : IsRegion b (SbpfChiplets.src rEndian "sbpf_endian" endianProg)
  split : IsRegion b (SbpfChiplets.src rMemSplit "sbpf_mem_split" memSplitProg)
  rodata : IsRegion b (SbpfChiplets.src rRodata "sbpf_rodata" rodataProg)
  sys : ∀ s ∈ sysSrcs, IsRegion b s
  recs : ∀ s ∈ recSrcs, IsRegion b s
  /-- No region has the number `31`. -/
  none : b.srcs.all (fun s => BitVec.ofNat 64 s.regionId != 31#64) = true

theorem family {r : Nat} {name : String} {p : SemM (W .u64)} (h : SbpfChiplets.src r name p ∈ SbpfChiplets.sbpfBook.srcs) :
    IsRegion callBook (SbpfChiplets.src r name p) :=
  isRegion_of_mem callBook_checks.2.1 (List.mem_append_left _ (List.mem_append_left _ h))

theorem reg_call : IsRegion callBook (SbpfChiplets.src rCall "sbpf_call" (SbpfChiplets.callProgOf fun _ _ dec pc => (dec +w pc))) :=
  family (p := callProg) (by simp [SbpfChiplets.sbpfBook])

instance : ExecBook callBook where
  callName := "sbpf_call"
  cellOf := fun _ _ dec pc => (dec +w pc)
  Target := fun mem x t p => t = (mem x.cfg).1 + p
  rule := wholeCell_rule
  alu := family (by simp [SbpfChiplets.sbpfBook])
  shift := family (by simp [SbpfChiplets.sbpfBook])
  call := reg_call
  mul := family (by simp [SbpfChiplets.sbpfBook])
  mem := family (by simp [SbpfChiplets.sbpfBook])
  branch := family (by simp [SbpfChiplets.sbpfBook])
  div := family (by simp [SbpfChiplets.sbpfBook])
  endian := family (by simp [SbpfChiplets.sbpfBook])
  split := family (by simp [SbpfChiplets.sbpfBook])
  rodata := family (by simp [SbpfChiplets.sbpfBook])
  sys := callBook_regions.1
  recs := callBook_regions.2
  none := by decide +kernel

/-- What a step needs of a decoded table: a cell that stands for a slot and names a region is the slot's, the cell after
it stands for the next slot, and what the call region finds for a slot stands for it. -/
structure Decoded (b : SemBook) [ExecBook b] (mem : Heap) (cfg : Cfg) (code : Word → Word) (loc : Loc) : Prop where
  slot : ∀ c p, loc.At c p → p < cfg.numSlots → (mem c).1 >>> 1 &&& 31#64 ≠ 31#64 →
    ∃ raw2 : Word, (kindOf cfg.ver (fields (code p)).opc = some .lddw → p + 1#64 < cfg.numSlots → raw2 = code (p + 1#64)) ∧
      SlotIs cfg.ver (code p) raw2 p cfg.numSlots loc (mem c).1 (mem c).2
  next : ∀ c p, loc.At c p → p < cfg.numSlots → (mem c).1 >>> 1 &&& 31#64 ≠ 31#64 → p + 1#64 < cfg.numSlots →
    loc.At (c + 1#64) (p + 1#64)
  target : ∀ (x : In) (t p : Word), mem x.cfg = (loc.dec, cfg.numSlots) → ExecBook.Target b mem x t p → p < cfg.numSlots → loc.At t p

/-- A table with every slot's cell, in order. -/
theorem decoded_whole {mem : Heap} {cfg : Cfg} {code : Word → Word} {dec : Word} (h : SlotsAt mem cfg code dec)
    (hb : dec.toNat + cfg.numSlots.toNat < 2 ^ 32) : Decoded callBook mem cfg code (.whole dec) where
  slot := by
    rintro c p rfl hp hr
    obtain ⟨raw2, h1, h2⟩ := h p hp
    exact ⟨raw2, fun _ => h1, slot_is hb hp h2 hr⟩
  next := by
    rintro c p rfl _ _ _
    exact BitVec.add_assoc ..
  target := by
    intro x t p hx ht _
    have ht : t = (mem x.cfg).1 + p := ht
    rw [hx] at ht; exact ht

/-! ## The arithmetic families -/

variable [ExecBook b]

/-- An ALU operation at its width. -/
def evalAlu (ver : Version) (is32 : Bool) (op : AluOp) (isImm : Bool) (a y : Word) : Option Word :=
  if is32 then evalAlu32 ver op isImm a y else evalAlu64 ver op isImm a y

/-- The immediate as the decoder hands it to the lane. -/
def laneY (ver : Version) (is32 isImm : Bool) (op : AluOp) (y : Word) : Word :=
  if isImm then
    (if op = .neg then 0#64 else if op = .hor64 then zext32 y <<< 32
      else if (aluFamily ver op is32 isImm).testBit 32 then zext32 y else y)
  else y

/-- **The four arithmetic regions compute the word machine's operations.** -/
theorem alu_run {is32 isImm : Bool} {op : AluOp} {y : Word} (hok : aluOk cfg.ver is32 isImm op = true)
    (hfl : ∀ i, 14 ≤ i → i ≤ 20 → x.d.getLsbD i = (BitVec.ofNat 64 (aluFamily cfg.ver op is32 isImm)).getLsbD i)
    (hy : x.opd 10 = laneY cfg.ver is32 isImm op y) (h6 : x.idx 6 ≤ 10) (h10 : x.idx 10 ≤ 11)
    (h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 (aluRegion op)) x.cell x.units x.carry ret) :
    ∃ v, evalAlu cfg.ver is32 op isImm (x.opd 6) y = some v ∧ RunsAt b mem sponge K
      (nextIn mem x (x.d >>> 32) (x.units + tick) (fun i => if i = x.idx 6 then v else x.regs i) x.opPtr x.frame) ret := by
  generalize hver : cfg.ver = ver at *
  have both : aluRegion op = rAlu → ¬(x.d.getLsbD 14 = true ∧ x.d.getLsbD 15 = true) := by
    rw [hfl 14 (by decide) (by decide), hfl 15 (by decide) (by decide)]
    cases op <;> intro hr <;> first
      | exact absurd hr (by decide)
      | (cases ver <;> cases is32 <;> cases isImm <;> decide)
  have R1 : aluRegion op = rAlu → ∃ v, v = aluVal (BitVec.ofNat 64 (aluFamily ver op is32 isImm)) (x.opd 6) (x.opd 10) ∧
      RunsAt b mem sponge K (nextIn mem x (x.d >>> 32) (x.units + tick) (fun i => if i = x.idx 6 then v else x.regs i)
        x.opPtr x.frame) ret := by
    intro hr
    rw [hr] at h
    obtain ⟨v, hv, hrun⟩ := writes_run (ExecBook.alu (b := b)) alu_writes h h6 h10
    exact ⟨v, by rw [hv (both hr), aluVal_congr hfl], hrun⟩
  have R2 : aluRegion op = rShift → ∃ v, v = shiftVal (BitVec.ofNat 64 (aluFamily ver op is32 isImm)) (x.opd 6) (x.opd 10) ∧
      RunsAt b mem sponge K (nextIn mem x (x.d >>> 32) (x.units + tick) (fun i => if i = x.idx 6 then v else x.regs i)
        x.opPtr x.frame) ret := by
    intro hr
    rw [hr] at h
    obtain ⟨v, hv, hrun⟩ := writes_run (ExecBook.shift (b := b)) shift_writes h h6 h10
    exact ⟨v, by rw [hv, shiftVal_congr fun i h1 h2 => hfl i h1 (by omega)], hrun⟩
  have R4 : aluRegion op = rMul → ∃ v, v = mulVal (BitVec.ofNat 64 (aluFamily ver op is32 isImm)) (x.opd 6) (x.opd 10) ∧
      RunsAt b mem sponge K (nextIn mem x (x.d >>> 32) (x.units + tick) (fun i => if i = x.idx 6 then v else x.regs i)
        x.opPtr x.frame) ret := by
    intro hr
    rw [hr] at h
    obtain ⟨v, hv, hrun⟩ := writes_run (ExecBook.mul (b := b)) mul_writes h h6 h10
    exact ⟨v, by rw [hv, mulVal_congr fun i h1 h2 => hfl i (by omega) (by omega)], hrun⟩
  have plain : (aluFamily ver op is32 isImm).testBit 32 = false → op ≠ .neg → op ≠ .hor64 → x.opd 10 = y := by
    intro h1 h2 h3
    rw [hy]; unfold laneY
    rw [h1]; simp [h2, h3]
  unfold evalAlu
  by_cases hdiv : op ∈ [AluOp.div, .mod, .sdiv, .smod]
  · have hr : aluRegion op = rDiv := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdiv
      rcases hdiv with e | e | e | e <;> subst e <;> rfl
    rw [hr] at h
    obtain ⟨v, hv, hrun⟩ := writes_run (ExecBook.div (b := b)) (div_writes_eval ver op is32 isImm hdiv) h h6 h10
    refine ⟨v, hv y (fun i h1 h2 => hfl i h1 (by omega)) ?_, hrun⟩
    rw [hy]; unfold laneY slotOpd
    have hf : isImm = false → (aluFamily ver op is32 isImm).testBit 32 = false := by
      intro e; subst e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdiv
      rcases hdiv with e | e | e | e <;> subst e <;> cases ver <;> cases is32 <;> decide
    cases isImm
    · rw [hf rfl]; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hdiv
      rcases hdiv with e | e | e | e <;> subst e <;> rfl
  have bit32 : op ≠ .uhmul → (aluFamily ver op is32 isImm).testBit 32 = false := by
    intro hu
    cases op <;> first
      | exact absurd rfl hu
      | exact absurd (by decide) hdiv
      | (cases ver <;> cases is32 <;> cases isImm <;> decide)
  cases op with
  | add | sub | or | and | xor | mov =>
    obtain ⟨v, hv, hrun⟩ := R1 rfl
    rw [plain (bit32 (by decide)) (by decide) (by decide)] at hv
    refine ⟨v, ?_, hrun⟩
    cases is32
    · rw [ite_eq_right (by decide), alu64_eval _ _ _ _ _ (by decide), hv]
    · rw [ite_eq_left rfl, alu32_eval _ _ _ _ _ (by decide), hv]
  | lsh | rsh | arsh =>
    obtain ⟨v, hv, hrun⟩ := R2 rfl
    rw [plain (bit32 (by decide)) (by decide) (by decide)] at hv
    refine ⟨v, ?_, hrun⟩
    cases is32
    · rw [ite_eq_right (by decide), shift64_eval _ _ _ _ _ (by decide), hv]
    · rw [ite_eq_left rfl, shift32_eval _ _ _ _ _ (by decide), hv]
  | neg =>
    obtain ⟨v, hv, hrun⟩ := R1 rfl
    cases isImm with
    | false => exact absurd hok (by cases ver <;> cases is32 <;> decide)
    | true =>
      rw [hy, show laneY ver is32 true .neg y = 0#64 from rfl] at hv
      refine ⟨v, ?_, hrun⟩
      obtain ⟨e1, e2, _⟩ := neg_hor_eval ver (x.opd 6) y
      cases is32
      · rw [ite_eq_right (by decide), e1, hv]
      · rw [ite_eq_left rfl, e2, hv]
  | hor64 =>
    obtain ⟨v, hv, hrun⟩ := R1 rfl
    cases isImm with
    | false => exact absurd hok (by cases ver <;> cases is32 <;> decide)
    | true =>
      cases is32 with
      | true => exact absurd hok (by cases ver <;> decide)
      | false =>
        rw [hy, show laneY ver false true .hor64 y = zext32 y <<< 32 from rfl] at hv
        exact ⟨v, by rw [ite_eq_right (by decide), (neg_hor_eval ver (x.opd 6) y).2.2, hv], hrun⟩
  | mul =>
    obtain ⟨v, hv, hrun⟩ := R4 rfl
    rw [plain (bit32 (by decide)) (by decide) (by decide)] at hv
    refine ⟨v, ?_, hrun⟩
    cases is32
    · rw [ite_eq_right (by decide), mul64_eval, hv]
    · rw [ite_eq_left rfl, mul32_eval, hv]
  | uhmul =>
    obtain ⟨v, hv, hrun⟩ := R4 rfl
    cases is32 with
    | true => exact absurd hok (by cases ver <;> cases isImm <;> decide)
    | false =>
      have hu : x.opd 10 = uImm isImm y := by
        rw [hy]
        cases isImm with
        | false => rfl
        | true => cases ver <;> first | rfl | exact absurd hok (by decide)
      rw [hu] at hv
      exact ⟨v, by rw [ite_eq_right (by decide), uhmul_eval, hv], hrun⟩
  | shmul =>
    obtain ⟨v, hv, hrun⟩ := R4 rfl
    rw [plain (bit32 (by decide)) (by decide) (by decide)] at hv
    cases is32 with
    | true => exact absurd hok (by cases ver <;> cases isImm <;> decide)
    | false => exact ⟨v, by rw [ite_eq_right (by decide), shmul_eval, hv], hrun⟩
  | div | mod | sdiv | smod => exact absurd (by decide) hdiv

/-! ## A step from its parts -/

/-- The run stands at the slot of `x`, whose inputs stand for the state `s`. -/
structure Ctx (mem : Heap) (cfg : Cfg) (sc : SysCfg) (ro m₀ : Bytes) (tapeEnd : Word) (loc : Loc) (x : In) (s : SbpfWordSem.St)
    (tape : List CallRecord) : Prop where
  env : SysEnv mem cfg sc ro x.cfg
  st : StAt mem cfg loc x s
  cu : s.cu.toNat + 1 < 2 ^ 32
  ram : RamAt mem cfg m₀ (mem (x.cfg + 2#64)).2 x.opPtr s.mem
  tape : TapeAt mem tapeEnd x.cfg tape
  cell : mem x.cell = (x.d, x.imm)
  next : s.pc + 1#64 < cfg.numSlots → loc.At (x.cell + 1#64) (s.pc + 1#64)

/-- The run goes on from the state the instruction `i` leaves. -/
def Goes (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (cfg : Cfg) (sc : SysCfg) (ro m₀ : Bytes) (tapeEnd : Word) (loc : Loc)
    (code : Word → Word) (x : In) (s : SbpfWordSem.St) (tape : List CallRecord) (ret : Word) (i : Insn) : Prop :=
  ∃ (s' : SbpfWordSem.St) (x' : In),
    SbpfWordSem.exec cfg ro (tapeSys cfg ro isInvocation (servedSys cfg sc ro) tape.head?) i s = some (.cont s') ∧
    StAt mem cfg loc x' s' ∧ SysEnv mem cfg sc ro x'.cfg ∧ (mem (x'.cfg + 2#64)).2 = (mem (x.cfg + 2#64)).2 ∧
    RamAt mem cfg m₀ (mem (x'.cfg + 2#64)).2 x'.opPtr s'.mem ∧
    TapeAt mem tapeEnd x'.cfg (if atRecorded cfg code isInvocation s then tape.tail else tape) ∧
    RunsAt b mem sponge K x' ret ∧
    s.cu.toNat < s'.cu.toNat ∧ (s'.cu = s.cu + 1#64 ∨ s'.cu.toNat ≤ cfg.budget.toNat)

theorem cu_succ (h : s.cu.toNat + 1 < 2 ^ 32) : s.cu.toNat < (s.cu + 1#64).toNat := by
  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

omit [ExecBook b] in
/-- An instruction that is not a syscall, on the same configuration. -/
theorem goes_plain (c : Ctx mem cfg sc ro m₀ tapeEnd loc x s tape) {i : Insn} {s' : SbpfWordSem.St} {x' : In}
    (hdec : decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64)) = some i) (hi : ∀ h, i ≠ .callSyscall h)
    (hex : SbpfWordSem.exec cfg ro (tapeSys cfg ro isInvocation (servedSys cfg sc ro) tape.head?) i s = some (.cont s'))
    (hst : StAt mem cfg loc x' s') (hcfg : x'.cfg = x.cfg) (hram : RamAt mem cfg m₀ (mem (x.cfg + 2#64)).2 x'.opPtr s'.mem)
    (hrun : RunsAt b mem sponge K x' ret) :
    Goes b mem sponge K cfg sc ro m₀ tapeEnd loc code x s tape ret i := by
  have hc : s'.cu = s.cu + 1#64 := exec_cu hi hex
  refine ⟨s', x', hex, hst, by rw [hcfg]; exact c.env, by rw [hcfg], by rw [hcfg]; exact hram, ?_, hrun,
    by rw [hc]; exact cu_succ c.cu, .inl hc⟩
  have : atRecorded cfg code isInvocation s = false := by
    unfold atRecorded
    rw [hdec]
    cases i with
    | callSyscall h => exact absurd rfl (hi h)
    | _ => rfl
  rw [this, hcfg]
  exact c.tape

/-- Inputs that stand for a state, with the decoded slot read again. -/
theorem stAt_next {x' : In} {s' : SbpfWordSem.St} (h : StAt mem cfg loc x' s') (hc : x'.cfg = x.cfg) :
    StAt mem cfg loc (nextIn mem x x'.cell x'.units x'.regs x'.opPtr x'.frame) s' :=
  { regs := h.regs, units := h.units, cell := h.cell, pc := h.pc, frames := h.frames, slots := by have := h.slots; rw [hc] at this; exact this,
    text := by have := h.text; rw [hc] at this; exact this, bound := h.bound }

theorem units_next (hs : StAt mem cfg loc x s) (hcu : s.cu.toNat + 1 < 2 ^ 32) : zext32 (x.units + tick) = s.cu + 1#64 := by
  rw [units_tick (by rw [hs.units]; exact hcu), hs.units]

/-- The state after a register is written. -/
theorem stAt_write (c : Ctx mem cfg sc ro m₀ tapeEnd loc x s tape) {next v pc' : Word} {dst : Nat} (hn : loc.At next pc')
    (hpc : pc' < cfg.numSlots) (hd : x.idx 6 = dst) :
    StAt mem cfg loc (nextIn mem x next (x.units + tick) (fun i => if i = x.idx 6 then v else x.regs i) x.opPtr x.frame)
      { ({ s with cu := s.cu + 1#64 } : SbpfWordSem.St).setReg dst v with pc := pc' } :=
  { regs := fun j hj => by
      show (if j = x.idx 6 then v else x.regs j) = if j = dst then v else s.regs j
      rw [hd, c.st.regs j hj]
    units := units_next c.st c.cu, cell := hn, pc := hpc, frames := c.st.frames, slots := c.st.slots, text := c.st.text,
    bound := c.st.bound }

/-- The state after a jump. -/
theorem stAt_jump (c : Ctx mem cfg sc ro m₀ tapeEnd loc x s tape) {next pc' : Word} (hn : loc.At next pc')
    (hpc : pc' < cfg.numSlots) :
    StAt mem cfg loc (nextIn mem x next (x.units + tick) x.regs x.opPtr x.frame) { s with cu := s.cu + 1#64, pc := pc' } :=
  { regs := c.st.regs, units := units_next c.st c.cu, cell := hn, pc := hpc, frames := c.st.frames, slots := c.st.slots,
    text := c.st.text, bound := c.st.bound }

theorem opd_reg (hs : StAt mem cfg loc x s) {at_ r : Nat} (h : x.idx at_ = r) (hr : r ≤ 10) : x.opd at_ = s.regs r := by
  unfold In.opd; rw [h, ite_eq_right (by omega), hs.regs r (by omega)]

theorem opd_imm {at_ : Nat} (h : x.idx at_ = 11) : x.opd at_ = x.imm := by unfold In.opd; rw [ite_eq_left h]

/-! ## The instructions by kind -/

/-- What `slot_is` gives of a slot of kind `k`, for the slot the run stands at. -/
structure AtKind (cfg : Cfg) (code : Word → Word) (loc : Loc) (raw2 : Word) (x : In) (s : SbpfWordSem.St) (k : Kind) : Prop where
  kind : kindOf cfg.ver (fields (code s.pc)).opc = some k
  check : k.check cfg.ver = true
  facts : SlotFacts (k.ctl cfg.ver) (code s.pc) raw2 s.pc cfg.numSlots loc x.d
  region : x.d >>> 1 &&& 31#64 = BitVec.ofNat 64 k.region
  imm : x.imm = immD (k.ctl cfg.ver) (code s.pc) raw2
  one : k = .call → (fields (code s.pc)).src = 1
  raw2 : k = .lddw → s.pc + 1#64 < cfg.numSlots → raw2 = code (s.pc + 1#64)

variable {k : Kind} {raw2 : Word}

theorem AtKind.asks (h : AtKind cfg code loc raw2 x s k) : SbpfChipletSound.asks (k.ctl cfg.ver) = k.asks cfg.ver := by
  have := h.check
  unfold Kind.check at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1

theorem AtKind.decode (h : AtKind cfg code loc raw2 x s k) :
    decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64)) =
      k.build cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64)) (fields (code s.pc)) := by
  rw [decode_kind, h.kind]; rfl

theorem flags_of {a c : Word} (h : ((List.range 7).all fun i => a.getLsbD (14 + i) == c.getLsbD (14 + i)) = true) (i : Nat)
    (h1 : 14 ≤ i) (h2 : i ≤ 20) : a.getLsbD i = c.getLsbD i := by
  have := List.all_eq_true.1 h (i - 14) (List.mem_range.2 (by omega))
  rwa [show 14 + (i - 14) = i by omega, beq_iff_eq] at this

/-- The conclusion for a slot whose instruction goes on. -/
abbrev GoesAt (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (cfg : Cfg) (sc : SysCfg) (ro m₀ : Bytes) (tapeEnd : Word) (loc : Loc)
    (code : Word → Word) (x : In) (s : SbpfWordSem.St) (tape : List CallRecord) (ret : Word) : Prop :=
  ∃ i, SbpfWordSem.decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64)) = some i ∧
    Goes b mem sponge K cfg sc ro m₀ tapeEnd loc code x s tape ret i

theorem step_alu {is32 isImm : Bool} {op : AluOp} (c : Ctx mem cfg sc ro m₀ tapeEnd loc x s tape)
    (a : AtKind cfg code loc raw2 x s (.alu is32 isImm op))
    (h : RunsTo b mem sponge (K + 1) (x.d >>> 1 &&& 31#64) x.cell x.units x.carry ret) :
    GoesAt b mem sponge K cfg sc ro m₀ tapeEnd loc code x s tape ret := by
  have f := a.facts
  have hq := a.asks
  have h6 : x.idx 6 = (fields (code s.pc)).dst := by have := f.a; rw [hq] at this; exact this
  have h10 : x.idx 10 = if isImm then 11 else (fields (code s.pc)).src := by
    have := f.y; rw [hq] at this; rw [show x.idx 10 = _ from this]; cases isImm <;> rfl
  have hnx := f.next (by rw [hq]; rfl)
  have hsucc := f.fall (by rw [hq]; rfl) (by rw [hq]; rfl) (by rw [hq]; rfl)
  rw [hq, ite_eq_right (show ¬ (Kind.asks cfg.ver (.alu is32 isImm op)).iLddw = true from Bool.false_ne_true)] at hsucc
  have hck := a.check
  unfold Kind.check at hck
  simp only [Bool.and_eq_true] at hck
  obtain ⟨_, hok, hall⟩ := hck
  have hfl : ∀ i, 14 ≤ i → i ≤ 20 → x.d.getLsbD i = (BitVec.ofNat 64 (aluFamily cfg.ver op is32 isImm)).getLsbD i :=
    fun i h1 h2 => (f.flag i h1 (by omega)).trans (flags_of hall i h1 h2)
  have hs := f.src
  have hd := f.dst
  rw [a.region] at h
  -- The second operand.
  have hy : x.opd 10 = laneY cfg.ver is32 isImm op
      (if isImm then sext32 (if op = .neg then 0#32 else (fields (code s.pc)).imm) else s.regs (fields (code s.pc)).src) := by
    cases isImm with
    | false => exact opd_reg c.st h10 hs
    | true =>
      rw [opd_imm h10, a.imm, immD_eq, hq]
      unfold laneY Kind.asks
      by_cases h1 : op = .neg
      · subst h1; rfl
      · by_cases h2 : op = .hor64
        · subst h2; rfl
        · simp only [h1, h2, beq_iff_eq, ↓reduceIte, Bool.false_eq_true]
  obtain ⟨v, hv, hrun⟩ := alu_run hok hfl hy (by omega) (by rw [h10]; split <;> omega) h
  rw [opd_reg c.st h6 hd] at hv
  have hst := stAt_write c (v := v) hsucc hnx h6
  have hdec := a.decode
  cases is32 <;> cases isImm <;>
    exact ⟨_, hdec, goes_plain c hdec nofun (congrArg (Option.map _) hv) hst rfl c.ram hrun⟩

theorem step_lddw (c : Ctx mem cfg sc ro m₀ tapeEnd loc x s tape) (a : AtKind cfg code loc raw2 x s .lddw)
    (h : RunsTo b mem sponge (K + 1) (x.d >>> 1 &&& 31#64) x.cell x.units x.carry ret) :
    GoesAt b mem sponge K cfg sc ro m₀ tapeEnd loc code x s tape ret := by
  have f := a.facts
  have hq := a.asks
  have h6 : x.idx 6 = (fields (code s.pc)).dst := by have := f.a; rw [hq] at this; exact this
  have h10 : x.idx 10 = 11 := by have := f.y; rw [hq] at this; exact this
  have hnx := f.next (by rw [hq]; rfl)
  have hsucc := f.fall (by rw [hq]; rfl) (by rw [hq]; rfl) (by rw [hq]; rfl)
  rw [hq, ite_eq_left (show (Kind.asks cfg.ver .lddw).iLddw = true from rfl)] at hsucc
  have hck := a.check
  unfold Kind.check at hck
  simp only [Bool.and_eq_true] at hck
  have hfl : ∀ i, 14 ≤ i → i ≤ 20 → x.d.getLsbD i = (BitVec.ofNat 64 (aluFamily cfg.ver .mov false true)).getLsbD i :=
    fun i h1 h2 => (f.flag i h1 (by omega)).trans (flags_of hck.2 i h1 h2)
  have hd := f.dst
  have h2 := f.lddw (by rw [hq]; rfl)
  rw [a.raw2 rfl hnx] at h2
  rw [a.region] at h
  obtain ⟨v, hv, hrun⟩ := alu_run (is32 := false) (isImm := true) (op := .mov) (y := x.imm) (by cases cfg.ver <;> decide) hfl
    (by rw [opd_imm h10]; cases cfg.ver <;> rfl) (by omega) (by omega) h
  obtain rfl : x.imm = v := Option.some.inj hv
  have hi : x.imm = lddwImm (code s.pc) (code (s.pc + 1#64)) := by rw [a.imm, immD_eq, hq, a.raw2 rfl hnx]; rfl
  have hn2 := f.next2 (by rw [hq]; rfl) (by rw [hq]; rfl)
  have hst := stAt_write c (v := x.imm) hsucc hn2 h6
  have hdec : SbpfWordSem.decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64)) =
      some (.lddw (fields (code s.pc)).dst x.imm) := by
    rw [a.decode, hi]; exact ite_eq_left ⟨hnx, h2⟩
  exact ⟨_, hdec, goes_plain c hdec nofun rfl hst rfl c.ram hrun⟩

theorem step_endian {big : Bool} (c : Ctx mem cfg sc ro m₀ tapeEnd loc x s tape) (a : AtKind cfg code loc raw2 x s (.endian big))
    (h : RunsTo b mem sponge (K + 1) (x.d >>> 1 &&& 31#64) x.cell x.units x.carry ret) :
    GoesAt b mem sponge K cfg sc ro m₀ tapeEnd loc code x s tape ret := by
  have f := a.facts
  have hq := a.asks
  have h6 : x.idx 6 = (fields (code s.pc)).dst := by have := f.a; rw [hq] at this; exact this
  have h10 : x.idx 10 = (fields (code s.pc)).dst := by have := f.y; rw [hq] at this; exact this
  have hnx := f.next (by rw [hq]; rfl)
  have hsucc := f.fall (by rw [hq]; rfl) (by rw [hq]; rfl) (by rw [hq]; rfl)
  rw [hq, ite_eq_right (show ¬ (Kind.asks cfg.ver (.endian big)).iLddw = true from Bool.false_ne_true)] at hsucc
  have hck := a.check
  unfold Kind.check at hck
  simp only [Bool.and_eq_true, beq_iff_eq] at hck
  have hd := f.dst
  rw [a.region] at h
  obtain ⟨v, ⟨e, hb, hi, hv⟩, hrun⟩ := writes_run (ExecBook.endian (b := b)) endian_writes_eval h (by omega) (by omega)
  rw [f.flag 14 (by decide) (by decide), hck.2] at hb
  rw [opd_reg c.st h6 hd] at hv
  have him : x.imm = (fields (code s.pc)).imm.setWidth 64 := by rw [a.imm, immD_eq, hq, ← zext32_sext32]; rfl
  have key : ∀ lit : BitVec 32, lit.setWidth 64 = x.imm → (fields (code s.pc)).imm = lit := fun lit e => by
    rw [him] at e
    have := congrArg (fun v : Word => v.setWidth 32) e
    simpa using this.symm
  have hdec : SbpfWordSem.decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64)) =
      some (.endian e (fields (code s.pc)).dst) := by
    rw [a.decode]
    unfold Kind.build
    cases e <;> first
      | rw [key 16#32 hi]
      | rw [key 32#32 hi]
      | rw [key 64#32 hi]
    all_goals (subst hb; rfl)
  subst hv
  have hst := stAt_write c (v := evalEndian e (s.regs (fields (code s.pc)).dst)) hsucc hnx h6
  exact ⟨_, hdec, goes_plain c hdec nofun rfl hst rfl c.ram hrun⟩

/-- **`R_8`**: a branch goes to its target or on. -/
theorem branch_run (h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 rBranch) x.cell x.units x.carry ret)
    (h6 : x.idx 6 ≤ 11) (h10 : x.idx 10 ≤ 11) :
    RunsAt b mem sponge K (nextIn mem x (if takenVal x.d (x.opd 6) (x.opd 10) then x.d >>> 32 else x.cell + 1#64)
      (x.units + tick) x.regs x.opPtr x.frame) ret := by
  obtain ⟨fuel, rs, h1, h2, h3⟩ := lane_of (ExecBook.branch (b := b)) h
  have hst := branch_steps x fuel rs h6 h10 h2
  rw [h1] at hst
  exact steps_to h3 hst

theorem step_ja (c : Ctx mem cfg sc ro m₀ tapeEnd loc x s tape) (a : AtKind cfg code loc raw2 x s .ja)
    (h : RunsTo b mem sponge (K + 1) (x.d >>> 1 &&& 31#64) x.cell x.units x.carry ret) :
    GoesAt b mem sponge K cfg sc ro m₀ tapeEnd loc code x s tape ret := by
  have f := a.facts
  have hq := a.asks
  have h6 : x.idx 6 = 11 := by have := f.a; rw [hq] at this; exact this
  have h10 : x.idx 10 = 11 := by have := f.y; rw [hq] at this; exact this
  have hj := f.jump (by rw [hq]; rfl)
  have hsucc := f.succ (by rw [hq]; rfl) (by rw [hq]; rfl)
  rw [hq] at hj hsucc
  rw [a.region] at h
  have hrun := branch_run h (by omega) (by omega)
  rw [opd_imm h6, opd_imm h10, takenVal_congr f.bit0 (fun i h1 h2 => f.flag i h1 (by omega)),
    show Kind.ctl cfg.ver .ja = BitVec.ofNat 64 (ctlOfInsn cfg.ver (.ja 0#16)) from rfl, ja_eval, ite_eq_left rfl] at hrun
  exact ⟨_, a.decode, goes_plain c a.decode nofun rfl (stAt_jump c hsucc hj) rfl c.ram hrun⟩

theorem step_jcc {is32 isImm : Bool} {cond : JmpCond} (c : Ctx mem cfg sc ro m₀ tapeEnd loc x s tape)
    (a : AtKind cfg code loc raw2 x s (.jcc is32 isImm cond))
    (h : RunsTo b mem sponge (K + 1) (x.d >>> 1 &&& 31#64) x.cell x.units x.carry ret) :
    GoesAt b mem sponge K cfg sc ro m₀ tapeEnd loc code x s tape ret := by
  have f := a.facts
  have hq := a.asks
  have hs := f.src
  have hd := f.dst
  have hnx := f.next (by rw [hq]; rfl)
  have hj := f.jump (by rw [hq]; rfl)
  have hsucc := f.succ (by rw [hq]; rfl) (by rw [hq]; rfl)
  rw [hq] at hj hsucc
  rw [a.region] at h
  let y := if isImm then sext32 (fields (code s.pc)).imm else s.regs (fields (code s.pc)).src
  have him : x.imm = sext32 (fields (code s.pc)).imm := by rw [a.imm, immD_eq, hq]; rfl
  have ha := f.a
  have hy := f.y
  rw [hq] at ha hy
  replace ha : x.idx 6 = if ((condFamily cond).2 && isImm) = true then 11
    else if ((condFamily cond).2 && !isImm) = true then (fields (code s.pc)).src else (fields (code s.pc)).dst := ha
  replace hy : x.idx 10 = if (!(condFamily cond).2 && isImm) = true then 11
    else if (!(condFamily cond).2 && !isImm) = true then (fields (code s.pc)).src else (fields (code s.pc)).dst := hy
  have ops : (x.idx 6 ≤ 11 ∧ x.idx 10 ≤ 11) ∧ x.opd 6 = (laneOpds cond (s.regs (fields (code s.pc)).dst) y).1 ∧
      x.opd 10 = (laneOpds cond (s.regs (fields (code s.pc)).dst) y).2 := by
    unfold laneOpds
    cases hsw : (condFamily cond).2 <;> cases isImm <;> rw [hsw] at ha hy <;>
      simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at ha hy ⊢
    · exact ⟨by omega, opd_reg c.st ha hd, opd_reg c.st hy hs⟩
    · exact ⟨by omega, opd_reg c.st ha hd, (opd_imm hy).trans him⟩
    · exact ⟨by omega, opd_reg c.st ha hs, opd_reg c.st hy hd⟩
    · exact ⟨by omega, (opd_imm ha).trans him, opd_reg c.st hy hd⟩
  obtain ⟨⟨b6, b10⟩, o6, o10⟩ := ops
  have hrun := branch_run h b6 b10
  obtain ⟨e1, e2, e3, e4⟩ := jcc_eval cfg.ver cond 0 0 0#16 0#32 (s.regs (fields (code s.pc)).dst) y
  have htk : takenVal x.d (x.opd 6) (x.opd 10) =
      if is32 then evalJcc32 cond (s.regs (fields (code s.pc)).dst) y else evalJcc64 cond (s.regs (fields (code s.pc)).dst) y := by
    rw [takenVal_congr f.bit0 (fun i h1 h2 => f.flag i h1 (by omega)), o6, o10]
    cases is32 <;> cases isImm
    · exact e2
    · exact e1
    · exact e4
    · exact e3
  have hcell := c.next hnx
  rw [htk] at hrun
  have hdec := a.decode
  generalize ht : (if is32 then evalJcc32 cond (s.regs (fields (code s.pc)).dst) y
    else evalJcc64 cond (s.regs (fields (code s.pc)).dst) y) = t at hrun
  have hst : StAt mem cfg loc (nextIn mem x (if t then x.d >>> 32 else x.cell + 1#64) (x.units + tick) x.regs x.opPtr x.frame)
      { s with cu := s.cu + 1#64, pc := if t then s.pc + 1#64 + sext16 (fields (code s.pc)).off else s.pc + 1#64 } := by
    cases t
    · exact stAt_jump c hcell hnx
    · exact stAt_jump c hsucc hj
  subst ht
  cases is32 <;> cases isImm <;> exact ⟨_, hdec, goes_plain c hdec nofun rfl hst rfl c.ram hrun⟩

/-! ## Calls and returns -/

/-- The record a run ends with, and the state an `exit` leaves. -/
def Ends (mem : Heap) (cfg : Cfg) (sc : SysCfg) (ro : Bytes) (x : In) (s : SbpfWordSem.St) (tape : List CallRecord) (ret : Word)
    (i : Insn) : Prop :=
  ∃ s' : SbpfWordSem.St,
    SbpfWordSem.exec cfg ro (tapeSys cfg ro isInvocation (servedSys cfg sc ro) tape.head?) i s = some (.exit s') ∧
    s'.mem = s.mem ∧ s'.cu = s.cu + 1#64 ∧ rec4 mem ret = (s'.regs 0, s'.cu, x.opPtr, x.cfg)

theorem step_call (c : Ctx mem cfg sc ro m₀ tapeEnd loc x s tape) (h0 : (mem 0#64).2.toNat < 2 ^ 32)
    (htarget : ∀ t p, ExecBook.Target b mem x t p → p < cfg.numSlots → loc.At t p) {i : Insn}
    (hdec : decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64)) = some i) (hi : CallAt cfg loc x s i)
    (h6 : x.idx 6 ≤ 11) (h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 rCall) x.cell x.units x.carry ret) :
    Goes b mem sponge K cfg sc ro m₀ tapeEnd loc code x s tape ret i ∨ Ends mem cfg sc ro x s tape ret i := by
  obtain ⟨fuel, rs, h1, h2, h3⟩ := lane_of (ExecBook.call (b := b)) h
  have hns : ∀ k, i ≠ .callSyscall k := by
    intro k e
    subst e
    exact hi.2.2
  have hc := call_exec ro (tapeSys cfg ro isInvocation (servedSys cfg sc ro) tape.head?) x
    (ExecBook.rule (b := b) mem sponge x) htarget c.next fuel rs h0 c.st c.cu hi h6 h2
    (fun q hq => (h3 q hq).1.1)
  dsimp only at hc
  rw [h1] at hc
  rcases hc with ⟨s', x', e, hst, hcfg, hop, _, hs⟩ | ⟨s', e, hr⟩
  · refine .inl (goes_plain c hdec hns e (stAt_next hst hcfg) rfl ?_ (steps_to h3 hs))
    have hm : s'.mem = s.mem := by
      cases i with
      | callImm t =>
        have e : (if t < cfg.numSlots ∧ s.frames.length + 1 < maxCallDepth then
          some (Out.cont (pushFrame cfg { s with cu := s.cu + 1#64 } (s.pc + 1#64) t)) else none) = some (.cont s') := e
        split at e
        · cases e; rfl
        · cases e
      | callReg r =>
        have e : (if s.frames.length + 1 < maxCallDepth ∧ cfg.textVaddr ≤ s.regs r ∧ (s.regs r - cfg.textVaddr) >>> 3 < cfg.numSlots then
          some (Out.cont (pushFrame cfg { s with cu := s.cu + 1#64 } (s.pc + 1#64) ((s.regs r - cfg.textVaddr) >>> 3))) else none) =
            some (.cont s') := e
        split at e
        · cases e; rfl
        · cases e
      | exit =>
        obtain ⟨regs, pc, cu, frames, m, rd, rp⟩ := s
        cases frames with
        | nil => cases e
        | cons f rest => cases e; rfl
      | _ => exact absurd hi.2.2 id
    show RamAt mem cfg m₀ _ x'.opPtr s'.mem
    rw [hop, hm]
    exact c.ram
  · refine .inr ⟨s', e, ?_, exec_cu hns e, hr⟩
    cases i with
    | exit =>
      obtain ⟨regs, pc, cu, frames, m, rd, rp⟩ := s
      cases frames with
      | nil => cases e; rfl
      | cons f rest => cases e
    | callImm t =>
      have e : (if t < cfg.numSlots ∧ s.frames.length + 1 < maxCallDepth then
        some (Out.cont (pushFrame cfg { s with cu := s.cu + 1#64 } (s.pc + 1#64) t)) else none) = some (.exit s') := e
      split at e <;> cases e
    | callReg r =>
      have e : (if s.frames.length + 1 < maxCallDepth ∧ cfg.textVaddr ≤ s.regs r ∧ (s.regs r - cfg.textVaddr) >>> 3 < cfg.numSlots then
        some (Out.cont (pushFrame cfg { s with cu := s.cu + 1#64 } (s.pc + 1#64) ((s.regs r - cfg.textVaddr) >>> 3))) else none) =
          some (.exit s') := e
      split at e <;> cases e
    | _ => exact absurd hi.2.2 id

/-- What the three slots of `R_3` hold. -/
theorem call_at (hb : k = .call ∨ k = .callx ∨ k = .exit) (a : AtKind cfg code loc raw2 x s k) :
    ∃ i, decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64)) = some i ∧ CallAt cfg loc x s i ∧ x.idx 6 ≤ 11 := by
  have f := a.facts
  have hq := a.asks
  have hs := f.src
  have hd := f.dst
  have ha := f.a
  replace ha : x.idx 6 = _ := ha
  have flag : ∀ {i : Insn}, BitVec.ofNat 64 (ctlOfInsn cfg.ver i) = k.ctl cfg.ver →
      x.d.getLsbD 14 = (BitVec.ofNat 64 (ctlOfInsn cfg.ver i)).getLsbD 14 ∧
        x.d.getLsbD 15 = (BitVec.ofNat 64 (ctlOfInsn cfg.ver i)).getLsbD 15 := fun e => by
    rw [e]; exact ⟨f.flag 14 (by decide) (by decide), f.flag 15 (by decide) (by decide)⟩
  rw [a.decode]
  rcases hb with rfl | rfl | rfl
  · have h1 := a.one rfl
    have hj := f.jump (by rw [hq]; rfl)
    have hsucc := f.succ (by rw [hq]; rfl) (by rw [hq]; rfl)
    have hnx := f.next (by rw [hq]; rfl)
    rw [hq] at hj hsucc ha
    refine ⟨.callImm (s.pc + 1#64 + sext32 (fields (code s.pc)).imm), ?_, ⟨(flag rfl).1, (flag rfl).2, hsucc, hj, hnx⟩, ?_⟩
    · unfold Kind.build
      dsimp only
      rw [ite_eq_left h1]
      exact ite_eq_left hj
    · rw [show x.idx 6 = (fields (code s.pc)).dst from ha]; omega
  · have hnx := f.next (by rw [hq]; rfl)
    have hlow := f.below (by rw [hq]; rfl)
    have hir := f.immReg
    rw [hq] at ha hlow hir
    replace ha : x.idx 6 = if cfg.ver.callxUsesSrc = true then (fields (code s.pc)).src
      else if (!cfg.ver.callxUsesDst && !cfg.ver.callxUsesSrc) = true then (fields (code s.pc)).imm.toNat % 16
      else (fields (code s.pc)).dst := ha
    replace hlow : (if cfg.ver.callxUsesSrc = true then (fields (code s.pc)).src
      else if (!cfg.ver.callxUsesDst && !cfg.ver.callxUsesSrc) = true then (fields (code s.pc)).imm.toNat % 16
      else (fields (code s.pc)).dst) < 10 := hlow
    replace hir : (!cfg.ver.callxUsesDst && !cfg.ver.callxUsesSrc) = true → (fields (code s.pc)).imm < 16#32 := hir
    have hi16 : (fields (code s.pc)).imm < 16#32 → (fields (code s.pc)).imm.toNat % 16 = (fields (code s.pc)).imm.toNat := fun h =>
      Nat.mod_eq_of_lt h
    unfold Kind.build
    dsimp only
    cases h1 : cfg.ver.callxUsesDst
    · cases h2 : cfg.ver.callxUsesSrc
      · rw [h1, h2] at ha hlow hir
        have hlt := hir rfl
        simp only [Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at ha hlow ⊢
        rw [hi16 hlt] at ha hlow
        exact ⟨_, ite_eq_left hlt, ⟨(flag rfl).1, (flag rfl).2, ha, by omega, hnx⟩, by omega⟩
      · rw [h1, h2] at ha hlow
        simp only [Bool.false_eq_true, ↓reduceIte] at ha hlow ⊢
        exact ⟨_, rfl, ⟨(flag rfl).1, (flag rfl).2, ha, by omega, hnx⟩, by omega⟩
    · have h2 : cfg.ver.callxUsesSrc = false := by revert h1; cases cfg.ver <;> decide
      rw [h1, h2] at ha hlow
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ha hlow ⊢
      exact ⟨_, rfl, ⟨(flag rfl).1, (flag rfl).2, ha, by omega, hnx⟩, by omega⟩
  · rw [hq] at ha
    exact ⟨.exit, rfl, ⟨(flag rfl).1, (flag rfl).2, trivial⟩, by rw [show x.idx 6 = (fields (code s.pc)).dst from ha]; omega⟩

/-! ## Syscalls -/

theorem step_sys (c : Ctx mem cfg sc ro m₀ tapeEnd loc x s tape) (small : ∀ r ∈ tape, r.Small) {hash : BitVec 32}
    (hdec : decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64)) = some (.callSyscall hash))
    (himm : x.imm = hash.setWidth 64) (hsucc : loc.At (x.d >>> 32) (s.pc + 1#64)) (hnx : s.pc + 1#64 < cfg.numSlots)
    (h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 rSys) x.cell x.units x.carry ret) :
    Goes b mem sponge K cfg sc ro m₀ tapeEnd loc code x s tape ret (.callSyscall hash) := by
  have R := And.intro (ExecBook.sys (b := b)) (ExecBook.recs (b := b))
  obtain ⟨s', x', rest, e, ht, hne, hst, henv, _, hbase, hram, htp, hrun⟩ := syscall_exec (R.1 _ (.head _)) (R.1 _ (.tail _ (.head _)))
    (R.1 _ (.tail _ (.tail _ (.head _)))) (R.1 _ (.tail _ (.tail _ (.tail _ (.head _))))) (R.2 _ (.head _)) (R.2 _ (.tail _ (.head _)))
    (R.2 _ (.tail _ (.tail _ (.head _)))) (R.2 _ (.tail _ (.tail _ (.tail _ (.head _))))) c.env c.st c.cu c.ram himm hsucc hnx c.tape small h
  obtain ⟨u1, u2⟩ := served_cu c.cu e
  refine ⟨s', x', e, hst, henv, hbase, hram, ?_, hrun, u1, .inr u2⟩
  have hat : atRecorded cfg code isInvocation s = isInvocation hash := by unfold atRecorded; rw [hdec]
  rw [hat]
  cases hi : isInvocation hash with
  | false => rw [hi] at ht; rw [ite_eq_right (by decide), ht]; exact htp
  | true =>
    rw [hi, ite_eq_left rfl] at ht
    rw [ite_eq_left rfl]
    cases tape with
    | nil => exact absurd rfl (hne hi)
    | cons r t =>
      obtain rfl : t = rest := by simpa using ht
      exact htp

/-! ## Words of the record table -/

/-- Eight bytes are the word they spell. -/
theorem word_of_bytes {m : Bytes} {A v : Word} (h : ∀ k < 8, (v >>> (8 * k)).setWidth 8 = m (A + BitVec.ofNat 64 k)) :
    readLE m A 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_readLE, ← h (i / 8) (by omega), BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    show 8 * (i / 8) + i % 8 = i by omega]
  simp [hi, show i % 8 < 8 by omega]

theorem alignW_aligned (a : Word) : alignW (alignW a) = alignW a := by
  have := alignW_add_small a (k := 0) (by decide)
  rwa [BitVec.add_zero] at this

theorem alignW_bit0 (a : Word) : (alignW a).getLsbD 0 = false := by
  unfold alignW; rw [BitVec.getLsbD_and, show (~~~7#64 : Word).getLsbD 0 = false by decide, Bool.and_false]

/-- The address of a byte is its word's and its place there. -/
theorem byte_split (a : Word) : ∃ k < 8, a = alignW a + BitVec.ofNat 64 k ∧ k = a.toNat % 8 := by
  refine ⟨a.toNat % 8, by omega, ?_, rfl⟩
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  rw [BitVec.toNat_add, alignW_toNat, BitVec.toNat_ofNat]; omega

/-- Writing a whole aligned word touches no other. -/
theorem write_other (m : Bytes) (A v a : Word) (h : alignW a ≠ alignW A) : writeLE m (alignW A) 8 v a = m a := by
  apply writeLE_of_ge
  refine Decidable.byContradiction fun hlt => h ?_
  have : a = alignW A + BitVec.ofNat 64 (a - alignW A).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [this, alignW_add_small _ (by omega)]

/-- **A record of a whole aligned word.** -/
theorem ram_word {recBase own va old after : Word} {m : Bytes} (hf : Fits cfg) (hr : RamAt mem cfg m₀ recBase own m)
    (ha : Access mem recBase own (alignW va) old after) :
    (ramOk cfg (alignW va) 8 = true ∧ old = readLE m (alignW va) 8) ∧
      RamAt mem cfg m₀ recBase (own + 2#64) (writeLE m (alignW va) 8 after) := by
  obtain ⟨h1, h2, h3⟩ := hr.access hf ha
  have hlen : keyLen cfg (alignW va) = 8 := by unfold keyLen; rw [ite_eq_right (by rw [alignW_bit0]; decide)]
  unfold KeyOk at h1
  rw [ite_eq_right (by rw [alignW_bit0]; decide)] at h1
  unfold Holds8 at h2 h3
  rw [hlen, alignW_aligned] at h2 h3
  exact ⟨⟨h1.2, (word_of_bytes h2).symm⟩, h3 _ (fun a h => write_other m va after a h)
    (fun k hk => (writeLE_at m _ after 8 k hk (by omega)).symm)⟩

/-! ## The memory families -/

/-- What the slots of `R_5` hold. -/
theorem mem_at (hb : (∃ w, k = .ldx w) ∨ (∃ w, k = .stx w) ∨ ∃ w, k = .stImm w) (a : AtKind cfg code loc raw2 x s k) :
    ∃ i w st, decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64)) = some i ∧ memKind i = some (w, st) ∧
      MemAt cfg x s i := by
  have f := a.facts
  have hq := a.asks
  have hs := f.src
  have hd := f.dst
  have ha := f.a
  have hy := f.y
  rw [hq] at ha hy
  have fl : ∀ j, 14 ≤ j → j ≤ 17 → x.d.getLsbD j = (k.ctl cfg.ver).getLsbD j := fun j h1 h2 => f.flag j h1 (by omega)
  rcases hb with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact ⟨_, _, _, a.decode, rfl, fl, f.next (by rw [hq]; rfl), f.off (by rw [hq]; rfl), ha, hs, hy, hd⟩
  · exact ⟨_, _, _, a.decode, rfl, fl, f.next (by rw [hq]; rfl), f.off (by rw [hq]; rfl), ha, hd, hy, hs⟩
  · exact ⟨_, _, _, a.decode, rfl, fl, f.next (by rw [hq]; rfl), f.off (by rw [hq]; rfl), ha, hd, hy,
      by rw [a.imm, immD_eq, hq]; rfl⟩

theorem memKind_not_sys {i : Insn} {w : MemWidth} {st : Bool} (h : memKind i = some (w, st)) : ∀ k, i ≠ .callSyscall k := by
  intro k e; subst e; cases h

/-- The operand indices and the width of a memory slot. -/
theorem mem_idx {i : Insn} {w : MemWidth} {st : Bool} (hk : memKind i = some (w, st)) (hi : MemAt cfg x s i) :
    x.idx 6 ≤ 11 ∧ x.idx 10 ≤ 11 ∧ (x.d.getLsbD 17 = false → x.idx 10 ≤ 10) ∧ WidthAt x.d w ∧ x.d.getLsbD 17 = st := by
  obtain ⟨hf, _, hi⟩ := hi
  obtain ⟨f14, f15, f16, f17⟩ := mem_flags cfg.ver hk
  rw [← hf 14 (by decide) (by decide)] at f14
  rw [← hf 15 (by decide) (by decide)] at f15
  rw [← hf 16 (by decide) (by decide)] at f16
  rw [← hf 17 (by decide) (by decide)] at f17
  rw [f17]
  cases i <;> simp only [memKind, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hk <;> obtain ⟨rfl, rfl⟩ := hk <;>
    refine ⟨by omega, by omega, fun h => ?_, .of_bits f14 f15 f16, rfl⟩ <;> first | exact absurd h (by decide) | omega

/-- `R_14` refuses a store. -/
theorem rodata_refuses (x : In) (fuel : Word) (rs : List Reply) (h6 : x.idx 6 ≤ 11) (h10 : x.idx 10 ≤ 11)
    (hok : (evalSrc (SbpfChiplets.src rRodata "sbpf_rodata" rodataProg) x.cell x.units fuel x.carry rs).status = 0#64) :
    x.d.getLsbD 17 = false := by
  refine (SemM.evalSrcC_wp rRodata "sbpf_rodata" 1 SbpfChiplets.ncarry rodataProg x.cell x.units fuel x.carry rfl rs
    (fun _ _ => x.d.getLsbD 17 = false) ?_ hok).2
  intro V es h0 h1 hc _
  have h := holds_of_carry h0 h1 hc
  unfold rodataProg
  rw [stateW_eq, sem_pure_bind]
  have hdid : V st₀.d.id = x.d := h.d
  have bd : st₀.d.id < 18 := by decide
  refine (wp_idxBits (by decide) (show _ < 3 + SbpfChiplets.ncarry by decide)).step ?_
  intro bi n1 e1 _ ⟨a1, _, c1, _, v1⟩
  rw [hdid] at v1
  have a1 : 19 < n1 := a1
  refine (wp_idxBits (by decide) (by omega)).step ?_
  intro ai n2 e2 _ ⟨a2, _, c2, _, v2⟩
  rw [hdid] at v2
  refine (wp_operand h (by omega) h6 c2 v2).step ?_
  intro base n3 e3 _ ⟨a3, c3, _, _⟩
  refine (wp_operand h (by omega) h10 (fun i => Nat.lt_trans (c1 i) (by omega)) v1).step ?_
  intro y n4 e4 _ ⟨a4, c4, _, _⟩
  refine (wp_flagW (by decide) (by omega)).step ?_
  intro f n5 e5 _ ⟨a5, c5, _, v5⟩
  refine (wp_notW c5).step ?_
  intro nf n6 e6 _ ⟨a6, c6, _, v6⟩
  refine (wp_requireW c6).step ?_
  intro _ n7 e7 _ ⟨_, _, v7⟩
  have hb := v7 rfl
  rw [v6, v5, hdid] at hb
  refine ⟨fun _ _ _ _ _ => ?_⟩
  cases hz : x.d.getLsbD 17
  · rfl
  · rw [hz] at hb; exact absurd hb (by decide)

/-- The read-only load, at `R_14`. -/
theorem step_rodata (c : Ctx mem cfg sc ro m₀ tapeEnd loc x s tape) {i : Insn} {w : MemWidth} {st : Bool}
    (hdec : decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64)) = some i) (hk : memKind i = some (w, st))
    (hi : MemAt cfg x s i) (h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 rRodata) x.cell x.units x.carry ret) :
    Goes b mem sponge K cfg sc ro m₀ tapeEnd loc code x s tape ret i := by
  obtain ⟨fuel, rs, h1, h2, h3⟩ := lane_of (ExecBook.rodata (b := b)) h
  obtain ⟨g1, g2, _, g4, g5⟩ := mem_idx hk hi
  have hz := rodata_refuses x fuel rs g1 g2 h2
  rw [hz] at g5
  subst g5
  cases i <;> simp only [memKind, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at hk
  obtain ⟨rfl, _⟩ := hk
  obtain ⟨_, hnx, ho, k1, k2, k3, k4⟩ := hi
  obtain ⟨s', x', e, hst, hm, hcfg, hop, _, hs⟩ := rodata_exec (tapeSys cfg ro isInvocation (servedSys cfg sc ro) tape.head?) x fuel rs
    c.st c.next c.cu c.env.ro ⟨g4, k1, k3, ho, k2, k4, hnx⟩ h2 (fun q hq => (h3 q hq).1.1)
  rw [h1] at hs
  refine goes_plain c hdec nofun e (stAt_next hst hcfg) rfl ?_ (steps_to h3 hs)
  show RamAt mem cfg m₀ _ x'.opPtr s'.mem
  rw [hop, hm]
  exact c.ram

/-- What a memory instruction does to the bytes, `W`: nothing, or its write. It looks at no byte outside the
access, so memories that agree there give the same step. -/
theorem exec_mem_congr {i : Insn} {w : MemWidth} {st : Bool} (hk : memKind i = some (w, st)) (hi : MemAt cfg x s i)
    (hs : StAt mem cfg loc x s) (sys : Sys) (hram : ramOk cfg (memVa x) w.bytes = true) {m : Bytes}
    (hm : ∀ j < w.bytes, m (memVa x + BitVec.ofNat 64 j) = s.mem (memVa x + BitVec.ofNat 64 j)) {t : SbpfWordSem.St}
    (h : SbpfWordSem.exec cfg ro sys i { s with mem := m } = some (.cont t)) :
    ∃ W : Bytes → Bytes, (∀ p q a, p a = q a → W p a = W q a) ∧
      (∀ p a, (∀ j < w.bytes, a ≠ memVa x + BitVec.ofNat 64 j) → W p a = p a) ∧ t.mem = W m ∧
      SbpfWordSem.exec cfg ro sys i s = some (.cont { t with mem := W s.mem }) := by
  have wr : ∀ v : Word, (∀ p q a, p a = q a → writeLE p (memVa x) w.bytes v a = writeLE q (memVa x) w.bytes v a) ∧
      (∀ p a, (∀ j < w.bytes, a ≠ memVa x + BitVec.ofNat 64 j) → writeLE p (memVa x) w.bytes v a = p a) := by
    intro v
    refine ⟨fun p q a e => ?_, fun p a ha => writeLE_of_ge _ _ _ _ _ (Nat.le_of_not_lt fun hlt => ?_)⟩
    · unfold writeLE; split
      · rfl
      · exact e
    · refine ha _ hlt ?_
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  replace hi := hi.2.2
  cases i <;> simp only [memKind, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hk <;> obtain ⟨rfl, rfl⟩ := hk
  · rename_i w dst sr off
    obtain ⟨ho, h6, h6', _, _⟩ := hi
    have hva : memVa x = s.regs sr + sext16 off := by unfold memVa; rw [ho, opd_reg hs h6 h6']
    refine ⟨id, fun _ _ _ e => e, fun _ _ _ => rfl, ?_⟩
    change ((load cfg m ro w (s.regs sr + sext16 off)).map _) = _ at h
    rw [← hva] at h
    unfold load at h
    rw [ite_eq_left hram] at h
    cases h
    refine ⟨rfl, ?_⟩
    show ((load cfg s.mem ro w (s.regs sr + sext16 off)).map _) = _
    rw [← hva]
    unfold load
    rw [ite_eq_left hram, readLE_congr m s.mem _ _ hm]
    rfl
  · rename_i w dst sr off
    obtain ⟨ho, h6, h6', _, _⟩ := hi
    have hva : memVa x = s.regs dst + sext16 off := by unfold memVa; rw [ho, opd_reg hs h6 h6']
    refine ⟨fun p => writeLE p (memVa x) w.bytes (s.regs sr), (wr _).1, (wr _).2, ?_⟩
    change ((store cfg m w (s.regs dst + sext16 off) (s.regs sr)).map _) = _ at h
    rw [← hva] at h
    unfold store at h
    rw [ite_eq_left hram] at h
    cases h
    refine ⟨rfl, ?_⟩
    show ((store cfg s.mem w (s.regs dst + sext16 off) (s.regs sr)).map _) = _
    rw [← hva]
    unfold store
    rw [ite_eq_left hram]
    rfl
  · rename_i w dst off imm
    obtain ⟨ho, h6, h6', _, _⟩ := hi
    have hva : memVa x = s.regs dst + sext16 off := by unfold memVa; rw [ho, opd_reg hs h6 h6']
    refine ⟨fun p => writeLE p (memVa x) w.bytes (sext32 imm), (wr _).1, (wr _).2, ?_⟩
    change ((store cfg m w (s.regs dst + sext16 off) (sext32 imm)).map _) = _ at h
    rw [← hva] at h
    unfold store at h
    rw [ite_eq_left hram] at h
    cases h
    refine ⟨rfl, ?_⟩
    show ((store cfg s.mem w (s.regs dst + sext16 off) (sext32 imm)).map _) = _
    rw [← hva]
    unfold store
    rw [ite_eq_left hram]
    rfl

/-- The key of a record whose address is the aligned word `A` with the tag of cell `p`. -/
theorem key_of_tag {A : Word} (p : Word) (hA : alignW A = A) :
    alignW (A ^^^ recTag mem p) = A ∧ (A ^^^ recTag mem p).getLsbD 0 = decide (recTag mem p ≠ 0#64) := by
  have h0 : A.getLsbD 0 = false := by rw [← hA]; exact alignW_bit0 A
  have ht : recTag mem p = 0#64 ∨ recTag mem p = 1#64 := by
    have : (recTag mem p).toNat < 2 := Nat.lt_of_le_of_lt (by unfold recTag; rw [BitVec.toNat_and]; exact Nat.and_le_right) (by decide)
    rcases (by omega : (recTag mem p).toNat = 0 ∨ (recTag mem p).toNat = 1) with h | h
    · exact .inl (BitVec.eq_of_toNat_eq h)
    · exact .inr (BitVec.eq_of_toNat_eq h)
  rcases ht with h | h <;> rw [h]
  · rw [BitVec.xor_zero]; exact ⟨hA, by rw [h0]; decide⟩
  · refine ⟨?_, by rw [BitVec.getLsbD_xor, h0]; decide⟩
    unfold alignW at hA ⊢
    have e : (A ^^^ 1#64) &&& ~~~7#64 = (A &&& ~~~7#64) ^^^ (1#64 &&& ~~~7#64) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
      cases A.getLsbD i <;> cases (1#64 : Word).getLsbD i <;> cases (~~~7#64 : Word).getLsbD i <;> rfl
    rw [e, hA, show (1#64 : Word) &&& ~~~7#64 = 0#64 by decide, BitVec.xor_zero]

/-- What a touched word's key says of it. -/
theorem mapped_of_key {A : Word} {p : Word} (hA : alignW A = A) (h : KeyOk cfg (A ^^^ recTag mem p)) :
    WordMapped cfg A (recTag mem p) ∧ (recTag mem p = 0#64 → keyLen cfg (A ^^^ recTag mem p) = 8) ∧
      (recTag mem p ≠ 0#64 → inputBase.toNat ≤ A.toNat ∧
        keyLen cfg (A ^^^ recTag mem p) = inputBase.toNat + cfg.inputLen.toNat - A.toNat) := by
  obtain ⟨h1, h2⟩ := key_of_tag (mem := mem) p hA
  unfold KeyOk at h
  unfold keyLen
  rw [h1] at h ⊢
  rw [h2] at h ⊢
  by_cases ht : recTag mem p = 0#64
  · rw [ht] at h ⊢
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero] at h ⊢
    exact ⟨.inl ⟨rfl, h.2⟩, fun _ => trivial, fun h => h.elim⟩
  · simp only [ne_eq, ht, not_false_eq_true, decide_true, ↓reduceIte] at h ⊢
    refine ⟨.inr ⟨ht, h.1, ?_⟩, fun h => h.elim, fun _ => ⟨h.1, trivial⟩⟩
    have := A.isLt
    rw [BitVec.toNat_sub]
    omega

/-- **An access over one word or two, at `R_13`.** Beyond the end of the input a record's word and the byte
memory need not agree; the lane is run on the memory that has the records' words, and touches no byte where the
two differ. -/
theorem step_split (c : Ctx mem cfg sc ro m₀ tapeEnd loc x s tape) {i : Insn} {w : MemWidth} {st : Bool}
    (hdec : decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64)) = some i) (hk : memKind i = some (w, st))
    (hi : MemAt cfg x s i) (h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 rMemSplit) x.cell x.units x.carry ret) :
    Goes b mem sponge K cfg sc ro m₀ tapeEnd loc code x s tape ret i := by
  obtain ⟨fuel, rs, h1, h2, h3⟩ := lane_of (ExecBook.split (b := b)) h
  obtain ⟨g1, g2, g3, g4, _⟩ := mem_idx hk hi
  have hrep := fun q hq => (h3 q hq).1.1
  have hf := c.env.fits
  obtain ⟨o0, o1, n0, n1, _, acc0, acc1, hend, _⟩ := split_lane x w fuel rs g1 g2 g3 g4 h2 hrep
  rw [c.env.input] at hend
  generalize hA : alignW (memVa x) = A at *
  have hAA : alignW A = A := by rw [← hA]; exact alignW_aligned _
  have hvaA : A.toNat = (memVa x).toNat - (memVa x).toNat % 8 := by rw [← hA]; exact alignW_toNat _
  have h7 := and7_toNat (memVa x)
  have hB : alignW (A + 8#64) = A + 8#64 := by
    apply BitVec.eq_of_toNat_eq
    have := A.isLt
    have e : (A + 8#64).toNat = (A.toNat + 8) % 2 ^ 64 := by rw [BitVec.toNat_add]; rfl
    rw [alignW_toNat, e]; omega
  have hAB : A + 8#64 ≠ A := fun e => by
    have e := congrArg BitVec.toNat e
    have := A.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at e; omega
  have hw : 1 ≤ w.bytes ∧ w.bytes ≤ 8 := by cases w <;> decide
  have hr : RamAt mem cfg m₀ (memRecBase mem x) x.opPtr s.mem := c.ram
  -- The first word.
  obtain ⟨k0, b0, up0⟩ := hr.access hf acc0
  obtain ⟨m0, l0, l0'⟩ := mapped_of_key hAA k0
  obtain ⟨al0, _⟩ := key_of_tag (mem := mem) x.opPtr hAA
  unfold Holds8 at b0 up0
  rw [al0] at b0 up0
  -- The second.
  have second : Crosses (memVa x) w → KeyOk cfg ((A + 8#64) ^^^ recTag mem (x.opPtr + 2#64)) ∧
      (∀ k < keyLen cfg ((A + 8#64) ^^^ recTag mem (x.opPtr + 2#64)), (o1 >>> (8 * k)).setWidth 8 = s.mem (A + 8#64 + BitVec.ofNat 64 k)) := by
    intro hc
    have r1 := up0 (writeLE s.mem A 8 n0) (fun a ha => by rw [← hAA]; exact write_other _ _ _ _ (by rwa [hAA]))
      (fun k hk => (writeLE_at _ _ _ 8 k (Nat.lt_of_lt_of_le hk (keyLen_le k0)) (by have := keyLen_le k0; omega)).symm)
    obtain ⟨k1, b1, _⟩ := r1.access hf (acc1 hc)
    obtain ⟨al1, _⟩ := key_of_tag (mem := mem) (x.opPtr + 2#64) hB
    refine ⟨k1, fun k hk => ?_⟩
    have := b1 k hk
    rw [al1] at this
    rw [this]
    have hk8 := Nat.lt_of_lt_of_le hk (keyLen_le k1)
    rw [← hAA]
    refine write_other _ _ _ _ ?_
    rw [hAA, ← hB, alignW_add_small _ hk8, hB]; exact hAB
  -- The memory with the records' words.
  let mb : Bytes := if Crosses (memVa x) w then writeLE s.mem (A + 8#64) 8 o1 else s.mem
  let mt : Bytes := writeLE mb A 8 o0
  have mt0 : ∀ k < 8, mt (A + BitVec.ofNat 64 k) = (o0 >>> (8 * k)).setWidth 8 := fun k hk => writeLE_at _ _ _ 8 k hk (by omega)
  have mt1 : Crosses (memVa x) w → ∀ k < 8, mt (A + 8#64 + BitVec.ofNat 64 k) = (o1 >>> (8 * k)).setWidth 8 := fun hc k hk => by
    have : mt (A + 8#64 + BitVec.ofNat 64 k) = mb (A + 8#64 + BitVec.ofNat 64 k) := by
      show writeLE mb A 8 o0 _ = _
      rw [← hAA]
      refine write_other _ _ _ _ ?_
      rw [hAA, ← hB, alignW_add_small _ hk, hB]; exact hAB
    rw [this]
    show (if Crosses (memVa x) w then writeLE s.mem (A + 8#64) 8 o1 else s.mem) _ = _
    rw [ite_eq_left hc]
    exact writeLE_at _ _ _ 8 k hk (by omega)
  have hram := split_ramOk (va := memVa x) (t0 := recTag mem x.opPtr) (t1 := recTag mem (x.opPtr + 2#64)) hf.stack hf.gapped hf.heap
    (by rw [hA]; exact m0) (fun hc => by rw [hA]; exact (mapped_of_key hB (second hc).1).1) hend
  -- No byte of the access is beyond the input.
  have top : ramOk cfg (memVa x) w.bytes = true → (memVa x).toNat + w.bytes < 2 ^ 63 := by
    intro hr
    have e1 : stackBase.toNat = 0x200000000 := rfl
    have e2 : heapBase.toNat = 0x300000000 := rfl
    have e3 : inputBase.toNat = 0x400000000 := rfl
    have f1 := hf.stack; have f2 := hf.heap; have f3 := hf.input
    have := (memVa x).isLt
    simp only [ramOk, inStack, inRegion, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      BitVec.le_def, BitVec.toNat_sub, frameSize] at hr
    rcases hr with (hr | hr) | hr
    · split at hr
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        obtain ⟨q1, ⟨q2, q3⟩, q4⟩ := hr
        replace q3 := of_decide_eq_true q3; replace q4 := of_decide_eq_true q4
        omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        omega
    · omega
    · omega
  have htop := top hram
  have tagged : (recTag mem x.opPtr ≠ 0#64 ∨ (Crosses (memVa x) w ∧ recTag mem (x.opPtr + 2#64) ≠ 0#64)) →
      inputBase.toNat ≤ (memVa x).toNat → (memVa x).toNat + w.bytes ≤ inputBase.toNat + cfg.inputLen.toNat := by
    intro ht hb
    have h := hend ht
    have e3 : inputBase.toNat = 0x400000000 := rfl
    have e4 : (BitVec.ofNat 64 (w.bytes - 1)).toNat = w.bytes - 1 := by rw [BitVec.toNat_ofNat]; omega
    have e5 : (memVa x - inputBase).toNat = (memVa x).toNat - inputBase.toNat := by rw [BitVec.toNat_sub]; omega
    rw [BitVec.toNat_add, e4, e5, Nat.mod_eq_of_lt (by omega)] at h
    omega
  have agree : ∀ j < w.bytes, mt (memVa x + BitVec.ofNat 64 j) = s.mem (memVa x + BitVec.ofNat 64 j) := by
    intro j hj
    have ej : (memVa x + BitVec.ofNat 64 j).toNat = (memVa x).toNat + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    by_cases hin : (memVa x).toNat % 8 + j < 8
    · have e : memVa x + BitVec.ofNat 64 j = A + BitVec.ofNat 64 ((memVa x).toNat % 8 + j) := by
        apply BitVec.eq_of_toNat_eq
        rw [ej, BitVec.toNat_add, BitVec.toNat_ofNat, hvaA]; omega
      rw [e, mt0 _ hin]
      refine b0 _ ?_
      by_cases ht : recTag mem x.opPtr = 0#64
      · rw [l0 ht]; exact hin
      · obtain ⟨l1, l2⟩ := l0' ht
        have := tagged (.inl ht) (by omega)
        rw [l2]; omega
    · have hc : Crosses (memVa x) w := by unfold Crosses; rw [h7]; omega
      obtain ⟨k1, b1⟩ := second hc
      obtain ⟨_, l1, l1'⟩ := mapped_of_key hB k1
      have eB : (A + 8#64).toNat = A.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have e : memVa x + BitVec.ofNat 64 j = A + 8#64 + BitVec.ofNat 64 ((memVa x).toNat % 8 + j - 8) := by
        apply BitVec.eq_of_toNat_eq
        rw [ej, BitVec.toNat_add, BitVec.toNat_ofNat, eB, hvaA]; omega
      rw [e, mt1 hc _ (by omega)]
      refine b1 _ ?_
      by_cases ht : recTag mem (x.opPtr + 2#64) = 0#64
      · rw [l1 ht]; omega
      · obtain ⟨l2, l3⟩ := l1' ht
        have hbase : inputBase.toNat ≤ (memVa x).toNat := by
          have e3 : inputBase.toNat = 0x400000000 := rfl
          by_cases ht0 : recTag mem x.opPtr = 0#64
          · refine Decidable.byContradiction fun hlt => ?_
            -- The access starts below the input and ends in it: no region holds it.
            have e1 : stackBase.toNat = 0x200000000 := rfl
            have e2 : heapBase.toNat = 0x300000000 := rfl
            have f1 := hf.stack; have f2 := hf.heap; have f3 := hf.input; have f4 := hf.gapped
            have := (memVa x).isLt
            have hr := hram
            simp only [ramOk, inStack, inRegion, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              BitVec.le_def, BitVec.toNat_sub, frameSize] at hr
            rcases hr with (hr | hr) | hr
            · split at hr
              · rename_i hg
                have := f4 hg
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
                obtain ⟨q1, ⟨q2, q3⟩, q4⟩ := hr
                replace q3 := of_decide_eq_true q3; replace q4 := of_decide_eq_true q4
                omega
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
                omega
            · omega
            · omega
          · have := (l0' ht0).1; omega
        have := tagged (.inr ⟨hc, ht⟩) hbase
        rw [l3]; omega
  -- The lane, on that memory.
  have hst : StAt mem cfg loc x { s with mem := mt } :=
    { regs := c.st.regs, units := c.st.units, cell := c.st.cell, pc := c.st.pc, frames := c.st.frames, slots := c.st.slots,
      text := c.st.text, bound := c.st.bound }
  have old_eq : ∀ {p u v v' z z' : Word}, Access mem (memRecBase mem x) p u v v' → Access mem (memRecBase mem x) p u z z' → v = z := by
    intro p u v v' z z' ⟨_, q, e1, e2, _⟩ ⟨_, q', e1', e2', _⟩
    rw [e1.trans e1'.symm, e2'] at e2
    exact (Prod.mk.inj e2).2.symm
  obtain ⟨t, x', e, hst', _, _, ham, hcfg, hop, _, hs⟩ := split_exec ro (tapeSys cfg ro isInvocation (servedSys cfg sc ro) tape.head?) x
    fuel rs hst c.next c.cu hk hi hf.stack hf.gapped hf.heap c.env.input
    (fun old after ac => by
      rw [hA] at ac ⊢
      exact ⟨m0, by rw [old_eq ac acc0]; exact word_of_bytes fun k hk => (mt0 k hk).symm⟩)
    (fun hc old after ac => by
      rw [hA] at ac ⊢
      exact ⟨(mapped_of_key hB (second hc).1).1, by rw [old_eq ac (acc1 hc)]; exact word_of_bytes fun k hk => (mt1 hc k hk).symm⟩)
    h2 hrep
  rw [h1] at hs
  obtain ⟨W, W1, W2, hW, e'⟩ := exec_mem_congr hk hi c.st _ hram agree e
  refine goes_plain c hdec (memKind_not_sys hk) e' (stAt_next (s' := { t with mem := W s.mem })
    { regs := hst'.regs, units := hst'.units, cell := hst'.cell, pc := hst'.pc, frames := hst'.frames, slots := hst'.slots,
      text := hst'.text, bound := hst'.bound } hcfg) rfl ?_ (steps_to h3 hs)
  show RamAt mem cfg m₀ (memRecBase mem x) x'.opPtr (W s.mem)
  rw [hop]
  rw [hW] at ham
  -- The records' new words are the memory's.
  have own0 : (mem x.opPtr).2 = n0 := by rw [acc0.1]
  have after0 : ∀ k < 8, W mt (A + BitVec.ofNat 64 k) = (n0 >>> (8 * k)).setWidth 8 := fun k hk => by
    rw [ham]
    unfold afterWords
    dsimp only
    rw [hA, own0]
    split
    · have : writeLE (writeLE mt A 8 n0) (A + 8#64) 8 (mem (x.opPtr + 2#64)).2 (A + BitVec.ofNat 64 k) =
          writeLE mt A 8 n0 (A + BitVec.ofNat 64 k) := by
        rw [← hB]
        refine write_other _ _ _ _ ?_
        rw [← hAA, alignW_add_small _ hk, hAA, hB]; exact fun h => hAB h.symm
      rw [this]; exact writeLE_at _ _ _ 8 k hk (by omega)
    · exact writeLE_at _ _ _ 8 k hk (by omega)
  have after1 : Crosses (memVa x) w → ∀ k < 8, W mt (A + 8#64 + BitVec.ofNat 64 k) = (n1 >>> (8 * k)).setWidth 8 := fun hc k hk => by
    rw [ham]
    unfold afterWords
    dsimp only
    rw [hA, ite_eq_left hc, show (mem (x.opPtr + 2#64)).2 = n1 by rw [(acc1 hc).1]]
    exact writeLE_at _ _ _ 8 k hk (by omega)
  -- Outside the words it touches the memory is as it was.
  have out : ∀ a, alignW a ≠ A → (Crosses (memVa x) w → alignW a ≠ A + 8#64) → W s.mem a = s.mem a := by
    intro a h1 h2
    refine W2 _ _ fun j hj e => ?_
    have ej : a.toNat = (memVa x).toNat + j := by
      rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have ea := alignW_toNat a
    by_cases hin : (memVa x).toNat % 8 + j < 8
    · exact h1 (BitVec.eq_of_toNat_eq (by omega))
    · refine h2 (by unfold Crosses; rw [h7]; omega) (BitVec.eq_of_toNat_eq ?_)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have holds0 : ∀ k < keyLen cfg (A ^^^ recTag mem x.opPtr), (n0 >>> (8 * k)).setWidth 8 = W s.mem (A + BitVec.ofNat 64 k) := by
    intro k hk
    have hk8 := Nat.lt_of_lt_of_le hk (keyLen_le k0)
    rw [← after0 k hk8]
    exact W1 _ _ _ ((mt0 k hk8).trans (b0 k hk))
  by_cases hc : Crosses (memVa x) w
  · rw [ite_eq_left hc]
    obtain ⟨k1, b1⟩ := second hc
    let mi : Bytes := fun a => if alignW a = A then W s.mem a else s.mem a
    have r1 := up0 mi (fun a ha => ite_eq_right ha) (fun k hk => by
      rw [holds0 k hk]
      have hk8 := Nat.lt_of_lt_of_le hk (keyLen_le k0)
      exact (ite_eq_left (by rw [← hAA, alignW_add_small _ hk8, hAA])).symm)
    obtain ⟨_, _, up1⟩ := r1.access hf (acc1 hc)
    obtain ⟨al1, _⟩ := key_of_tag (mem := mem) (x.opPtr + 2#64) hB
    unfold Holds8 at up1
    rw [al1] at up1
    have r2 := up1 (W s.mem) (fun a ha => by
      show _ = if alignW a = A then W s.mem a else s.mem a
      split
      · rfl
      · rename_i h; exact out a h fun _ => ha) (fun k hk => by
      have hk8 := Nat.lt_of_lt_of_le hk (keyLen_le k1)
      rw [← after1 hc k hk8]
      exact W1 _ _ _ ((mt1 hc k hk8).trans (b1 k hk)))
    rw [BitVec.add_assoc] at r2
    exact r2
  · rw [ite_eq_right hc]
    exact up0 (W s.mem) (fun a ha => out a ha fun h => absurd h hc) holds0

omit [ExecBook b] in
theorem goes_mono {K' : Nat} {i : Insn} (h : Goes b mem sponge K cfg sc ro m₀ tapeEnd loc code x s tape ret i) (hK : K ≤ K') :
    Goes b mem sponge K' cfg sc ro m₀ tapeEnd loc code x s tape ret i :=
  let ⟨s', x', h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  ⟨s', x', h1, h2, h3, h4, h5, h6, ⟨h7.1, h7.2.mono hK⟩, h8⟩

theorem step_mem (c : Ctx mem cfg sc ro m₀ tapeEnd loc x s tape) {i : Insn} {w : MemWidth} {st : Bool}
    (hdec : decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64)) = some i) (hk : memKind i = some (w, st))
    (hi : MemAt cfg x s i) (h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 rMem) x.cell x.units x.carry ret) :
    Goes b mem sponge K cfg sc ro m₀ tapeEnd loc code x s tape ret i := by
  obtain ⟨fuel, rs, h1, h2, h3⟩ := lane_of (ExecBook.mem (b := b)) h
  have hr : RamAt mem cfg m₀ (memRecBase mem x) x.opPtr s.mem := c.ram
  have hm := mem_exec ro (tapeSys cfg ro isInvocation (servedSys cfg sc ro) tape.head?) x fuel rs c.st c.next c.cu hk hi
    (fun _ _ ac => (ram_word c.env.fits hr ac).1) h2 (fun q hq => (h3 q hq).1.1)
  dsimp only at hm
  rw [h1] at hm
  rcases hm with ⟨s', x', old, after, e, hst, ac, hm, hcfg, hop, _, hs⟩ | hh
  · refine goes_plain c hdec (memKind_not_sys hk) e (stAt_next hst hcfg) rfl ?_ (steps_to h3 hs)
    show RamAt mem cfg m₀ _ x'.opPtr s'.mem
    rw [hop, hm]
    exact (ram_word c.env.fits hr ac).2
  · have h' := hands_to c.cell h3 hh
    cases K with
    | zero => obtain ⟨_, _, _, hlt, _⟩ := h'; exact absurd hlt (Nat.not_lt_zero _)
    | succ K =>
      split at h'
      · exact goes_mono (step_rodata c hdec hk hi h') (Nat.le_succ K)
      · exact goes_mono (step_split c hdec hk hi h') (Nat.le_succ K)

/-! ## The step -/

/-- No region of the book has the number `31`. -/
theorem no_region (h : RunsTo b mem sponge K 31#64 x.cell x.units x.carry ret) : False := by
  obtain ⟨_, _, _, _, h⟩ := h
  cases h with
  | mk _ calls hr _ =>
    obtain ⟨src, hs, hid, _⟩ := hr
    have := List.all_eq_true.1 (ExecBook.none (b := b)) src hs
    rw [bne_iff_ne] at this
    exact this hid

/-- **A lane of the book is a step of the word machine.** -/
theorem book_step (he : SysEnv mem cfg sc ro x.cfg) (h0 : (mem 0#64).2.toNat < 2 ^ 32) (hslots : Decoded b mem cfg code loc)
    (hs : StAt mem cfg loc x s) (hcu : s.cu.toNat + 1 < 2 ^ 32) (hr : RamAt mem cfg m₀ (mem (x.cfg + 2#64)).2 x.opPtr s.mem)
    (ht : TapeAt mem tapeEnd x.cfg tape) (small : ∀ r ∈ tape, r.Small) (h : RunsAt b mem sponge (K + 1) x ret) :
    ∃ i, decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64)) = some i ∧
      ((∃ (s' : SbpfWordSem.St) (x' : In),
          SbpfWordSem.exec cfg ro (tapeSys cfg ro isInvocation (servedSys cfg sc ro) tape.head?) i s = some (.cont s') ∧
          StAt mem cfg loc x' s' ∧ SysEnv mem cfg sc ro x'.cfg ∧ (mem (x'.cfg + 2#64)).2 = (mem (x.cfg + 2#64)).2 ∧
          RamAt mem cfg m₀ (mem (x'.cfg + 2#64)).2 x'.opPtr s'.mem ∧
          TapeAt mem tapeEnd x'.cfg (if atRecorded cfg code isInvocation s then tape.tail else tape) ∧
          RunsAt b mem sponge K x' ret ∧
          s.cu.toNat < s'.cu.toNat ∧ (s'.cu = s.cu + 1#64 ∨ s'.cu.toNat ≤ cfg.budget.toNat)) ∨
       (∃ s' : SbpfWordSem.St,
          SbpfWordSem.exec cfg ro (tapeSys cfg ro isInvocation (servedSys cfg sc ro) tape.head?) i s = some (.exit s') ∧
          s'.mem = s.mem ∧ s'.cu = s.cu + 1#64 ∧ rec4 mem ret = (s'.regs 0, s'.cu, x.opPtr, x.cfg))) := by
  obtain ⟨hx, hrun⟩ := h
  have hne : x.d >>> 1 &&& 31#64 ≠ 31#64 := fun e => no_region (e ▸ hrun)
  have hne' : (mem x.cell).1 >>> 1 &&& 31#64 ≠ 31#64 := by rw [hx]; exact hne
  have c : Ctx mem cfg sc ro m₀ tapeEnd loc x s tape := ⟨he, hs, hcu, hr, ht, hx, hslots.next _ _ hs.cell hs.pc hne'⟩
  have htarget := fun t p => hslots.target x t p hs.slots
  obtain ⟨raw2, hraw, hcell⟩ := hslots.slot _ _ hs.cell hs.pc hne'
  rw [hx] at hcell
  cases hcell with
  | sys kind src route region hash next succ =>
    rw [region] at hrun
    have hdec : decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64)) = some (.callSyscall (fields (code s.pc)).imm) := by
      rw [decode_kind, kind]
      show (if (fields (code s.pc)).src = 1 then _ else if _ then _ else _) = _
      rw [ite_eq_right src, ite_eq_left route]
    exact ⟨_, hdec, .inl (step_sys c small hdec hash succ next hrun)⟩
  | insn k kind check facts region imm_eq one =>
    have a : AtKind cfg code loc raw2 x s k := ⟨kind, check, facts, region, imm_eq, one, fun e => hraw (e ▸ kind)⟩
    have call (hb : k = .call ∨ k = .callx ∨ k = .exit) (hreg : k.region = rCall) := call_at hb a
    have memory (hb : (∃ w, k = .ldx w) ∨ (∃ w, k = .stx w) ∨ ∃ w, k = .stImm w) (hreg : k.region = rMem) :
        GoesAt b mem sponge K cfg sc ro m₀ tapeEnd loc code x s tape ret := by
      obtain ⟨i, w, st, h1, h2, h3⟩ := mem_at hb a
      rw [region, hreg] at hrun
      exact ⟨i, h1, step_mem c h1 h2 h3 hrun⟩
    cases k with
    | alu is32 isImm op =>
      obtain ⟨i, h1, h2⟩ := step_alu c a hrun
      exact ⟨i, h1, .inl h2⟩
    | endian big =>
      obtain ⟨i, h1, h2⟩ := step_endian c a hrun
      exact ⟨i, h1, .inl h2⟩
    | lddw =>
      obtain ⟨i, h1, h2⟩ := step_lddw c a hrun
      exact ⟨i, h1, .inl h2⟩
    | ldx w =>
      obtain ⟨i, h1, h2⟩ := memory (.inl ⟨w, rfl⟩) rfl
      exact ⟨i, h1, .inl h2⟩
    | stx w =>
      obtain ⟨i, h1, h2⟩ := memory (.inr (.inl ⟨w, rfl⟩)) rfl
      exact ⟨i, h1, .inl h2⟩
    | stImm w =>
      obtain ⟨i, h1, h2⟩ := memory (.inr (.inr ⟨w, rfl⟩)) rfl
      exact ⟨i, h1, .inl h2⟩
    | ja =>
      obtain ⟨i, h1, h2⟩ := step_ja c a hrun
      exact ⟨i, h1, .inl h2⟩
    | jcc is32 isImm cond =>
      obtain ⟨i, h1, h2⟩ := step_jcc c a hrun
      exact ⟨i, h1, .inl h2⟩
    | call =>
      obtain ⟨i, h1, h2, h3⟩ := call (.inl rfl) rfl
      rw [region] at hrun
      exact ⟨i, h1, step_call c h0 htarget h1 h2 h3 hrun⟩
    | callx =>
      obtain ⟨i, h1, h2, h3⟩ := call (.inr (.inl rfl)) rfl
      rw [region] at hrun
      exact ⟨i, h1, step_call c h0 htarget h1 h2 h3 hrun⟩
    | exit =>
      obtain ⟨i, h1, h2, h3⟩ := call (.inr (.inr rfl)) rfl
      rw [region] at hrun
      exact ⟨i, h1, step_call c h0 htarget h1 h2 h3 hrun⟩

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.alu_run
  PanZk.Zkvm.SbpfChipletSound.step_split
  PanZk.Zkvm.SbpfChipletSound.book_step
