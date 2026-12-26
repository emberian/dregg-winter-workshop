import PanZk.Zkvm.Rv64ImGptMmap
import RvLift.Isa.StepLemmas
import RvLift.Arx.Bits
import RvLift.Run.Machine
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-! Compile a block directly from the bytes fetched by the RV64IM runner.
Only aligned 32-bit instructions in the straight-line language are admitted.
The wider constants of `demoStaticBb` remain available in the region IR. -/
namespace PanZk.Zkvm.Rv64ImGptMmap.Decoded
open RvLift.Isa
open PanZk.Compile.TwistRam PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.ZkLean PanZk.ZkLean.SemVmBook

set_option autoImplicit false

def lower : Instr → Option Rv64BbInst
  | .itype .addi d a i => some (.addi d.val a.val (i.signExtend 64))
  | .itype .xori d a i => some (.xori d.val a.val (i.signExtend 64))
  | .itype .andi d a i => some (.andi d.val a.val (i.signExtend 64))
  | .addiw d a i => some (.addiw d.val a.val (i.signExtend 64))
  | .shiftiop .slli d a k => some (.slli d.val a.val k.toNat.toUInt8)
  | .shiftiop .srli d a k => some (.srli d.val a.val k.toNat.toUInt8)
  | .rtype .add d a b => some (.add d.val a.val b.val)
  | .rtype .sub d a b => some (.sub d.val a.val b.val)
  | .rtypew .addw d a b => some (.addw d.val a.val b.val)
  | .mul .mul d a b => some (.mul d.val a.val b.val)
  | _ => none

def block (mem : Mem) : Nat → BitVec 64 → Option (List Rv64BbInst)
  | 0, _ => some []
  | n+1, pc => do
    if !aligned4 pc then none
    let i ← decode (mem.read32 pc)
    return (← lower i) :: (← block mem n (pc + 4))

def Agree (s : State) (regs : Rv64Regs) : Prop :=
  ∀ r : Reg, readReg regs r.val = s.reg r

/-- Populate the machine register file from the region arguments. The
initial memory and streams are unrestricted, and x0 is architectural. -/
theorem initial (s : State) (a b : BitVec 64) :
    Agree { s with x := fun r => initBbRegs a b r.val } (initBbRegs a b) := by
  intro r
  have zr : r.val = 0 ↔ r = 0 := ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
  simp only [State.reg, readReg, Nat.mod_eq_of_lt r.isLt, beq_iff_eq, zr]
  rfl

private theorem write {s : State} {regs : Rv64Regs} (eq : Agree s regs)
    (rd : Reg) (v : BitVec 64) :
    Agree ((s.setReg rd v).nextPc 4) (writeReg regs rd.val v) := by
  intro r
  change _ = (s.setReg rd v).reg r
  rw [reg_setReg]
  by_cases e : r = rd
  · subst r
    by_cases z : rd = 0
    · subst rd
      exact (readReg_writeReg_zero regs v 0).trans (eq 0)
    · rw [readReg_writeReg_same _ _ _ rd.isLt (fun h => z (Fin.ext h)), ite_eq_left ⟨rfl,z⟩]
  · rw [readReg_writeReg_ne _ _ _ _ rd.isLt r.isLt (fun h => e (Fin.ext h)),
        ite_eq_right (fun h => e h.1), eq]

private theorem wordAdd (a b : BitVec 64) :
    Rv64ImGptMmap.sext32 (a+b) = RvLift.Isa.sext32 (lo32 a + lo32 b) := by
  rw [← BitVec.setWidth_add _ _ (by decide), RvLift.Arx.sext_lo]
  rfl

private theorem loImm (i : BitVec 12) : lo32 (i.signExtend 64) = i.signExtend 32 := by
  ext k hk
  simp [lo32, BitVec.getElem_signExtend, show k < 64 by omega]

private theorem shiftAmount (k : BitVec 6) : k.toNat.toUInt8.toNat = k.toNat := by
  have h := k.isLt
  simp [Nat.mod_eq_of_lt (show k.toNat < 256 by omega)]

set_option maxHeartbeats 800000 in
theorem one {s : State} {rs : Rv64Regs} {i : Instr} {b : Rv64BbInst}
    (eq : Agree s rs) (f : Fetched s i) (ok : lower i = some b) :
    Agree (step s) (evalBbInst b rs s.pc).1 ∧ (step s).pc = s.pc + 4 ∧
    (step s).status = .running ∧ (step s).mem = s.mem ∧ (evalBbInst b rs s.pc).2 = s.pc + 4 := by
  rw [step_of_fetched f]
  have next (d : Reg) (v : BitVec 64) :
      ((s.setReg d v).nextPc 4).pc = s.pc + 4 ∧
      ((s.setReg d v).nextPc 4).status = .running ∧
      ((s.setReg d v).nextPc 4).mem = s.mem ∧ s.pc + 4 = s.pc + 4 := by
    simp only [State.setReg, State.nextPc]; split <;> simp [f.1]
  have read : ∀ r : Reg, readReg rs r.val = s.reg r := eq
  unfold lower at ok
  split at ok <;> cases ok
  all_goals
    simp only [evalBbInst, read, wordAdd, shiftAmount, loImm]
    exact ⟨write eq _ _, next _ _⟩

/-- The decoder reads only the initial image. Each successful step preserves it.
The count and the whole architectural register file agree even for writes to x0. -/
theorem runs {n : Nat} {s : State} {rs : Rv64Regs} {bb : List Rv64BbInst}
    (good : s.status = .running) (eq : Agree s rs)
    (ok : block s.mem n s.pc = some bb) (k : Nat) :
    let r := runFrom n k s
    let t := evalBbSteps bb rs s.pc
    r.1 = k+n ∧ r.2.status = .running ∧ r.2.mem = s.mem ∧ r.2.pc = t.2 ∧ Agree r.2 t.1 := by
  induction n generalizing s rs bb k with
  | zero =>
    simp only [block, Option.some.injEq] at ok
    subst bb
    exact ⟨rfl,good,rfl,rfl,eq⟩
  | succ n ih =>
    by_cases align : aligned4 s.pc = true
    · cases dec : decode (s.mem.read32 s.pc) with
      | none => simp [block, align, dec] at ok
      | some i =>
        cases l : lower i with
        | none => simp [block, align, dec, l] at ok
        | some b =>
          cases tail : block s.mem n (s.pc + 4#64) with
          | none => simp [block, align, dec, tail] at ok
          | some bs =>
            simp [block, align, dec, l, tail] at ok
            subst bb
            obtain ⟨e,p,h,m,q⟩ := one eq (i := i) ⟨good, align, dec⟩ l
            have r := ih h e (bb := bs) (by rw [m,p]; exact tail) (k+1)
            simp only [runFrom, good, evalBbSteps, q, p, m, Nat.add_assoc,
              Nat.add_comm 1 n] at r ⊢
            exact r
    · simp [block, align] at ok

/-- The machine and the fused region use the same initial argument registers.
The program bytes are inputs of the checker. No branch, memory operation or
compressed instruction can enter the region through this decoder. -/
theorem compiled_runner (regionId : Nat) (name : String)
    (cache : RvLift.Run.DCache) (s : RvLift.Run.IState) (n : Nat)
    (bb : List Rv64BbInst) (ready : s.abs.status = .running)
    (decoded : block s.abs.mem n s.abs.pc = some bb)
    (heap : Heap) (H : Sponge64)
    (w : Nat → BitVec 64)
    (inputs : Agree s.abs (initBbRegs (w wArg0) (w wArg1)))
    (hsat : (SemReg.compile (SemM.region regionId name 1 (liftRv64BasicBlockToSemDsl s.abs.pc bb))).circuit.Sat w)
    (hen : w wEn = BitVec.allOnes 64)
    (hok : w (SemReg.compile (SemM.region regionId name 1 (liftRv64BasicBlockToSemDsl s.abs.pc bb))).statusWord = 0#64)
    (hArena : ∀ qr ∈ (SemReg.compile (SemM.region regionId name 1 (liftRv64BasicBlockToSemDsl s.abs.pc bb))).effects.filterMap (portQR w),
      ReplyOk heap (fun xs => ∃ u0 u1 u2 u3 u4 u5 u6 u7,
        let o := H (u0, u1, u2, u3, u4, u5, u6, u7)
        xs = [u0, u1, u2, u3, u4, u5, u6, u7, o.1, o.2.1, o.2.2.1, o.2.2.2]) qr) :
    let result := RvLift.Run.runI cache n s
    let reached := result.2.abs
    let ret := w (SemReg.compile (SemM.region regionId name 1
      (liftRv64BasicBlockToSemDsl s.abs.pc bb))).ret0Word
    result.1 = n ∧ reached.status = .running ∧ reached.mem = s.abs.mem ∧
    heap ret = (reached.reg 10, reached.reg 11) ∧
    heap (ret ^^^ 1#64) = (reached.reg 12, reached.pc) := by
  have spec := runs ready inputs decoded 0
  change (run n s.abs).1 = 0+n ∧ (run n s.abs).2.status = .running ∧
    (run n s.abs).2.mem = s.abs.mem ∧
    (run n s.abs).2.pc = (evalBbSteps bb _ s.abs.pc).2 ∧
    Agree (run n s.abs).2 (evalBbSteps bb _ s.abs.pc).1 at spec
  rw [← RvLift.Run.runI_eq cache n s, Nat.zero_add] at spec
  obtain ⟨count,live,mem,pc,regs⟩ := spec
  have fused := liftRv64BasicBlock_refines_steps regionId name s.abs.pc bb
    heap H w hsat hen hok hArena
  refine ⟨count,live,mem,?_,?_⟩
  · exact fused.2.1.trans (Prod.ext (regs 10) (regs 11))
  · exact fused.2.2.trans (Prod.ext (regs 12) pc.symm)

-- ADDI a0,x0,-1 followed by ADDI a1,a0,2. The sign bit matters.
private def image : Mem :=
  Mem.write32 (Mem.write32 (fun _ => 0) 0 0xfff00513) 4 0x00250593

private def start : State := ⟨0, fun _ => 0, image, [], [], .running⟩

set_option maxRecDepth 4096 in
#tooth encoded_pair :
    block image 2 0 = some [.addi 10 0 (-1), .addi 11 10 2] ∧
    (run 2 start).2.reg 10 = -1 ∧ (run 2 start).2.reg 11 = 1 ∧
    (run 2 start).2.pc = 8 ∧
    block (Mem.write32 image 4 0x0000006f) 2 0 = none ∧
    block image 2 2 = none := by decide

#assert_std_axioms initial one runs compiled_runner encoded_pair

end PanZk.Zkvm.Rv64ImGptMmap.Decoded
