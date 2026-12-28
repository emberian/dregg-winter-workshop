-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCommon
import SolanaLift.SolanaSquaredRun
import SolanaLift.SbpfZkExec.Decode
import SolanaLift.SolanaSquaredSbpfFiles
import Dsig.Tactics.StdAxioms

/-!
# The program in a general sBPF evidence receipt

A deployment supplies an ELF accepted by both loaders. Its name covers the key, version,
slot count, entry, read-only length, both sparse tree roots, stack length and text address.
The input size, dictionary, tape and compute charge vary independently at each call.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm Trjitt SolanaLift.Refine SolanaLift.SbpfZkExec SolanaLift.Cpi
open PanZk.Zkvm PanZk.Zkvm.SbpfChipletSound
open PanZk.Zkvm.SolanaSquared.Book (Comp Dg D50 headD50)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence

set_option autoImplicit false

/-- A deployed program. The byte equalities can be checked on a concrete ELF.
All instruction semantics below follow from the verifier in the certificate. -/
structure DeployedSparse (env : ExecEnv) where
  key : Dg
  elf : ByteArray
  rc : RuntimeCertificate env.features elf
  v0 : Bool
  version : rc.image.version = if v0 then .v0 else .v3
  gaps : rc.prog.cfg.enableStackFrameGaps = v0
  code : List Word
  code_eq : code = (List.range (rc.image.text.size / 8)).map fun i =>
    (Sbpf.readU64LE rc.image.text (8 * i)).toBitVec
  code_lt : code.length < 2 ^ 31
  entry : Word
  entry_eq : rc.prog.entryPc = entry.toNat
  entry_lt : entry.toNat < code.length
  ro : SbpfWordSem.ByteList
  ro_lt : ro.length < 2 ^ 31
  ro_size : rc.loaded.rodataSz = ro.length
  ro_bytes : ∀ k, (hk : k < ro.length) →
    ((rc.loaded.image.extract 0 rc.loaded.rodataSz).get! k).toBitVec = ro[k]

structure Call where
  inputLen : Word
  dict : List Touched
  tape : List SbpfWordSem.CallRecord
  cu : Word

def entryRegs : Nat → Word
  | 1 => 0x400000000#64
  | 10 => 0x200001000#64
  | _ => 0#64

namespace DeployedSparse

variable {env : ExecEnv} (d : DeployedSparse env)

/-- The stack allocated by scenarioVm, including its short stack for leaf programs. -/
def stackSize : Nat :=
  if !SbpfFiles.hasCalls d.rc then 4096 else if d.rc.image.version.stackFrameGaps then 131072 else 65536

theorem stack_bounds : d.stackSize ≤ 131072 ∧ d.stackSize % 4096 = 0 := by
  unfold stackSize
  split <;> first | decide | (split <;> decide)

def statement (c : Call) : Stmt where
  ver := if d.v0 then .v0 else .v3
  code := d.code
  entry := d.entry
  ro := d.ro
  textVaddr := d.rc.prog.cfg.textVaddr.toBitVec
  roVaddr := if d.v0 then 0x100000000#64 else 0#64
  gaps := d.v0
  regs := entryRegs
  stackLen := BitVec.ofNat 64 d.stackSize
  heapLen := 32768#64
  inputLen := c.inputLen
  height := 1#64
  dict := c.dict
  tape := c.tape
  exitCode := 0#64
  cuUsed := c.cu
  bus := default

/-- The nine cells of the image, in the order read by programName and programRoot. -/
def image (H : Comp) : List Word :=
  let s := d.statement ⟨0#64, [], [], 0#64⟩
  let roots := SbpfSparseSound.treeTop s (compToH H)
  d.key.words ++ [s.ver.toWord, s.numSlots, s.entry, s.roLen] ++
    (digToDg roots.1).words ++ (digToDg roots.2).words ++ [s.stackLen, s.textVaddr]

theorem image_length (H : Comp) : (d.image H).length = 18 := rfl

def name (H : Comp) : D50 := headD50 (programNameSpec (d.image H))

/-- The two particular preimages of a program/v2 name. -/
def NameClash (H : Comp) (opened : List Word) : Prop :=
  opened.length = 18 ∧ opened ≠ d.image H ∧ headD50 (programNameSpec opened) = d.name H

theorem image_of_name {H : Comp} {opened : List Word} (len : opened.length = 18)
    (named : headD50 (programNameSpec opened) = d.name H) :
    opened = d.image H ∨ d.NameClash H opened :=
  (Classical.em (opened = d.image H)).imp_right fun ne => ⟨len, ne, named⟩

variable (c : Call)

theorem slots : (d.statement c).numSlots.toNat = d.rc.image.text.size / 8 := by
  change (BitVec.ofNat 64 d.code.length).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := d.code_lt; omega), d.code_eq]
  simp

theorem verified : Sbpf.verifyProgramWithConfig (ver (d.statement c).ver) d.rc.image.text
    d.rc.image.entryPc (Sbpf.AgaveConfig.forElf d.rc.image
      (env.features.active .virtual_address_space_adjustments)) = .ok d.rc.prog := by
  have e : ver (d.statement c).ver = d.rc.image.version := by
    rw [d.version]
    dsimp only [statement]
    cases d.v0 <;> rfl
  rw [e]
  exact d.rc.verified

theorem cfgRel : SbpfZkExec.CfgRel ((d.statement c).cfg 200000#64) d.rc.prog := by
  obtain ⟨v, n, sz, _⟩ := verify_facts (cfg := (d.statement c).cfg 200000#64)
    (d.verified c) (d.slots c)
  exact ⟨v, n, sz, rfl, d.rc.progRel.depth, d.rc.progRel.frame, d.gaps⟩

theorem between (small : c.inputLen.toNat < 2 ^ 32) :
    Between ((d.statement c).cfg 200000#64) d.rc.prog.cfg (d.rc.loaded.toProgram env.features).memCfg := by
  obtain ⟨le, mult⟩ := d.stack_bounds
  have stk : (d.statement c).stackLen.toNat = d.stackSize :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega))
  refine ⟨?_, d.gaps, d.rc.progRel.frame, d.rc.progRel.gaps⟩
  refine ⟨?_, by change 200000 < 2 ^ 63; decide, ?_, ?_,
    by change 32768 ≤ 2 ^ 32; decide, Nat.le_of_lt small, ?_⟩
  · change (BitVec.ofNat 64 d.code.length).toNat < _
    rw [BitVec.toNat_ofNat]; have := d.code_lt; omega
  · have bound (g : Bool) : (if g then 2 else 1) * d.stackSize ≤ 2 ^ 32 := by
      cases g <;> simp <;> omega
    dsimp only [Stmt.cfg]
    rw [stk]
    exact bound (d.statement c).gaps
  · intro _
    dsimp only [Stmt.cfg]; rw [stk]; exact mult
  · change (if d.v0 then 0x100000000#64 else 0#64).toNat +
      (BitVec.ofNat 64 d.ro.length).toNat ≤ 0x200000000
    have := d.ro_lt
    split <;> simp only [BitVec.toNat_ofNat] <;> omega

/-- Only an in-bounds second slot can affect decoding, including at the last slot of v0. -/
private theorem decode_eq (pc : Word) (hp : pc.toNat < d.rc.prog.numSlots) :
    let s := d.statement c
    SbpfWordSem.decode s.ver s.numSlots pc (s.codeWord pc) (s.codeWord (pc + 1#64)) =
      SbpfWordSem.decode s.ver s.numSlots pc (slotWord d.rc.image.text pc)
        (slotWord d.rc.image.text (pc + 1#64)) := by
  let s := d.statement c
  have h : ∀ i : Word, i.toNat < s.numSlots.toNat → s.codeWord i = slotWord d.rc.image.text i := by
    intro i hi
    rw [d.slots c] at hi
    change d.code.getD i.toNat 0#64 = _
    rw [d.code_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp [slotWord, Nat.mul_comm]
  have size : d.rc.prog.numSlots = s.numSlots.toNat := (d.cfgRel c).numSlots
  rw [size] at hp
  dsimp only
  rw [h pc hp]
  by_cases hn : pc + 1#64 < s.numSlots
  · rw [h _ hn]
  · have last : ∀ w, SbpfWordSem.decode s.ver s.numSlots pc (slotWord d.rc.image.text pc) w =
        SbpfWordSem.decode s.ver s.numSlots pc (slotWord d.rc.image.text pc) 0#64 := by
      intro w
      unfold SbpfWordSem.decode
      dsimp only
      split <;> try rfl
      cases s.ver.disableLddw <;> simp [hn]
    exact (last _).trans (last _).symm

theorem progOk (small : c.inputLen.toNat < 2 ^ 32) :
    ProgOk ((d.statement c).cfg 200000#64) (d.statement c).codeWord d.rc.prog := by
  have ok := progOk_of_verify (cfg := (d.statement c).cfg 200000#64) (d.verified c)
    (d.slots c) (d.between c small).ok.numSlots
  exact {
    decode := fun pc i hp hd => ok.decode pc i hp ((d.decode_eq c pc hp).symm.trans hd)
    regs := fun pc i hp hd => ok.regs pc i hp ((d.decode_eq c pc hp).symm.trans hd)
    jump := fun pc i o hp hd => ok.jump pc i o hp ((d.decode_eq c pc hp).symm.trans hd) }

end DeployedSparse

#assert_std_axioms DeployedSparse.image_of_name DeployedSparse.between DeployedSparse.progOk

end SolanaLift.SolanaSquared.SbpfGeneral
