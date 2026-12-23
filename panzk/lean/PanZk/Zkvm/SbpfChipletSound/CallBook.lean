-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.CallRegions
import PanZk.Zkvm.SbpfChipletSound.Sys

/-!
# `PanZk.Zkvm.SbpfChipletSound.CallBook`: the chiplet book with recorded calls

`callBook` has the families, the syscall regions and the regions of a recorded call. `syscall_exec`: a run of it
that does not trap and enters `sbpf_sys` at a `callSyscall`, with the cells of a tape of records at the
configuration's next cell, goes on at the next slot in the state the word machine gives, where an invocation, a question about a sysvar or one for an address
is answered by the tape's next record (`tapeSys`) and every other number by the machine itself (`servedSys`).
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets (sbpfBook tick rSys rCodeHash rOpTab rDecode)
open PanZk.Zkvm.SbpfSyscalls
open PanZk.Zkvm.SbpfCallRegions
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfZkExec (sbpfCfgCell)
open PanZk.Zkvm.SbpfWordSem

set_option autoImplicit false

/-- A source of a book with distinct region numbers is the region of its number. -/
theorem isRegion_of_mem {b : SemBook} {src : SemSrc} (h : checkUniqueRegionIds b = true) (hm : src ∈ b.srcs) : IsRegion b src :=
  fun s hs he => uniqueRegionIds_eq_of_bv h s hs src hm he

/-- The numbers a record answers: the two invocations, the two questions about a sysvar (`PanZk.Zkvm.SbpfSysvarRecord`), and the two for an address of a program
(`PanZk.Zkvm.SbpfAddressRecord`). -/
def isRecorded (h : BitVec 32) : Bool :=
  (decide (h = 0xa22b9c85#32) || decide (h = 0xd7449092#32)) ||
    ((decide (h = 0xbf7188f6#32) || decide (h = 0x13c1b505#32)) || (decide (h = 0x9377323c#32) || decide (h = 0x48504a38#32)))

theorem isRecordedN_iff (h : BitVec 32) : isRecordedN (h.setWidth 64) = isRecorded h := by
  have key : ∀ lit : BitVec 32, (h.setWidth 64 = lit.setWidth 64) ↔ h = lit := fun lit =>
    ⟨fun e => by have := congrArg (fun v : Word => v.setWidth 32) e; simpa using this, fun e => by rw [e]⟩
  unfold isRecordedN isRecorded
  rw [show (0xa22b9c85#64 : Word) = (0xa22b9c85#32).setWidth 64 from rfl,
    show (0xd7449092#64 : Word) = (0xd7449092#32).setWidth 64 from rfl, show (0xbf7188f6#64 : Word) = (0xbf7188f6#32).setWidth 64 from rfl,
    show (0x13c1b505#64 : Word) = (0x13c1b505#32).setWidth 64 from rfl, show (0x9377323c#64 : Word) = (0x9377323c#32).setWidth 64 from rfl,
    show (0x48504a38#64 : Word) = (0x48504a38#32).setWidth 64 from rfl, decide_eq_decide.2 (key _), decide_eq_decide.2 (key _),
    decide_eq_decide.2 (key _), decide_eq_decide.2 (key _), decide_eq_decide.2 (key _), decide_eq_decide.2 (key _)]

variable {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {cfg : Cfg} {m₀ : Bytes} {tapeEnd : Word} {sc : SysCfg} {ro : Bytes}

/-- **A syscall of the book is the word machine's**, with a tape for its recorded calls. -/
theorem syscall_exec (hb15 : IsRegion b sysSrc) (hb16 : IsRegion b sysCopySrc) (hb17 : IsRegion b sysCmpSrc)
    (hb18 : IsRegion b sysRetSrc) (hb19 : IsRegion b recSrc) (hb20 : IsRegion b recChunkSrc)
    (hb21 : IsRegion b recBytesSrc) (hb22 : IsRegion b recEndSrc) {x : In} {s : SbpfWordSem.St} {loc : Loc} {ret : Word}
    {hash : BitVec 32} {tape : List CallRecord} (he : SysEnv mem cfg sc ro x.cfg) (hs : StAt mem cfg loc x s)
    (hcu : s.cu.toNat + 1 < 2 ^ 32) (hr : RamAt mem cfg m₀ (mem (x.cfg + 2#64)).2 x.opPtr s.mem)
    (himm : x.imm = hash.setWidth 64) (hd : loc.At (x.d >>> 32) (s.pc + 1#64)) (hpc : s.pc + 1#64 < cfg.numSlots)
    (ht : TapeAt mem tapeEnd x.cfg tape) (small : ∀ r ∈ tape, r.Small)
    (h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 rSys) x.cell x.units x.carry ret) :
    ∃ (s' : SbpfWordSem.St) (x' : In) (rest : List CallRecord),
      SbpfWordSem.exec cfg ro (tapeSys cfg ro isRecorded (servedSys cfg sc ro) tape.head?) (.callSyscall hash) s =
        some (.cont s') ∧
      tape = (if isRecorded hash then tape.take 1 else []) ++ rest ∧ (isRecorded hash = true → tape ≠ []) ∧
      StAt mem cfg loc x' s' ∧ SysEnv mem cfg sc ro x'.cfg ∧
      ((x.units >>> 32).toNat + 1 < 2 ^ 32 → x'.units >>> 32 = x.units >>> 32 + 1#64) ∧
      (mem (x'.cfg + 2#64)).2 = (mem (x.cfg + 2#64)).2 ∧
      RamAt mem cfg m₀ (mem (x'.cfg + 2#64)).2 x'.opPtr s'.mem ∧ TapeAt mem tapeEnd x'.cfg rest ∧ RunsAt b mem sponge K x' ret := by
  cases hi : isRecorded hash
  · -- A syscall the machine computes.
    obtain ⟨s', x', g1, g2, g3, g4, g5, g6⟩ := sys_exec hb15 hb16 hb17 hb18 he hs hr himm
      (by rw [isRecordedN_iff]; exact hi) hd hpc h
    refine ⟨s', x', tape, ?_, by simp, fun h => absurd h (by decide), g2, by rw [g3]; exact he, g4, by rw [g3], by rw [g3]; exact g5,
      by unfold TapeAt; rw [g3]; exact ht, g6⟩
    rw [← g1]
    show (tapeSys cfg ro isRecorded (servedSys cfg sc ro) tape.head? hash _).map _ = _
    unfold tapeSys
    rw [hi]
    rfl
  · have hl := sys_lane hb15 h
    rw [himm, isRecordedN_iff, hi] at hl
    obtain ⟨save, y0, y1, y2, y3, y4, sv1, sv2, sv3, hrun⟩ := hl
    rw [himm] at hrun
    have hfin : IsEnd cfg ((mem (sbpfCfgCell + 2#64)).2 + 0x400000000#64) := by
      unfold IsEnd
      rw [he.input, BitVec.toNat_add]
      have := he.fits.input
      simp only [BitVec.toNat_ofNat]; omega
    obtain ⟨r, rest, s', x', e, _, g1, g2, g3, g4, g5, g6, g7, g8⟩ := rec_exec hb18 hb19 hb20 hb21 hb22
      (base := servedSys cfg sc ro) (recorded := isRecorded) he hfin hs hcu hr ⟨sv1, sv2, sv3⟩ hd hpc
      (by intro e; rw [e] at hi; exact absurd hi (by decide)) hi ht small hrun
    refine ⟨s', x', rest, g1, by rw [e]; rfl, fun _ => by rw [e]; exact List.cons_ne_nil _ _, g2, g3, g5, by rw [g4], by rw [g4]; exact g6, g7, g8⟩

/-! ## The book -/

theorem callBook_checks :
    checkBookCosts callBook = true ∧ checkUniqueRegionIds callBook = true ∧
      activelyRow0Anchored callBook 0 rCodeHash = true ∧ activelyRow0Anchored callBook 0 rOpTab = true ∧
      activelyRow0Anchored callBook 0 rDecode = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem callBook_regions : (∀ s ∈ sysSrcs, IsRegion callBook s) ∧ ∀ s ∈ recSrcs, IsRegion callBook s :=
  ⟨fun _ hs => isRegion_of_mem callBook_checks.2.1 (List.mem_append_left _ (List.mem_append_right _ hs)),
    fun _ hs => isRegion_of_mem callBook_checks.2.1 (List.mem_append_right _ hs)⟩

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.syscall_exec
  PanZk.Zkvm.SbpfChipletSound.callBook_checks
  PanZk.Zkvm.SbpfChipletSound.callBook_regions
