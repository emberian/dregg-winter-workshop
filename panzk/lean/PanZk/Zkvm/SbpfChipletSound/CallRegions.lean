-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.CallChunks
import PanZk.Zkvm.SbpfChipletSound.CallStart
import PanZk.Zkvm.SbpfChipletSound.CallEnd

/-!
# `PanZk.Zkvm.SbpfChipletSound.CallRegions`: the regions of a recorded call perform it

`rec_exec`: in a book that has the four regions, a run that does not trap and enters `sbpf_rec`, with the
cells of the records `tape` at the configuration's next cell, did what the first of them says
(`SbpfWordSem.recordSys`) and goes on at the next slot with the rest of the tape.
`tape_of_transcript`: cells whose chain is the transcript of a tape are that tape's, or give a collision.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfSyscalls
open PanZk.Zkvm.SbpfCallRegions
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfChiplets (tick)
open PanZk.Zkvm.SbpfWordSem

set_option autoImplicit false

abbrev recSrc : SemSrc := SemM.regionC rRec "sbpf_rec" 1 sysCarry recProg
abbrev recEndSrc : SemSrc := SemM.regionC rRecEnd "sbpf_rec_end" 1 sysCarry recEndProg

variable {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {cfg : Cfg} {m₀ : Bytes} {e : Word} {sc : SysCfg} {ro : Bytes} {recBase fin : Word}

/-! ## The record -/

/-- The environment of a run does not depend on which copy of the configuration it is read from. -/
theorem SysEnv.copy {c c' next : Word} (he : SysEnv mem cfg sc ro c) (h : CfgCopy mem c c' next) : SysEnv mem cfg sc ro c' where
  fits := he.fits
  ro := { len := by rw [h.c3]; exact he.ro.len
          vaddr := h.ro.trans he.ro.vaddr
          fit := he.ro.fit
          data := by rw [h.c3]; exact he.ro.data }
  budget := he.budget
  small := he.small
  input := he.input
  height := he.height
  host := he.host

/-- What a record of units, writes and `r0` leaves. -/
theorem record_served {r : CallRecord} {s : SbpfWordSem.St} {m' : Bytes} (hargs : argsOf (called s) = r.args)
    (hspent : (called s).cu = r.spent) (hreads : r.reads.all (holds cfg s.mem ro) = true)
    (hwrites : writeAll cfg s.mem r.writes = some m')
    (hcons : consume cfg (called s) r.units = some { called s with cu := s.cu + 1#64 + r.units }) :
    recordSys cfg ro r (called s) = some (served s r.units m' r.r0) := by
  unfold recordSys
  rw [ite_eq_left ⟨hargs, hspent, hreads⟩, hcons, Option.bind_some]
  show (writeAll cfg s.mem r.writes).bind _ = _
  rw [hwrites]
  rfl

/-- The records still to be used: their cells from the configuration's next cell on, up to the cell `e`. -/
def TapeAt (mem : Heap) (e c : Word) (tape : List CallRecord) : Prop :=
  CellsAt mem (mem (c + 4#64)).2 (tapeCells tape) ∧ (mem (c + 4#64)).2 + BitVec.ofNat 64 (tapeCells tape).length = e

/-- **A recorded call.** -/
theorem rec_exec (hb18 : IsRegion b sysRetSrc) (hb19 : IsRegion b recSrc) (hb20 : IsRegion b recChunkSrc)
    (hb21 : IsRegion b recBytesSrc) (hb22 : IsRegion b recEndSrc) {x : In} {s : SbpfWordSem.St}
    {loc : Loc} {save ret x0 x1 x2 x3 x4 : Word} {hash : BitVec 32} {tape : List CallRecord} {base : Sys}
    {recorded : BitVec 32 → Bool} (he : SysEnv mem cfg sc ro x.cfg) (hfin : IsEnd cfg fin) (hs : StAt mem cfg loc x s)
    (hcu : s.cu.toNat + 1 < 2 ^ 32) (hr : RamAt mem cfg m₀ recBase x.opPtr s.mem) (hsave : Saved mem x save)
    (hd : loc.At (x.d >>> 32) (s.pc + 1#64)) (hpc : s.pc + 1#64 < cfg.numSlots) (hash0 : hash ≠ 0#32)
    (hrec : recorded hash = true) (ht : TapeAt mem e x.cfg tape) (small : ∀ r ∈ tape, r.Small)
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rRec) save (x.units + tick)
      [x0, x1, x2, x3, x4, x.opPtr, x.cfg, hash.setWidth 64, recBase, fin] ret) :
    ∃ (r : CallRecord) (rest : List CallRecord) (s' : SbpfWordSem.St) (x' : In), tape = r :: rest ∧ r.hash = hash ∧
      SbpfWordSem.exec cfg ro (tapeSys cfg ro recorded base tape.head?) (.callSyscall hash) s = some (.cont s') ∧
      StAt mem cfg loc x' s' ∧ SysEnv mem cfg sc ro x'.cfg ∧ mem (x'.cfg + 2#64) = mem (x.cfg + 2#64) ∧
      ((x.units >>> 32).toNat + 1 < 2 ^ 32 → x'.units >>> 32 = x.units >>> 32 + 1#64) ∧
      RamAt mem cfg m₀ recBase x'.opPtr s'.mem ∧ TapeAt mem e x'.cfg rest ∧ RunsAt b mem sponge K x' ret := by
  obtain ⟨hhead, hch, hbud, ha1, ha23, ha45, hrun⟩ := rec_lane hb19 h
  obtain ⟨ht, hend⟩ := ht
  generalize hat : (mem (x.cfg + 4#64)).2 = at_ at *
  have hu := hs.units
  have hnow : (x.units + tick) &&& 0xFFFFFFFF#64 = s.cu + 1#64 := by
    rw [← hu]; exact units_tick (by rw [hu]; exact hcu)
  rw [hnow] at hhead hbud
  have hhash : hash.setWidth 64 ≠ 0#64 := by
    intro e; apply hash0
    have := congrArg (fun w : Word => w.setWidth 32) e
    simpa using this
  cases tape with
  | nil =>
    have := ht.cons.1
    rw [hhead] at this
    exact absurd (congrArg Prod.fst this) hhash
  | cons r rest =>
    have hsm := small r List.mem_cons_self
    rw [tapeCells, List.flatMap_cons, List.append_assoc] at ht
    obtain ⟨hcr, hcrest⟩ := ht.append
    have hcr0 := hcr
    unfold CallRecord.cells at hcr
    dsimp only at hcr
    obtain ⟨c0, hcr⟩ := hcr.cons
    obtain ⟨c1, hcr⟩ := hcr.cons
    obtain ⟨c2, hcr⟩ := hcr.cons
    obtain ⟨c3, hcr⟩ := hcr.cons
    have e2 : at_ + 1#64 + 1#64 = at_ + 2#64 := BitVec.add_assoc ..
    have e3 : at_ + 2#64 + 1#64 = at_ + 3#64 := BitVec.add_assoc ..
    have e4 : at_ + 3#64 + 1#64 = at_ + 4#64 := BitVec.add_assoc ..
    rw [e2] at c2
    rw [e2, e3] at c3
    rw [e2, e3, e4] at hcr
    rw [hhead] at c0
    rw [c1] at hch hbud ha1 hrun
    rw [c2] at ha23
    rw [c3] at ha45
    simp only [Prod.mk.injEq] at c0 ha23 ha45
    dsimp only at hch hbud ha1 hrun
    rw [he.budget] at hbud
    obtain ⟨sv1, sv2, sv3⟩ := id hsave
    rw [sv1] at ha1 ha23 ha45
    rw [sv2] at ha45
    dsimp only at ha1 ha23 ha45
    -- The record's fields.
    have hrh : r.hash = hash := by
      have := congrArg (fun w : Word => w.setWidth 32) c0.1
      simpa using this.symm
    have hargs : argsOf (called s) = r.args := by
      obtain ⟨a, l1⟩ : ∃ a, r.args = a := ⟨_, rfl⟩
      have hlen := hsm.args
      rw [l1] at ha1 ha23 ha45 hlen ⊢
      match a, hlen with
      | [a0, a1, a2, a3, a4], _ =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at ha1 ha23 ha45
        rw [hs.regs 1 (by decide)] at ha1
        rw [hs.regs 2 (by decide), hs.regs 3 (by decide)] at ha23
        rw [hs.regs 4 (by decide), hs.regs 5 (by decide)] at ha45
        show [s.regs 1, s.regs 2, s.regs 3, s.regs 4, s.regs 5] = _
        rw [ha1, ha23.1, ha23.2, ha45.1, ha45.2]
    have hspent : (called s).cu = r.spent := c0.2
    -- The chunks.
    obtain ⟨m', op', hchunks, hr', hrun'⟩ := chunks_loop hb20 hb21 he.fits hfin he.ro r.chunks (by
      intro c hc
      simp only [CallRecord.chunks, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · exact hsm.chunks k (List.mem_append_left _ hk)
      · exact hsm.chunks k (List.mem_append_right _ hk)) hcr hrun hr
    obtain ⟨hreads, hwrites⟩ := runChunks_split r.writes r.reads hchunks
    -- The units.
    have hcost : r.units.toNat < 2 ^ 57 := by
      have := congrArg BitVec.toNat hch
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hbud' : ((x.units &&& 0xFFFFFFFF#64) + 1#64 + r.units).toNat ≤ cfg.budget.toNat := by
      rw [show x.units &&& 0xFFFFFFFF#64 = s.cu from hu]; exact hbud
    obtain ⟨hcons, hunits⟩ := consume_eq hu he.small hcost hbud'
    -- Back to the program.
    obtain ⟨c', hcopy, hret⟩ := end_lane hb22 hrun'
    have hs' : StAt mem cfg loc { x with cfg := c' } s :=
      { regs := hs.regs, units := hs.units, cell := hs.cell, pc := hs.pc, frames := hs.frames, bound := hs.bound
        slots := hcopy.c0.trans hs.slots, text := hcopy.c1.trans hs.text }
    obtain ⟨x', g1, g2, g3, g4, g5⟩ := sys_back (x := { x with cfg := c' }) hb18 hs' hsave hd hpc hunits hr' hret
    dsimp only at g2 g3
    refine ⟨r, rest, _, x', rfl, hrh, ?_, g1, by rw [g2]; exact he.copy hcopy, by rw [g2]; exact hcopy.c2, fun hw => ?_, g4, ?_, g5⟩
    · show (tapeSys cfg ro recorded base (some r) hash (called s)).map _ = _
      unfold tapeSys
      rw [ite_eq_left hrec]
      dsimp only
      rw [ite_eq_left hrh, record_served hargs hspent hreads hwrites hcons]
      rfl
    · rw [g3]; exact high_tick hbud' he.small hcost hw
    · unfold TapeAt
      rw [g2, hcopy.next, tapeCells]
      have : at_ + 4#64 + BitVec.ofNat 64 ((r.chunks.flatMap chunkCells).length + 1) = at_ + BitVec.ofNat 64 r.cells.length := by
        rw [BitVec.add_assoc]
        congr 1
        rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
        congr 1
        simp only [CallRecord.cells, List.length_cons, List.length_append, List.length_nil]
        omega
      rw [this]
      refine ⟨hcrest, ?_⟩
      rw [← hend, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp only [tapeCells, List.flatMap_cons, List.append_assoc, List.length_append]

/-! ## The transcript in the statement -/

/-- **Cells with a tape's transcript are the tape's cells**, or the compression function has a collision. What
the entry region hashes is `(first cell, number of cells)` of the header; the records are the verifier's. -/
theorem tape_of_transcript {H : Dig → Dig → Dig} {init : Dig} {cs : List Cell} {tape : List CallRecord} {at_ : Word}
    (hc : CellsAt mem at_ cs) (l1 : cs.length < 2 ^ 64) (l2 : (tapeCells tape).length < 2 ^ 64)
    (h : H (chain H 0 init cs) (BitVec.ofNat 64 cs.length, domCalls, 0#64, 0#64) = transcript H init tape) :
    (cs = tapeCells tape ∧ CellsAt mem at_ (tapeCells tape)) ∨ Collision H := by
  unfold transcript at h
  dsimp only at h
  by_cases e : (chain H 0 init cs, ((BitVec.ofNat 64 cs.length, domCalls, 0#64, 0#64) : Dig)) =
      (chain H 0 init (tapeCells tape), (BitVec.ofNat 64 (tapeCells tape).length, domCalls, 0#64, 0#64))
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have hl := ofNat_inj l1 l2 (Prod.mk.inj e2).1
    refine (chain_binds 0 _ _ hl e1).imp (fun h => ?_) id
    have := h.2
    subst this
    exact ⟨rfl, hc⟩
  · exact .inr ⟨_, _, _, _, e, h⟩

/-- When the run ends with its next record at the last cell of the tape, no record is left. -/
theorem tape_used {tape : List CallRecord} (hl : (tapeCells tape).length < 2 ^ 64) {at_ : Word}
    (h : at_ + 1#64 = at_ + BitVec.ofNat 64 (tapeCells tape).length) : tape = [] := by
  have h := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h
  have h : (tapeCells tape).length = 1 := by have := at_.isLt; omega
  cases tape with
  | nil => rfl
  | cons r rest =>
    simp only [tapeCells, List.flatMap_cons, CallRecord.cells, List.length_append, List.length_cons] at h
    omega

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.rec_exec
  PanZk.Zkvm.SbpfChipletSound.tape_of_transcript
  PanZk.Zkvm.SbpfChipletSound.tape_used
