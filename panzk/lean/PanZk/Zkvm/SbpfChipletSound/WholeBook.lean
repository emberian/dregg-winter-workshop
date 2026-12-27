-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Entry
import PanZk.Zkvm.SbpfChipletSound.Dict
import PanZk.Zkvm.SbpfChipletSound.CodeHash
import PanZk.Zkvm.SbpfChipletSound.Tables
import PanZk.Zkvm.SbpfChipletSound.Budget
import PanZk.Zkvm.SbpfChipletSound.Step
import PanZk.Zkvm.SbpfChipletSound.BookLinks
import PanZk.Zkvm.SbpfSparseSound.Window

/-!
# `PanZk.Zkvm.SbpfChipletSound.WholeBook`: a run of the sBPF book is a run of the word machine

`book_run`: from a state of the machine to the top-level `exit`, by induction on the fuel of the lane the
run is at. `callBook_run_sound`: an execution of `callBook` from its entry that does not trap and returns
the settled root of a statement proves the statement (`Stmt.Proves`), or the blocks the trace hashed and
the verifier's exhibit a collision or a block with the zero digest (`Broken`).
`callBook_trace_sound`: the same of a trace whose coprocessor checks pass.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfZkExec
open PanZk.Zkvm.SbpfChiplets (entrySrc dictSrc)
open PanZk.Zkvm.SbpfCallRegions
open PanZk.Zkvm.GigacircuitSparseRam (cellW)
open PanZk.Zkvm.SbpfWordSem
open PanZk.Zkvm.SbpfSparseSound

set_option autoImplicit false

/-! ## The run -/

/-- **From any instruction to the end.** `K` bounds the fuel left, so the number of lanes; with it the unit
counter, a half word, does not wrap. `hu`, `he` are what the entry region checks of the final record. -/
theorem book_run {b : SemBook} [ExecBook b] {mem : Heap} {sponge : SpongeRel} {cfg : Cfg} {sc : SysCfg} {ro m₀ : Bytes} {code : Word → Word}
    {loc : Loc} {recBase tapeEnd ret : Word} (h0 : (mem 0#64).2.toNat < 2 ^ 32) (hslots : Decoded b mem cfg code loc)
    (hu : (rec4 mem ret).2.1.toNat ≤ cfg.budget.toNat) (he : (mem ((rec4 mem ret).2.2.2 + 4#64)).2 + 1#64 = tapeEnd) :
    ∀ (K : Nat) (x : In) (s : SbpfWordSem.St) (tape : List CallRecord), SysEnv mem cfg sc ro x.cfg → StAt mem cfg loc x s →
      (mem (x.cfg + 2#64)).2 = recBase → RamAt mem cfg m₀ recBase x.opPtr s.mem → TapeAt mem tapeEnd x.cfg tape →
      (∀ r ∈ tape, r.Small) → (tapeCells tape).length < 2 ^ 64 → s.cu.toNat + K < 2 ^ 32 → K ≤ 2 ^ 31 →
      RunsAt b mem sponge K x ret →
      ∃ (fuel : Nat) (s' : SbpfWordSem.St),
        runRec cfg code ro isRecorded (servedSys cfg sc ro) fuel s tape = some s' ∧ s.cu.toNat < s'.cu.toNat ∧
        s'.regs 0 = (rec4 mem ret).1 ∧ s'.cu = (rec4 mem ret).2.1 ∧ RamAt mem cfg m₀ recBase (rec4 mem ret).2.2.1 s'.mem
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, h => by
    obtain ⟨_, _, _, _, h, _⟩ := h; exact absurd h (Nat.not_lt_zero _)
  | K + 1, x, s, tape, henv, hs, hrb, hr, ht, small, hlen, hK, hK', h => by
    obtain ⟨i, hdec, hstep⟩ := book_step henv h0 hslots hs (by omega) (by rw [hrb]; exact hr) ht small h
    have fetch : ∀ s1 : SbpfWordSem.St, s.cu.toNat < s1.cu.toNat → s1.cu.toNat ≤ cfg.budget.toNat →
        SbpfWordSem.step cfg code ro (tapeSys cfg ro isRecorded (servedSys cfg sc ro) tape.head?) s =
          SbpfWordSem.exec cfg ro (tapeSys cfg ro isRecorded (servedSys cfg sc ro) tape.head?) i s := by
      intro s1 h1 h2
      have : s.cu < cfg.budget ∧ s.pc < cfg.numSlots := ⟨BitVec.lt_def.2 (by omega), hs.pc⟩
      unfold SbpfWordSem.step
      rw [ite_eq_left this, hdec, Option.bind_some]
    rcases hstep with ⟨s', x', hex, hs', henv', hrb', hr', ht', hrun, hlt, hcu⟩ | ⟨s', hex, hmem, hcu, hret⟩
    · have htail : ∀ r ∈ (if atRecorded cfg code isRecorded s then tape.tail else tape), r.Small := by
        intro r hr; split at hr
        · exact small r (List.mem_of_mem_tail hr)
        · exact small r hr
      have htl : (tapeCells (if atRecorded cfg code isRecorded s then tape.tail else tape)).length < 2 ^ 64 := by
        split
        · cases tape with
          | nil => exact hlen
          | cons r rest =>
            simp only [tapeCells, List.flatMap_cons, List.length_append, List.tail_cons] at hlen ⊢
            omega
        · exact hlen
      have hb := henv.small
      have hsum : s'.cu.toNat + K < 2 ^ 32 := by
        rcases hcu with e | e
        · rw [e, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        · omega
      obtain ⟨fuel, s'', g1, g2, g3, g4, g5⟩ := book_run h0 hslots hu he K x' s' _ henv' hs' (hrb'.trans hrb)
        (by rw [← hrb, ← hrb']; exact hr') ht' htail htl hsum (by omega) hrun
      refine ⟨fuel + 1, s'', ?_, by omega, g3, g4, g5⟩
      unfold runRec
      rw [fetch s'' (by omega) (by rw [g4]; exact hu), hex]
      exact g1
    · have e1 : s'.cu = (rec4 mem ret).2.1 := by rw [hret]
      have hlt : s.cu.toNat < s'.cu.toNat := by
        rw [hcu, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      have hnil : tape = [] := by
        obtain ⟨_, hend⟩ := ht
        rw [hret] at he
        exact tape_used hlen (he.trans hend.symm)
      refine ⟨1, s', ?_, hlt, by rw [hret], e1, by rw [hret, hmem]; exact hr⟩
      unfold runRec
      rw [fetch s' hlt (by rw [e1]; exact hu), hex, hnil]
      rfl

/-! ## From the arena to the statement -/

theorem heapCells_append (mem : Heap) (at_ : Word) (a b : Nat) :
    heapCells mem at_ (a + b) = heapCells mem at_ a ++ heapCells mem (at_ + BitVec.ofNat 64 a) b := by
  unfold heapCells
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  show mem (at_ + BitVec.ofNat 64 (a + i)) = mem (at_ + BitVec.ofNat 64 a + BitVec.ofNat 64 i)
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem cellsAt_heapCells {mem : Heap} {at_ : Word} {n : Nat} {cs : List Cell} (h : heapCells mem at_ n = cs) :
    CellsAt mem at_ cs := by
  intro i c hc
  rw [← h] at hc
  unfold heapCells at hc
  rw [List.getElem?_map] at hc
  obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.1 hc
  obtain ⟨hl, hj⟩ := List.getElem?_eq_some_iff.1 hj
  rw [List.getElem_range] at hj
  rw [hj]; exact e

/-- The slot words of the cells that hold the code. -/
theorem codeAt_code {mem : Heap} {cb : Word} {st : Stmt} (h : CellsAt mem cb st.codeCells) {i : Word}
    (hi : i.toNat < st.code.length) : st.codeWord i = codeAt mem cb i := by
  have h2 : (i >>> 1).toNat = i.toNat / 2 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hc := h (i.toNat / 2) (st.code.getD (2 * (i.toNat / 2)) 0#64, st.code.getD (2 * (i.toNat / 2) + 1) 0#64) (by
    unfold Stmt.codeCells
    rw [List.getElem?_map, List.getElem?_range (by omega)]; rfl)
  have e : BitVec.ofNat 64 (i.toNat / 2) = i >>> 1 := by rw [← h2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e] at hc
  have hb : i.getLsbD 0 = decide (i.toNat % 2 = 1) := by
    rw [← BitVec.testBit_toNat, Nat.testBit_zero]
  unfold codeAt Stmt.codeWord
  rw [hc, hb]
  by_cases ho : i.toNat % 2 = 1
  · rw [decide_eq_true ho, ite_eq_left rfl, show 2 * (i.toNat / 2) + 1 = i.toNat by omega]
  · rw [decide_eq_false ho, ite_eq_right (by decide), show 2 * (i.toNat / 2) = i.toNat by omega]

/-- The bits `0x80000FFF` of a stack length are clear: it is whole frames and below `2 ^ 31`. -/
theorem stack_mask {x : Word} (h : x &&& 0x80000FFF#64 = 0#64) (hx : x.toNat < 2 ^ 32) :
    x.toNat < 2 ^ 31 ∧ x.toNat % 4096 = 0 := by
  have hbit : ∀ i, (0x80000FFF#64 : Word).getLsbD i = true → x.getLsbD i = false := fun i hi => by
    have := congrArg (fun v : Word => v.getLsbD i) h
    simpa [hi] using this
  constructor
  · have h31 := hbit 31 (by decide)
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h31
    omega
  · have : x &&& 0xFFF#64 = 0#64 := by
      have e : (0xFFF#64 : Word) = 0x80000FFF#64 &&& 0xFFF#64 := by decide
      rw [e, ← BitVec.and_assoc, h, BitVec.zero_and]
    have := congrArg BitVec.toNat this
    rw [BitVec.toNat_and] at this
    exact (Nat.and_two_pow_sub_one_eq_mod x.toNat 12).symm.trans this

theorem shl1_nat {x : Word} (h : x.toNat < 2 ^ 31) : (x <<< 1).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem touched_ext {a b : List Touched} (h1 : (a.map fun t => (t.addr, t.before)) = b.map fun t => (t.addr, t.before))
    (h2 : (a.map fun t => (t.addr, t.after)) = b.map fun t => (t.addr, t.after)) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp at h1
  | cons x a ih => cases b with
    | nil => simp at h1
    | cons y b =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h1 h2
      obtain ⟨x1, x2, x3⟩ := x
      obtain ⟨y1, y2, y3⟩ := y
      dsimp only at h1 h2
      rw [h1.1.1, h1.1.2, h2.1.2, ih h1.2 h2.2]

theorem gapsW_bit (st : Stmt) : st.gapsW.getLsbD 0 = st.gaps := by unfold Stmt.gapsW; cases st.gaps <;> decide

/-- `entry_spec` for an execution of the book. -/
theorem entry_of_run {b : SemBook} {mem : Heap} {sponge : SpongeRel} {H : Dig → Dig → Dig} (hH : IsHash H sponge)
    (hb : IsRegion b entrySrc) {K : Nat} {a0 a1 ret : Word} (h : RunsTo b mem sponge (K + 1) 0#64 a0 a1 [] ret) :
    HeaderOk mem ∧ EntryRuns b mem sponge H K ret := by
  have hid : entrySrc.regionId = 0 := by
    unfold entrySrc SP.region; exact PanZk.Zkvm.TransparentRun.regionC_regionId _ _ _ _ _
  have h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 entrySrc.regionId) a0 a1 [] ret := by rw [hid]; exact h
  obtain ⟨_, fi', rs, _, e1, e3, hq⟩ := h.inv hb
  exact e1 ▸ entry_spec hH e3 fun q hq' => (hq q hq').1

/-! ## A statement from the parts of an entry

The two execution books differ in what their entries know of the program. `EntryRest` is what both entries run beside
that, `ProgramPart` what each has to show of its own tables, and `proves_of_parts` the whole theorem from the two. -/

/-- The ranges both entries check of the header. -/
structure HeaderCore (mem : Heap) : Prop where
  ver : (mem 0#64).2.toNat < 4
  table : 22 < (mem 9#64).2.toNat
  budget : (mem 12#64).1.toNat < 2 ^ 31
  small : ∀ v ∈ [(mem 1#64).2, (mem 9#64).1, (mem 9#64).2, (mem 10#64).1], v.toNat < 2 ^ 31
  lens : ∀ v ∈ [(mem 19#64).2, (mem 20#64).1, (mem 20#64).2], v.toNat < 2 ^ 32
  gapped : (mem 19#64).1.getLsbD 0 = true → (mem 19#64).2 &&& 0x80000FFF#64 = 0#64

/-- What an entry ran beside its program's tables, and the record it returns: `prog` is the program's digest, `first` the
cell of the first instruction, and `roBase`, `roLen`, `roVaddr` place the read-only bytes the run sees. -/
def EntryRest (b : SemBook) (mem : Heap) (sponge : SpongeRel) (H : Dig → Dig → Dig) (K : Nat) (ret : Word) (prog : Dig)
    (first roBase roLen roVaddr : Word) : Prop :=
  let recEnd := (mem 9#64).2 + (mem 9#64).1 <<< 1 + (mem 10#64).1 <<< 1
  ∃ c out t top : Word, ∃ bus : SbpfHash384,
    (mem c = ((mem 10#64).2, (mem 1#64).2) ∧ mem (c + 1#64) = ((mem 18#64).1, bumpOf mem) ∧
      mem (c + 2#64) = ((mem 3#64).2, (mem 9#64).2) ∧ mem (c + 3#64) = (roBase, roLen) ∧
      mem (c + 4#64) = (roVaddr, (mem 22#64).1)) ∧
    RunsTo b mem sponge K ((mem first).1 >>> 1 &&& 31#64) first 0#64
      (0#64 :: (List.range 10).map (fun i => regsOf mem (i + 1)) ++
        [0#64, (mem 9#64).2 + (mem 9#64).1 <<< 1, c, (mem first).1, (mem first).2]) out ∧
    (let fin := rec4 mem out;
      fin.2.2.1 = recEnd ∧ (mem (fin.2.2.2 + 4#64)).2 + 1#64 = (mem 22#64).1 + (mem 22#64).2 ∧
        fin.2.1.toNat ≤ (mem 12#64).1.toNat) ∧
    RunsTo b mem sponge K (BitVec.ofNat 64 PanZk.Zkvm.SbpfChiplets.rCodeHash) 0#64 (mem 22#64).2
      [(mem 22#64).1, domCalls, 0#64, 0#64, 0#64] t ∧
    ((mem 9#64).1 ≠ 0#64 → RunsTo b mem sponge K (BitVec.ofNat 64 PanZk.Zkvm.SbpfChiplets.rDict) 0#64 (mem 9#64).1
      ([0#64] ++ List.replicate 8 0#64 ++ [1#64, 0#64, 0#64, 0#64, 0#64, 1#64, 0#64, 0#64, 0#64, 0#64, (mem 9#64).2, (mem 11#64).1,
        recEnd]) top) ∧
    (let regs := regsDigest H (regsOf mem) (mem 19#64).2 (mem 20#64).1 (mem 20#64).2 (mem 21#64).1;
      let pre := if (mem 9#64).1 ≠ 0#64 then rec4 mem (mem (mem top).1).1 else zeroD;
      let post := if (mem 9#64).1 ≠ 0#64 then rec4 mem (mem (mem top).1).2 else zeroD;
      let calls := H (rec4 mem t) (callsBlock (rec4 mem t) (mem 22#64).2).2;
      rec4 mem ret = rootOf H prog regs pre post (mem 0#64).2 (rec4 mem out).1 (rec4 mem out).2.1 bus calls ∧
      (∀ x ∈ rootBlocks H prog regs pre post (mem 0#64).2 (rec4 mem out).1 (rec4 mem out).2.1 bus calls, Queried H sponge x) ∧
      Queried H sponge (callsBlock (rec4 mem t) (mem 22#64).2) ∧
      ∀ x ∈ regsBlocks H (regsOf mem) (mem 19#64).2 (mem 20#64).1 (mem 20#64).2 (mem 21#64).1, Queried H sponge x)

/-- What an entry's own tables show of the statement's program, its digest being the statement's. -/
structure ProgramPart (b : SemBook) [ExecBook b] (mem : Heap) (st : Stmt) (first roBase roLen roVaddr : Word) : Prop where
  slots : (mem 1#64).2 = st.numSlots
  short : st.code.length < 2 ^ 31
  entry : st.entry.toNat < st.code.length
  text : (mem 18#64).1 = st.textVaddr
  gaps : (mem 19#64).1 = st.gapsW
  fits : st.roVaddr.toNat + st.ro.length ≤ 2 ^ 33
  /-- The run sees a window of the read-only data. -/
  window : ∃ off, roVaddr = st.roVaddr + BitVec.ofNat 64 off ∧ off + roLen.toNat ≤ st.ro.length
  bytes : ∀ ro : Bytes, st.RoIs ro → ∀ k < roLen.toNat,
    ro (roVaddr + BitVec.ofNat 64 k) = roBytes mem roBase roVaddr (roVaddr + BitVec.ofNat 64 k)
  table : ∃ loc : Loc, loc.dec = (mem 10#64).2 ∧ loc.At first st.entry ∧ (∀ c p, loc.At c p → p < st.numSlots → c.toNat < 2 ^ 32) ∧
    ∀ cfg : Cfg, cfg.ver = st.ver → cfg.numSlots = st.numSlots → Decoded b mem cfg st.codeWord loc

/-- What an entry ran of the program: `c` is the run's configuration, `out` its last record. -/
structure RunPart (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (first roBase roLen roVaddr c out : Word) : Prop where
  cells : mem c = ((mem 10#64).2, (mem 1#64).2) ∧ mem (c + 1#64) = ((mem 18#64).1, bumpOf mem) ∧
    mem (c + 2#64) = ((mem 3#64).2, (mem 9#64).2) ∧ mem (c + 3#64) = (roBase, roLen) ∧ mem (c + 4#64) = (roVaddr, (mem 22#64).1)
  run : RunsTo b mem sponge K ((mem first).1 >>> 1 &&& 31#64) first 0#64
    (0#64 :: (List.range 10).map (fun i => regsOf mem (i + 1)) ++
      [0#64, (mem 9#64).2 + (mem 9#64).1 <<< 1, c, (mem first).1, (mem first).2]) out
  fin : (rec4 mem out).2.2.1 = (mem 9#64).2 + (mem 9#64).1 <<< 1 + (mem 10#64).1 <<< 1 ∧
    (mem ((rec4 mem out).2.2.2 + 4#64)).2 + 1#64 = (mem 22#64).1 + (mem 22#64).2 ∧ (rec4 mem out).2.1.toNat ≤ (mem 12#64).1.toNat

/-- The header has the statement's entry state. -/
structure EntryState (mem : Heap) (st : Stmt) : Prop where
  stack : (mem 19#64).2 = st.stackLen
  heap : (mem 20#64).1 = st.heapLen
  input : (mem 20#64).2 = st.inputLen
  height : (mem 21#64).1 = st.height
  regs : ∀ i, 1 ≤ i → i ≤ 10 → regsOf mem i = st.regs i

/-- The digest of the entry state binds it. -/
theorem entryState_of {mem : Heap} {sponge : SpongeRel} {H : Dig → Dig → Dig} {st : Stmt} {bs : List (Dig × Dig)}
    (hno : ¬ Clash H sponge bs) (mRegs : ∀ x ∈ regsBlocks H st.regs st.stackLen st.heapLen st.inputLen st.height, x ∈ bs)
    (qR : ∀ x ∈ regsBlocks H (regsOf mem) (mem 19#64).2 (mem 20#64).1 (mem 20#64).2 (mem 21#64).1, Queried H sponge x)
    (b2 : regsDigest H (regsOf mem) (mem 19#64).2 (mem 20#64).1 (mem 20#64).2 (mem 21#64).1 = st.regsD H) : EntryState mem st := by
  simp only [regsBlocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at qR mRegs
  obtain ⟨y1, y2⟩ := eq_of_no_clash hno qR.2.2 mRegs.2.2 b2
  obtain ⟨y3, y4⟩ := eq_of_no_clash hno qR.2.1 mRegs.2.1 y1
  obtain ⟨y5, y6⟩ := eq_of_no_clash hno qR.1 mRegs.1 y3
  simp only [Prod.mk.injEq] at y2 y4 y5 y6
  obtain ⟨xsk, xhp, xin, xhg⟩ := y2
  obtain ⟨z8, z9, z10, _⟩ := y4
  obtain ⟨_, z1, z2, z3⟩ := y5
  obtain ⟨z4, z5, z6, z7⟩ := y6
  have xregs : ∀ i, 1 ≤ i → i ≤ 10 → regsOf mem i = st.regs i := fun i h1 h2 => by
    match i, h1, h2 with
    | 1, _, _ => exact z1 | 2, _, _ => exact z2 | 3, _, _ => exact z3 | 4, _, _ => exact z4 | 5, _, _ => exact z5
    | 6, _, _ => exact z6 | 7, _, _ => exact z7 | 8, _, _ => exact z8 | 9, _, _ => exact z9 | 10, _, _ => exact z10
  exact ⟨xsk, xhp, xin, xhg, xregs⟩

/-- The digest of the call records binds the cells the run read them from. -/
theorem tape_of {b : SemBook} {mem : Heap} {sponge : SpongeRel} {H : Dig → Dig → Dig} (hH : IsHash H sponge)
    (hR7 : IsRegion b sbpfCodeHashSrc) {st : Stmt} (sized : st.Sized) {bs : List (Dig × Dig)} (hno : ¬ Clash H sponge bs)
    (mCalls : ∀ x ∈ callsBlock (chainT H 1#64 0 (domCalls, 0#64, 0#64, 0#64) (tapeCells st.tape))
      (BitVec.ofNat 64 (tapeCells st.tape).length) :: chainBlocks H 1#64 0 (domCalls, 0#64, 0#64, 0#64) (tapeCells st.tape),
      x ∈ bs) {K : Nat} {t : Word}
    (rC : RunsTo b mem sponge K (BitVec.ofNat 64 PanZk.Zkvm.SbpfChiplets.rCodeHash) 0#64 (mem 22#64).2
      [(mem 22#64).1, domCalls, 0#64, 0#64, 0#64] t) (qC : Queried H sponge (callsBlock (rec4 mem t) (mem 22#64).2))
    (b8 : H (rec4 mem t) (callsBlock (rec4 mem t) (mem 22#64).2).2 = st.callsDigest H) :
    (mem 22#64).2 = BitVec.ofNat 64 (tapeCells st.tape).length ∧
      heapCells mem (mem 22#64).1 (tapeCells st.tape).length = tapeCells st.tape := by
  have hcalls : st.callsDigest H = H (chainT H 1#64 0 (domCalls, 0#64, 0#64, 0#64) (tapeCells st.tape))
      (BitVec.ofNat 64 (tapeCells st.tape).length, domCalls, 0#64, 0#64) := by
    unfold Stmt.callsDigest transcript; dsimp only; rw [chain_eq_chainT]
  rw [hcalls] at b8
  obtain ⟨t1, t2⟩ := eq_of_no_clash hno qC (mCalls _ List.mem_cons_self) b8
  have hcn : (mem 22#64).2 = BitVec.ofNat 64 (tapeCells st.tape).length := (Prod.mk.inj t2).1
  have htpos : 0 < (tapeCells st.tape).length := by unfold tapeCells; simp
  have hcnN : (mem 22#64).2.toNat = (tapeCells st.tape).length := by
    rw [hcn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sized.tape]
  obtain ⟨u1, u2⟩ := codeHash_chain (d := (domCalls, 0#64, 0#64, 0#64)) hH hR7 (.inr rfl) rC
  rw [show max 1 ((mem 22#64).2.toNat - (0#64 : Word).toNat) = (tapeCells st.tape).length by
    rw [hcnN]; simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega, BitVec.add_zero] at u1 u2
  obtain ⟨_, htape⟩ := chainT_inj hno 0 _ _ (heapCells_length ..) u2 (fun x hx => mCalls x (List.mem_cons_of_mem _ hx))
    (u1.symm.trans t1)
  exact ⟨hcn, htape⟩

/-- What the dictionary's lanes show, under any configuration the header's layout words are of. -/
def DictPart (mem : Heap) (st : Stmt) : Prop :=
  ∀ cfg : Cfg, Fits cfg → (cfg.gaps = true → cfg.stackLen.toNat % 4096 = 0) → (mem (sbpfCfgCell + 1#64)).1.getLsbD 0 = cfg.gaps →
    (mem (sbpfCfgCell + 1#64)).2 = cfg.stackLen → mem (sbpfCfgCell + 2#64) = (cfg.heapLen, cfg.inputLen) →
    st.dict.length = (mem 9#64).1.toNat ∧ st.dict.Pairwise (fun s t => s.addr.toNat < t.addr.toNat) ∧
      ∀ k t, st.dict[k]? = some t → RowOk mem cfg (mem 9#64).2 ((mem 9#64).2 + (mem 9#64).1 <<< 1 + (mem 10#64).1 <<< 1) k t

/-- The first execution call carries the zero frame pointer. Its stack
therefore represents the frames of every allowed initial state. -/
theorem entry_frames {st : Stmt} {m : Bytes} {s : SbpfWordSem.St} (start : st.Starts m s)
    (mem : Heap) (loc : Loc) (slots : Word) : FramesAt mem loc slots 0#64 s.frames := by
  rw [start.frames]
  rfl

/-- **A statement from what an entry shows of its header**, whatever digests it used for that. -/
theorem proves_of_facts {b : SemBook} [ExecBook b] {mem : Heap} {sponge : SpongeRel} {st : Stmt} (sized : st.Sized) {K : Nat}
    (hK : K + 1 = 2 ^ 31) {first roBase roLen roVaddr c out : Word} (hok : HeaderCore mem) (xver : (mem 0#64).2 = st.ver.toWord)
    (hprog : ProgramPart b mem st first roBase roLen roVaddr) (hrun : RunPart b mem sponge K first roBase roLen roVaddr c out)
    (hstate : EntryState mem st) (hcn : (mem 22#64).2 = BitVec.ofNat 64 (tapeCells st.tape).length)
    (htape : heapCells mem (mem 22#64).1 (tapeCells st.tape).length = tapeCells st.tape) (hdict : DictPart mem st)
    (b6 : (rec4 mem out).1 = st.exitCode) (b7 : (rec4 mem out).2.1 = st.cuUsed) : st.Proves := by
  obtain ⟨xn, hs31, hent0, xtv, xgp, hro, ⟨off, hwv, hwl⟩, hbytes, loc, hdec, hfirst, hlocb, hdecoded⟩ := hprog
  obtain ⟨⟨c0, c1, c2, c3, c4⟩, rX, ⟨f1, f2, f3⟩⟩ := hrun
  obtain ⟨xsk, xhp, xin, xhg, xregs⟩ := hstate
  have small := hok.small
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at small
  obtain ⟨n2, n7, n8, n9⟩ := small
  have hN : (mem 1#64).2.toNat = st.code.length := by rw [xn, Stmt.numSlots, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sized.code]
  -- The configuration.
  have lens := hok.lens
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lens
  obtain ⟨l1, l2, l3⟩ := lens
  rw [xsk] at l1; rw [xhp] at l2; rw [xin] at l3
  have hgapped : st.gaps = true → st.stackLen.toNat < 2 ^ 31 ∧ st.stackLen.toNat % 4096 = 0 := fun hg => by
    have := hok.gapped (by rw [xgp, gapsW_bit]; exact hg)
    rw [xsk] at this
    exact stack_mask this l1
  have hcu : st.cuUsed.toNat ≤ (mem 12#64).1.toNat := by rw [← b7]; exact f3
  have hbud := hok.budget
  refine ⟨⟨hs31, hent0, hro, l1, hgapped, l2, l3, by omega⟩, ?_⟩
  intro budget sc ro m s hbudget hheight hhost hrois hm hstart
  let cfg := withRo (st.cfg (mem 12#64).1) roVaddr roLen
  have hRL : st.roLen.toNat = st.ro.length := by rw [Stmt.roLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sized.ro]
  have hinside : Inside (st.cfg (mem 12#64).1) roVaddr roLen :=
    inside_of (off := off) hwv (by show _ ≤ st.roLen.toNat; rw [hRL]; exact hwl) (by show _ + st.roLen.toNat ≤ _; rw [hRL]; exact hro)
  have fits : Fits cfg := ⟨l1, fun h => (hgapped h).1, l2, l3⟩
  have k1 : (mem (sbpfCfgCell + 1#64)).1.getLsbD 0 = cfg.gaps := by
    show (mem 19#64).1.getLsbD 0 = st.gaps
    rw [xgp, gapsW_bit]
  have k2 : (mem (sbpfCfgCell + 1#64)).2 = cfg.stackLen := xsk
  have k3 : mem (sbpfCfgCell + 2#64) = (cfg.heapLen, cfg.inputLen) := Prod.ext xhp xin
  obtain ⟨d1, d2, d3⟩ := hdict cfg fits (fun h => (hgapped h).2) k1 k2 k3
  -- The run's first state.
  have hrc := hok.table
  have hop : (mem 9#64).2 + (mem 9#64).1 <<< 1 = (mem 9#64).2 + BitVec.ofNat 64 (2 * (mem 9#64).1.toNat) := by
    rw [← shl1_nat n7, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hram : RamAt mem cfg m (mem 9#64).2 ((mem 9#64).2 + (mem 9#64).1 <<< 1) m := by
    rw [hop]
    exact dict_ram fits (by omega) rfl (by omega) d1 d2 d3 hm
  have hslots : Decoded b mem cfg st.codeWord loc := hdecoded cfg rfl rfl
  have hroat : RoAt mem cfg ro c := by
    refine { len := by rw [c3], vaddr := by rw [c4], fit := ?_, data := fun k hk => ?_ }
    · show roVaddr.toNat + roLen.toNat ≤ _
      rw [hwv, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [c3]; exact hbytes ro hrois k hk
  have henv : SysEnv mem cfg sc ro c :=
    { fits, ro := hroat, budget := rfl, small := hbud, input := xin, height := by rw [hheight]; exact xhg, host := hhost }
  let x : In :=
    { cell := first, units := 0#64, regs := fun i => if i = 0 then 0#64 else regsOf mem i, frame := 0#64
      opPtr := (mem 9#64).2 + (mem 9#64).1 <<< 1, cfg := c, d := (mem first).1
      imm := (mem first).2 }
  have hbump : bumpOf mem = callBump cfg := by
    unfold bumpOf callBump
    rw [xver, xgp, gapsW_bit]
    show _ = if st.ver.manualStackFrameBump then _ else if st.gaps then _ else _
    cases st.ver <;> cases st.gaps <;> decide
  have hst : StAt mem cfg loc x s := by
    refine { regs := fun i hi => ?_, units := ?_, cell := ?_, pc := ?_, frames := ?_, slots := ?_, text := ?_, bound := ?_ }
    · show (if i = 0 then 0#64 else regsOf mem i) = _
      split
      · rename_i h; rw [h, hstart.r0]
      · rw [xregs i (by omega) (by omega), hstart.regs i (by omega) (by omega)]
    · rw [hstart.cu]; show zext32 0#64 = 0#64; decide
    · rw [hstart.pc]; exact hfirst
    · rw [hstart.pc]
      show st.entry.toNat < st.numSlots.toNat
      rw [← xn, hN]; exact hent0
    · exact entry_frames hstart mem loc cfg.numSlots
    · show mem c = _
      rw [c0, hdec]; exact congrArg _ xn
    · show mem (c + 1#64) = _
      rw [c1, hbump]; exact congrArg (·, callBump cfg) xtv
    · exact hlocb
  have hrunsAt : RunsAt b mem sponge K x out := ⟨rfl, rX⟩
  have htapeAt : TapeAt mem ((mem 22#64).1 + (mem 22#64).2) c st.tape := by
    unfold TapeAt
    rw [c4]
    exact ⟨cellsAt_heapCells htape, by rw [hcn]⟩
  have hver0 := hok.ver
  obtain ⟨fuel, s', r1, _, r2, r3, r4⟩ := book_run (cfg := cfg) (recBase := (mem 9#64).2) (by omega) hslots f3 f2 K x s st.tape henv hst (by show (mem (c + 2#64)).2 = _; rw [c2])
    (by rw [hstart.mem]; exact hram) htapeAt sized.records sized.tape (by rw [hstart.cu]; simp only [BitVec.toNat_ofNat]; omega) (by omega) hrunsAt
  have hcu' : s'.cu = st.cuUsed := r3.trans b7
  refine ⟨fuel, s', runRec_budget (runRec_window hinside _ _ _ _ r1) (by rw [hcu']; exact hbudget), r2.trans b6, hcu', ?_⟩
  rw [f1] at r4
  refine dict_final fits rfl ?_ d1 d3 r4
  have e1 := shl1_nat n7
  have e2 := shl1_nat n9
  rw [BitVec.toNat_add, BitVec.toNat_add, e1, e2]
  omega

/-- **A statement from its parts.** `bs` are the verifier's blocks. -/
theorem proves_of_parts {b : SemBook} [ExecBook b] {mem : Heap} {sponge : SpongeRel} {H : Dig → Dig → Dig} (hH : IsHash H sponge)
    (hR6 : IsRegion b dictSrc) (hR7 : IsRegion b sbpfCodeHashSrc) {st : Stmt} (sized : st.Sized) {bs : List (Dig × Dig)}
    (hno : ¬ Clash H sponge bs) (hz : ∀ x, (x ∈ bs ∨ Queried H sponge x) → H x.1 x.2 ≠ zeroD) {prog' : Dig}
    (mRoot : ∀ x ∈ rootBlocks H prog' (st.regsD H) (st.preDigest H) (st.postDigest H) st.ver.toWord st.exitCode
      st.cuUsed st.bus (st.callsDigest H), x ∈ bs)
    (mRegs : ∀ x ∈ regsBlocks H st.regs st.stackLen st.heapLen st.inputLen st.height, x ∈ bs)
    (mPre : ∀ x ∈ chainBlocks H 1#64 0 zeroD st.preCells, x ∈ bs) (mPost : ∀ x ∈ chainBlocks H 2#64 0 zeroD st.postCells, x ∈ bs)
    (mCalls : ∀ x ∈ callsBlock (chainT H 1#64 0 (domCalls, 0#64, 0#64, 0#64) (tapeCells st.tape))
      (BitVec.ofNat 64 (tapeCells st.tape).length) :: chainBlocks H 1#64 0 (domCalls, 0#64, 0#64, 0#64) (tapeCells st.tape),
      x ∈ bs) {K : Nat} (hK : K + 1 = 2 ^ 31) {ret : Word} {prog : Dig} {first roBase roLen roVaddr : Word} (hok : HeaderCore mem)
    (hent : EntryRest b mem sponge H K ret prog first roBase roLen roVaddr)
    (hroot : rec4 mem ret = rootOf H prog' (st.regsD H) (st.preDigest H) (st.postDigest H) st.ver.toWord st.exitCode
      st.cuUsed st.bus (st.callsDigest H))
    (hprog : prog = prog' → (mem 0#64).2 = st.ver.toWord → ProgramPart b mem st first roBase roLen roVaddr) : st.Proves := by
  unfold EntryRest at hent
  dsimp only at hent
  obtain ⟨c, out, t, top, bus, hcells, rX, hfin, rC, rR, hr, hqr, qC, qR⟩ := hent
  rw [hr] at hroot
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := rootOf_inj hno hqr mRoot hroot
  obtain ⟨hcn, htape⟩ := tape_of hH hR7 sized hno mCalls rC qC b8
  refine proves_of_facts sized hK hok b5 (hprog b1 b5) ⟨hcells, rX, hfin⟩ (entryState_of hno mRegs qR b2) hcn htape ?_ b6 b7
  intro cfg fits hg4 k1 k2 k3
  have ne_of_len : ∀ {l : List Cell}, 0 < l.length → l ≠ [] := fun h e => by rw [e] at h; exact absurd h (by decide)
  have n7 : (mem 9#64).1.toNat < 2 ^ 31 := hok.small _ (by simp)
  by_cases hd : (mem 9#64).1 = 0#64
  · simp only [hd, ne_eq, not_true_eq_false, ↓reduceIte] at b3
    have hnil : st.dict = [] := by
      by_cases hdn : st.dict = []
      · exact hdn
      · obtain ⟨x, hx, ex⟩ := chainT_last (H := H) (tag := 1#64) (a := st.preCells) zeroD (by unfold Stmt.preCells; simpa using hdn)
        exact absurd (ex.trans b3.symm) (hz x (.inl (mPre x hx)))
    rw [hnil, hd]
    exact ⟨rfl, List.Pairwise.nil, fun k t h => by simp at h⟩
  · simp only [hd, ne_eq, not_false_eq_true, ↓reduceIte] at b3 b4
    have hpos : 0 < (mem 9#64).1.toNat := Nat.pos_of_ne_zero fun h => hd (BitVec.eq_of_toNat_eq h)
    obtain ⟨rows, g1, g2, g3, g4, g5, g6, g7⟩ := dict_rows (cfg := cfg) (prev := 0#64)
      (p := [1#64, 0#64, 0#64, 0#64, 0#64, 1#64, 0#64, 0#64, 0#64, 0#64]) hH fits (hg4) k1 k2 k3 hR6 rfl hpos (rR hd)
    have hrne : (rows.map fun t => ((t.addr, t.before) : Cell)) ≠ [] := ne_of_len (by rw [List.length_map, g1]; exact hpos)
    have hdne : st.dict ≠ [] := fun e => by
      obtain ⟨x, hx, ex⟩ := chainT_last (H := H) (tag := 1#64) zeroD hrne
      have : st.preDigest H = zeroD := by unfold Stmt.preDigest Stmt.preCells; rw [e]; rfl
      exact hz x (.inr (g4 x hx)) (ex.trans (g2.symm.trans (b3.trans this)))
    have e1 := g2.symm.trans b3
    have e2 := g3.symm.trans b4
    have hl : (rows.map fun t => ((t.addr, t.before) : Cell)).length = st.preCells.length :=
      chainT_length hno _ _ hrne (by unfold Stmt.preCells; simpa using hdne) (by rw [List.length_map, g1]; omega)
        (by unfold Stmt.preCells; rw [List.length_map]; exact sized.dict) g4 mPre e1
    have hl2 : (rows.map fun t => ((t.addr, t.after) : Cell)).length = st.postCells.length := by
      unfold Stmt.preCells at hl; unfold Stmt.postCells
      simp only [List.length_map] at hl ⊢; exact hl
    have h1 := (chainT_inj hno 0 _ _ hl g4 mPre e1).2
    have h2 := (chainT_inj hno 0 _ _ hl2 g5 mPost e2).2
    obtain rfl : rows = st.dict := touched_ext h1 h2
    exact ⟨g1, g6, g7⟩

/-- `entrySrc`'s run, split. -/
theorem EntryRuns.rest {b : SemBook} {mem : Heap} {sponge : SpongeRel} {H : Dig → Dig → Dig} {K : Nat} {ret : Word}
    (h : EntryRuns b mem sponge H K ret) : ∃ p q1 q2 : Word,
      (let seed := H (seedOf mem).1 (seedOf mem).2;
        RunsTo b mem sponge K (BitVec.ofNat 64 PanZk.Zkvm.SbpfChiplets.rCodeHash) 0#64 (codePairsOf mem + roPairsOf mem)
          [(mem 2#64).1, seed.1, seed.2.1, seed.2.2.1, seed.2.2.2] p) ∧
      RunsTo b mem sponge K (BitVec.ofNat 64 PanZk.Zkvm.SbpfChiplets.rOpTab) 0#64 (mem 0#64).2 [(mem 12#64).2] q1 ∧
      RunsTo b mem sponge K (BitVec.ofNat 64 PanZk.Zkvm.SbpfChiplets.rDecode) 0#64 (mem 1#64).2
        [(mem 2#64).1, (mem 12#64).2, (mem 10#64).2] q2 ∧
      Queried H sponge (seedOf mem) ∧
      EntryRest b mem sponge H K ret (rec4 mem p) ((mem 10#64).2 + (mem 1#64).1) (mem 2#64).2 (mem 3#64).1 (mem 18#64).2 := by
  unfold EntryRuns at h
  dsimp only at h
  obtain ⟨p, q1, q2, c, out, t, top, bus, rP, rT, rD, hc, rX, hf, rC, rR, hr, hqr, qS, qC, qR⟩ := h
  exact ⟨p, q1, q2, rP, rT, rD, qS, c, out, t, top, bus, hc, rX, hf, rC, rR, hr, hqr, qC, qR⟩

/-- **A run of the sBPF book proves its statement.** `h` is an execution of the book's entry region that did
not trap, with less than `2 ^ 31` fuel, and `hroot` says that the record it returned is the settled root of
the statement `st`. Then the word machine runs the statement's program to its result, or the trace and the
statement's own hashing exhibit a collision or a zero digest. -/
theorem callBook_run_sound {mem : Heap} {sponge : SpongeRel} {H : Dig → Dig → Dig} (hH : IsHash H sponge) (st : Stmt)
    (sized : st.Sized) {a0 a1 fi ret fo : Word} (hfuel : fi.toNat < 2 ^ 31)
    (h : BookSem callBook mem sponge ⟨0#64, a0, a1, fi, ret, fo, 0#64, []⟩) (hroot : rec4 mem ret = st.root H) :
    st.Proves ∨ Broken H sponge (st.blocks H) := by
  by_cases hb : Broken H sponge (st.blocks H)
  · exact .inr hb
  refine .inl ?_
  have hno : ¬ Clash H sponge (st.blocks H) := fun h => hb (.inl h)
  have hz : ∀ x, (x ∈ st.blocks H ∨ Queried H sponge x) → H x.1 x.2 ≠ zeroD := fun x h e => hb (.inr ⟨x, h, e⟩)
  have reg : ∀ s ∈ callBook.srcs, IsRegion callBook s := fun s hs => isRegion_of_mem callBook_checks.2.1 hs
  have base : ∀ s ∈ PanZk.Zkvm.SbpfChiplets.sbpfBook.srcs, s ∈ callBook.srcs := fun s hs =>
    List.mem_append_left _ (List.mem_append_left _ hs)
  have hR0 : IsRegion callBook entrySrc := reg _ (base _ (List.mem_of_getElem? (i := 0) rfl))
  have hR6 : IsRegion callBook dictSrc := reg _ (base _ (List.mem_of_getElem? (i := 6) rfl))
  have hR7 : IsRegion callBook sbpfCodeHashSrc := reg _ (base _ (List.mem_of_getElem? (i := 7) rfl))
  have hR9 : IsRegion callBook decodeSrc := reg _ (base _ (List.mem_of_getElem? (i := 9) rfl))
  have hR10 : IsRegion callBook opTabSrc := reg _ (base _ (List.mem_of_getElem? (i := 10) rfl))
  obtain ⟨K, hK⟩ : ∃ K, K + 1 = 2 ^ 31 := ⟨2 ^ 31 - 1, by decide⟩
  have hrun : RunsTo callBook mem sponge (K + 1) 0#64 a0 a1 [] ret := ⟨callBook_plain, fi, fo, by omega, h⟩
  obtain ⟨hok, hent⟩ := entry_of_run hH hR0 hrun
  clear hrun h hfuel
  obtain ⟨p, q1, q2, rP, rT, rD, qS, hrest⟩ := hent.rest
  have mRoot : ∀ x ∈ rootBlocks H (st.progDigest H) (st.regsD H) (st.preDigest H) (st.postDigest H) st.ver.toWord st.exitCode
      st.cuUsed st.bus (st.callsDigest H), x ∈ st.blocks H := fun x hx => by
    unfold Stmt.blocks; simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (.inl hx))))
  have mProg : ∀ x ∈ st.seed :: chainBlocks H 1#64 0 (H st.seed.1 st.seed.2) st.progCells, x ∈ st.blocks H := fun x hx => by
    unfold Stmt.blocks; simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (.inr hx))))
  have mRegs : ∀ x ∈ regsBlocks H st.regs st.stackLen st.heapLen st.inputLen st.height, x ∈ st.blocks H := fun x hx => by
    unfold Stmt.blocks; simp only [List.mem_append]; exact .inl (.inl (.inl (.inr hx)))
  have mPre : ∀ x ∈ chainBlocks H 1#64 0 zeroD st.preCells, x ∈ st.blocks H := fun x hx => by
    unfold Stmt.blocks; simp only [List.mem_append]; exact .inl (.inl (.inr hx))
  have mPost : ∀ x ∈ chainBlocks H 2#64 0 zeroD st.postCells, x ∈ st.blocks H := fun x hx => by
    unfold Stmt.blocks; simp only [List.mem_append]; exact .inl (.inr hx)
  have mCalls : ∀ x ∈ callsBlock (chainT H 1#64 0 (domCalls, 0#64, 0#64, 0#64) (tapeCells st.tape))
      (BitVec.ofNat 64 (tapeCells st.tape).length) :: chainBlocks H 1#64 0 (domCalls, 0#64, 0#64, 0#64) (tapeCells st.tape),
      x ∈ st.blocks H := fun x hx => by
    unfold Stmt.blocks; simp only [List.mem_append]; exact .inr hx
  have core : HeaderCore mem :=
    { ver := hok.ver, table := hok.table, budget := hok.budget, lens := hok.lens, gapped := hok.gapped
      small := fun v hv => hok.small v (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
        rcases hv with h | h | h | h <;> simp [h]) }
  refine proves_of_parts hH hR6 hR7 sized hno hz mRoot mRegs mPre mPost mCalls hK core hrest hroot fun b1 b5 => ?_
  have ne_of_len : ∀ {l : List Cell}, 0 < l.length → l ≠ [] := fun h e => by rw [e] at h; exact absurd h (by decide)
  have small : ∀ v ∈ [(mem 1#64).1, (mem 1#64).2, (mem 2#64).1, (mem 2#64).2, (mem 3#64).1, (mem 3#64).2, (mem 9#64).1, (mem 9#64).2,
    (mem 10#64).1, (mem 10#64).2, (mem 12#64).2, (mem 22#64).1, (mem 22#64).2], v.toNat < 2 ^ 31 := hok.small
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at small
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := small
  have hcp : (codePairsOf mem).toNat = ((mem 1#64).2.toNat + 1) / 2 := by
    unfold codePairsOf
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hrp : (roPairsOf mem).toNat = ((mem 3#64).1.toNat + 15) / 16 := by
    unfold roPairsOf
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hsum : (codePairsOf mem + roPairsOf mem).toNat = (codePairsOf mem).toNat + (roPairsOf mem).toNat := by
    rw [BitVec.toNat_add]; omega
  obtain ⟨v1, v2⟩ := codeHash_chain (d := H (seedOf mem).1 (seedOf mem).2) hH hR7 (.inr rfl) rP
  have hent0 := hok.entry
  rw [show max 1 ((codePairsOf mem + roPairsOf mem).toNat - (0#64 : Word).toNat) = (codePairsOf mem).toNat + (roPairsOf mem).toNat by
    rw [hsum]; simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega, BitVec.add_zero] at v1 v2
  have hs0 := sized.some
  have hs1 := sized.code
  have hs2 := sized.ro
  have hplen : st.progCells.length = (st.code.length + 1) / 2 + (st.ro.length + 15) / 16 := by
    unfold Stmt.progCells Stmt.codeCells
    rw [List.length_append, packCells_length]; simp
  have he : chainT H 1#64 0 (H (seedOf mem).1 (seedOf mem).2) (heapCells mem (mem 2#64).1 ((codePairsOf mem).toNat + (roPairsOf mem).toNat)) =
      chainT H 1#64 0 (H st.seed.1 st.seed.2) st.progCells := v1.symm.trans b1
  have hl := chainT_length hno _ _ (ne_of_len (by rw [heapCells_length]; omega)) (ne_of_len (by rw [hplen]; omega))
    (by rw [heapCells_length]; omega) (by rw [hplen]; omega) v2 (fun x hx => mProg x (List.mem_cons_of_mem _ hx)) he
  obtain ⟨hsd, hcells⟩ := chainT_inj hno 0 _ _ hl v2 (fun x hx => mProg x (List.mem_cons_of_mem _ hx)) he
  obtain ⟨w1, w2⟩ := eq_of_no_clash hno (a := (seedOf mem).1) (b := (seedOf mem).2) qS (mProg _ List.mem_cons_self) hsd
  simp only [seedOf, seedBlock, Prod.mk.injEq] at w1 w2
  obtain ⟨_, xver, xn, xent⟩ := w1
  obtain ⟨xrl, xtv, xrv, xgp⟩ := w2
  have hN : (mem 1#64).2.toNat = st.code.length := by rw [xn, Stmt.numSlots, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs1]
  have hRL : (mem 3#64).1.toNat = st.ro.length := by rw [xrl, Stmt.roLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs2]
  have hro : st.roVaddr.toNat + st.ro.length ≤ 2 ^ 33 := by
    have h1 := hok.ro; have h2 := hok.roEnd
    rw [BitVec.toNat_add, hRL] at h2
    rw [xrv] at h1 h2
    omega
  have hccells : heapCells mem (mem 2#64).1 (codePairsOf mem).toNat = st.codeCells ∧
      heapCells mem (mem 2#64).2 (roPairsOf mem).toNat = packCells ((st.ro.length + 15) / 16) st.ro := by
    rw [heapCells_append] at hcells
    have := List.append_inj hcells (by rw [heapCells_length]; unfold Stmt.codeCells; simp; omega)
    refine ⟨this.1, ?_⟩
    rw [← this.2, hok.roBase]; simp
  refine { slots := xn, short := by omega, entry := by rw [← xent, ← hN]; exact hent0, text := xtv, gaps := xgp, fits := hro
           window := ⟨0, by rw [xrv]; exact (BitVec.add_zero _).symm, by rw [hRL]; omega⟩, bytes := fun ro hrois k hk => ?_
           table := ⟨.whole (mem 10#64).2, rfl, ?_, ?_, fun cfg hv hn => ?_⟩ }
  · have hk' : k < st.ro.length := by rw [← hRL]; exact hk
    rw [xrv]
    show ro (st.roVaddr + BitVec.ofNat 64 k) = arenaBytes mem (mem 2#64).2 (st.roVaddr + BitVec.ofNat 64 k - st.roVaddr)
    rw [hrois k hk', BitVec.add_comm, BitVec.add_sub_cancel]
    exact (pack_byte (cellsAt_heapCells hccells.2) (by omega) (by omega) (List.getElem?_eq_getElem hk')).symm
  · show _ = _ + _
    rw [xent]
  · rintro c p rfl hp
    have hp : p.toNat < st.numSlots.toNat := hp
    rw [← xn] at hp
    rw [BitVec.toNat_add]; omega
  · refine decoded_whole (slots_of_tables (cfg := cfg) hR10 hR9 rT (by rw [hn, ← xn]; exact rD) (by rw [hv]; exact xver.symm)
      fun i hi => ?_) (by rw [hn, ← xn]; omega)
    refine codeAt_code (cellsAt_heapCells hccells.1) ?_
    have : i.toNat < cfg.numSlots.toNat := hi
    rw [hn, ← xn, hN] at this
    exact this

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.book_run
  PanZk.Zkvm.SbpfChipletSound.proves_of_facts
  PanZk.Zkvm.SbpfChipletSound.proves_of_parts
  PanZk.Zkvm.SbpfChipletSound.callBook_run_sound
