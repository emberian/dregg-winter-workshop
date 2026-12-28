-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import PanZk.Zkvm.RvCfgWrap
import PanZk.Zkvm.TransparentMachineEmit
import PanZk.Zkvm.TransparentMachineTrace
import PanZk.Zkvm.SolanaSquaredBook.SettleV3

/-!
# Checking a registered bound state proof against a trace

A 4/17 state proof has a 36-word statement. Each descriptor is checked
against the lowering of its own verifier steps and opening. The header
names the encoded state book. The wiring ties 31 variable words to the
same streams on which the machine checked those programs.

A binary verifier accepting is distinct from extracting a table. The
trace checks below take the extracted rows, links and sponge records.
They derive the wide entry run, including the local return pointer and
remaining fuel. The verifier alone supplies no extracted rows.
-/

namespace PanZk.Zkvm.SolanaSquared.BoundStateTrace

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmField192
open PanZk.Zkvm.SemVmBookDigest (bookDomain digestBytes)
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.TransparentRun (Streams VOp)
open PanZk.Zkvm.TransparentMachine (Child Seg lower loaded nameOf describes readBy IsProof
  statedWords whole_of_isProof machineBook machineBook_costs machineBook_over192)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.LastProofSteps (Circuit Hashing Whole)
open RvCfgWrap (childStatement)
open Dsig.BinField (bin192)

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def abi : StateAbi := ⟨4, 17⟩

/-- Inputs of `TransparentMachine.childOf` after reading the shape files. -/
structure Source where
  shape : Fold.Shape bin192
  opening : TransparentOpeningPlan.Shape

def Source.programs (s : Source) : List (List (VOp bin192)) :=
  let v := s.shape.verifier
  let runs := v.steps.map (·.prog)
  let g := ((LastProofSteps.streamWords runs []).getD 2 0 + 24) / 25 * 25
  let op := LastProofSteps.opening s.opening v.rootPos v.rootLen g v.openStart.cur
    v.openStart.epos v.claimOff v.claimVars
  runs ++ [op.prog]

def Source.child (s : Source) (segs : List (Seg bin192)) : Child :=
  let p := s.shape.places
  { calls := s.shape.verifier.allCalls, segs
    sponges := TransparentOpeningNative.sponges bin192 s.opening
    aliases := TransparentOpeningNative.aliases bin192 s.opening
    lanes := s.shape.verifier.openStart.cur.apos
    wiring := p.wiring.map fun (i, w) => (p.header + i, w)
    stated := (List.range s.shape.words).map (p.header + ·)
    exports := loaded segs 2 }

/-- The six digest words of the SVS1 file followed by its hash domain and rounds. -/
def identityWords (b : SemBook) : List Word :=
  let bs := encodeStateBook b abi
  let digest := Dsig.Emit.turboShake256List bs.data.toList bookDomain digestBytes
  ((List.range 6).map fun i => leWord ((digest.drop (8*i)).take 8)) ++ [0x1f#64, 12#64]

def fixed (entry : Nat) : List (Nat × Word) :=
  [(0,BitVec.ofNat 64 entry), (1,0#64), (2,0#64), (3,4294967296#64), (10,0#64)]

def pins (b : SemBook) (entry header : Nat) : List (Nat × Word) :=
  ((identityWords b).zipIdx.map fun (w,i) => (header - 8 + i, w)) ++
    (fixed entry).map fun (i,w) => (header + i, w)

def pinned (segs : List (Seg bin192)) (p : Nat × Word) : Bool :=
  segs.any fun seg => seg.words.contains (0, p.1, p.2)

/-- The registered child is built from the same lowerings that the
descriptor names. No separate circuit, hashing schedule or selector
map is supplied by the proof sender. -/
structure Registered (b : SemBook) (entry : Nat) where
  fits : entry < 2 ^ 64
  D : List Word
  src : Source
  segs : List (Seg bin192)
  lowered : src.programs.mapM (lower 2) = some segs
  desc : describes D (src.child segs) = true
  len : src.shape.words = 36
  room : 8 ≤ src.shape.places.header
  covers : src.shape.places.wiring.map Prod.fst = varying 36
  constants : (pins b entry src.shape.places.header).all (pinned segs) = true

def register (b : SemBook) (entry : Nat) (D : List Word) (s : Source) : Option (Registered b entry) :=
  if small : entry < 2 ^ 64 then
    match h : s.programs.mapM (lower 2) with
    | none => none
    | some segs =>
      if hd : describes D (s.child segs) = true then
        if n : s.shape.words = 36 then
          if r : 8 ≤ s.shape.places.header then
            if c : s.shape.places.wiring.map Prod.fst = varying 36 then
              if k : (pins b entry s.shape.places.header).all (pinned segs) = true then
                some ⟨small, D, s, segs, h, hd, n, r, c, k⟩
              else none
            else none
          else none
        else none
      else none
  else none

variable {b : SemBook} {entry : Nat} {S : Streams}

namespace Registered

def child (d : Registered b entry) := d.src.child d.segs
def name (d : Registered b entry) := dgAt (nameOf 12 d.D) 0

theorem slots (d : Registered b entry) :
    d.child.stated = (List.range 36).map (d.src.shape.places.header + ·) := by
  change (List.range d.src.shape.words).map _ = _
  rw [d.len]

theorem size (d : Registered b entry) : d.child.stated.length = 36 := by simp [d.slots]

theorem selected (d : Registered b entry) (S : Streams) (i : Nat) (hi : i < 36) :
    childStatement d.child S i = S 0 (d.src.shape.places.header + i) := by
  simp [childStatement, d.slots, List.getD_eq_getElem?_getD, hi]

theorem constant (d : Registered b entry) (h : IsProof d.child S)
    {p : Nat × Word} (hp : p ∈ pins b entry d.src.shape.places.header) : S 0 p.1 = p.2 := by
  obtain ⟨seg, hm, hw⟩ := List.any_eq_true.mp (List.all_eq_true.mp d.constants p hp)
  obtain ⟨_, hs⟩ := h.segs seg hm
  exact hs.2.2 _ (List.contains_iff_mem.mp hw)

theorem header (d : Registered b entry) (h : IsProof d.child S) :
    ∀ p ∈ fixed entry, childStatement d.child S p.1 = p.2 := by
  intro p hp
  have lt : p.1 < 36 := by
    simp only [fixed, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
  rw [d.selected S _ lt]
  exact d.constant h (p := (d.src.shape.places.header + p.1, p.2))
    (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))

/-- Only the statement, wiring and lane positions of a last-proof
circuit occur in `Whole`. No last-proof table is being claimed here. -/
def layout (d : Registered b entry) : Circuit :=
  ⟨#[], 0, #[], 0, [], [], d.child.stated, 0, d.src.shape.places.header,
    d.src.shape.places.wiring, 0, some (d.child.lanes, 0)⟩

def hashing (d : Registered b entry) : Hashing :=
  ⟨64, d.child.calls, d.child.sponges, d.child.aliases⟩

theorem whole (d : Registered b entry) (h : IsProof d.child S) :
    Whole d.src.programs d.layout d.hashing (statedWords d.child S) S :=
  whole_of_isProof _ _ h 2 _ d.lowered _ _ rfl
    (fun i w hw => List.mem_map.mpr ⟨(i,w), hw, rfl⟩)
    (fun _ _ eq => by cases eq; rfl) rfl rfl rfl

end Registered

/-- The executable registration returns the descriptor and verifier that
were passed in. In particular the name in a closing key is computed on D. -/
theorem register_sound {D : List Word} {s : Source} {d : Registered b entry}
    (ok : register b entry D s = some d) :
    d.D = D ∧ d.src = s ∧ d.name = dgAt (nameOf 12 D) 0 ∧
    describes D d.child = true ∧ s.programs.mapM (lower 2) = some d.segs := by
  unfold register at ok
  iterate 7 (split at ok <;> try contradiction)
  cases ok
  exact ⟨rfl, rfl, rfl, by assumption, by assumption⟩

/-- This finite comparison reads variable words at the wiring run's
positions. Only the five fixed words are read directly from the header. -/
def matchesEntry (d : Registered b entry) (S : Streams) (T : Trace) : Bool :=
  ((List.range 36).all fun i => decide (i ∈ varying 36) ||
    T.entry (entryWord 4 i) == S 0 (d.src.shape.places.header + i)) &&
  d.src.shape.places.wiring.all fun x => T.entry (entryWord 4 x.1) == S 0 x.2

theorem entry_eq {d : Registered b entry} {T : Trace}
    (whole : Whole d.src.programs d.layout d.hashing (statedWords d.child S) S)
    (ok : matchesEntry d S T = true) (i : Nat) (hi : i < 36) :
    T.entry (entryWord 4 i) = childStatement d.child S i := by
  rw [d.selected S i hi]
  simp only [matchesEntry, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at ok
  rcases ok.1 i hi with hv | e
  · rw [← d.covers] at hv
    obtain ⟨⟨j,w⟩, hw, rfl⟩ := List.mem_map.mp hv
    exact (ok.2 _ hw).trans (whole.wiring j w hw).symm
  · exact e

/-! ## Replay the finite trace obligations -/

private def every {α : Type} (xs : List α) (f : α → Nat → Bool) :=
  xs.zipIdx.all fun x => f x.1 x.2

private theorem at_index {α : Type} {xs : List α} {f : α → Nat → Bool}
    (ok : every xs f = true) (i : Nat) (hi : i < xs.length) : f xs[i] i = true :=
  List.all_eq_true.mp ok (xs[i], i) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi))

private def link (L : Link) : Bool :=
  every L.hosts fun h k => every h.ports fun p j => every h.lanes fun w u =>
    !(w p.en).getLsbD 0 || L.entry (L.ptr k j u) == portWords p w

private theorem link_ok {L : Link} (ok : link L = true) : L.Ok := by
  intro k hk j hj u hu en
  have h := at_index (at_index (at_index ok k hk) j hj) u hu
  simp only [en, Bool.not_true, Bool.false_or, beq_iff_eq] at h
  exact h

private def aligned (T : Trace) (t : SemSrc × List (Nat → Word)) (p : Port) : Bool :=
  (List.range p.vals.length).all fun c =>
    every t.2 fun w i => w (p.vals.getD c 0) == T.comp t.1 p i c

private theorem aligned_ok {T : Trace} {t : SemSrc × List (Nat → Word)} {p : Port}
    (ok : aligned T t p = true) : AlignedOk T t p := by
  intro c hc i hi
  exact eq_of_beq (at_index (List.all_eq_true.mp ok c (List.mem_range.mpr hc)) i hi)

def links (b : SemBook) (T : Trace) : Bool :=
  ((execWidths T).all fun W => link (execLink T W)) &&
  link (arenaLink T) && link (hashLink T) &&
  T.tabs.all fun t =>
    let r := SemReg.compile t.1
    link (adjLink t) &&
    ((staticKeys r).all fun k => link (staticLink b T.tabs t k)) &&
    ((r.effects.filterMap treadOf).all fun tp => link (tableLink t tp)) &&
    r.alignedPorts.all fun p => decide (isPerm p) || aligned T t p

theorem links_ok {T : Trace} (ok : links b T = true) : T.LinksOk b := by
  simp only [links, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨exec, arena⟩, hash⟩, tabs⟩ := ok
  refine ⟨fun W => ?_, link_ok arena, link_ok hash, fun t ht => link_ok (tabs t ht).1.1.1,
    fun t ht k => ?_, fun t ht tp hp => ?_, fun t ht p hp np => ?_⟩
  · by_cases h : W ∈ execWidths T
    · exact link_ok (exec W h)
    · exact execLink_ok_of_not_width T W h
  · by_cases h : k ∈ staticKeys (SemReg.compile t.1)
    · exact link_ok ((tabs t ht).1.1.2 k h)
    · exact Link.static_ok_of_no_ports (staticGroup_nil _ k h)
  · exact link_ok ((tabs t ht).1.2 tp (List.mem_filterMap.mpr ⟨_, hp, rfl⟩))
  · exact aligned_ok (((tabs t ht).2 p hp).resolve_left np)

private instance (io : List Word) : Decidable (SpongeReal 12 0x1f io) := by
  unfold SpongeReal
  infer_instance

private instance (io : List Word) : Decidable (PermReal 12 io) := by
  unfold PermReal
  infer_instance

def hashes (T : Trace) : Bool :=
  ((List.range (2 ^ T.spongeLg)).all fun j => decide (SpongeReal 12 0x1f (spongeRec T j))) &&
  T.tabs.all fun t => (SemReg.compile t.1).alignedPorts.all fun p =>
    if isPerm p then t.2.all fun w => decide (PermReal 12 (p.vals.map w))
    else (List.range t.2.length).all fun i => decide (SpongeReal 12 0x1f (compRec T t.1 p i))

theorem hashes_ok {T : Trace} (ok : hashes T = true) : ∀ io, T.spongeRel io → realSponge 12 0x1f io := by
  simp only [hashes, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at ok
  rintro _ (⟨j, hj, rfl⟩ | ⟨t, ht, p, hp, np, i, hi, rfl⟩ | ⟨t, ht, p, hp, pm, w, hw, rfl⟩)
  · exact .inl (ok.1 j hj)
  · have h := ok.2 t ht p hp
    rw [ite_eq_right np] at h
    exact .inl (of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi)))
  · have h := ok.2 t ht p hp
    rw [ite_eq_left pm] at h
    exact .inr (of_decide_eq_true (List.all_eq_true.mp h w hw))

/-- The state ABI is fixed here, including the non-oblivious entry
offsets. These are the rows that the two state programs use. -/
def state (entry : Nat) (t : Trace) : Trace :=
  { t with stateAbi := some abi, root := entry, rootMode := .arenaHashPtr, obl := false }

/-- The same row checks apply when comparing with the caller's selected
statement or with the actual verifier streams. -/
def checkRows (b : SemBook) (T : Trace) (matched : Bool) : Bool :=
  matched && (T.entry entryWEn == BitVec.allOnes 64) &&
    decide ((stateEntryCircuit abi false).Sat T.entry) &&
    decide (T.RootCopy (stateEntryRecord abi false)) &&
    ((tableLanes T.tabs).all fun l => decide (l.1 ∈ b.srcs) &&
      decide ((SemReg.compile l.1).circuit.Sat l.2) && checkProducts192 (SemReg.compile l.1) l.2) &&
    links b T && hashes T

def replay (d : Registered b entry) (S : Streams) (t : Trace) : Bool :=
  let T := state entry t
  checkRows b T (matchesEntry d S T)

/-- Check the 36 words of the caller's out record before the streams
from its verifier call have been recovered. -/
def checkSelected (b : SemBook) (entry : Nat) (st : Nat → Word) (t : Trace) : Bool :=
  let T := state entry t
  checkRows b T ((List.range 36).all fun i => T.entry (entryWord 4 i) == st i)

/-- Transport the 31 variable values through the verified wiring. In
particular changing either local word 8 or 9 invalidates this comparison. -/
theorem replay_of_selected {t : Trace} {d : Registered b entry} {st : Nat → Word}
    (proof : IsProof d.child S)
    (same : ∀ i < 36, childStatement d.child S i = st i)
    (check : checkSelected b entry st t = true) : replay d S t = true := by
  simp only [checkSelected, replay, checkRows, Bool.and_eq_true] at check ⊢
  obtain ⟨⟨⟨⟨⟨⟨words, en⟩, sat⟩, copy⟩, rows⟩, good⟩, hash⟩ := check
  refine ⟨⟨⟨⟨⟨⟨?_, en⟩, sat⟩, copy⟩, rows⟩, good⟩, hash⟩
  have atHeader (i : Nat) (hi : i < 36) :
      (state entry t).entry (entryWord 4 i) = S 0 (d.src.shape.places.header + i) :=
    (eq_of_beq (List.all_eq_true.mp words i (List.mem_range.mpr hi))).trans
      ((same i hi).symm.trans (d.selected S i hi))
  simp only [matchesEntry, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  refine ⟨fun i hi => .inr (atHeader i hi), ?_⟩
  rintro ⟨i, w⟩ hw
  have hv : i ∈ varying 36 := by
    rw [← d.covers]
    exact List.mem_map.mpr ⟨(i,w), hw, rfl⟩
  have hi := List.mem_range.mp (List.mem_filter.mp hv).1
  exact (atHeader i hi).trans ((d.whole proof).wiring i w hw)

structure Compatible (b : SemBook) : Prop where
  field : ∀ s ∈ b.srcs, over192 (SemReg.compile s) = true
  costs : ∀ s ∈ b.srcs, 1 ≤ s.cost ∧ s.cost < 2 ^ 64

theorem compatible_of (extra : List SemSrc) (src : b.srcs = machineBook.srcs ++ extra)
    (flat : (extra.all fun s => s.ops.all rowless) = true)
    (cost : (extra.all fun s => decide (1 ≤ s.cost ∧ s.cost < 2 ^ 64)) = true) : Compatible b := by
  constructor <;> intro s hs <;> rw [src] at hs
  · rcases List.mem_append.mp hs with h | h
    · exact machineBook_over192 _ h
    · exact over192_of_rowless (List.all_eq_true.mp flat s h)
  · rcases List.mem_append.mp hs with h | h
    · exact machineBook_costs _ h
    · exact of_decide_eq_true (List.all_eq_true.mp cost s h)

def record (T : Trace) : SRec :=
  ⟨T.entry entryWRegion, T.entry entryWArg0, T.entry entryWArg1, T.entry entryWFuelIn,
    T.entry entryWRet0, T.entry entryWFuelOut, T.entry entryWStatus,
    entryPreRoots.map T.entry ++ (stateEntryArgs abi false).map T.entry⟩

/-- Every field comes from the selected words, even the two fields
that the wrapper does not forward. -/
structure Realized (b : SemBook) (entry : Nat) (st : Nat → Word) (mem : Heap) (r : SRec) : Prop where
  run : BookSem b mem (realSponge 12 0x1f) r
  region : r.region = BitVec.ofNat 64 entry
  arg0 : r.arg0 = 0#64
  arg1 : r.arg1 = 0#64
  fuel : r.fuelIn = 4294967296#64
  ok : r.status = 0#64
  ret : r.ret = st 8
  left : r.fuelOut = st 9
  pre : dgAt r.carry 0 = dgS st preAt
  args : dgAt r.carry 4 = dgS st instAt
  post : recAt mem (mem r.ret).1 = dgS st settledAt
  outs : ∀ j < 17, spineWord mem (mem r.ret).2 j = st (outsAt + j)

/-- Retain the trace's finite set of queries when a consumer needs a
collision statement scoped to those very calls. -/
theorem trace_run {d : Registered b entry} (compat : Compatible b)
    {t : Trace} (check : replay d S t = true) :
    BookSem b (heapOf t.arena) (state entry t).spongeRel (record t) := by
  let T := state entry t
  simp only [replay, checkRows, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at check
  obtain ⟨⟨⟨⟨⟨⟨_, en⟩, _⟩, copy⟩, rows⟩, good⟩, _⟩ := check
  have lint := links_ok good
  have lanes := (checked_links_sound192 b compat.field compat.costs T
    (fun l hl => ⟨(rows l hl).1.1, (rows l hl).1.2, (rows l hl).2⟩) lint).1
  obtain ⟨m, hm, eq⟩ := copy_gives_root T _ copy
  have h0 := congrArg List.head? eq
  simp [stateEntryRecord, entryRecord, CompiledSemRegion.record, en, T] at h0
  have run := lanes m hm h0.symm
  rw [← eq, stateEntry_record] at run
  exact run

theorem realize {d : Registered b entry} (compat : Compatible b) (h : IsProof d.child S)
    {t : Trace} (check : replay d S t = true) :
    Realized b entry (childStatement d.child S) (heapOf t.arena) (record t) := by
  have raw := trace_run compat check
  let T := state entry t
  simp only [replay, checkRows, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at check
  obtain ⟨⟨⟨⟨⟨⟨wires, _⟩, sat⟩, _⟩, _⟩, good⟩, hash⟩ := check
  have lint := links_ok good
  have run := bookSem_mono _ _ (hashes_ok hash) _ raw
  have word := entry_eq (d.whole h) wires
  have pin (i : Nat) (w : Word) (hi : i < 36) (hw : (i,w) ∈ fixed entry) :
      T.entry (entryWord 4 i) = w := (word i hi).trans (d.header h _ hw)
  have ok : T.entry entryWStatus = 0#64 := pin 10 0#64 (by decide) (by simp [fixed])
  obtain ⟨root, outputs⟩ := (stateEntry_reads abi false T.entry sat _ (arena_gives_entry T lint.arena)).2.1 ok
  refine ⟨run, pin 0 (BitVec.ofNat 64 entry) (by decide) List.mem_cons_self, pin 1 0#64 (by decide) (by simp [fixed]),
    pin 2 0#64 (by decide) (by simp [fixed]), pin 3 4294967296#64 (by decide) (by simp [fixed]), ok,
    word 8 (by decide), word 9 (by decide), ?_, ?_, ?_, fun j hj => ?_⟩
  · exact Dg.ext (word 4 (by decide)) (word 5 (by decide)) (word 6 (by decide)) (word 7 (by decide))
  · exact Dg.ext (word 15 (by decide)) (word 16 (by decide)) (word 17 (by decide)) (word 18 (by decide))
  · have e := congrArg (fun xs => dgAt xs 0) root.symm
    refine e.trans ?_
    exact Dg.ext (word 11 (by decide)) (word 12 (by decide)) (word 13 (by decide)) (word 14 (by decide))
  · have idx : entryWord 4 (outsAt + j) = sOut abi false j := by
      change entryWord 4 (19 + j) = 24 + 4 + 3 + 2 * j
      unfold entryWord
      simp only [ite_eq_right (show ¬ 19 + j < 4 by omega), ite_eq_right (show ¬ 19 + j < 8 by omega),
        ite_eq_right (show 19 + j ≠ 8 by omega), ite_eq_right (show 19 + j ≠ 9 by omega),
        ite_eq_right (show 19 + j ≠ 10 by omega), ite_eq_right (show ¬ 19 + j < 15 by omega),
        ite_eq_right (show ¬ 19 + j < 15 + 4 by omega)]
      omega
    have w := word (outsAt + j) (by unfold outsAt; omega)
    rw [idx] at w
    exact (outputs j hj).symm.trans w

/-- A check on the exact streams supplied by the parent. The missing
trace alternative is local to this proof, including all 36 selectors. -/
def Follow (d : Registered b entry) (S : Streams) (P : Heap → SRec → Prop) : Prop :=
  IsProof d.child S ∧ Whole d.src.programs d.layout d.hashing (statedWords d.child S) S ∧
  (∀ p ∈ pins b entry d.src.shape.places.header, S 0 p.1 = p.2) ∧
  ((¬ ∃ t, replay d S t = true) ∨ ∃ t, replay d S t = true ∧
    Realized b entry (childStatement d.child S) (heapOf t.arena) (record t) ∧
    P (heapOf t.arena) (record t))

theorem follow {d : Registered b entry} {P : Heap → SRec → Prop}
    (compat : Compatible b) (h : IsProof d.child S)
    (next : ∀ t, replay d S t = true → Realized b entry (childStatement d.child S) (heapOf t.arena) (record t) →
      P (heapOf t.arena) (record t)) :
    Follow d S P := by
  refine ⟨h, d.whole h, fun _ hp => d.constant h hp, ?_⟩
  by_cases existsTrace : ∃ t, replay d S t = true
  · obtain ⟨t, check⟩ := existsTrace
    have run := realize compat h check
    exact .inr ⟨t, check, run, next _ check run⟩
  · exact .inl existsTrace

/-- A different selected entry cannot pass on these streams. -/
#tooth wrong_entry_refused : ∀ {b : SemBook} {entry : Nat} (d : Registered b entry) (S : Streams),
    childStatement d.child S 0 ≠ BitVec.ofNat 64 entry → ¬ IsProof d.child S := by
  intro _ _ d _ bad h
  exact bad (d.header h _ List.mem_cons_self)

/-- Even the last output must come from the designated wiring copy. -/
#tooth wrong_output_refused : ∀ {b : SemBook} {entry : Nat} (d : Registered b entry) (S : Streams)
    (T : Trace) (j : Nat), IsProof d.child S → j < 17 →
    T.entry (entryWord 4 (outsAt + j)) ≠ childStatement d.child S (outsAt + j) →
    matchesEntry d S T ≠ true := by
  intro _ _ d _ _ j proof hj bad m
  exact bad (entry_eq (d.whole proof) m (outsAt + j) (by unfold outsAt; omega))

#assert_std_axioms wrong_entry_refused wrong_output_refused
#assert_std_axioms Registered.slots Registered.size Registered.selected Registered.constant
  Registered.header Registered.whole register_sound entry_eq replay_of_selected links_ok hashes_ok compatible_of trace_run realize follow

end PanZk.Zkvm.SolanaSquared.BoundStateTrace
