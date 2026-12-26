-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfSparseSound.WholeBook
import PanZk.Zkvm.SemVmHiddenSegmentPlan
import Dsig.Tooth

/-!
# `PanZk.Zkvm.PrivateTier`: runs padded to a room

A room (`Room`) is a number of lanes for each region of a book, the arena's and the sponge's sizes, and a fuel. A run is proved in it: each region's table is filled up with lanes that are not
enabled, the record that the run returns lies in the arena's last cells, and of the fuel used the statement says that it is no more than the room's.

* **Padding is inert.** `pad_sat`, `pad_enabled`: lanes that are not enabled satisfy the circuits exactly when the lanes of the run do, and the enabled lanes, whose records are all that the
  book's semantics is of, are the run's. `one_run`: a trace of the sparse book that a verifier's checks accept, of whatever shape, has one run to its root: the touched words, the call
  records, the exit code and the units of any two statements with the root are the same. `padding_is_inert` relates a trace to its idle extension in the chosen room.
  Both have the same public entry words and enabled records. The padded layout is the room's.
* **The statement carries no length.** `statement_of_room`: the entry's words that a verifier pins are a function of the room and the root (`Room.statement`). `plan_of_room`: the committed table's
  layout, from which the shapes of all messages are computed, is one of the room, whatever lanes the table has. `fuel_within`: what the proof says of the fuel is a bound that the room has.
-/

namespace PanZk.Zkvm.PrivateTier

open PanZk.Zkvm.SemVmLinks
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfWordSem
open PanZk.Zkvm.SbpfChipletSound
open PanZk.Zkvm.SbpfSparse
open PanZk.Zkvm.SbpfSparseSound
open Dsig.Piop Dsig.Piop.Twist

set_option autoImplicit false

/-! ## Rooms -/

structure Room where
  /-- The `log2` of each region's lanes, in the book's order. -/
  lanes : List Nat
  /-- The `log2` of the arena's words. -/
  arena : Nat
  /-- The `log2` of the hashes. -/
  hashes : Nat
  fuel : Word

/-- The shape of every proof in the room. -/
def Room.shape (r : Room) : HiddenBookSound.Shape where
  lvs := r.lanes.map some
  root := 0
  obl := true
  spongeLg := r.hashes

/-- The cell of the record that a run in the room returns: the last there is. -/
def Room.last (r : Room) : Word := BitVec.ofNat 64 (2 ^ (r.arena - 1) - 2)

/-- The entry's words that a statement in the oblivious mode fixes: the entry lane's flag, the region, the two arguments, the fuel given, the result's cell, the status, the most fuel used, and the
settled root. The fuel left is not among them. -/
def pins : List Nat :=
  [entryWEn, entryWRegion, entryWArg0, entryWArg1, entryWFuelIn, entryWRet0, entryWStatus, entryWFuelEnv] ++ (List.range 4).map entryWSettledRoot

/-- What a verifier fixes them to, for a proof with the root `d`. -/
def Room.statement (r : Room) (d : Dig) : List Word := [BitVec.allOnes 64, 0#64, 0#64, 0#64, r.fuel, r.last, 0#64, r.fuel] ++ words d

/-- The trace's entry is the statement's. -/
def Pinned (r : Room) (T : Trace) (d : Dig) : Prop := T.obl = true ∧ pins.map T.entry = r.statement d

/-- **Of a proof's statement only the root is the run's.** Two traces in one room, whatever ran in them, have the same words there but for the last four. -/
theorem statement_of_room {r : Room} {T U : Trace} {d e : Dig} (hT : Pinned r T d) (hU : Pinned r U e) :
    (pins.map T.entry).take 8 = (pins.map U.entry).take 8 ∧ (pins.map T.entry).drop 8 = words d ∧ (pins.map U.entry).drop 8 = words e := by
  rw [hT.2, hU.2]; exact ⟨rfl, rfl, rfl⟩

/-- **The layout is the room's.** The plan of the committed table, of which every segment's place and every message's size is a function, does not look at the table. -/
theorem plan_of_room (G : HiddenPlacement.Geom) (b : SemBook) (r : Room) (W W' : Nat → Nat) :
    HiddenTiled.planOf (HiddenBookSound.readTrace G b r.shape W) = HiddenTiled.planOf (HiddenBookSound.readTrace G b r.shape W') := by
  rw [HiddenTiled.plan_read, HiddenTiled.plan_read]

/-- What the proof says of the fuel used: that it is no more than the room's. -/
theorem fuel_within {r : Room} {T : Trace} {d : Dig} (h : Pinned r T d) (hEntry : (entryCircuit T.rootMode T.obl).Sat T.entry) :
    (T.entry entryWFuelIn).toNat - (T.entry entryWFuelOut).toNat ≤ r.fuel.toNat := by
  obtain ⟨_, _, _, _, f⟩ := entryCircuit_sound _ _ _ hEntry
  have e : T.entry entryWFuelEnv = r.fuel := by
    have := congrArg (fun l => l.getD 7 0#64) h.2
    simpa [pins, Room.statement] using this
  rw [← e]
  exact (f h.1).2

/-! ## Lanes that do nothing -/

/-- A lane of the region that is not enabled, and satisfies its rows. -/
def Idle (src : SemSrc) (w : Nat → Word) : Prop := w wEn = 0#64 ∧ (compile src).circuit.Sat w ∧ (compile src).FieldSat w

/-- The trace with more lanes in each table. -/
def pad (T : Trace) (more : SemSrc → List (Nat → Word)) : Trace := { T with tabs := T.tabs.map fun t => (t.1, t.2 ++ more t.1) }

theorem mem_pad {T : Trace} {more : SemSrc → List (Nat → Word)} {l : SemSrc × (Nat → Word)} :
    l ∈ tableLanes (pad T more).tabs ↔ l ∈ tableLanes T.tabs ∨ ∃ t ∈ T.tabs, l.1 = t.1 ∧ l.2 ∈ more t.1 := by
  simp only [tableLanes, pad, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, w, hw, rfl⟩
    rcases List.mem_append.1 hw with hw | hw
    · exact .inl ⟨t, ht, w, hw, rfl⟩
    · exact .inr ⟨t, ht, rfl, hw⟩
  · rintro (⟨t, ht, w, hw, rfl⟩ | ⟨t, ht, e, hw⟩)
    · exact ⟨_, ⟨t, ht, rfl⟩, w, List.mem_append_left _ hw, rfl⟩
    · exact ⟨_, ⟨t, ht, rfl⟩, l.2, List.mem_append_right _ hw, Prod.ext e.symm rfl⟩

/-- **The lanes satisfy their rows exactly when those of the run do.** -/
theorem pad_sat {b : SemBook} {T : Trace} {more : SemSrc → List (Nat → Word)} (idle : ∀ t ∈ T.tabs, ∀ w ∈ more t.1, Idle t.1 w) (active : ∀ t ∈ T.tabs, t.1 ∈ b.srcs) :
    (∀ l ∈ tableLanes (pad T more).tabs, l.1 ∈ b.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2) ↔
      ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2 := by
  refine ⟨fun h l hl => h l (mem_pad.2 (.inl hl)), fun h l hl => ?_⟩
  rcases mem_pad.1 hl with hl | ⟨t, ht, e, hw⟩
  · exact h l hl
  · obtain ⟨_, s, f⟩ := idle t ht l.2 hw
    rw [e]; exact ⟨active t ht, s, f⟩

/-- The records of the lanes that are enabled, which are all that `BookSem` is of. -/
def did (T : Trace) : List (List Word) :=
  ((tableLanes T.tabs).filter fun l => decide (l.2 wEn = BitVec.allOnes 64)).map fun l => (compile l.1).record.map l.2

/-- **What a padded trace did is what the trace did.** -/
theorem pad_enabled {T : Trace} {more : SemSrc → List (Nat → Word)} (idle : ∀ t ∈ T.tabs, ∀ w ∈ more t.1, w wEn = 0#64) : did (pad T more) = did T := by
  have off : ∀ (src : SemSrc) (l : List (Nat → Word)), (∀ w ∈ l, w wEn = 0#64) →
      (l.map fun w => (src, w)).filter (fun l : SemSrc × (Nat → Word) => decide (l.2 wEn = BitVec.allOnes 64)) = [] := by
    intro src l h
    refine List.filter_eq_nil_iff.2 fun x hx => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    simp only [decide_eq_true_eq]
    rw [h w hw]; decide
  suffices ∀ tabs : List (SemSrc × List (Nat → Word)), (∀ t ∈ tabs, ∀ w ∈ more t.1, w wEn = 0#64) →
      (tableLanes (tabs.map fun t => (t.1, t.2 ++ more t.1))).filter (fun l => decide (l.2 wEn = BitVec.allOnes 64)) =
        (tableLanes tabs).filter fun l => decide (l.2 wEn = BitVec.allOnes 64) by
    unfold did pad; rw [this T.tabs idle]
  intro tabs
  induction tabs with
  | nil => intro _; rfl
  | cons t tabs ih =>
    intro h
    simp only [tableLanes, List.map_cons, List.flatMap_cons, List.filter_append, List.map_append] at ih ⊢
    rw [off t.1 (more t.1) (h t List.mem_cons_self), List.append_nil, ih fun t ht => h t (List.mem_cons_of_mem _ ht)]

/-! ## One root, one run -/

/-- What a verifier's checks of a trace of `b` with the settled root `d` establish (`trace_runs`), but for its links, which hold or a check passes on few coins. -/
structure Checked (b : SemBook) (rounds : Nat) (dom : UInt8) (T : Trace) (d : Dig) : Prop where
  sat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2
  tab : ∀ j, j < 2 ^ T.spongeLg → ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ spongeRec T j = spongeRecOf rounds v
  comp : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → ∀ i, i < t.2.length →
    ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ compRec T t.1 p i = spongeRecOf rounds v
  perm : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, isPerm p → ∀ w ∈ t.2, PermReal rounds (p.vals.map w)
  plain : T.stateAbi = none
  mode : T.rootMode = .arenaHashPtr
  entry : (entryCircuit T.rootMode T.obl).Sat T.entry
  copy : T.RootCopy entryRecord
  en : T.entry entryWEn = BitVec.allOnes 64
  region : T.entry entryWRegion = 0#64
  status : T.entry entryWStatus = 0#64
  fuel : (T.entry entryWFuelIn).toNat < 2 ^ 31
  root : (T.entry (entryWSettledRoot 0), T.entry (entryWSettledRoot 1), T.entry (entryWSettledRoot 2), T.entry (entryWSettledRoot 3)) = d

/-- What a run did, as its statement has it. -/
structure Same (st st' : Stmt) : Prop where
  touched : st.dict = st'.dict
  calls : st.tape = st'.tape
  exit : st.exitCode = st'.exitCode
  units : st.cuUsed = st'.cuUsed

/-- **An execution of the sparse book is of one run.** Any two statements with the root that it returned are of the same touched words, call records, exit code and units. -/
theorem one_run {mem : Heap} {sponge : SpongeRel} {H : Dig → Dig → Dig} (hH : IsHash H sponge) {a0 a1 fi ret fo : Word} (hfuel : fi.toNat < 2 ^ 31)
    (h : BookSem sparseCallBook mem sponge ⟨0#64, a0, a1, fi, ret, fo, 0#64, []⟩) {st st' : Stmt} (sized : st.Sized) (sized' : st'.Sized) {salt salt' : Dig}
    (e : rec4 mem ret = sparseRoot st H salt) (e' : rec4 mem ret = sparseRoot st' H salt') :
    Same st st' ∨ Clash H sponge (sparseBlocks st H salt) ∨ Clash H sponge (sparseBlocks st' H salt') := by
  by_cases no : Clash H sponge (sparseBlocks st H salt)
  · exact .inr (.inl no)
  by_cases no' : Clash H sponge (sparseBlocks st' H salt')
  · exact .inr (.inr no')
  refine .inl ?_
  -- The run's own lists, each equal to a statement's.
  have reg : ∀ {s : SemSrc} (i : Nat), sparseCallBook.srcs[i]? = some s → IsRegion sparseCallBook s := fun _ h => sparse_region (List.mem_of_getElem? h)
  obtain ⟨K, hK⟩ : ∃ K, K + 1 = 2 ^ 31 := ⟨2 ^ 31 - 1, by decide⟩
  have hrun : RunsTo sparseCallBook mem sponge (K + 1) 0#64 a0 a1 [] ret := ⟨sparseCallBook_plain, fi, fo, by omega, h⟩
  obtain ⟨hok, hent⟩ := sparse_entry_of_run hH (reg 0 rfl) hrun
  obtain ⟨_, _, _, _, _, _, _, _, _, _, out, t, top, _, rC, rW, hr, hqs, hqr, qC, _⟩ := hent
  have small : (mem 9#64).1.toNat < 2 ^ 31 := hok.small _ (by simp)
  have hc31 : (mem 22#64).2.toNat < 2 ^ 31 := hok.small _ (by simp)
  have rows : ∃ rows : List Touched, rows.length = (mem 9#64).1.toNat ∧ (if (mem 9#64).1 ≠ 0#64 then rec4 mem top else zeroD) = rowChain H 0 zeroD rows ∧
      ∀ x ∈ rowBlocks H 0 zeroD rows, Queried H sponge x := by
    by_cases hd : (mem 9#64).1 = 0#64
    · exact ⟨[], by rw [hd]; rfl, by rw [hd]; simp [rowChain], fun x hx => by cases hx⟩
    · have lens := hok.lens
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lens
      obtain ⟨l1, l2, l3⟩ := lens
      let cfg : Cfg := { ver := .v3, numSlots := 0#64, textVaddr := 0#64, gaps := (mem 19#64).1.getLsbD 0, roVaddr := 0#64, roLen := 0#64,
                         stackLen := (mem 19#64).2, heapLen := (mem 20#64).1, inputLen := (mem 20#64).2, budget := 0#64 }
      have hg : cfg.gaps = true → cfg.stackLen.toNat < 2 ^ 31 ∧ cfg.stackLen.toNat % 4096 = 0 := fun h => stack_mask (hok.gapped h) l1
      have hpos : 0 < (mem 9#64).1.toNat := Nat.pos_of_ne_zero fun h => hd (BitVec.eq_of_toNat_eq h)
      obtain ⟨rows, g1, g2, g4, _⟩ := touched_rows (cfg := cfg) (prev := 0#64) hH ⟨l1, fun h => (hg h).1, l2, l3⟩ (fun h => (hg h).2) rfl rfl rfl (reg 6 rfl) hpos (rW hd)
      exact ⟨rows, g1, by rw [ite_eq_left hd]; exact g2, g4⟩
  obtain ⟨rows, g1, g2, g4⟩ := rows
  have key : ∀ {st : Stmt} (_ : st.Sized) {salt : Dig}, rec4 mem ret = sparseRoot st H salt → ¬ Clash H sponge (sparseBlocks st H salt) →
      st.dict = rows ∧ tapeCells st.tape = heapCells mem (mem 22#64).1 (mem 22#64).2.toNat ∧ st.exitCode = (rec4 mem out).1 ∧ st.cuUsed = (rec4 mem out).2.1 := by
    intro st sized salt e hno
    rw [hr] at e
    have e := (eq_of_no_clash hno hqs List.mem_cons_self e).1
    obtain ⟨_, _, b3, b4, b5, b6, b7⟩ := sparseRootOf_inj hno hqr (fun x hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx)) e
    have hlen : (mem 9#64).1.toNat = st.dict.length := by rw [b7, numTouched, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sized.dict]
    have m3 : ∀ x ∈ rowBlocks H 0 zeroD st.dict, x ∈ sparseBlocks st H salt := fun x hx =>
      List.mem_cons_of_mem _ <| List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx)))
    have m4 : ∀ x ∈ callsBlock (tapeChain st H) (BitVec.ofNat 64 (tapeCells st.tape).length) :: cellBlocks H (domCalls, 0#64, 0#64, 0#64) (tapeCells st.tape),
        x ∈ sparseBlocks st H salt := fun x hx =>
      List.mem_cons_of_mem _ <| List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hx)))
    have hrows := (rowChain_inj hno 0 _ _ (g1.trans hlen) g4 m3 (g2.symm.trans b3)).2
    obtain ⟨t1, t2⟩ := eq_of_no_clash hno qC (m4 _ List.mem_cons_self) b4
    have hcn : (mem 22#64).2.toNat = (tapeCells st.tape).length := by
      rw [(Prod.mk.inj t2).1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sized.tape]
    have htpos : 0 < (tapeCells st.tape).length := by unfold tapeCells; simp
    obtain ⟨u1, u2⟩ := tapeHash_chain (d := (domCalls, 0#64, 0#64, 0#64)) hH (reg 7 rfl) (by omega) (by omega) rC
    have htape := (cellChain_inj hno _ _ (by rw [heapCells_length, hcn]) u2 (fun x hx => m4 x (List.mem_cons_of_mem _ hx)) (u1.symm.trans t1)).2
    exact ⟨hrows.symm, htape.symm, b5.symm, b6.symm⟩
  obtain ⟨d1, t1, x1, c1⟩ := key sized e no
  obtain ⟨d2, t2, x2, c2⟩ := key sized' e' no'
  exact ⟨d1.trans d2.symm, tape_inj sized.records sized'.records (List.append_cancel_right (t1.trans t2.symm)), x1.trans x2.symm, c1.trans c2.symm⟩

/-- The room fixes the exact table lengths in book order, including the tables
with no enabled rows. The arena holds pairs of words. -/
structure Fills (r : Room) (b : SemBook) (P : Trace) : Prop where
  count : r.lanes.length = b.srcs.length
  lengths : P.tabs.map (fun t => (t.1, t.2.length)) =
    (HiddenTiled.plan b r.shape).tabs.map (fun t => (t.1, 2 ^ t.2))
  arena : P.arena.length = 2 ^ (r.arena - 1)
  sponge : P.spongeLg = r.hashes
  root : P.root = 0

/-- Every committed table read with the room's dimensions fills that room,
independently of its contents. No table can be dropped by a short zip. -/
theorem fills_read (G : HiddenPlacement.Geom) (b : SemBook) (r : Room) (W : Nat → Nat)
    (count : r.lanes.length = b.srcs.length) (arena : G.arena.logK = r.arena) :
    Fills r b (HiddenBookSound.readTrace G b r.shape W) := by
  refine ⟨count, ?_, ?_, rfl, rfl⟩
  · simp only [HiddenBookSound.readTrace, HiddenBookSound.shapeTrace, HiddenBookSound.readTabs,
      HiddenBookSound.readTab, HiddenTiled.plan, List.map_filterMap, Option.map_map, Function.comp_def,
      List.length_map, List.length_range]
  · simp only [HiddenBookSound.readTrace, List.length_map, List.length_range, arena]

theorem Fills.layout {r : Room} {b : SemBook} {P : Trace} (f : Fills r b P)
    (mode : P.rootMode = b.rootMode) (plain : P.stateAbi = none) (obl : P.obl = true) :
    HiddenTiled.planOf P = HiddenTiled.plan b r.shape := by
  have tabs := congrArg (List.map fun t : SemSrc × Nat => (t.1, lg t.2)) f.lengths
  simp only [List.map_map, Function.comp_def, HiddenPlacement.lg_pow] at tabs
  have views : P.tabs.map HiddenTiled.view = (HiddenTiled.plan b r.shape).tabs := by
    change P.tabs.map HiddenTiled.view = (HiddenTiled.plan b r.shape).tabs.map id at tabs
    rw [List.map_id] at tabs
    exact tabs
  rw [HiddenTiled.planOf, views, f.sponge, Trace.entryWords, Trace.entryPorts, mode, plain, obl]
  rfl

/-- Two proofs that fill the same room and publish the same root have the
same public words, segment plan and arena size, even if the numbers of
enabled rows differ. The raw, unfilled tables may have different lengths. -/
theorem room_observations {r : Room} {T U : Trace} {d : Dig} {rounds : Nat} {dom : UInt8}
    (ft : Fills r sparseCallBook T) (fu : Fills r sparseCallBook U)
    (pt : Pinned r T d) (pu : Pinned r U d)
    (ct : Checked sparseCallBook rounds dom T d) (cu : Checked sparseCallBook rounds dom U d) :
    (pins.map T.entry, HiddenTiled.planOf T, T.arena.length) =
    (pins.map U.entry, HiddenTiled.planOf U, U.arena.length) := by
  rw [pt.2, pu.2, ft.layout ct.mode ct.plain pt.1, fu.layout cu.mode cu.plain pu.1, ft.arena, fu.arena]

section
variable {R : Type}

/-- Two accepted traces opening the same root describe the same touched words,
calls, exit and units outside the stated exceptions, even across different rooms. -/
theorem same_of_checked_root [LawfulIntegralDomain R] [DecidableEq R] (S : List R) (hS : S.Nodup) {rounds : Nat} {dom : UInt8} {T P : Trace} {d : Dig}
    (hT : Checked sparseCallBook rounds dom T d) (hP : Checked sparseCallBook rounds dom P d) {st st' : Stmt} (sized : st.Sized) (sized' : st'.Sized) {salt salt' : Dig}
    (e : d = sparseRoot st (spongeH rounds dom) salt) (e' : d = sparseRoot st' (spongeH rounds dom) salt') :
    (st.Proves ∧ st'.Proves ∧ Same st st') ∨
      (Clash (spongeH rounds dom) T.spongeRel (sparseBlocks st (spongeH rounds dom) salt) ∨ Clash (spongeH rounds dom) P.spongeRel (sparseBlocks st' (spongeH rounds dom) salt') ∨
        Clash (spongeH rounds dom) P.spongeRel (sparseBlocks st (spongeH rounds dom) salt)) ∨
      (∃ c ∈ T.checks (R := R) sparseCallBook, c.Small S) ∨ ∃ c ∈ P.checks (R := R) sparseCallBook, c.Small S := by
  rcases sparseCallBook_trace_sound S hS T hT.sat rounds dom hT.tab hT.comp hT.perm hT.plain hT.mode hT.entry hT.copy hT.en hT.region hT.status hT.fuel st sized salt
    (hT.root.trans e) with ok | bad | few
  rotate_left
  · exact .inr (.inl (.inl bad))
  · exact .inr (.inr (.inl few))
  rcases sparseCallBook_trace_sound S hS P hP.sat rounds dom hP.tab hP.comp hP.perm hP.plain hP.mode hP.entry hP.copy hP.en hP.region hP.status hP.fuel st' sized' salt'
    (hP.root.trans e') with ok' | bad | few
  rotate_left
  · exact .inr (.inl (.inr (.inl bad)))
  · exact .inr (.inr (.inr few))
  rcases trace_runs sparseCallBook sparseCallBook_linksWF sparseCallBook_costs S hS P hP.sat rounds dom hP.tab hP.comp hP.perm hP.plain hP.mode hP.entry
    hP.copy hP.en hP.region hP.status with ⟨hrec, hroot, hH⟩ | few
  · rcases one_run hH hP.fuel hrec sized sized' (hroot.trans (hP.root.trans e)) (hroot.trans (hP.root.trans e')) with same | bad | bad
    · exact .inl ⟨ok, ok', same⟩
    · exact .inr (.inl (.inr (.inr bad)))
    · exact .inr (.inl (.inr (.inl bad)))
  · exact .inr (.inr (.inr few))

/-- The padded proof preserves the pinned entry, its fuel bound and the ordered
enabled records. Its table layout is computed from the room. Outside the stated
exceptions both proofs establish the same touched words, calls, exit and units. -/
theorem padding_is_inert [LawfulIntegralDomain R] [DecidableEq R] (S : List R) (hS : S.Nodup) {rounds : Nat} {dom : UInt8} {T P : Trace} {d : Dig}
    {r : Room} (pin : Pinned r T d) (more : SemSrc → List (Nat → Word))
    (idle : ∀ t ∈ T.tabs, ∀ w ∈ more t.1, Idle t.1 w) (extension : P = pad T more) (full : Fills r sparseCallBook P)
    (hT : Checked sparseCallBook rounds dom T d) (hP : Checked sparseCallBook rounds dom P d) {st st' : Stmt} (sized : st.Sized) (sized' : st'.Sized) {salt salt' : Dig}
    (e : d = sparseRoot st (spongeH rounds dom) salt) (e' : d = sparseRoot st' (spongeH rounds dom) salt') :
    Pinned r P d ∧ pins.map P.entry = pins.map T.entry ∧ did P = did T ∧
    HiddenTiled.planOf P = HiddenTiled.plan sparseCallBook r.shape ∧
    (P.entry entryWFuelIn).toNat - (P.entry entryWFuelOut).toNat ≤ r.fuel.toNat ∧
    ((st.Proves ∧ st'.Proves ∧ Same st st') ∨
      (Clash (spongeH rounds dom) T.spongeRel (sparseBlocks st (spongeH rounds dom) salt) ∨ Clash (spongeH rounds dom) P.spongeRel (sparseBlocks st' (spongeH rounds dom) salt') ∨
        Clash (spongeH rounds dom) P.spongeRel (sparseBlocks st (spongeH rounds dom) salt)) ∨
      (∃ c ∈ T.checks (R := R) sparseCallBook, c.Small S) ∨ ∃ c ∈ P.checks (R := R) sparseCallBook, c.Small S) := by
  have pinP : Pinned r P d := by rw [extension]; exact pin
  refine ⟨pinP, pinP.2.trans pin.2.symm, ?_, full.layout hP.mode hP.plain pinP.1, fuel_within pinP hP.entry, ?_⟩
  · rw [extension]
    exact pad_enabled fun t ht w hw => (idle t ht w hw).1
  exact same_of_checked_root S hS hT hP sized sized' e e'

end

/-! ## Teeth -/

/-- Adding even one extra lane to a full table exceeds that room. -/
#tooth tooth_extra_lane_changes_room : ∀ {r : Room} {b : SemBook} {P : Trace}
    {src : SemSrc} {ws : List (Nat → Word)} {ts} (w : Nat → Word),
    P.tabs = (src, ws) :: ts → Fills r b P → ¬ Fills r b {P with tabs := (src, w :: ws) :: ts} := by
  intro r b P src ws ts w old full extra
  have h := full.lengths.trans extra.lengths.symm
  rw [old] at h
  simp at h

/-- **A lane that is enabled is no padding**: whoever adds one has another run, whose record is among those the semantics is of. -/
#tooth tooth_enabled_lane_is_seen : ∀ {T : Trace} {more : SemSrc → List (Nat → Word)} {t : SemSrc × List (Nat → Word)} {w : Nat → Word},
    t ∈ T.tabs → w ∈ more t.1 → w wEn = BitVec.allOnes 64 → (compile t.1).record.map w ∈ did (pad T more) := by
  intro T more t w ht hw en
  exact List.mem_map.2 ⟨(t.1, w), List.mem_filter.2 ⟨mem_pad.2 (.inr ⟨t, ht, rfl, hw⟩), decide_eq_true en⟩, rfl⟩

/-- **Without the room the fuel left would be in the statement**: two runs that used different fuel are told apart by it. -/
#tooth tooth_fuel_left_tells : ∀ {T U : Trace}, T.entry entryWFuelOut ≠ U.entry entryWFuelOut → (pins ++ [entryWFuelOut]).map T.entry ≠ (pins ++ [entryWFuelOut]).map U.entry := by
  intro T U ne h
  rw [List.map_append, List.map_append] at h
  exact ne (by simpa using (List.append_inj' h rfl).2)

end PanZk.Zkvm.PrivateTier

#assert_std_axioms
  PanZk.Zkvm.PrivateTier.statement_of_room
  PanZk.Zkvm.PrivateTier.plan_of_room
  PanZk.Zkvm.PrivateTier.fuel_within
  PanZk.Zkvm.PrivateTier.pad_sat
  PanZk.Zkvm.PrivateTier.pad_enabled
  PanZk.Zkvm.PrivateTier.one_run
  PanZk.Zkvm.PrivateTier.fills_read
  PanZk.Zkvm.PrivateTier.Fills.layout
  PanZk.Zkvm.PrivateTier.room_observations
  PanZk.Zkvm.PrivateTier.same_of_checked_root
  PanZk.Zkvm.PrivateTier.padding_is_inert
  PanZk.Zkvm.PrivateTier.tooth_extra_lane_changes_room
