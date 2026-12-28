-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClearParent
import PanZk.Zkvm.BankedSpendBooks
import PanZk.Zkvm.BoundStateTrace

/-! Feed the committed state entry to the parent on its actual heap.
Recover the successor from that execution, including the fixed opening
obligations for the selected hiding transcripts. -/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmLinks (heapOf copy_gives_root)
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmField192 (rowless checkProducts192 checked_links_sound192)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryIndex PanZk.Zkvm.SolanaSquared.Pool5Leg
open PanZk.Zkvm.BankedSpendReceiver (TableWords inputRoot)
open PanZk.Pool.GlobalNullifiers PanZk.Pool.GlobalNullifiers.Located
open PanZk.Zkvm.SortedGapNft
open Dsig.Spine.BinPcsVerify (Bytes)

set_option autoImplicit false

private def WordOnly (s : SemSrc) : Prop := s.ops.all rowless = true ∧ s.cost = 1

private theorem typed {α : SemTy} {id n : Nat} {name : String} {p : SemM (W α)} :
    WordOnly (SemM.regionC id name 1 n p) := by
  obtain ⟨eq, ops, _, _⟩ := semRegionC_no_slots id name 1 n p
  rw [eq]
  refine ⟨List.all_eq_true.mpr fun op h => ?_, rfl⟩
  have no := ops op h
  cases op <;> first | rfl | simp [SOp.noField] at no

private theorem compatibility : BoundStateTrace.Compatible spendBook := by
  have good : ∀ s ∈ [spendRegion, ordersRegion, walkRegion], WordOnly s := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨typed, typed, typed⟩
  refine BoundStateTrace.compatible_of [spendRegion, ordersRegion, walkRegion] rfl ?_ ?_
  · exact List.all_eq_true.mpr fun s hs => (good s hs).1
  · refine List.all_eq_true.mpr fun s hs => ?_
    rw [(good s hs).2]
    decide

open Pool5FlowCollect in
theorem collectionCompatible : BoundStateTrace.Compatible Pool5FlowCollect.book := by
  let extra := [SemM.regionC Pool5FlowCollect.entryId "flow_collect_entry" 1 8 Pool5FlowCollect.entryProg,
    SemM.regionC pendingSuffixId "flow_collect_suffix" 1 3 pendingSuffixProg,
    SemM.regionC pendingPushId "flow_collect_push" 1 10 pendingPushProg,
    SemM.regionC pendingFinalizeId "flow_collect_finalize" 1 15 pendingFinalizeProg]
  have good : ∀ s ∈ extra, WordOnly s := by
    simp only [extra, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨typed, typed, typed, typed⟩
  refine BoundStateTrace.compatible_of extra rfl ?_ ?_
  · exact List.all_eq_true.mpr fun s hs => (good s hs).1
  · refine List.all_eq_true.mpr fun s hs => ?_
    rw [(good s hs).2]
    decide

def stateFor (abi : StateAbi) (id : Nat) (t : SemVmLinks.Trace) : SemVmLinks.Trace :=
  { t with stateAbi := some abi, root := id, rootMode := .arenaHashPtr, obl := false }

def traceRecord (abi : StateAbi) (t : SemVmLinks.Trace) : SRec :=
  ⟨t.entry entryWRegion, t.entry entryWArg0, t.entry entryWArg1, t.entry entryWFuelIn,
    t.entry entryWRet0, t.entry entryWFuelOut, t.entry entryWStatus,
    entryPreRoots.map t.entry ++ (stateEntryArgs abi false).map t.entry⟩

namespace TraceHashes

open PanZk.Zkvm.SemVmLinks (SpongeReal PermReal spongeRec compRec)
open PanZk.WitnessedCall.Text (ksOf lanesOf_ksOf perm_lane)

private theorem lane (s : Nat → Word) (j : Nat) (hj : j < 25) :
    (permute ((List.range 25).map s)).getD j 0#64 = keccakPRounds 12 12 s j := by
  have mapped : ∀ k < 25, s k = PanZk.WitnessedCall.Text.lanesOf (ksOf ((List.range 25).map s)) k := by
    intro k hk
    rw [lanesOf_ksOf _ _ hk]
    simp [List.getD_eq_getElem?_getD, hk]
  rw [perm_lane s _ mapped j hj]
  simp [permute, List.getD_eq_getElem?_getD, hj]

/-- Materialize once per record, keeping the full 12/50 word checks. -/
def sponge (io : List Word) :=
  let out := permute ((List.range 25).map (sponge64InitState 0x1f fun i => io.getD i 0#64))
  decide (io.length = 12 ∧ ∀ j ∈ List.range 4, io.getD (8+j) 0#64 = out.getD j 0#64)

def permutation (io : List Word) :=
  let out := permute ((List.range 25).map fun j => if j < 25 then io.getD j 0#64 else 0#64)
  decide (io.length = 50 ∧ ∀ i ∈ List.range 25, io.getD (25+i) 0#64 = out.getD i 0#64)

private theorem sponge_iff (io : List Word) : sponge io = true ↔ SpongeReal 12 0x1f io := by
  simp only [sponge, decide_eq_true_eq, List.mem_range, SpongeReal]
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
  rw [lane _ j (by omega)]

private theorem permutation_iff (io : List Word) : permutation io = true ↔ PermReal 12 io := by
  simp only [permutation, decide_eq_true_eq, List.mem_range, PermReal]
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
  rw [lane _ j hj]

def check (T : SemVmLinks.Trace) : Bool :=
  ((List.range (2 ^ T.spongeLg)).all fun j => sponge (spongeRec T j)) &&
  T.tabs.all fun t => (compile t.1).alignedPorts.all fun p =>
    if isPerm p then t.2.all fun w => permutation (p.vals.map w)
    else (List.range t.2.length).all fun i => sponge (compRec T t.1 p i)

theorem check_eq (T : SemVmLinks.Trace) : check T = BoundStateTrace.hashes T := by
  have choose (p : Prop) [Decidable p] (x y : Bool) :
      (if p then x else y) = true ↔ ((p → x = true) ∧ (¬ p → y = true)) := by
    by_cases h : p <;> simp [h]
  apply Bool.eq_iff_iff.mpr
  simp only [check, BoundStateTrace.hashes, Bool.and_eq_true, List.all_eq_true,
    choose, sponge_iff, permutation_iff, decide_eq_true_eq]

#guard sponge (Dg.zero.words ++ Dg.zero.words ++ (compress Dg.zero Dg.zero).words)
#guard !sponge (List.replicate 12 0)
#guard permutation (List.replicate 25 0 ++ permute (List.replicate 25 0))
#guard !permutation (List.replicate 50 0)

end TraceHashes

/-- Recheck a state trace at the supplied ABI.
The wide root copy includes the pre-root and terms. -/
def checkState (book : SemBook) (abi : StateAbi) (id : Nat) (t : SemVmLinks.Trace) : Bool :=
  let T := stateFor abi id t
  (T.entry entryWEn == BitVec.allOnes 64) &&
    decide ((stateEntryCircuit abi false).Sat T.entry) &&
    decide (T.RootCopy (stateEntryRecord abi false)) &&
    ((tableLanes T.tabs).all fun l => decide (l.1 ∈ book.srcs) &&
      decide ((compile l.1).circuit.Sat l.2) && checkProducts192 (compile l.1) l.2) &&
    BoundStateTrace.links book T && TraceHashes.check T

theorem state_checked {book : SemBook} {abi : StateAbi} {id : Nat}
    (compat : BoundStateTrace.Compatible book) {t : SemVmLinks.Trace} (ok : checkState book abi id t = true) :
    BookSem book (heapOf t.arena) (realSponge 12 0x1f) (traceRecord abi t) ∧
      ((traceRecord abi t).status = 0 →
        recAt (heapOf t.arena) ((heapOf t.arena) (traceRecord abi t).ret).1 =
          dgAt (entrySettledRoots.map t.entry) 0 ∧
        ∀ i < abi.nouts, t.entry (sOut abi false i) =
          spineWord (heapOf t.arena) ((heapOf t.arena) (traceRecord abi t).ret).2 i) := by
  let T := stateFor abi id t
  simp only [checkState, TraceHashes.check_eq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨en, sat⟩, copy⟩, rows⟩, good⟩, hash⟩ := ok
  have links := BoundStateTrace.links_ok good
  have lanes := (checked_links_sound192 book compat.field compat.costs T
    (fun l hl => ⟨(rows l hl).1.1, (rows l hl).1.2, (rows l hl).2⟩) links).1
  obtain ⟨m, hm, eq⟩ := copy_gives_root T _ copy
  have h0 := congrArg List.head? eq
  simp [stateEntryRecord, entryRecord, CompiledSemRegion.record, en, T] at h0
  have run := lanes m hm h0.symm
  rw [← eq, stateEntry_record] at run
  refine ⟨SemVmLinks.bookSem_mono _ _ (BoundStateTrace.hashes_ok hash) _ run, ?_⟩
  intro status
  have root := ((stateEntry_reads abi false T.entry sat _
    (SemVmLinks.arena_gives_entry T links.arena)).2.1 status)
  exact ⟨congrArg (fun ws => dgAt ws 0) root.1.symm, root.2⟩

def checkTrace := checkState spendBook ordersAbi ordersId
def orderRecord := traceRecord ordersAbi

theorem trace_checked {t : SemVmLinks.Trace} (ok : checkTrace t = true) :
    BookSem spendBook (heapOf t.arena) (realSponge 12 0x1f) (orderRecord t) ∧
      ((orderRecord t).status = 0 →
        recAt (heapOf t.arena) ((heapOf t.arena) (orderRecord t).ret).1 =
          dgAt (entrySettledRoots.map t.entry) 0) := by
  have r := state_checked (abi := ordersAbi) (id := ordersId) compatibility ok
  exact ⟨r.1, fun status => (r.2 status).1⟩

def ofTrace (t : SemVmLinks.Trace) (ok : checkTrace t = true) : OrdersRun :=
  ⟨heapOf t.arena, orderRecord t, (trace_checked ok).1⟩

/-- Public call from a raw VM trace. No proof or success bit is an input. -/
def executeParent (g : Installed) (root : Dg) (inbox : Word) (p : Prior)
    (t : SemVmLinks.Trace) (b : BatchInput) : Option Effect :=
  if ok : checkTrace t = true then parent g root inbox p (ofTrace t ok) b else none

variable {g : Installed} {root : Dg} {inbox : Word} {p : Prior} {o : OrdersRun}
  {b : BatchInput} {e : Effect}

theorem executeParent_sound {t : SemVmLinks.Trace} (ok : executeParent g root inbox p t b = some e) :
    ∃ checked : checkTrace t = true, parent g root inbox p (ofTrace t checked) b = some e ∧
      dgAt (entrySettledRoots.map t.entry) 0 = e.digest ∧
      Received g root inbox p (ofTrace t checked) b e := by
  unfold executeParent at ok
  split at ok
  · rename_i checked
    have h := received ok
    have status := (of_decide_eq_true h.entry).2.1
    exact ⟨checked, ok, ((trace_checked checked).2 status).symm.trans h.answer, h⟩
  · cases ok

/-- The physical output commitment and the actual movement, even before
using a dealer or ledger interpretation of the commitments. -/
theorem parent_transition (ok : parent g root inbox p o b = some e) :
    let initial := beforeAt o.mem
    let edits := editsAt o.mem permute
    let change := changeFrontier o.mem permute o.frame initial.front o.rows
    beforeView o.mem permute o.frame initial = p.pre ∧
    o.frame.terms.commit compress = p.terms ∧
    p.tx = p.transaction compress e.chosenRoute.ask.isSome ∧ p.fee.toNat = feeFor (b.sum o p) ∧
    e.result.movement.d0 + (e.chosenRoute.delta p b.poolData).1 + p.fee.toNat = 0 ∧
    e.result.movement.d1 + (e.chosenRoute.delta p b.poolData).2 = 0 ∧
    Checked p.ladder (b.sum o p) o.spends initial.pending (reserveAt o.mem)
      e.chosenRoute.idx (e.chosenRoute.execution p b.poolData).2 e.result ∧
    edits.map Edit.nf = nfKeys o.mem permute o.rows ∧
    change.2 = (frontierSpec permute o.mem initial.afterFront change.1).1 ∧
    frontierRootSpec permute change.1 change.2 = recAt o.mem (o.frame.anchors + (o.frame.count <<< 1)) ∧
    pendingRoot permute e.result.pending = PanZk.Pool.PackedTable.commit (pair permute 27) zeroD50
      Pool5FlowCollect.pendingDepth (pendingDigests permute e.result.pending) ∧
    ∃ u, Accepted (gapLeaf permute) (pair permute 27) MAX_400 maxDepth initial.nfs edits u ∧
      afterView o.mem permute o.frame initial o.rows u e.result = e.post := by
  have h := received ok
  obtain ⟨rs, agree, runs, state⟩ := h.trace
  obtain ⟨terms, before, _, _, _, cleared, keys, _, packed, frontier, last, u, edits, after⟩ :=
    replayState_sound compress_ok permute_ok runs state
  obtain ⟨sp, _, nf, _⟩ := row_values agree permute o.frame g.descriptor
  obtain ⟨_, _, _, tx, fee⟩ := of_decide_eq_true h.applied.priced
  rw [sp] at cleared
  unfold afterView at after
  rw [row_frontier agree] at frontier last after
  exact ⟨before, terms, tx, fee, h.applied.money, h.applied.goods, checked cleared,
    keys.trans nf, frontier, last, packed, u, edits, after⟩

theorem parent_fresh (ok : parent g root inbox p o b = some e) {hist : List Nat} {G : GState}
    (inv : Inv MAX_400 startDepth maxDepth hist G)
    (before : (beforeAt o.mem).nfs = G.toV (gapLeaf permute) (pair permute 27)) :
    let edits := editsAt o.mem permute
    (Inv MAX_400 startDepth maxDepth (hist ++ nfKeys o.mem permute o.rows) (after G edits) ∧
      afterView o.mem permute o.frame (beforeAt o.mem) o.rows
        ((after G edits).toV (gapLeaf permute) (pair permute 27)) e.result = e.post) ∨
      CollisionAmong (gapLeaf permute) (pair permute 27) (gapsOf G edits)
        (pairsOf (gapLeaf permute) (pair permute 27) G edits) := by
  obtain ⟨rs, agree, runs, state⟩ := (received ok).trace
  have fresh := replayState_fresh compress_ok permute_ok runs state inv before
  obtain ⟨_, _, nf, _⟩ := row_values agree permute o.frame []
  unfold afterView at fresh
  rw [nf, row_frontier agree] at fresh
  exact fresh

theorem fixed_orders (ok : parent g root inbox p o b = some e) (input : Bytes → TableWords) :
    ∃ child rs, BankedSpendReceiver.Registered g.descriptor g.circuit child ∧ Trace p o b e rs ∧
      ∀ r ∈ rs, FixedOrder o.mem permute o.frame g.descriptor g.circuit child input r := by
  have h := received ok
  obtain ⟨rs, agree, runs, state⟩ := h.trace
  obtain ⟨child, reg⟩ := h.registered
  obtain ⟨_, _, _, _, good, _⟩ := replayState_sound compress_ok permute_ok runs state
  obtain ⟨_, _, _, pins⟩ := row_values agree permute o.frame g.descriptor
  refine ⟨child, rs, reg, ⟨agree, runs, state⟩, ?_⟩
  intro r hr
  have same := good r hr
  have pin := List.all_eq_true.mp (pins.trans h.pins) r hr
  rcases receipt_verified compress_ok permute_ok (runs r hr) same pin reg.desc reg.hc reg.wf reg.sh reg.len with
    coll | proof
  · exact .inl coll
  refine .inr ⟨proof, ?_⟩
  intro S actual
  have size := receipt_size o.mem permute o.frame r
  obtain ⟨paths, counts, result⟩ := reg.fixed actual.2 size.1 size.2 (input (inputRoot g.circuit S))
  refine ⟨paths, counts, ?_⟩
  rcases result with ⟨op, sat⟩ | bad
  · exact .inl ⟨op, sat, receipt_spent same ⟨_, PanZk.Pool.PoolBanked.pool5SpendBanked_sat 12 _ _ sat⟩⟩
  · exact .inr bad

#assert_std_axioms TraceHashes.check_eq trace_checked executeParent_sound parent_transition parent_fresh fixed_orders

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear.Controls
open PanZk.Zkvm.SolanaSquared.Book

private def cut : SpanHistory.Joint.Opening :=
  let z := Dg.zero
  let x : Dg := ⟨1, 2, 3, 4⟩
  ⟨0, 42, 44, 0, z, x, z, x, x, 7, x, z, 0, 2, x, x⟩

#tooth inside_cut :
    windowOK cut 41 = false ∧ windowOK cut 42 = true ∧ windowOK cut 43 = true ∧
    windowOK cut 44 = false ∧ windowOK {cut with mode := 0, flow := Dg.zero} 42 = false ∧
    windowOK {cut with mode := 1, sealLog := 1} 42 = false ∧
    windowOK {cut with mode := 1, sealLog := 1, encryption := cut.installed} 42 = true := by decide


/-- Same lower candidate and pool state as orders_clear_and_collect.
Only an actual fill funds the residual. The other direction is unfunded. -/
private def sampleRoute (bought sold : Nat) : Option (Int × Int × Option Nat) := do
  let z := Dg.zero
  let p : Prior := ⟨z,z,z,z,z,0,19,42,15000,7,z,⟨20,1,100,1073741824⟩,z,z,z,0,cut⟩
  let data : Dg := ⟨1000000,2000000,0,0⟩
  let (_, r) ← routeAt p data 0 ⟨20,100,bought,sold,3,147,(0,0),none⟩
  let paid := (r.execution p data).2
  let m ← PanZk.Pool.FlowClearMove.run ⟨20,100,bought,sold,3,147,(0,0),paid⟩
  if m.d0 + (r.delta p data).1 + p.fee.toNat = 0 ∧ m.d1 + (r.delta p data).2 = 0 then
    some (m.d0,m.d1,paid)
  else none

#guard sampleRoute 510 512 == some (-14901, -200, some 99)
#guard sampleRoute 512 512 == some (-15000, 0, none)
#guard (sampleRoute 513 512).isNone

/-- One path is 32 siblings. A second path cannot share the same words,
and an otherwise valid read must consume the exact input. -/
private def path (count words : Nat) : List Word :=
  List.replicate 36 0 ++ [BitVec.ofNat 64 count] ++ List.replicate words 0

#guard (readPage 0 (path 1 128)).isSome
#guard (readPage 0 (path 2 256)).isSome
#guard (readPage 0 (path 0 0)).isNone
#guard (readPage 0 (path 2 128)).isNone
#guard (readPage 0 (path 1 129)).isNone
#guard (readPage 0 (path 9 1152)).isNone

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear.Controls
