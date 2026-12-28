-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CustodyJointShield
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanJointTrace
import PanZk.Zkvm.SolanaSquaredNoteBoxReplay
import PanZk.Zkvm.SolanaSquaredPool5ShieldFunding

/-!
# Check the Step and Closing rows for a joint Shield settlement

The returned words distinguish the outer statement. To recover the private
partition, replay each archived Step as well as the counted direct child.
Check the Closing entry on the same arena as its enabled wrapper calls.
Keep the trace-local sponge relation for the collision alternative.
-/

namespace SolanaLift.Vault.Settle.CustodyHeader.Inner.Claimed

open PanZk.Zkvm PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmLinks (Trace heapOf copy_gives_root bookSem_mono)
open PanZk.Zkvm.SemVmField192 (rowless over192_of_rowless checked_links_sound192)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.SolanaSquared
open PanZk.Zkvm.SolanaSquared.Book hiding Row
open PanZk.Zkvm.SolanaSquared.Book.SpanHistory
open PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint
open GiftDelivery (closingAbi)
open Pool5FlowClear (stateFor traceRecord checkState)
open SolanaLift.Ran (keccak)

set_option autoImplicit false

structure Traces where
  archive : List Trace
  direct : Trace
  closing : Trace

namespace Traces

private def UnitRegion (s : SemSrc) := s.ops.all rowless = true ∧ s.cost = 1

open PanZk.Zkvm.SemDsl in
private theorem typed {α : SemTy} {id n : Nat} {name : String} {p : SemM (W α)} :
    UnitRegion (SemM.regionC id name 1 n p) := by
  obtain ⟨eq, ops, _, _⟩ := semRegionC_no_slots id name 1 n p
  rw [eq]
  refine ⟨List.all_eq_true.mpr fun op h => ?_, rfl⟩
  have no := ops op h
  cases op <;> first | rfl | simp [SOp.noField] at no

theorem stepCompatible : BoundStateTrace.Compatible solanaSquaredStepBook := by
  have good : ∀ s ∈ solanaSquaredStepBook.srcs, UnitRegion s := by
    simp only [solanaSquaredStepBook, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨typed, typed, typed, typed, typed, typed, typed, typed, typed, typed,
      typed, typed, typed, typed, typed, typed, typed, typed, typed, typed,
      typed, typed, typed, typed, typed⟩
  constructor <;> intro s h
  · exact over192_of_rowless (good s h).1
  · rw [(good s h).2]
    decide

/-- Keep the original port witnesses until the caller chooses the domain.
Widening directly to all real hash calls would lose the scope of Q. -/
theorem checked_rows {book : SemBook} {abi : StateAbi} {id : Nat} {t : Trace}
    (compat : BoundStateTrace.Compatible book) (ok : checkState book abi id t = true) :
    BookSem book (heapOf t.arena) (stateFor abi id t).spongeRel (traceRecord abi t) ∧
    ∀ io, (stateFor abi id t).spongeRel io → realSponge 12 0x1f io := by
  let T := stateFor abi id t
  simp only [checkState, Pool5FlowClear.TraceHashes.check_eq, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨en, _⟩, copy⟩, rows⟩, good⟩, hash⟩ := ok
  have links := BoundStateTrace.links_ok good
  have lanes := (checked_links_sound192 book compat.field compat.costs T
    (fun l hl => ⟨(rows l hl).1.1, (rows l hl).1.2, (rows l hl).2⟩) links).1
  obtain ⟨m, hm, eq⟩ := copy_gives_root T _ copy
  have h0 := congrArg List.head? eq
  simp [stateEntryRecord, entryRecord, CompiledSemRegion.record, en, T] at h0
  have run := lanes m hm h0.symm
  rw [← eq, stateEntry_record] at run
  exact ⟨run, BoundStateTrace.hashes_ok hash⟩

def step (t : Trace) : Entry := ⟨heapOf t.arena, traceRecord stepAbi t⟩

def parent (ts : Traces) := stateFor closingAbi Closing.entryId ts.closing

def rows (ts : Traces) : SpongeRel := fun io =>
  ts.parent.spongeRel io ∨
  ∃ t ∈ ts.direct :: ts.archive, (stateFor stepAbi 0 t).spongeRel io

def checkRows (ts : Traces) : Bool :=
  checkState Closing.closingBook closingAbi Closing.entryId ts.closing &&
    (ts.direct :: ts.archive).all (checkState solanaSquaredStepBook stepAbi 0)

variable {ts : Traces}

theorem opened (ok : ts.checkRows = true) :
    (∀ io, ts.rows io → realSponge 12 0x1f io) ∧
    (∀ e ∈ ts.archive.map step, BookSem solanaSquaredStepBook e.mem ts.rows e.r) ∧
    BookSem solanaSquaredStepBook (step ts.direct).mem ts.rows (step ts.direct).r ∧
    BookSem Closing.closingBook (heapOf ts.parent.arena) ts.rows (traceRecord closingAbi ts.closing) := by
  obtain ⟨close, all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨run, real⟩ := checked_rows NoteBox.Replay.closingCompatible close
  have steps := fun t (h : t ∈ ts.direct :: ts.archive) =>
    checked_rows stepCompatible (List.all_eq_true.mp all t h)
  have lift (t : Trace) (h : t ∈ ts.direct :: ts.archive) :
      BookSem solanaSquaredStepBook (step t).mem ts.rows (step t).r :=
    bookSem_mono _ _ (fun _ m => .inr ⟨t, h, m⟩) _ (steps t h).1
  refine ⟨?_, ?_, lift _ List.mem_cons_self, bookSem_mono _ _ (fun _ m => .inl m) _ run⟩
  · rintro io (h | ⟨t, hit, h⟩)
    · exact real io h
    · exact (steps t hit).2 io h
  · intro e m
    obtain ⟨t, hit, rfl⟩ := List.mem_map.mp m
    exact lift t (List.mem_cons_of_mem _ hit)

#tooth reject_disabled : ∀ (t : Traces), t.direct.entry entryWEn ≠ BitVec.allOnes 64 →
    t.checkRows = false := by
  intro t wrong
  apply Bool.eq_false_iff.mpr
  intro ok
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ List.mem_cons_self
  simp only [checkState, Bool.and_eq_true, beq_iff_eq] at h
  exact wrong h.1.1.1.1.1

#assert_std_axioms stepCompatible checked_rows opened reject_disabled

theorem compression : Pool5ShieldPayer.hashPair = Caller.vmHash :=
  Pool5ShieldPayer.hashPair_eq

/-- No independent advice for entry records or sponge coverage. -/
def receive (ts : Traces) (mem : Heap) (fixed : Dg) (rs : List Receipt)
    (prior : Dg → Option (List UInt8)) (installed : Dg → Word → Option Window)
    (keys : Keys) (read : Parents) (u : Settled) (child : Dg) (ps : List Part)
    (bs : List Packet) (before : Table) (slots : List Keep.Shards.Slot)
    (chunk : List UInt8) (ws : List Word) : Option Table :=
  if ts.checkRows && rs.all (fun r => Pool5Shield.Wrapped.checkEnabled ts.closing r.base) &&
      checkShield Pool5ShieldPayer.hashPair mem fixed child u.pre u.post ps (ts.archive.map step)
        (step ts.direct) (parentEntry ts.parent (traceRecord closingAbi ts.closing)) rs then
    receiveChecked prior installed keys read u child ps bs before slots chunk ws
  else none

theorem calls {rs : List Receipt} (ok : ts.checkRows = true)
    (en : rs.all (fun r => Pool5Shield.Wrapped.checkEnabled ts.closing r.base) = true) :
    checkCalls ts.parent rs = true := by
  exact List.all_eq_true.mpr fun r m => Pool5Shield.Wrapped.checkCall_of_state
    (Bool.and_eq_true_iff.mp ok).1 (List.all_eq_true.mp en r m)

def domain (ts : Traces) (extra : Asked) (ps : List Part) (rs : List Receipt) :=
  used extra ts.rows ps rs

/-- All 17 additions to the verifier in the entry-24 book are unit-cost
word programs. Use the existing verifier product checks for its prefix. -/
theorem jointCompatible (fixed : Dg) : BoundStateTrace.Compatible (Caller.book fixed) := by
  let xs := [spanSettleSrc fixed, spanChainSrc, spanRecordSrc, spanOutSrc, spanNodeSrc,
    spanLeafSrc, spanMemberSrc, spanClimbSrc, spanSigSrc, spanReturnedSrc] ++
    Keep.sources ++ [Caller.src, Caller.padSrc]
  have good : ∀ s ∈ xs, UnitRegion s := by
    simp only [xs, Keep.sources, List.cons_append, List.nil_append, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨typed, typed, typed, typed, typed, typed, typed, typed, typed, typed,
      typed, typed, typed, typed, typed, typed, typed⟩
  refine BoundStateTrace.compatible_of xs ?_ (List.all_eq_true.mpr fun s h => (good s h).1) ?_
  · simp only [xs, Caller.book, custodySpanBook, List.append_assoc]
  · refine List.all_eq_true.mpr fun s h => ?_
    rw [(good s h).2]
    decide

def joint (t : Trace) := stateFor Caller.abi 24 t

def withJoint (extra : Asked) (t : Trace) : Asked :=
  fun a b => extra a b ∨ Caller.queries (joint t).spongeRel a b

def checkReturn (fixed : Dg) (t : Trace) (ws : List Word) : Bool :=
  decide (t.entry entryWRegion = 24#64 ∧ t.entry entryWStatus = 0#64 ∧
    Caller.traceWords t = ws) && checkState (Caller.book fixed) Caller.abi 24 t

/-- Entry 24 is checked with the supplied fixed key commitment. The extra
query set can cover the initial ledger and the installed configuration. -/
theorem joint_run (ts : Traces) (extra : Asked) (ps : List Part) (rs : List Receipt)
    {fixed : Dg} {t : Trace} {ws : List Word} (ok : checkReturn fixed t ws = true) :
    let Q := ts.domain (withJoint extra t) ps rs
    let pre := dgAt (entryPreRoots.map t.entry) 0
    let vault := dgAt ((stateEntryArgs Caller.abi false).map t.entry) 0
    ∃ run : Caller.Run Caller.vmHash Q (TransparentDuplex.perm 12) (Caller.book fixed)
        (joint t).spongeRel (heapOf t.arena) fixed pre vault (t.entry entryWRet0),
      ws = Caller.publicWords (heapOf t.arena) pre vault (t.entry entryWRet0) ∧
      Caller.CheckedRange run ws ∧
      ∃ es d r c m, Records Caller.vmHash Q run.span.s run.x es d r c m := by
  obtain ⟨frame, checked⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨reg, status, words⟩ := of_decide_eq_true frame
  simp only [checkState, Pool5FlowClear.TraceHashes.check_eq, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.all_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨en, entry⟩, copy⟩, lanes⟩, links⟩, hash⟩ := checked
  obtain ⟨comp, perm, keccak⟩ := Caller.port_laws (BoundStateTrace.hashes_ok hash)
  have hs : IsComp Caller.vmHash (ts.domain (withJoint extra t) ps rs) (joint t).spongeRel := by
    intro a b r h
    obtain ⟨eq, used⟩ := comp a b r h
    exact ⟨eq, .inl (.inr used)⟩
  obtain ⟨run, eq, recs⟩ := Caller.trace_run fixed hs perm keccak (joint t) rfl rfl
    entry en copy (fun l h => ⟨(lanes l h).1.1, (lanes l h).1.2,
      SemVmField192.fieldSat192_of_products ((jointCompatible fixed).field _ (lanes l h).1.1)
        (lanes l h).2⟩)
    (BoundStateTrace.links_ok links) (fun _ h => h) reg status
  have exactFrame := words.symm.trans eq
  exact ⟨run, exactFrame.trans run.public_eq.symm, run.checked_range exactFrame, recs⟩

#tooth reject_other_entry : ∀ (fixed : Dg) (t : Trace) (ws : List Word),
    t.entry entryWRegion ≠ 24#64 → checkReturn fixed t ws = false := by
  intro fixed t ws wrong
  simp [checkReturn, wrong]

#assert_std_axioms jointCompatible joint_run reject_other_entry

def receiveJoint (ts : Traces) (t : Trace) (fixed : Dg) (rs : List Receipt)
    (prior : Dg → Option (List UInt8)) (installed : Dg → Word → Option Window)
    (keys : Keys) (read : Parents) (u : Settled) (child : Dg) (ps : List Part)
    (bs : List Packet) (before : Table) (slots : List Keep.Shards.Slot)
    (chunk : List UInt8) (ws : List Word) : Option Table :=
  if checkReturn fixed t ws then
    ts.receive (heapOf t.arena) fixed rs prior installed keys read u child ps bs before slots chunk ws
  else none

/-- Both premises of settled which depend on the receipt, for the same
caller, claims, physical history and accepted table. The remaining
premises cover installation, the prior ledger and its deposit queue. -/
theorem accepted (extra : Asked) {t : Trace} {fixed child : Dg} {ps : List Part} {rs : List Receipt}
    {prior : Dg → Option (List UInt8)} {installed : Dg → Word → Option Window}
    {keys : Keys} {read : Parents} {u : Settled} {bs : List Packet} {before after : Table}
    {slots : List Keep.Shards.Slot} {chunk : List UInt8} {ws : List Word}
    (ok : ts.receiveJoint t fixed rs prior installed keys read u child ps bs before slots chunk ws =
      some after) :
    let Q := ts.domain (withJoint extra t) ps rs
    let pre := dgAt (entryPreRoots.map t.entry) 0
    let vault := dgAt ((stateEntryArgs Caller.abi false).map t.entry) 0
    ∃ run : Caller.Run Caller.vmHash Q (TransparentDuplex.perm 12) (Caller.book fixed)
        (joint t).spongeRel (heapOf t.arena) fixed pre vault (t.entry entryWRet0),
      ws = Caller.publicWords (heapOf t.arena) pre vault (t.entry entryWRet0) ∧
      Caller.CheckedRange run ws ∧
      (∃ es d r c m, Records Caller.vmHash Q run.span.s run.x es d r c m) ∧
      ts.receive (heapOf t.arena) fixed rs prior installed keys read u child ps bs before slots chunk
        (Caller.publicWords (heapOf t.arena) pre vault (t.entry entryWRet0)) = some after := by
  unfold receiveJoint at ok
  split at ok
  · rename_i checked
    obtain ⟨run, eq, range, records⟩ := ts.joint_run extra ps rs checked
    rw [eq] at ok
    exact ⟨run, eq, range, records, ok⟩
  · contradiction

#assert_std_axioms accepted

/-- Recover the partition and the kernel batch on the same transition.
The caller run, installation, authenticated queue and previous ledger are
still required. Keep the collision alternatives tied to every successful
opening of the very same bytes. -/
theorem settled {extra : Asked} {P : Permutation} {joint : SpongeRel} {cfg : Config} {s : L2State}
    {mem : Heap} {fixed pre vault child : Dg} {ret : Word} {ps : List Part} {rs : List Receipt}
    {prior : Dg → Option (List UInt8)} {installed : Dg → Word → Option Window}
    {keys : Keys} {read : Parents} {u : Settled} {bs : List Packet} {before after : Table}
    {slots : List Keep.Shards.Slot} {chunk : List UInt8} {E : Type} [Nonempty E] (ev : Dg → Backend E)
    (run : Caller.Run Caller.vmHash (ts.domain extra ps rs) P (Caller.book fixed) joint mem fixed pre vault ret)
    (bc : BookCfg Caller.vmHash (ts.domain extra ps rs) cfg)
    (ks : Book.Kept Caller.vmHash (ts.domain extra ps rs) s) (start : rootOf Caller.vmHash s = pre)
    (queue : ∀ j (hj : j < run.span.rs.length),
      cfg.deposits[s.inbox + j]? = some (spanDepositOf Caller.vmHash run.span.rs[j]))
    (has : before.Has Caller.vmHash (ts.domain extra ps rs) s) (cells : Keep.Cells before.records)
    (ok : ts.receive mem fixed rs prior installed keys read u child ps bs before slots chunk
      (Caller.publicWords mem pre vault ret) = some after)
    {b : List UInt8} (outbox : b = (run.span.es.map exitLeaf).flatMap Clean.Outbox.body)
    (room : Clean.outboxLen + b.length ≤ 10240) :
    let H := Caller.vmHash
    let Q := ts.domain extra ps rs
    let backend := Closing.insideBackend H Q ev (says H) run.span.inst
    (∃ body x, Keep.decodeKept (sectionBytes chunk) = some body ∧
      rebuild prior installed keys read u child ps bs body = some x) ∧
    ∀ body x, Keep.decodeKept (sectionBytes chunk) = some body →
      rebuild prior installed keys read u child ps bs body = some x →
      (∀ packet ∈ bs, ∃ inputs os, read packet = some inputs ∧
        observations read x packet = some os ∧ CheckedLegs x packet inputs os) ∧
      (Broken H Q ∨ Keep.Clash (jointBytes run.span.s run.x) (jointBytes u x) ∨
        Keep.Clash (sectionBytes chunk) (Caller.payloadBytes mem) ∨
        (Caller.Matched run u x child ∧
          Consumed H Q ts.rows ev fixed run.span.inst pre run.span.s.post
            (spanChildOuts mem run.span.base run.span.key) ps (ts.archive.map step) (step ts.direct)
            (parentEntry ts.parent (traceRecord closingAbi ts.closing)) rs ∧
          sectionBytes chunk = Caller.payloadBytes mem ∧
          bs.map Packet.row = SpanHistory.rows vault x.first.toNat pre s.inbox ps ∧
          x.trailOut = trailOver keccak x.trailIn (bs.map (digest keccak)) ∧
          x.linkOut = linkChain keccak x.linkIn s.inbox run.span.ds ∧
          Paths vault u (run.span.es.map exitLeaf) b ∧ Keep.Cells after.records ∧
          ∃ (as : List (List (Action E))) (t : L2State),
            Passes H cfg backend s ps as t ∧ as.length = bs.length ∧
            applyAll cfg backend s as.flatten = some t ∧
            rootOf H t = u.post ∧ u.consumedTo.toNat = t.inbox ∧
            as.flatten.flatMap exitsOf = run.span.es.map (fun e => e.pays H) ∧
            Book.Kept H Q t ∧ Keep.Net H s t body.entries ∧ after.Has H Q t ∧ Pages H Q u.post t after)) := by
  unfold receive at ok
  split at ok
  · rename_i checked
    obtain ⟨first, shield⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨chk, en⟩ := Bool.and_eq_true_iff.mp first
    rw [compression] at shield
    have verified := receive_of_checks shield (calls chk en) ok
    obtain ⟨real, archive, childRun, closingRun⟩ := opened chk
    obtain ⟨hs, machine, cov⟩ := ports extra ts.rows ps rs real
    exact Claimed.settled (ev := ev) run hs machine
      archive childRun closingRun cov bc ks start queue has cells verified outbox room
  · contradiction

#assert_std_axioms compression calls settled

end Traces
end SolanaLift.Vault.Settle.CustodyHeader.Inner.Claimed
