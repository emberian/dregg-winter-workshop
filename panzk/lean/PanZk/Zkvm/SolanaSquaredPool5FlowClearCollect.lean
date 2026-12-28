-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClearTransition

/-! Immediate owner collection after an accepted clearing. Check the
actual collection execution against the new root, key, nonce, frontier,
anchor window, reserve, nullifier state and waiting table. No reordering
or replacement of the claimed pending entry is permitted. -/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryIndex PanZk.Zkvm.SolanaSquared.Pool5Leg
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.SolanaSquared.Pool5FlowCollect (said saidD CollectValid Published notesAfter)
open PanZk.Pool.FlowSelfSettle (Pending self_settle_nullifier_prevents_double_claim)
open PanZk.Pool.FlowKeeperSettle (Clear)

set_option autoImplicit false

structure CollectionRun where
  mem : Heap
  entry : SRec
  verified : BookSem Pool5FlowCollect.book mem (realSponge 12 0x1f) entry

def CollectionRun.escrow (c : CollectionRun) := (saidD c.mem 17).words

def CollectionRun.anchors (c : CollectionRun) (o : OrdersRun) : Bool :=
  let f := o.frame
  let n := if f.count = 256 then f.count else f.count + 1
  let base := if f.count = 256 then f.anchors + 2 else f.anchors
  let pos := changeFrontier o.mem permute f (beforeAt o.mem).front o.rows
  decide (c.mem 16 = (pos.1, n) ∧
    (frontierSpec permute c.mem (BitVec.ofNat 64 Pool5FlowCollect.frontAt) pos.1).1 = pos.2 ∧
    ∀ i ∈ List.range n.toNat,
      recAt c.mem (BitVec.ofNat 64 (Pool5FlowCollect.anchorsAt + 2*i)) =
        recAt o.mem (base + BitVec.ofNat 64 (2*i)))

/-- The runtime's single-account collection salt, ssq-self in LE64. -/
def collectionSalt (nonce : Word) : Dg := ⟨nonce, 0x666c65732d717373, 0, 0⟩

def collectionTx (account : Dg) (nonce : Word) :=
  Book.chain compress [compress (collectionSalt nonce) Dg.zero, account]

def CollectionRun.pinned (c : CollectionRun) (p : Prior) (o : OrdersRun) (e : Effect) :=
  let m := c.mem
  let f := o.frame
  decide (c.entry.region = BitVec.ofNat 64 Pool5FlowCollect.entryId ∧ c.entry.status = 0 ∧
    dgAt c.entry.carry 0 = e.post ∧ dgAt c.entry.carry 4 = p.terms ∧
    c.entry.arg0 = 0 ∧ c.entry.arg1 = 0 ∧ c.entry.fuelIn = 0x100000000 ∧
    recAt m 2#64 = p.account ∧ recAt m 4#64 = p.joint.installed ∧
    (m 6#64).1.toNat = p.nonce.toNat + 1 ∧ p.slot.toNat ≤ (m 6#64).2.toNat ∧
    recAt m 8#64 = collectionSalt (m 6#64).1 ∧
    (m 7#64).2 = p.asset ∧ recAt m 10 = p.vk ∧ recAt m 12 = p.venue ∧
    recAt m 14 = f.terms.selfDesc ∧ recAt m 32 = f.terms.pool5Desc ∧ recAt m 34 = f.terms.wideDesc ∧
    (m 19#64).1.toNat = e.result.movement.reserve.1 ∧ (m 19#64).2.toNat = e.result.movement.reserve.2 ∧
    (readD50 m 24).words = (pendingRoot permute e.result.pending).words)

def CollectionRun.nullifiers (c : CollectionRun) (o : OrdersRun) :=
  match insertAll permute (beforeAt o.mem).nfs (editsAt o.mem permute) with
  | none => false
  | some u => decide ((c.mem 17#64).1.toNat = u.depth ∧ (c.mem 17#64).2.toNat = u.next ∧
      (readD50 c.mem 20).words = u.root.words)

def CollectionRun.after (c : CollectionRun) (rest : Pending) :=
  let m := c.mem
  let pos := notesAfter permute m
  let base := BitVec.ofNat 64 Pool5FlowCollect.anchorsAt
  let n := (m 16#64).2
  viewSpec permute m (frontierSpec permute m (BitVec.ofNat 64 Pool5FlowCollect.postAt) pos.1).2
    (m 17#64).1 (readD50 m 20) (m 17#64).2 (if n = 256 then base + 2 else base)
    (if n = 256 then n else n + 1) (m 19#64).1 (m 19#64).2
    (if rest.isEmpty then 0 else 1) (pendingRoot permute rest)

def CollectionRun.sameClear (c : CollectionRun) (k : Clear) :=
  decide (said c.mem 12 = k.tick ∧ said c.mem 13 = k.price ∧ said c.mem 14 = k.size ∧
    said c.mem 15 = k.kBuy ∧ said c.mem 16 = k.kSell)

def collectNext (g : Installed) (root : Dg) (inbox : Word) (p : Prior) (o : OrdersRun)
    (b : BatchInput) (c : CollectionRun) : Option (Effect × Clear × Pending × Dg) :=
  (parent g root inbox p o b).bind fun e =>
    if c.pinned p o e && c.anchors o && c.nullifiers o then
      (e.result.pending.take c.escrow).bind fun (k, rest) =>
        let post := c.after rest
        if c.sameClear k && decide (post = recAt c.mem 28) then some (e, k, rest, post) else none
    else none

variable {g : Installed} {root : Dg} {inbox : Word} {p : Prior} {o : OrdersRun} {b : BatchInput}
  {c : CollectionRun} {e : Effect} {k : Clear} {rest : Pending} {post : Dg}

theorem collected (ok : collectNext g root inbox p o b c = some (e, k, rest, post)) :
    parent g root inbox p o b = some e ∧ dgAt c.entry.carry 0 = e.post ∧
    c.pinned p o e = true ∧ c.anchors o = true ∧ c.nullifiers o = true ∧
    Published c.mem c.entry.ret ∧
    CollectValid compress requests permute (BookSem Pool5FlowCollect.book c.mem (realSponge 12 0x1f))
      c.mem p.terms e.post ∧
    c.sameClear k = true ∧ (c.escrow, k) ∈ e.result.pending ∧
    e.result.pending.take c.escrow = some (k, rest) ∧ c.escrow ∉ rest.names ∧ rest.take c.escrow = none ∧
    c.after rest = post ∧ recAt c.mem (c.mem c.entry.ret).1 = post := by
  unfold collectNext at ok
  obtain ⟨out, run, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨guards, ok⟩ := guards_passed ok
  simp only [Bool.and_eq_true] at guards
  obtain ⟨⟨pin, window⟩, nfs⟩ := guards
  obtain ⟨⟨tick, left⟩, take, ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  obtain ⟨last, ok⟩ := guards_passed ok
  simp only [Option.some.injEq, Prod.mk.injEq] at ok
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ok
  obtain ⟨id, accepted, prior, terms, _⟩ := of_decide_eq_true pin
  obtain ⟨pub, valid⟩ := Pool5FlowCollect.book_entry_sound compress_ok permute_ok c.verified id accepted
  rw [terms, prior] at valid
  obtain ⟨_, _, _, _, _, _, clear, _⟩ := parent_transition run
  have once := self_settle_nullifier_prevents_double_claim clear.unique take
  obtain ⟨same, digest⟩ := Bool.and_eq_true_iff.mp last
  exact ⟨run, prior, pin, window, nfs, pub, valid, same, (Pending.take_spec take).1, take,
    once.2.1, once.2.2, rfl, pub.1.trans (of_decide_eq_true digest).symm⟩

/-- The owner invocation uses the next account nonce without wrap,
and the same identity as the order frame. Its public words name the
single-account transaction of the runtime. -/
theorem collection_location (ok : collectNext g root inbox p o b c = some (e, k, rest, post)) :
    let nonce := (c.mem 6#64).1
    let slot := (c.mem 6#64).2
    nonce.toNat = p.nonce.toNat + 1 ∧ p.slot.toNat ≤ slot.toNat ∧
    recAt c.mem 8 = collectionSalt nonce ∧
    outputs c.mem (c.mem c.entry.ret).2 17 =
      [BitVec.ofNat 64 Pool5FlowCollect.opKindFlowSelfSettle, 0, 0] ++
        (collectionTx p.account nonce).words ++ [nonce, slot] ++ p.account.words ++
        p.joint.installed.words := by
  obtain ⟨_, _, pin, _, _, pub, v, _⟩ := collected ok
  obtain ⟨_, _, _, _, _, _, _, acct, inst, successor, later, salt, _⟩ := of_decide_eq_true pin
  refine ⟨successor, later, salt, ?_⟩
  rw [pub.2, Pool5FlowCollect.expected, ← v.alone, salt, acct, inst]
  rfl

theorem wrong_predecessor (ne : dgAt c.entry.carry 0 ≠ e.post) :
    collectNext g root inbox p o b c ≠ some (e, k, rest, post) :=
  fun ok => ne (collected ok).2.1

open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemVmLinks (heapOf)
open PanZk.Zkvm.SemVmRegionsEmit (entryPreRoots entrySettledRoots)

def checkCollection := checkState Pool5FlowCollect.book Pool5FlowCollect.abi Pool5FlowCollect.entryId

def collectionOf (t : SemVmLinks.Trace) (ok : checkCollection t = true) : CollectionRun :=
  ⟨heapOf t.arena, traceRecord Pool5FlowCollect.abi t,
    (state_checked (abi := Pool5FlowCollect.abi) (id := Pool5FlowCollect.entryId) collectionCompatible ok).1⟩

/-- Replay the two real traces. The second call consumes the exact first
result using only the public collection fields and the verified heap. -/
def executeBoth (g : Installed) (root : Dg) (inbox : Word) (p : Prior)
    (orders : SemVmLinks.Trace) (b : BatchInput) (collection : SemVmLinks.Trace) :
    Option (Effect × Clear × Pending × Dg) :=
  if h : checkTrace orders = true then
    if j : checkCollection collection = true then
      collectNext g root inbox p (ofTrace orders h) b (collectionOf collection j)
    else none
  else none

theorem both_checked {orders collection : SemVmLinks.Trace}
    (ok : executeBoth g root inbox p orders b collection = some (e, k, rest, post)) :
    executeParent g root inbox p orders b = some e ∧
    dgAt (entryPreRoots.map collection.entry) 0 = e.post ∧
    dgAt (entrySettledRoots.map collection.entry) 0 = post ∧
    (stateEntryOuts Pool5FlowCollect.abi false).map collection.entry =
      Pool5FlowCollect.expected (heapOf collection.arena) ∧
    ∃ h j, collectNext g root inbox p (ofTrace orders h) b (collectionOf collection j) =
      some (e, k, rest, post) := by
  unfold executeBoth at ok
  split at ok
  case isFalse => cases ok
  rename_i h
  split at ok
  case isFalse => cases ok
  rename_i j
  obtain ⟨run, pre, pin, _, _, pub, _, _, _, _, _, _, _, settled⟩ := collected ok
  have status := (of_decide_eq_true pin).2.1
  obtain ⟨commit, outs⟩ := (state_checked (abi := Pool5FlowCollect.abi) (id := Pool5FlowCollect.entryId)
    collectionCompatible j).2 status
  refine ⟨by rw [executeParent, dite_eq_left h]; exact run, pre, commit.symm.trans settled, ?_, h, j, ok⟩
  change _ = Pool5FlowCollect.expected (collectionOf collection j).mem
  rw [← pub.2, stateEntryOuts, List.map_map]
  have eq := List.map_congr_left (l := List.range Pool5FlowCollect.abi.nouts)
    (f := collection.entry ∘ sOut Pool5FlowCollect.abi false)
    (g := spineWord (heapOf collection.arena)
      ((heapOf collection.arena) (traceRecord Pool5FlowCollect.abi collection).ret).2)
    fun i hi => outs i (List.mem_range.mp hi)
  rw [eq]
  rfl

#assert_std_axioms collected collection_location wrong_predecessor both_checked

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear
