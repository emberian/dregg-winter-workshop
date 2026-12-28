-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClearTable

/-!
# Replay the two account transitions of prepared_owner_orders

A test of the native caller against the executable ledger functions.
Rust runs the two Machines and supplies the opened cumulative demand,
two complete account paths and both execution records in a fresh
directory. No private key or proof is read here. The one-packet interval
only exercises placement. Authentication of the interval, the opening
and the complete proof tables belongs to the parent and span.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear.Parity

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SemVmRefine (SRec)
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryIndex PanZk.Zkvm.SolanaSquared.Pool5Leg
open PanZk.Pool.FlowCurve (FlowStepSchedule)

set_option autoImplicit false

private def requireCheck (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"Flow replay failed at {name}")

private def word (bs : ByteArray) (j : Nat) : Word :=
  (List.range 8).foldl (fun w i => w ||| (BitVec.ofNat 64 (bs[8*j+i]!).toNat <<< (8*i))) 0

/-- The first word is the number of arena words. The public data follows
the arena. Read the arena in place, two words per cell. -/
private structure Capture where
  mem : Heap
  field : Nat → Word
  count : Nat
  arenaWords : Nat

private def capture (file : System.FilePath) (minimum : Nat) : IO Capture := do
  let bs ← IO.FS.readBinFile file
  requireCheck "file alignment" (bs.size ≥ 8 && bs.size % 8 == 0)
  let n := (word bs 0).toNat
  requireCheck "arena length" (n > 0 && n % 2 == 0 && 8*(1+n+minimum) ≤ bs.size)
  let mem : Heap := fun i =>
    let j := 2*i.toNat
    if j < n then (word bs (1+j), word bs (2+j)) else (0,0)
  return ⟨mem, fun j => word bs (1+n+j), bs.size / 8 - (1+n), n⟩

/-- Each path starts with its byte length. The account read later
checks the exact number and order of all siblings. -/
private def pathAt (c : Capture) (i : Nat) : IO (List Word × Nat) := do
  requireCheck "missing path" (i < c.count)
  let bytes := (c.field i).toNat
  let n := bytes / 8
  requireCheck "path length" (bytes % 8 == 0 && 37 ≤ n && n ≤ 37 + 128*8 && i+1+n ≤ c.count)
  return ((List.range n).map (fun j => c.field (i+1+j)), i+1+n)

/-- Buy demand is a suffix sum and sell supply is a prefix sum. Check
monotonicity before taking differences in the naturals. -/
private def schedule (w : Nat → Word) : IO FlowStepSchedule := do
  let buy := fun i => (w (55+i)).toNat
  let sell := fun i => (w (183+i)).toNat
  requireCheck "cumulative demand" ((List.range 127).all fun i =>
    decide (buy (i+1) ≤ buy i ∧ sell i ≤ sell (i+1)))
  return ⟨fun i => buy i.val - if i.val = 127 then 0 else buy (i.val+1),
    fun i => sell i.val - if i.val = 0 then 0 else sell (i.val-1)⟩

private instance (mem : Heap) (f : Frame) (r : SRec) :
    Decidable (SameOrder mem permute f r) := by
  unfold SameOrder
  infer_instance

/-- orders.bin carries the opening, successor, terms, order digest,
21 outputs, pool data, rates, pool opening and vk, fee, pool nonce,
two 128-tick sums, 48-byte pool book id, ledger root, inbox, two paths
and finally the independent sequence, epoch, asset and ladder. -/
private def opening (c : Capture) : IO ProofTable.Opening := do
  let w := c.field
  let dg := dgS w
  let (notes, next) ← pathAt c 322
  let (pool, last) ← pathAt c next
  requireCheck "orders tail" (c.count == last+7)
  let seq := w last
  let z := Dg.zero
  let interval : SpanHistory.Joint.Opening :=
    ⟨0,seq,seq+1,0,z,z,z,z,dg 29,w (last+1),z,z,0,2,dg 33,z⟩
  let p : Prior := ⟨dg 0, dg 8, dg 25, dgAt notes 16, dgAt pool 12, w 23, w 24, seq, w 53,
    w (last+2), dg 19, ⟨w (last+3),w (last+4),w (last+5),w (last+6)⟩,
    dg 45, dg 49, dg 41, w 54, interval⟩
  let data := dg 37
  let book := (List.range 6).flatMap (fun i => Dsig.Compiler.SlabKeccak.le8 (w (311+i)))
  let accounts : Accounts := ⟨notes, pool⟩
  let root := dg 317
  let inbox := w 321
  requireCheck "both accounts at one step" (accountsOK root inbox p data accounts)
  requireCheck "wrong inbox accepted" (!accountsOK root (inbox+1) p data accounts)
  let s ← schedule w
  return ⟨p,root,inbox,accounts,book,data,s⟩

private def orders (c : Capture) : IO (Prior × Effect) := do
  let mem := c.mem
  let w := c.field
  let dg := dgS w
  let ⟨p,_,_,_,book,data,s⟩ ← opening c
  let seq := p.seq
  let interval := p.joint
  let z := Dg.zero
  let run := fun pr heap => step book pr heap data s
  let some e := run p mem | throw (IO.userError "Flow replay failed at clearing")
  requireCheck "ordered Machine statements" ((orderRows mem permute).all fun r =>
    decide (SameOrder mem permute (frameAt mem) r))
  requireCheck "order digest and successor" (decide (e.digest = dg 12 ∧ e.post = dg 4))
  requireCheck "clearing outputs" (decide (e.outputs p mem = (List.range 21).map (fun i => w (16+i))))
  requireCheck "three waiting orders and fee" ((mem 7#64).1 == 3 &&
    (oldTable mem).isEmpty && e.result.pending.length == 3 &&
    e.result.movement.d0 == -10000 && e.result.movement.d1 == 0 && e.chosenRoute.ask.isNone)
  let flip := fun (cell : Word) i => if i = cell then ((mem i).1 ^^^ 1#64, (mem i).2) else mem i
  requireCheck "changed prior accepted" (run {p with pre := {p.pre with a := p.pre.a ^^^ 1#64}} mem).isNone
  requireCheck "changed payment accepted" (run p (flip 31)).isNone
  requireCheck "changed sequence accepted" (run {p with seq := seq+1} mem).isNone
  requireCheck "changed order link accepted" (run p (flip (BitVec.ofNat 64 (firstOrder+4)))).isNone
  requireCheck "changed epoch accepted" (run {p with joint := {interval with flow := z}} mem).isNone
  return (p,e)

/-- collect.bin carries the predecessor, terms, successor and 17 outputs.
Open the new state again in this second arena. -/
private def collect (mem : Heap) (p : Prior) (e : Effect) (owner : Capture) : IO Unit := do
  requireCheck "collection tail" (owner.count == 29)
  let cm := owner.mem
  let tc := owner.field
  let croot := dgS tc 0
  let cpost := dgS tc 8
  requireCheck "collection predecessor" (decide (croot = e.post ∧ dgS tc 4 = p.terms ∧ croot ≠ p.pre))
  let f := frameAt mem
  requireCheck "collection key and location" (decide ((cm 6#64).1.toNat = p.nonce.toNat+1 ∧
    (cm 6#64).2.toNat ≥ p.slot.toNat ∧ recAt cm 2 = p.account ∧ recAt cm 4 = p.joint.installed ∧
    (cm 7#64).2 = p.asset ∧ recAt cm 10 = p.vk ∧ recAt cm 12 = p.venue ∧
    recAt cm 14 = f.terms.selfDesc ∧ recAt cm 32 = f.terms.pool5Desc ∧
    recAt cm 34 = Dg.zero ∧ recAt cm 8 = collectionSalt (cm 6#64).1 ∧
    recAt cm 0 = collectionTx p.account (cm 6#64).1))
  let some u := insertAll permute (beforeAt mem).nfs (editsAt mem permute)
    | throw (IO.userError "Flow replay failed at nullifier edits")
  let pos := changeFrontier mem permute f (beforeAt mem).front (orderRows mem permute)
  let base : Word := BitVec.ofNat 64 Pool5FlowCollect.anchorsAt
  let window := if f.count = 256 then f.count else f.count+1
  let oldBase := if f.count = 256 then f.anchors+2 else f.anchors
  let front := frontierSpec permute cm (BitVec.ofNat 64 Pool5FlowCollect.frontAt) pos.1
  requireCheck "global tree, frontier and anchors" (decide ((cm 17#64).1.toNat = u.depth ∧
    (cm 17#64).2.toNat = u.next ∧ (readD50 cm 20).words = u.root.words ∧ cm 16 = (pos.1, window) ∧
    front.1 = pos.2 ∧ ∀ i ∈ List.range window.toNat, recAt cm (base + BitVec.ofNat 64 (2*i)) =
      recAt mem (oldBase + BitVec.ofNat 64 (2*i))))
  requireCheck "reserve and pending root" (decide (
    ((cm 19#64).1.toNat, (cm 19#64).2.toNat) = e.result.movement.reserve ∧
    (readD50 cm 24).words = (pendingRoot permute e.result.pending).words))
  let opened := viewSpec permute cm front.2 (cm 17#64).1 (readD50 cm 20) (cm 17#64).2 base window
    (cm 19#64).1 (cm 19#64).2 1 (readD50 cm 24)
  requireCheck "opening the same successor" (decide (opened = e.post))
  let escrow := (Pool5FlowCollect.saidD cm 17).words
  let some (clear, rest) := e.result.pending.take escrow | throw (IO.userError "Flow replay failed at missing escrow")
  let idx := (cm 18#64).1.toNat
  requireCheck "escrow index and suffix length" (decide (
    (e.result.pending.map Prod.fst)[idx]? = some escrow ∧
    idx + 1 + (cm 18#64).2.toNat = e.result.pending.length))
  let said := Pool5FlowCollect.said cm
  requireCheck "clearing of selected escrow" (decide (said 12 = clear.tick ∧ said 13 = clear.price ∧
    said 14 = clear.size ∧ said 15 = clear.kBuy ∧ said 16 = clear.kSell))
  requireCheck "second collection accepted" (rest.length + 1 == e.result.pending.length && (rest.take escrow).isNone)
  let after := Pool5FlowCollect.notesAfter permute cm
  let postFront := frontierSpec permute cm (BitVec.ofNat 64 Pool5FlowCollect.postAt) after.1
  requireCheck "owner notes and appended anchor" (decide (
    Pool5FlowCollect.saidD cm 21 ≠ Dg.zero ∧ Pool5FlowCollect.saidD cm 25 ≠ Dg.zero ∧
    after.2 = postFront.1 ∧ frontierRootSpec permute after.1 after.2 =
      recAt cm (base + (window <<< 1))))
  let updated := viewSpec permute cm postFront.2
    (cm 17#64).1 (readD50 cm 20) (cm 17#64).2 (if window = 256 then base+2 else base)
    (if window = 256 then window else window+1) (cm 19#64).1 (cm 19#64).2
    (if rest.isEmpty then 0 else 1) (pendingRoot permute rest)
  requireCheck "owner successor and outputs" (decide (updated = cpost ∧ cpost = recAt cm 28 ∧
    (List.range 17).map (fun i => tc (12+i)) = Pool5FlowCollect.expected cm))

def run (dir : System.FilePath) : IO Unit := do
  let before ← capture (dir / "orders.bin") 331
  let (p,e) ← orders before
  collect before.mem p e (← capture (dir / "collect.bin") 29)
  IO.println "Flow replay matched both account paths, clearing, collection and all 21 + 17 output words."


open ProofTable (Input)

private def tableRows (dir : System.FilePath) (c : Capture) : IO Input := do
  requireCheck "logical arena size" (c.arenaWords == ProofTable.arenaBlock.2.2)
  let bytes ← IO.FS.readBinFile (dir / "table.bin")
  let n := (ProofTable.blocks.map fun b => b.2.2).sum
  requireCheck "table segments" (bytes.size == 8*n)
  requireCheck "segment positions" (ProofTable.positions ProofTable.room)
  let arena := fun i =>
    let cell := c.mem (BitVec.ofNat 64 (i/2))
    if i%2 = 0 then cell.1 else cell.2
  let data := ((List.range n).map (word bytes)).toArray
  return ProofTable.packed (ProofTable.unpack arena (fun i => data[i]?.getD 0))

private def explainFailure (p : Prior) (st : List Word) (v : Input) : IO Unit := do
  requireCheck "statement or entry" (ProofTable.header p st v)
  requireCheck "entry copy" v.copy
  requireCheck "call pointers" v.pointers
  requireCheck "arena or sponge link" v.links
  let some t := ProofTable.rowsRun v.mem v.sorted | throw (IO.userError "Flow replay failed at compiled rows")
  requireCheck "ordered calls" (v.wired t)
  requireCheck "SVS1 identity" (decide (ProofTable.program spendBook = ProofTable.identity))
  throw (IO.userError "Flow replay failed at account transition")

private def mutations (x : ProofTable.Opening) (v : Input) (st : List Word) (t : ProofTable.Tree) : IO Unit := do
  -- Every transcript position, including the two return words and
  -- the *unrounded* activation counts, has to match.
  for i in [:59] do
    let bad := st.set i (st.getD i 0 ^^^ 1#64)
    requireCheck "accepted changed proof header" (!ProofTable.header x.prior bad v)
  let flip := fun (row : ProofTable.Row) i => if i = 0 then row i ^^^ 1#64 else row i
  let zero := {v with rows := {v.rows with root := flip v.rows.root}}
  requireCheck "accepted changed root record" (!zero.copy)
  let changed := {v with aux := fun k =>
    if k = (HiddenTiled.Key.execPtr 26 10) then flip (v.aux k) else v.aux k}
  requireCheck "accepted changed walk pointer" (!changed.pointers)
  let other := {v with mem := fun i =>
    if i = (v.mem v.record.ret).1 then ((v.mem i).1 ^^^ 1#64, (v.mem i).2) else v.mem i}
  requireCheck "accepted changed returned digest" (!ProofTable.header x.prior st other)
  let corrupt := fun (key : HiddenTiled.Key) (i : Nat) =>
    {v with aux := fun k j => if k = key ∧ j = i then v.aux k j ^^^ 1#64 else v.aux k j}
  requireCheck "accepted changed sponge record" (!(corrupt .sponge 8).links)
  requireCheck "accepted changed pointer padding" (!(corrupt .entryPtr 3).links)
  let old := t.machine.a.result
  let fake := {t with machine := {t.machine with a :=
    {t.machine.a with result := {old with fuelOut := old.fuelOut ^^^ 1#64}}}}
  requireCheck "accepted changed verifier fuel" (!v.wired fake)
  let spent := v.sorted.spend.a
  let altered := fun j => if j = SemVmRegionsEmit.wCarry 14 then spent j ^^^ 1#64 else spent j
  requireCheck "accepted changed spend record"
    (ProofTable.runRow v.mem (SemVmRegionsEmit.SemReg.compile spendRegion) altered).isNone
  requireCheck "accepted disabled spend lane"
    (ProofTable.runRow v.mem (SemVmRegionsEmit.SemReg.compile spendRegion) (flip spent)).isNone

/-- A private projection written from the same assembled table that
went to the prover. statement.bin is exported only by the verifying
receiver. Running this local comparison does not verify a proof file. -/
def proofTable (dir : System.FilePath) : IO Unit := do
  let start ← IO.monoMsNow
  let raw ← IO.FS.readBinFile (dir / "statement.bin")
  requireCheck "statement length" (raw.size == 59*8)
  let st := (List.range 59).map (word raw)
  let c ← capture (dir / "orders.bin") 331
  let x ← opening c
  let v ← tableRows dir c
  IO.println s!"Read D12 projection in {(← IO.monoMsNow) - start}ms"
  (← IO.getStdout).flush
  let some (t,e) := ProofTable.replay x st v | explainFailure x.prior st v
  let dg := dgS c.field
  requireCheck "projected digest and successor" (decide (e.digest = dg 12 ∧ e.post = dg 4))
  requireCheck "projected output words" (decide (e.outputs x.prior v.mem =
    (List.range 21).map (fun i => c.field (16+i))))
  requireCheck "measured crossing" ((oldTable v.mem).isEmpty && e.result.pending.length == 2 &&
    x.prior.fee == 15000 && e.result.movement.d0 == -14901 && e.result.movement.d1 == -200 &&
    e.result.movement.reserve == (59,0) && (e.chosenRoute.execution x.prior x.pool).2 == some 99)
  mutations x v st t
  IO.println s!"Matched 59 statement words, seven lanes, order digest, both accounts and 21 clearing outputs in {(← IO.monoMsNow) - start}ms. Remaining verifier calls: {t.remaining.length}."

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear.Parity

def main : List String → IO Unit
  | ["--orders", dir] => PanZk.Zkvm.SolanaSquared.Pool5FlowClear.Parity.proofTable dir
  | [dir] => PanZk.Zkvm.SolanaSquared.Pool5FlowClear.Parity.run dir
  | _ => throw (IO.userError "usage: flow-owner-replay [--orders] DIR")
