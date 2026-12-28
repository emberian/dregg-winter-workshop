-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredNoteBoxReplay

/-! Read one local Rust payment. The closing checks here concern the entry,
the selected calls and the claim records. They do not replace verification
of the closing proof, the shield proof or the backend premises. -/

namespace PanZk.Zkvm.SolanaSquared.NoteBox.Replay

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemVmLinks (Trace srcTab)
open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.TransparentMachine (Child childOf streamsOf)
open Book Fold Closing
open GiftDelivery (arena closingAbi publicOut)
open Pool5FlowClear (permute traceRecord)
open Pool5FlowClear.Plain (Room)

set_option autoImplicit false

private def ensure (what : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"NoteBox replay failed at {what}")

private def read (dir : System.FilePath) (file : String) (count : Nat) : IO (Nat → Word) := do
  let bs ← IO.FS.readBinFile (dir / file)
  ensure file (bs.size == count * 8)
  return fun i => (le64 bs i).toBitVec

private def segment : HiddenTiled.Key → String
  | .entry => "entry"
  | .region i => s!"r{i}"
  | .arena => "arena"
  | .entryPtr => "p_entry"
  | .arenaPtr i => s!"p{i}"
  | .sponge => "keccak"
  | .hashPtr i => s!"q{i}"
  | .execPtr 8 i => s!"c{i}"
  | .execPtr w i => s!"c{w}_{i}"
  | .companion i p => s!"al{i}_{p}"

private def size (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError s!"bad size {s}")
  return n

private def logSize (s : String) : IO (Option Nat) := do
  if s == "-" then return none
  let n ← size s
  ensure "room log" (n ≤ 32)
  return some n

private def load (dir : System.FilePath) (name : String) (b : SemBook) (a : StateAbi)
    (id : Nat) : IO Trace := do
  let lines ← IO.FS.lines (dir / (name ++ ".layout"))
  let head :: lanes :: ranges := lines.toList | throw (IO.userError "missing layout")
  let [count, k, sp, mul] := head.splitOn " " | throw (IO.userError "bad layout")
  let r : Room := ⟨← (lanes.splitOn " ").mapM logSize, ← size k, ← size sp, ← logSize mul⟩
  ensure "room" (r.lanes.length == b.srcs.length && r.logK ≤ 32 && r.spongeLg ≤ 32 &&
    r.mulLg.isNone && (b.srcs.zipIdx.all fun (s, i) => s.regionId == i))
  let (plan, n) := r.ranges b a id
  ensure (name ++ " logical size") (n == (← size count))
  let expected := plan.map fun (key, off, len) => s!"{segment key} {off} {len}"
  unless expected == ranges do
    throw (IO.userError s!"{name} segment mismatch, expected {expected}, read {ranges}")
  let bs ← IO.FS.readBinFile (dir / (name ++ ".bin"))
  ensure (name ++ " exact length") (bs.size == 8*n)
  IO.eprintln s!"{name} matched {ranges.length} ranges and {n} logical words"
  let some t := (if name == "box" then Pool5FlowClear.Plain.load r b a id (decoded bs)
                 else loadBytes r b a id bs) | throw (IO.userError "invalid room")
  let st ← read dir (name ++ ".statement") (15+a.nargs+a.nouts)
  ensure (name ++ " statement") ((List.range (15+a.nargs+a.nouts)).all fun i =>
    st i == t.entry (entryWord a.nargs i))
  return t

private def record (dir : System.FilePath) : IO GiftDelivery.Record := do
  let bs ← IO.FS.readBinFile (dir / "record.bin")
  ensure "record widths" (bs.size == 32+1584+40)
  return ⟨dgS (fun i => (le64 bs i).toBitVec) 0,
    (bs.extract 32 1616).data.toList, (bs.extract 1616 1656).data.toList⟩

/-- The independently serialized invoice has the two amounts BEFORE the memo. -/
private def original (x : Invoice) (v : Nat → Word) : Bool :=
  decide (x.notes = dgS v 0 ∧ x.note = dgS v 4 ∧ x.lamports = v 8 ∧ x.fee = v 9 ∧
    x.memo = dgS v 10 ∧ x.memo ≠ Dg.zero ∧ x.nonce = 0 ∧ x.lamports = 2000001 ∧ x.fee = 5000)

/-- Both the native proof's absorbed stream and the copy in the closing
must have each selected word. Missing selectors never count as zero. -/
private def selected (t : Trace) (m : Heap) (base : Word) (ds : List Word)
    (child : Child) (stream : ByteArray) : Bool :=
  let copied := streamsOf m base.toNat ds child.aliases.toArray
  child.stated.length == 41 && stream.size % 8 == 0 &&
    child.stated.zipIdx.all fun (w,i) =>
      let v := t.entry (entryWord 4 i)
      w < stream.size / 8 && (le64 stream w).toBitVec == v && copied 0 w == v

private def lane (c : Trace) (id : Nat) : IO SRec := do
  let some (src, w :: rest) := srcTab c.tabs id | throw (IO.userError s!"missing lane {id}")
  let r := SemReg.compile src
  ensure s!"enabled lane {id}" (w wEn == BitVec.allOnes 64 &&
    rest.all (fun v => v wEn == 0) && decide (r.circuit.Sat w) &&
    SemVmField192.checkProducts192 r w)
  return recOfVals (r.record.map w)

/-- pair.bin = selected base, instance, keys, two 8-block openings,
two digests from the Step child, and the single retained digest. -/
private def closing (c t : Trace) (p batch : Nat → Word) : IO Unit := do
  let x := invoice (arena t)
  let m := indexed c.arena.toArray
  let base := p 0
  let h := Pool5FlowClear.compress
  let inst := dgS p 1
  let keys := dgS p 5
  let pre := x.commit permute
  let tx := x.tx h permute
  let names := chain h [installed]
  let vk := pairedKey h names Dg.zero 0
  let debit := 0#64 - (x.lamports + x.fee)
  let a := legOf tx x.account pre debit 0 0 pre vk inst x.nonce x.slot
  let post := dgS p 49
  let before := dgS p 57
  let other := dgS p 61
  let nonce := p 70
  let credit := fun paid => legOf tx x.notes post paid 0 0 before other inst nonce x.slot
  let first := chain h a
  let second := chain h (credit x.lamports)
  let cs := chain h [first, second]
  let left := chain h [second]
  let blocks := fun start => (List.range 8).map (fun i => dgS p (start+4*i))
  ensure "two original claims and unique fee" (decide (inst = x.inst ∧
    a = blocks 9 ∧ credit x.lamports = blocks 41 ∧ debit + p 53 + x.fee = 0 ∧
    first = dgS p 73 ∧ second = dgS p 77 ∧ second = dgS p 81 ∧ first ≠ second ∧ post ≠ before))
  let claimed := claimsMatch c inst tx x.account pre pre debit 0 0 x.nonce x.slot
  ensure "closing_trace openings" (claimed [dgS p 73, dgS p 77] [dgS p 81])
  ensure "changed retained payment accepted" (!claimed [first, second] [chain h (credit (x.lamports+1))])
  let r := traceRecord closingAbi c
  let outs := publicOut c closingAbi
  ensure "closing entry, root and spine" (decide (c.entry entryWEn = BitVec.allOnes 64 ∧
    (stateEntryCircuit closingAbi false).Sat c.entry ∧ c.RootCopy (stateEntryRecord closingAbi false) ∧
    r.region = 9 ∧ r.status = 0 ∧ r.arg0 = 0 ∧ r.arg1 = 0 ∧ r.fuelIn = 4294967296 ∧
    dgAt r.carry 4 = inst ∧ dgAt r.carry 8 = keys ∧ GiftDelivery.outputs m r 13 = outs ∧
    GiftDelivery.post m r = dgAt (entrySettledRoots.map c.entry) 0))
  let root ← lane c Closing.entryId
  ensure "closing root call" (decide (root = r))
  let child := kidStream m 0
  ensure "batch statement" ((List.range 32).all fun i => child (nameWords+i) == batch i)
  ensure "closing kept only the credit" (decide (dgS batch 15 = inst ∧ dgS batch 20 = cs ∧
    dgAt r.carry 0 = dgS batch 4 ∧ GiftDelivery.post m r = dgS batch 11 ∧
    (kidAt m 0).claims = cs ∧ outs = [batch 19] ++ left.words ++ (List.range 8).map (fun i => batch (24+i))))
  let start := (m 1).1
  let q := start + 2
  let taken := q + 16
  let paired ← lane c pairedId
  let done ← lane c doneId
  ensure "paired then done" (decide ((m start).1 = 21 ∧ paired.arg0 = q ∧ paired.arg1 = q ∧
    paired.status = 0 ∧ paired.carry = Dg.zero.words ++ cs.words ++ Dg.zero.words ++ inst.words ++ keys.words ∧
    (m (q+26)).1 = 15 ∧ done.arg0 = q+28 ∧ done.status = 0 ∧
    done.carry = cs.words ++ cs.words ++ left.words ++ inst.words ++ keys.words))
  ensure "selected verifier and companion at paired leg" (decide (
    recAt m q = tx ∧ recAt m (q+2) = x.account ∧ recAt m (q+4) = pre ∧
    m (q+6) = (debit, 0) ∧ (m (q+7)).1 = 0 ∧ recAt m (q+8) = pre ∧ m (q+10) = (x.nonce,x.slot) ∧
    recAt m (q+12) = names ∧ recAt m (q+14) = Dg.zero ∧ m taken = (base,0) ∧
    (m (taken+1)).2 = 1 ∧ recAt m (m (taken+1)).1 = installed ∧ base ≠ kidBase m 0 ∧
    recAt m (q+18) = post ∧ recAt m (q+20) = before ∧ recAt m (q+22) = other ∧ (m (q+24)).1 = nonce))
  ensure "enabled verifier call" (GiftDelivery.verifies c base installed)

def run (dir : System.FilePath) : IO Unit := do
  let t ← load dir "box" noteBoxBook abi NoteBox.entryId
  let n ← record dir
  let v ← read dir "invoice.bin" 14
  let p ← read dir "pair.bin" 85
  let batch ← read dir "batch.statement" 32
  let x := invoice (arena t)
  ensure "original invoice" (original x v)
  let c ← load dir "closing" closingBook closingAbi Closing.entryId
  closing c t p batch
  IO.eprintln "Matched closing entry, paired call, two claims and retained credit."
  let raw ← IO.FS.readBinFile (dir / "descriptor.bin")
  ensure "descriptor length" (raw.size ≥ 256 && raw.size % 128 == 0)
  let ds := (decoded raw).toList.map UInt64.toBitVec
  let child ← childOf dir.toString
  let stream ← IO.FS.readBinFile (dir / "absorbed.bin")
  let base := p 0
  let m := indexed c.arena.toArray
  ensure "all selectors" (selected t m base ds child stream)
  IO.eprintln "Matched all 41 absorbed words. Checking the pinned descriptor and child trace."
  ensure "checked invoice" (receive c base ds child t (some n))
  let wrong := { child with stated := child.stated.reverse }
  ensure "reversed selectors accepted" (!selected t m base ds wrong stream &&
    !TransparentMachine.describesFast ds wrong)
  let changed (i : Nat) :=
    { t with entry := fun j => if j == Fold.entryWord 4 i then t.entry j ^^^ 1#64 else t.entry j }
  ensure "changed selector accepted" ((List.range 41).all fun i =>
    !matchesEntry (changed i) (outOf m base))
  let bad := { n with body := n.body.set 0 (n.body.head! ^^^ 1) }
  ensure "changed or missing memo accepted" (!receive c base ds child t (some bad) &&
    !receive c base ds child t none)
  ensure "wrong note accepted" (!receive c base ds child t (some { n with cm := Dg.zero }))
  ensure "wrong base accepted" (!receive c (kidBase m 0) ds child t (some n))
  ensure "wrong fee accepted" (!original x (fun i => if i = 9 then v i + 1 else v i))
  IO.println s!"NoteBox replay matched 41 selectors, debit {x.lamports.toNat+x.fee.toNat}, credit {x.lamports.toNat}, fee {x.fee.toNat}. Mutation checks passed."

end PanZk.Zkvm.SolanaSquared.NoteBox.Replay

def main : List String → IO Unit
  | [dir] => PanZk.Zkvm.SolanaSquared.NoteBox.Replay.run dir
  | _ => throw (IO.userError "usage: NoteBoxReplay DIR")
