import SolanaLift.Consensus.Emit
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# A bank from Svm's replay of a block

`Bank.ofReplay` reads what `svm-test bankchange` writes (`Svm.Harness.BlockTest.bankChange` in the
fork `emberian/ar-lean-svm`): the runtime model replays a block (a Firedancer block fixture, or a
dumped ledger block) and exports every account the block changed, before and after, with the
lattice hash and the bank hash on both sides. `Svm` exports it only when its own bank hash is the
one the block's source recorded.

    "SBNK"  u32 2  u64 slot  u64 parent slot  u64 hard forks crossed
    parent bank hash (32)  parent inner hash (32)  blockhash (32)  bank hash (32)
    u64 signature count  parent lattice hash (2048)  lattice hash (2048)
    u64 changes;  per change: address (32), the account before, the account after
    an account: u8 0 when it does not exist, else
                u8 1  u64 lamports  owner (32)  u8 executable  u64 length  data

The parent inner hash is `sha256(parent's parent bank hash ‖ LE64 parent's signature count ‖
parent's blockhash)`, the 32 bytes the step circuits open the parent bank hash with.

Four checks stand between that file and a `Bank`. The parent inner hash and the parent lattice
hash must hash to the parent bank hash (the opening the step circuits make); the changes, sorted by
address, must take the parent lattice hash to `Svm`'s lattice hash (so no changed account is missing
from the export); the bank hash of that vector must be the recorded one; and the block must cross
no hard fork, because `Svm.SlotBank.bankHash` then hashes the count once more and the bank-hash
circuit does not.
-/

namespace SolanaLift.Consensus

set_option autoImplicit false

/-- A cursor over the file. -/
abbrev Parse := ReaderT ByteArray (StateT Nat (Except String))

def bytesP (n : Nat) : Parse ByteArray := do
  let b ← read
  let i ← get
  if i + n > b.size then throw s!"the file ends inside a field at byte {i}"
  set (i + n)
  return b.extract i (i + n)

def u64P : Parse UInt64 := do
  let x ← bytesP 8
  return leWord x 0 ||| leWord x 1 <<< 32

def u8P : Parse UInt8 := do
  return (← bytesP 1).get! 0

/-- One side of a change: the image of a live account at `key`, or none. -/
def sideP (key : ByteArray) : Parse (Option ByteArray) := do
  if (← u8P) == 0 then return none
  let lamports ← u64P
  let owner ← bytesP 32
  let executable ← u8P
  let data ← bytesP (← u64P).toNat
  return some (image key lamports data (executable != 0) owner)

/-- Addresses compare as byte strings, the order the step circuit requires of a change table. -/
def keyLt (a b : ByteArray) : Bool := Id.run do
  for i in [0:min a.size b.size] do
    if a.get! i != b.get! i then return a.get! i < b.get! i
  return a.size < b.size

/-- The slot and the bank of one replayed block. -/
def replayP : Parse (UInt64 × Bank) := do
  unless (← bytesP 4) == "SBNK".toUTF8 do throw "not a bank change file"
  unless leWord (← bytesP 4) 0 == 2 do throw "unknown bank change version"
  let slot ← u64P
  let _parentSlot ← u64P
  let crossed ← u64P
  let parentHash ← bytesP 32
  let parentInner ← bytesP 32
  let last ← bytesP 32
  let frozen ← bytesP 32
  let signatures ← u64P
  let parent ← bytesP 2048
  let lattice ← bytesP 2048
  unless sha256 (parentInner ++ parent) == parentHash do
    throw s!"slot {slot}: the parent inner hash and lattice hash do not open the parent bank hash"
  let count := (← u64P).toNat
  let mut read : Array Change := Array.emptyWithCapacity (min count 65536)
  for _ in [0:count] do
    let key ← bytesP 32
    let old ← sideP key
    let new ← sideP key
    let mut delta := ByteArray.mk (Array.replicate 2048 0)
    if let some x := old then delta := addLanes delta (latticeHash x) (sub := true)
    if let some x := new then delta := addLanes delta (latticeHash x)
    read := read.push { key, old, new, delta }
  let changes := read.qsort fun x y => keyLt x.key y.key
  let child := changes.foldl (fun acc c => addLanes acc c.delta) parent
  unless child == lattice do
    throw s!"slot {slot}: the {changes.size} exported changes do not take the parent lattice hash to Svm's"
  let b : Bank := { parentInner, parent, parentHash, signatures, last, frozen, changes, child }
  unless crossed == 0 do
    throw s!"slot {slot} crosses {crossed} hard forks, which the bank-hash circuit does not hash"
  unless sha256 b.outer == frozen do
    throw s!"slot {slot}: bank hash {hex (sha256 b.outer)} is not the recorded {hex frozen}"
  return (slot, b)

def Bank.ofReplay (file : ByteArray) : Except String (UInt64 × Bank) :=
  (replayP.run file).run' 0

/-- The largest image on the new side of a change. -/
def Bank.largestNew (b : Bank) : Option ByteArray :=
  b.changes.foldl (fun (m : Option ByteArray) c =>
    match m, c.new with
    | some y, some x => if y.size < x.size then some x else m
    | none, x => x
    | m, none => m) none

/-- `OUT_DIR replay FILE ...`: read and check each replayed block and print its slot, changes,
images and bytes hashed. For a single file, also write its circuits and vectors as the `bank` mode
does for the capture (`BankStep.stepCircuit` of the change table with its vector,
`BankOpen.stepCircuit` of the tree-opened bank with its vector, the bank hash vector, the lattice
term of the largest new image). Returns the number of files refused. -/
def emitReplay (dir : System.FilePath) (files : List String) : IO UInt32 := do
  let mut refused : UInt32 := 0
  for f in files do
    match Bank.ofReplay (← IO.FS.readBinFile f) with
    | .error e =>
      refused := refused + 1
      IO.eprintln s!"{f}: {e}"
    | .ok (slot, b) =>
      let (images, bytes) := b.changes.foldl (fun (n, s) c =>
        let (n, s) := match c.old with | some x => (n + 1, s + x.size) | none => (n, s)
        match c.new with | some x => (n + 1, s + x.size) | none => (n, s)) (0, 0)
      IO.println s!"slot {slot}: bank hash {hex b.frozen}, {b.changes.size} changes, {images} images, {bytes} bytes"
      if files.length == 1 then
        emitStep dir b
        emitOpenStep dir b
        emitBankHash dir b
        if let some x := b.largestNew then emitTerm dir b x
  return refused

/-- The slot of a replayed block and its after records: the address and new image of every change
with a new side, in the file's order. Nothing is checked: these are the records of banks a step
reads its old sides from, each of which was checked when its own step was written. -/
def afterP : Parse (UInt64 × Array (ByteArray × ByteArray)) := do
  unless (← bytesP 4) == "SBNK".toUTF8 do throw "not a bank change file"
  unless leWord (← bytesP 4) 0 == 2 do throw "unknown bank change version"
  let slot ← u64P
  let _ ← bytesP (8 + 8 + 32 * 4 + 8 + 2048 * 2)
  let count := (← u64P).toNat
  let mut out : Array (ByteArray × ByteArray) := #[]
  for _ in [0:count] do
    let key ← bytesP 32
    let _ ← sideP key
    if let some x ← sideP key then out := out.push (key, x)
  return (slot, out)

/-- `OUT_DIR replay-lookup FILE PREV ...`: the bank of `FILE` with every old side that equals an
after image of its address in one of the earlier banks `PREV ...` read instead of opened
(`BankOpen.Change.read`), and the after records of the bank just before it (the latest `PREV`)
held as the circuit's last words; written as `solana_bank_step_open_lookup` (`lookup<n>` for `n`
earlier banks) with its run order. Prints how many old sides are read and from how many banks
back. -/
def emitReplayLookup (dir : System.FilePath) (file : String) (prevs : List String) : IO UInt32 := do
  let (slot, b) ← IO.ofExcept (Bank.ofReplay (← IO.FS.readBinFile file))
  let keys : Std.HashSet String := b.changes.foldl (fun m c => m.insert (hex c.key)) {}
  let mut banks : Array (UInt64 × Array (ByteArray × ByteArray)) := #[]
  for f in prevs do
    banks := banks.push (← IO.ofExcept ((afterP.run (← IO.FS.readBinFile f)).run' 0))
  banks := banks.qsort (·.1 < ·.1)
  let some last := banks.back? | throw (IO.userError "replay-lookup needs an earlier bank")
  unless last.1 < slot do throw (IO.userError s!"bank {last.1} is not before slot {slot}")
  -- For every address of this bank, the earlier banks' after images of it, with their slots.
  let mut after : Std.HashMap String (Array (UInt64 × ByteArray)) := {}
  for (s, recs) in banks do
    for (key, img) in recs do
      let k := hex key
      if keys.contains k then after := after.insert k ((after.getD k #[]).push (s, img))
  let back (c : Change) : Option Nat := do
    let x ← c.old
    let hits := (after.getD (hex c.key) #[]).filter (·.2 == x)
    let (s, _) ← hits.back?
    return (slot - s).toNat
  let mut hist : Array Nat := Array.replicate 65 0
  let mut olds := 0
  for c in b.changes do
    if c.old.isSome then olds := olds + 1
    if let some d := back c then hist := hist.modify (min d 64) (· + 1)
  let reads := hist.foldl (· + ·) 0
  IO.println s!"slot {slot}: {olds} old sides, {reads} equal an after image of their address in the {banks.size} earlier banks (slots {banks[0]!.1}..{last.1}); by slots back: {(List.range 65).filterMap fun d => if hist[d]! = 0 then none else some (d, hist[d]!)}"
  let tag := if banks.size == 1 then "lookup" else s!"lookup{banks.size}"
  emitOpenStep dir b tag (fun c => (back c).isSome) last.2
  return 0

end SolanaLift.Consensus
