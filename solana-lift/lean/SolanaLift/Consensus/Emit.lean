import Lean.Data.Json
import Svm.Spec.Crypto.Blake3
import Svm.Spec.Crypto.Sha256
import PanZk.Solana.BankStep
import PanZk.Solana.BankOpen
import PanZk.Solana.BankOpenKey
import PanZk.Solana.BankRun
import PanZk.Solana.FoldJoinRows
import Dsig.Compiler.SlabCallArx

/-!
# Circuits and test vectors of the consensus half, from one captured bank

What `solana-consensus-emit` (`SolanaConsensusEmit.lean`) writes. The circuits are the Lean values
the theorems are about (`LatticeSlab.termCircuit`, `BankSlab.bankCircuit`, `BankStep.stepCircuit`,
`FoldJoin.joinCircuit`). A slab circuit is written as `SLCL` (`Dsig.Compiler.SlabCall.encode`; a
circuit with `arx` blocks through `SlabCall.ofSlabArx`, which has the same satisfying witnesses:
`ofSlabArx_sat`). Beside each bank step circuit is its run order (`SLRN`, `emitRun`): the
definitions in an order checked by `Circuit.runOkFast`, which a prover runs from the vector's values
to get the witness (`BankOpen.stepCircuit_run_eq`). A lattice vector the circuits hold is 256 words, coordinate `4 r + k` in bits
`16 k ..` of word `r` (`LatticePack.coordOf`): word `r` is bytes `8 r .. 8 r + 7` of the vector
read little-endian (`packedWord`). The fold's Step
and Join programs are written by `solana-fold-blocks` (panzk), with their compressions as one block
each; a vector here places a bank's data at the words of the program written out
(`FoldJoin.joinCircuit`), which the Rust tests carry into the blocked layout by its word map. A
vector places a bank's data at the words the circuit's layout names: the Rust tests solve the
remaining words from it.

Everything here is bytes in, bytes out. A bank is read once into `ByteArray`s (`Bank.load`); an
account image is one `ByteArray`; its lattice hash is `Svm.Crypto.Blake3.hashXof` and the bank hash
`Svm.Crypto.Sha256.hash`, the runtime specification's own functions; a lattice vector is its 2048
bytes, added lane by lane in place (`addLanes`). `Bank.load` refuses a bank whose hash, computed
that way from the parent vector and every changed image, is not the one the validator froze.

## Vector format

Little-endian `u64`s. Runs of consecutive words, then a terminator, then bytes the test compares
the circuit's public words with:

    per run:   count ≥ 1,  first word index,  count values
    0
    trailer

`Vec.put` takes one `(word, value)` at a time and starts a new run whenever the word is not the
successor of the last, so a writer follows the circuit's layout functions and never assumes which
of them are contiguous.
-/

namespace SolanaLift.Consensus

open Lean (Json)
open PanZk.Solana
open PanZk.Solana.LatticeSlab (termCircuit termIn imageBase)
open PanZk.Solana.LatticePack (accWord)
open PanZk.Solana.BankSlab (bankCircuit bankAcc innerMsg outerMsg)
open Dsig.Compiler.SlabArx (SlabArxCircuit)

set_option autoImplicit false

/-! ## Bytes -/

@[inline] def pushU64 (b : ByteArray) (x : UInt64) : ByteArray :=
  (((((((b.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push
    (x >>> 24).toUInt8).push (x >>> 32).toUInt8).push (x >>> 40).toUInt8).push
    (x >>> 48).toUInt8).push (x >>> 56).toUInt8

/-- Overwrite the eight bytes at `at`, which exist. -/
@[inline] def setU64 (b : ByteArray) (at_ : Nat) (x : UInt64) : ByteArray :=
  (((((((b.set! at_ x.toUInt8).set! (at_ + 1) (x >>> 8).toUInt8).set! (at_ + 2)
    (x >>> 16).toUInt8).set! (at_ + 3) (x >>> 24).toUInt8).set! (at_ + 4) (x >>> 32).toUInt8).set!
    (at_ + 5) (x >>> 40).toUInt8).set! (at_ + 6) (x >>> 48).toUInt8).set! (at_ + 7) (x >>> 56).toUInt8

/-- Byte `i`, zero past the end. -/
@[inline] def byteAt (b : ByteArray) (i : Nat) : UInt64 := if h : i < b.size then b[i].toUInt64 else 0

/-- Little-endian 32-bit word `j`: a BLAKE3 message word, an address word. -/
@[inline] def leWord (b : ByteArray) (j : Nat) : UInt64 :=
  byteAt b (4 * j) ||| byteAt b (4 * j + 1) <<< 8 ||| byteAt b (4 * j + 2) <<< 16 |||
    byteAt b (4 * j + 3) <<< 24

/-- Big-endian 32-bit word `j`: a SHA-256 message or digest word. -/
@[inline] def beWord (b : ByteArray) (j : Nat) : UInt64 :=
  byteAt b (4 * j) <<< 24 ||| byteAt b (4 * j + 1) <<< 16 ||| byteAt b (4 * j + 2) <<< 8 |||
    byteAt b (4 * j + 3)

/-- Word `r` of a lattice vector held four coordinates a word: bytes `8 r .. 8 r + 7`,
little-endian. -/
@[inline] def packedWord (b : ByteArray) (r : Nat) : UInt64 := Id.run do
  let mut x : UInt64 := 0
  for k in [0:8] do x := x ||| (byteAt b (8 * r + k) <<< (8 * k).toUInt64)
  return x

/-- Coordinate `i` of a lattice vector: its `i`-th little-endian `u16`. -/
@[inline] def lane (b : ByteArray) (i : Nat) : UInt64 := byteAt b (2 * i) ||| byteAt b (2 * i + 1) <<< 8

/-- A hex digit's value; 255 for any other byte. -/
@[inline] def hexDigit (c : UInt8) : UInt8 :=
  if 48 ≤ c && c ≤ 57 then c - 48 else if 97 ≤ c && c ≤ 102 then c - 87
  else if 65 ≤ c && c ≤ 70 then c - 55 else 255

def unhex (s : String) : Except String ByteArray := do
  let src := s.toUTF8
  unless src.size % 2 = 0 do throw "odd hex length"
  let mut out := ByteArray.emptyWithCapacity (src.size / 2)
  for i in [0:src.size / 2] do
    let hi := hexDigit (src.get! (2 * i))
    let lo := hexDigit (src.get! (2 * i + 1))
    if hi == 255 || lo == 255 then throw s!"bad hex digit at {2 * i}"
    out := out.push (hi <<< 4 ||| lo)
  return out

def hex (b : ByteArray) : String := Id.run do
  let digit (n : UInt8) : Char := Char.ofNat (if n < 10 then 48 + n.toNat else 87 + n.toNat)
  let mut s := ""
  for x in b do s := (s.push (digit (x >>> 4))).push (digit (x &&& 15))
  return s

/-- `acc + x` (or `acc - x`) in `(Z/2^16)^1024`, written over `acc`. -/
def addLanes (acc x : ByteArray) (sub : Bool := false) : ByteArray := Id.run do
  let mut acc := acc
  for i in [0:1024] do
    let a := lane acc i
    let b := lane x i
    let s := if sub then a - b else a + b
    acc := (acc.set! (2 * i) s.toUInt8).set! (2 * i + 1) (s >>> 8).toUInt8
  return acc

/-- The 2048-byte Accounts Lattice Hash of one account image. -/
def latticeHash (image : ByteArray) : ByteArray := Svm.Crypto.Blake3.hashXof image 2048

/-- The message SHA-256 compresses: `msg`, padded to whole blocks. -/
def sha256Padded (msg : ByteArray) : ByteArray := Svm.Crypto.Sha2.pad 4 msg

def sha256 (msg : ByteArray) : ByteArray := Svm.Crypto.Sha256.hash msg

/-! ## A bank -/

/-- One changed account: its address, the image (`PanZk.Solana.image`) on each side it is live,
and its contribution to the lattice vector (the new image's lattice hash minus the old one's). -/
structure Change where
  key : ByteArray
  old : Option ByteArray
  new : Option ByteArray
  delta : ByteArray
  deriving Inhabited

/-- A frozen bank as the consensus circuits see it. `parent` and `child` are lattice vectors;
`parentHash` is the parent's bank hash, which `parentInner ‖ parent` hashes to. -/
structure Bank where
  parentInner : ByteArray
  parent : ByteArray
  parentHash : ByteArray
  signatures : UInt64
  last : ByteArray
  frozen : ByteArray
  changes : Array Change
  child : ByteArray

/-- The bytes hashed into the lattice for a live account (SIMD-0215). -/
def image (key : ByteArray) (lamports : UInt64) (data : ByteArray) (executable : Bool)
    (owner : ByteArray) : ByteArray :=
  let out := pushU64 (ByteArray.emptyWithCapacity (73 + data.size)) lamports
  (out ++ data).push (if executable then 1 else 0) ++ owner ++ key

def field (j : Json) (name : String) : Except String ByteArray := do
  unhex (← j.getObjValAs? String name)

/-- A side of a change: absent (`null` or no such field), or a live account. -/
def side (key : ByteArray) (row : Json) (name : String) : Except String (Option ByteArray) := do
  match row.getObjVal? name with
  | .error _ | .ok .null => return none
  | .ok a =>
    let lamports ← a.getObjValAs? Nat "lamports"
    let owner ← field a "owner"
    unless owner.size = 32 do throw s!"{name}: owner is {owner.size} bytes"
    return some (image key lamports.toUInt64 (← field a "data") (← a.getObjValAs? Bool "executable") owner)

/-- The inner message of the bank hash: parent bank hash, signature count, last blockhash. -/
def Bank.inner (b : Bank) : ByteArray := pushU64 b.parentHash b.signatures ++ b.last

/-- The outer message: the inner hash, then the child's lattice vector. -/
def Bank.outer (b : Bank) : ByteArray := sha256 b.inner ++ b.child

/-- Read bank `name` of a capture (`consensus/agave/changes.json.gz`, decompressed) and compute its
child lattice vector. Refused unless the bank hash of that vector is the frozen one. -/
def Bank.load (json : Json) (name : String) : Except String Bank := do
  let j ← json.getObjVal? name
  let parent ← field j "parent_raw"
  unless parent.size = 2048 do throw s!"parent_raw is {parent.size} bytes"
  let parentInner ← field j "parent_inner"
  let mut child := parent
  let mut changes := #[]
  for row in ← j.getObjValAs? (Array Json) "changes" do
    let key ← field row "key"
    unless key.size = 32 do throw s!"key is {key.size} bytes"
    let old ← side key row "old"
    let new ← side key row "new"
    let mut delta := ByteArray.mk (Array.replicate 2048 0)
    if let some x := old then delta := addLanes delta (latticeHash x) (sub := true)
    if let some x := new then delta := addLanes delta (latticeHash x)
    child := addLanes child delta
    changes := changes.push { key, old, new, delta }
  let b : Bank :=
    { parentInner, parent, parentHash := sha256 (parentInner ++ parent)
      signatures := (← j.getObjValAs? Nat "signatures").toUInt64
      last := ← field j "last", frozen := ← field j "bank", changes, child }
  unless sha256 b.outer == b.frozen do
    throw s!"bank hash {hex (sha256 b.outer)} is not the frozen {hex b.frozen}"
  return b

/-! ## Vectors -/

/-- A vector under construction: the bytes so far, the open run (the offset of its count in
`buf`, its number of words, the word after its last; `count = 0` when none is open), and every
word written, in order: value `j` of the vector is word `words[j]`, the run order's inputs. -/
structure Vec where
  buf : ByteArray
  run : Nat
  count : Nat
  next : Nat
  words : Array Nat

def Vec.empty : Vec := ⟨ByteArray.emptyWithCapacity 4096, 0, 0, 0, #[]⟩

/-- End the open run, writing its count. -/
def Vec.close (v : Vec) : Vec :=
  if v.count = 0 then v else
    match v with
    | ⟨buf, run, count, next, ws⟩ => ⟨setU64 buf run count.toUInt64, run, 0, next, ws⟩

/-- Word `i` holds `x`. -/
def Vec.put : Vec → Nat → UInt64 → Vec
  | ⟨buf, run, count, next, ws⟩, i, x =>
    if count != 0 && i == next then ⟨pushU64 buf x, run, count + 1, i + 1, ws.push i⟩
    else
      let buf := if count = 0 then buf else setU64 buf run count.toUInt64
      let run := buf.size
      ⟨pushU64 (pushU64 (pushU64 buf 0) i.toUInt64) x, run, 1, i + 1, ws.push i⟩

/-- Words `at j` for `j < n` hold `val j`. -/
@[specialize] def Vec.fill (v : Vec) (n : Nat) (at_ : Nat → Nat) (val : Nat → UInt64) : Vec := Id.run do
  let mut v := v
  for j in [0:n] do v := v.put (at_ j) (val j)
  return v

/-- The terminator and the trailer. -/
def Vec.finish (v : Vec) (trailer : ByteArray) : ByteArray := pushU64 v.close.buf 0 ++ trailer

/-- Hand the finished runs to `h` once they pass 64 KiB, so a bank of large accounts is written
image by image. -/
def Vec.drain (v : Vec) (h : IO.FS.Handle) : IO Vec := do
  if v.buf.size < 65536 then return v
  let v := v.close
  h.write v.buf
  return ⟨ByteArray.emptyWithCapacity 65536, 0, 0, 0, v.words⟩

/-- The words an image read from word `ib` occupies (`LatticeSlab.imageWords`): every full word,
then the free word the circuit masks to the image's last bytes, or two zero words when the length
is a multiple of four. -/
def Vec.imageAt (v : Vec) (img : ByteArray) (ib : Nat) : Vec :=
  let full := img.size / 4
  let v := v.fill full (ib + ·) (leWord img)
  if img.size % 4 = 0 then (v.put (ib + full) 0).put (ib + full + 1) 0
  else v.put (ib + full + 1) (leWord img full)

/-- The image words of a lattice term at base `b`. -/
def Vec.image (v : Vec) (img : ByteArray) (b : Nat) : Vec := v.imageAt img (imageBase b)

/-- The message words of a bank hash region at `base` (`BankSlab.innerMsg`, `outerMsg`) for the
72-byte inner message `inner` and the lattice vector `child`. The first eight outer words are the
inner digest, which the circuit computes. -/
def Vec.hashMsg (v : Vec) (inner child : ByteArray) (base : Nat) : Vec :=
  let outer := sha256Padded (sha256 inner ++ child)
  let v := v.fill 32 (innerMsg base) (beWord (sha256Padded inner))
  v.fill 520 (fun j => outerMsg base (j + 8)) (fun j => beWord outer (j + 8))

/-- The message words of bank `b`'s hash at `base`. -/
def Vec.bankHash (v : Vec) (b : Bank) (base : Nat) : Vec := v.hashMsg b.inner b.child base

/-- 1024 coordinates as `u64`s: what a test compares public coordinate words with. -/
def lanes (x : ByteArray) (out : ByteArray) : ByteArray := Id.run do
  let mut out := out
  for i in [0:1024] do out := pushU64 out (lane x i)
  return out

/-- A layout function of the 1024 coordinates, on `Nat`. -/
@[inline] def coord (f : Fin 1024 → Nat) (i : Nat) : Nat := if h : i < 1024 then f ⟨i, h⟩ else 0

/-! ## What is written -/

/-- The bytes of a slab circuit with call blocks: `SLCL`. -/
def encodeCircuit (c : Dsig.Compiler.SlabCall.Circuit) : ByteArray := Dsig.Compiler.SlabCall.encode c

/-- One call block: its coprocessor, instances, families, the families of at least 64 instances
(the prover reads those as strided port runs) and the instances they hold, and the longest
family. -/
def blockStats (b : Dsig.Compiler.SlabCall.CallBlock) : String :=
  let fs := b.families
  let long := fs.filter (64 ≤ ·.count)
  s!"{b.co.tag}: {b.instances} instances in {fs.length} families ({long.length} of 64 or more, holding " ++
    s!"{(long.map (·.count)).sum}; longest {(fs.map (·.count)).foldl max 0})"

/-- Words, AND rows (the fixed rows and the rows of the uniform blocks), compressions, bytes. -/
def stats (c : Dsig.Compiler.SlabCall.Circuit) : String :=
  s!"{c.base.numWords} words, {c.base.andRows.length} rows + {(c.base.blocks.map fun b => b.count * b.templateAndRows.length).sum} " ++
    s!"in {c.base.blocks.length} blocks, {(c.calls.map (·.instances)).sum} compressions; SLCL {(encodeCircuit c).size} bytes " ++
    s!"(SLBC {(Dsig.Compiler.SlabCircuit.encodeSlabCircuitSlbc c.base).size}); " ++
    String.intercalate "; " (c.calls.map blockStats)

/-- `termCircuit` for an image of this length, and the image added to the bank's parent vector:
the image words and the 1024 input coordinates, then the input and the output coordinates. -/
def emitTerm (dir : System.FilePath) (b : Bank) (img : ByteArray) : IO Unit := do
  let len := img.size
  let c := termCircuit len
  IO.FS.writeBinFile (dir / s!"solana_lattice_term_{len}.slcl") (encodeCircuit c)
  let v := (Vec.empty.image img LatticeSlab.termB).fill 256 (accWord (termIn len)) (packedWord b.parent)
  let after := addLanes b.parent (latticeHash img)
  IO.FS.writeBinFile (dir / s!"solana_lattice_term_{len}.vec")
    (v.finish (lanes after (lanes b.parent .empty)))
  IO.println s!"lattice term, {len}-byte image: {stats c}"

/-- `bankCircuit` and the bank's hash: the message words and the child's coordinates, then the
frozen bank hash. -/
def emitBankHash (dir : System.FilePath) (b : Bank) : IO Unit := do
  IO.FS.writeBinFile (dir / "solana_bank_hash.slcl") (encodeCircuit (Dsig.Compiler.SlabCall.ofSlabArx bankCircuit))
  let v := (Vec.empty.bankHash b 0).fill 1024 (coord bankAcc) (lane b.child)
  IO.FS.writeBinFile (dir / "solana_bank_hash.vec") (v.finish b.frozen)
  IO.println s!"bank hash {hex b.frozen}: {stats (Dsig.Compiler.SlabCall.ofSlabArx bankCircuit)}"

/-- The first 32-bit word where two images of one length differ (0 when they do not). -/
def firstDiff (x y : ByteArray) : Nat := Id.run do
  for i in [0:x.size] do
    if x.get! i != y.get! i then return i / 4
  return 0

/-- The change table's shape as `BankStep.stepCircuit` takes it. -/
def shape (b : Bank) : List BankStep.Change :=
  b.changes.toList.map fun c =>
    let diff := match c.old, c.new with
      | some x, some y => if x.size == y.size then firstDiff x y else 0
      | _, _ => 0
    ⟨c.old.map (·.size), c.new.map (·.size), diff⟩

/-- A shape as bytes, the code a bank's key is a function of: little-endian `u64`s, the number of
changes, then per change the old image's length, the new image's length (`0`: absent; a live
image has at least 73 bytes) and the differing word. -/
def encodeShape (s : List BankStep.Change) : ByteArray :=
  s.foldl (fun out c => pushU64 (pushU64 (pushU64 out (c.old.getD 0).toUInt64) (c.new.getD 0).toUInt64)
    c.diff.toUInt64) (pushU64 (ByteArray.emptyWithCapacity (8 + 24 * s.length)) s.length.toUInt64)

@[inline] def readU64 (b : ByteArray) (i : Nat) : Nat := Id.run do
  let mut x : UInt64 := 0
  for k in [0:8] do x := x ||| (byteAt b (8 * i + k) <<< (8 * k).toUInt64)
  return x.toNat

/-- The shape `encodeShape` wrote; refused when the length is not the one its count gives. -/
def decodeShape (b : ByteArray) : Except String (List BankStep.Change) := do
  let n := readU64 b 0
  unless b.size = 8 + 24 * n do throw s!"shape of {n} changes in {b.size} bytes"
  let side (x : Nat) : Option Nat := if x = 0 then none else some x
  return (List.range n).map fun i =>
    ⟨side (readU64 b (1 + 3 * i)), side (readU64 b (2 + 3 * i)), readU64 b (3 + 3 * i)⟩

/-- **The key of a shape, from the shape alone**: the circuit a node recomputes
(`Solana.BankKey.bankKey`), as the bytes a prover and a verifier load. -/
def emitKey (out : System.FilePath) (shapeFile : System.FilePath) : IO Unit := do
  let s ← IO.ofExcept (decodeShape (← IO.FS.readBinFile shapeFile))
  let c := BankStep.stepCircuit s
  IO.FS.writeBinFile out (encodeCircuit c)
  IO.println s!"bank key of {s.length} changes: {stats c}"

/-- **The tree-opened step's key from its shape's bytes alone** (`BankOpen.openKeyBytes`, the
function `panzk-zkvm`'s receiver runs), for a circuit of at most `limit` words and `before` steps
before it in its span. -/
def emitOpenKey (out : System.FilePath) (shapeFile : System.FilePath) (limit before : Nat) : IO Unit := do
  let b ← IO.FS.readBinFile shapeFile
  let t0 ← IO.monoMsNow
  let (_, k) ← IO.ofExcept (BankOpen.openKeyBytes limit before b)
  IO.FS.writeBinFile out k
  let t1 ← IO.monoMsNow
  IO.println s!"tree-opened bank key of a shape of {b.size} bytes: SLCL {k.size} bytes, {t1 - t0} ms"

/-! ## Run orders -/

open Dsig.Compiler.SlabCall (Def Fns) in
/-- Why `defs` does not reach every word: the unreached words and a row reading the first. -/
def runGaps (c : Dsig.Compiler.SlabCall.Circuit) (fn : Fns) (inputs : Array Nat) (defs : List Def) : String := Id.run do
  let x := c.ix
  let mut known : Array Bool := Array.replicate c.base.numWords false
  for i in inputs do known := known.set! i true
  for d in defs do
    if let some s := x.step fn d then
      for i in s.dsts do known := known.set! i true
  let mut gaps : Array Nat := #[]
  for i in [0:c.base.numWords] do
    if !known[i]! then gaps := gaps.push i
  let some g := gaps[0]? | return "every word is reached; an order fails runOkFast's checks"
  let mut row := "no AND row reads it"
  for r in c.base.allAndRows do
    if (Dsig.Compiler.SlabCall.rowWords r).contains g then
      row := s!"{repr r}"
      break
  return s!"{gaps.size} words unreached, first {gaps.toList.take 8}; a row with word {g}: {row}"

open Dsig.Compiler.SlabCall (Fns) in
/-- The circuit's run order from the vector's words (`Circuit.schedule`), written as `SLRN` to
`path` only when `Circuit.runOkFast` accepts it: then `BankStep.stepCircuit_run_eq` /
`BankOpen.stepCircuit_run_eq` say running it from the vector's values gives the witness. -/
def emitRun (path : System.FilePath) (c : Dsig.Compiler.SlabCall.Circuit) (fn : Fns) (words : Array Nat) :
    IO Unit := do
  let t0 ← IO.monoMsNow
  let inputs := words.toList
  let defs := c.schedule inputs
  let t1 ← IO.monoMsNow
  unless c.runOkFast fn inputs defs do
    throw (IO.userError s!"run order of {path} not written: {runGaps c fn words defs}")
  let t2 ← IO.monoMsNow
  let bytes := Dsig.Compiler.SlabCall.encodeRun c (inputs.zipIdx) defs
  IO.FS.writeBinFile path bytes
  let t3 ← IO.monoMsNow
  IO.println s!"run order {path}: {words.size} inputs, {defs.length} definitions, {bytes.size} bytes; schedule {t1 - t0} ms, runOkFast {t2 - t1} ms, encode {t3 - t2} ms"

/-- `BankStep.stepCircuit` of the whole bank and its vector: every image, the parent coordinates,
the message words of the bank hash and of the parent opening (the parent's inner hash, then the
parent vector), then the frozen bank hash. With a `tag`, the files are
`solana_bank_step_<tag>.{shape,slcl,vec}`. -/
def emitStep (dir : System.FilePath) (b : Bank) (tag : String := "") : IO Unit := do
  let s := shape b
  let c := BankStep.stepCircuit s
  let stem := if tag.isEmpty then "solana_bank_step" else s!"solana_bank_step_{tag}"
  IO.FS.writeBinFile (dir / s!"{stem}.shape") (encodeShape s)
  IO.FS.writeBinFile (dir / s!"{stem}.slcl") (encodeCircuit c)
  let h ← IO.FS.Handle.mk (dir / s!"{stem}.vec") .write
  let mut v := (Vec.empty.bankHash b 0).fill 256 (accWord BankStep.parentAccA) (packedWord b.parent)
  v := v.fill 528 (BankStep.openMsg s) (beWord (sha256Padded (b.parentInner ++ b.parent)))
  let mut placed := BankStep.place s BankStep.changesBase
  for ch in b.changes do
    let p :: rest := placed | throw (IO.userError "placement is shorter than the change table")
    placed := rest
    if let (some x, some (_, base)) := (ch.old, p.old) then v ← (v.image x base).drain h
    if let (some x, some (_, base)) := (ch.new, p.new) then v ← (v.image x base).drain h
  h.write (v.finish b.frozen)
  IO.println s!"bank step {tag}, {b.changes.size} changes: {stats c}"
  emitRun (dir / s!"{stem}.slrn") c (Dsig.Compiler.SlabCall.arxFns (BankStep.stepCalls s)) v.words

/-! ## The bank step with tree openings -/

/-- The chunks where two images of one length differ. -/
def diffChunks (x y : ByteArray) : List Nat := Id.run do
  let mut out : Array Nat := #[]
  for c in [0:(x.size + 1023) / 1024] do
    let mut d := false
    for i in [1024 * c:min x.size (1024 * c + 1024)] do
      if x.get! i != y.get! i then d := true
    if d then out := out.push c
  return out.toList

/-- The 24 root output words of an image, chaining value then message block
(`BankOpen.outVal`'s order). -/
def rootWords (x : ByteArray) : Array UInt32 :=
  let o := Svm.Crypto.Blake3.subtree 64 x 0 x.size 0
  o.cv.toArray ++ o.block.toArray

/-- The first 64-byte block where chunk `c` of two images of one length differs. -/
def firstBlock (x y : ByteArray) (c : Nat) : Nat := Id.run do
  let lo := 1024 * c
  let hi := min x.size (lo + 1024)
  for i in [lo:hi] do
    if x.get! i != y.get! i then return (i - lo) / 64
  return 0

/-- Each changed chunk with the block it is hashed from when that block is not its first
(`BankOpen.Change.partFrom` keeps those before the last chunk that hold no address byte). -/
def partsOf (x y : ByteArray) (d : List Nat) : List (Nat × Nat) :=
  d.filterMap fun c => let k := firstBlock x y c; if k = 0 then none else some (c, k)

/-- The new side inherits the rightmost chunk when the image has more than one chunk, its address
lies in the rightmost chunk, and that chunk is unchanged (`BankOpen.Change.grafted`). -/
def graftOk (x : ByteArray) (d : List Nat) : Bool :=
  let n := x.size
  1024 < n && (n - 32) / 1024 == (n - 1) / 1024 && !d.contains ((n - 1) / 1024)

/-- The root output words (`BankOpen.outVal`'s order) where two images' root outputs differ, a bit each. -/
def outDiffs (x y : ByteArray) : UInt32 := Id.run do
  let a := rootWords x
  let b := rootWords y
  let mut m : UInt32 := 0
  for i in [0:24] do
    if a[i]! != b[i]! then m := m ||| (1 <<< i.toUInt32)
  return m

/-- The lowest bit set in `m` (0 when none is). -/
def lowBit (m : UInt32) : Nat := ((List.range 24).find? fun i => (m >>> i.toUInt32) &&& 1 == 1).getD 0

/-- One change's form, with no differing word named: a change of one length opens the chunks that
differ (the address's chunks are opened by the circuit), each from its first changed block, and
inherits the rightmost chunk when it is unchanged; any other side is whole. -/
def formOf (c : Change) (read : Bool) : BankOpen.Change :=
  match c.old, c.new with
  | some x, some y =>
    if x.size == y.size then
      let d := diffChunks x y
      { old := some x.size, new := some y.size, opened := d, diff := 0, read, parts := partsOf x y d, graft := graftOk x d }
    else { old := some x.size, new := some y.size, opened := [], diff := 0, read }
  | _, _ => { old := c.old.map (·.size), new := c.new.map (·.size), opened := [], diff := 0, read }

/-- The bank's shape as `BankOpen.stepCircuit` takes it, and the bank's changes in the shape's order
(change `k` of the shape is `b.changes[flat[k]]`). Changes of one form are one group, in address
order; a group of pairs names a root output word where every one of its pairs differs, and splits by
each pair's first when there is none. `read` gives the record an old side is (steps back, index);
such a side is read, not opened. -/
def openShape (b : Bank) (read : Change → Option (Nat × Nat) := fun _ => none) : BankOpen.Shape × Array Nat := Id.run do
  let mut index : Std.HashMap (List UInt8) Nat := {}
  let mut groups : Array (BankOpen.Change × UInt32 × Array (Nat × UInt32)) := #[]
  for i in [0:b.changes.size] do
    let c := b.changes[i]!
    let f := formOf c (read c).isSome
    let m := match c.old, c.new with
      | some x, some y => if x.size == y.size then outDiffs x y else 0xffffff
      | _, _ => 0xffffff
    let k := BankOpen.Wire.change.put f
    match index.get? k with
    | some g => groups := groups.modify g fun (f, a, l) => (f, a &&& m, l.push (i, m))
    | none =>
      index := index.insert k groups.size
      groups := groups.push (f, m, #[(i, m)])
  let mut parts : Array (BankOpen.Group × Array Nat) := #[]
  for (f, a, l) in groups do
    if a != 0 then parts := parts.push (({ f with diff := lowBit a }, l.size), l.map (·.1))
    else
      for d in [0:24] do
        let part := l.filter fun x => lowBit x.2 == d
        if part.size != 0 then parts := parts.push (({ f with diff := d }, part.size), part.map (·.1))
  -- Larger slots first, so that every group starts at a multiple of its own; single changes last.
  let slot (g : BankOpen.Group) : Nat := if g.2 = 1 then 0 else (BankOpen.placeOne g.1 default default default 0).next.nextPowerOfTwo
  let sorted := (parts.map fun p => (slot p.1, p)).qsort fun x y => x.1 > y.1
  let out := sorted.map fun p => p.2.1
  let flat := sorted.flatMap fun p => p.2.2
  let mut order : Array Nat := Array.replicate flat.size 0
  for k in [0:flat.size] do order := order.set! flat[k]! k
  let picks := flat.filterMap fun i => read b.changes[i]!
  return (⟨out.toList, order.toList, picks.toList⟩, flat)

/-- The closed subtrees of a skeleton over `n` chunks from chunk `a` and its chunks given from a
block (`some` that block), in the order `TreeSlab.emit` gives them chaining value words. -/
def closedOf : TreeSlab.Skel → Nat → Nat → List (Nat × Nat × Option Nat)
  | .closed, n, a => [(n, a, none)]
  | .chunk, _, _ => []
  | .part j, _, a => [(1, a, some j)]
  | .join l r, n, a =>
    closedOf l (Blake3.splitAt n) a ++ closedOf r (n - Blake3.splitAt n) (a + Blake3.splitAt n)

/-- The chaining value of the `n` chunks from chunk `a` of `img`. -/
def subtreeCv (img : ByteArray) (n a : Nat) : Vector UInt32 8 :=
  (Svm.Crypto.Blake3.subtree 64 img (1024 * a) (min (1024 * n) (img.size - 1024 * a)) a).chainingValue

/-- The chaining value of chunk `a` of `img` after its first `j` blocks. -/
def midCv (img : ByteArray) (a j : Nat) : Vector UInt32 8 :=
  (List.range j).foldl (init := Svm.Crypto.Blake3.iv) fun cv i =>
    (Svm.Crypto.Blake3.compress cv (Svm.Crypto.Blake3.blockWords img (1024 * a + 64 * i) 64) a 64
      (if i = 0 then Svm.Crypto.Blake3.flagChunkStart else 0)).take 8

/-- A side's words: the bytes of every open chunk at the words `TreeSlab.emit` gave it, and of
every chunk given from a block from that block on. Open chunks are `256` words apart, the last one
laid out its `imageWords`; a chunk given from block `j` is its `256 - 16 j` words. -/
def Vec.side (v : Vec) (img : ByteArray) (r : TreeSlab.Res) : Vec :=
  let last := r.chunks.getLast?
  let v := r.chunks.foldl (fun v (c, ib) =>
    let bytes := img.extract (1024 * c) (min img.size (1024 * c + 1024))
    if some (c, ib) == last then v.imageAt bytes ib else v.fill 256 (ib + ·) (leWord bytes)) v
  r.parts.foldl (fun v (c, j, ib) =>
    let bytes := img.extract (1024 * c + 64 * j) (min img.size (1024 * c + 1024))
    v.fill (bytes.size / 4) (ib + ·) (leWord bytes)) v

/-- A pair's shared words: the chaining value of every closed subtree, and of every chunk given from
a block after the blocks before it. -/
def Vec.closed (v : Vec) (img : ByteArray) (S : TreeSlab.Skel) (n cvb : Nat) : Vec := Id.run do
  let mut v := v
  let mut k := 0
  for (m, a, j) in closedOf S n 0 do
    let cv := match j with | none => subtreeCv img m a | some j => midCv img a j
    v := v.fill 8 (cvb + 8 * k + ·) (fun i => (cv[i]!).toUInt64)
    k := k + 1
  return v

/-- What an image's record holds of it past its address and length: the 13 packed root inputs
(`LatticeSlab.packRows`: chaining value pairs, message pairs, block length and flags with the root
flag), the packed chaining value of the rightmost chunk (`BankOpen.recTail`; zero for an image of one
chunk), then the 256 lattice words. -/
def recordTail (img : ByteArray) : Array UInt64 := Id.run do
  let o := Svm.Crypto.Blake3.subtree 64 img 0 img.size 0
  let pair (x y : UInt32) : UInt64 := x.toUInt64 ||| (y.toUInt64 <<< 32)
  let mut out : Array UInt64 := Array.emptyWithCapacity 273
  for k in [0:4] do out := out.push (pair o.cv.toArray[2 * k]! o.cv.toArray[2 * k + 1]!)
  for k in [0:8] do out := out.push (pair o.block.toArray[2 * k]! o.block.toArray[2 * k + 1]!)
  out := out.push (pair o.len (o.flags ||| Svm.Crypto.Blake3.flagRoot))
  if 1024 < img.size then
    let t := subtreeCv img 1 ((img.size - 1) / 1024)
    for k in [0:4] do out := out.push (pair t[2 * k]! t[2 * k + 1]!)
  else
    for _ in [0:4] do out := out.push 0
  let lat := o.rootBytes 2048
  for r in [0:256] do out := out.push (packedWord lat r)
  return out

/-- The record at `r`: the address bytes a word each, the image length `len`, the image's
`recordTail`. -/
def Vec.record (v : Vec) (r : BankOpen.RecAt) (key : ByteArray) (len : Nat) (tail : Array UInt64) : Vec :=
  let v := (v.fill 32 (r.head + ·) (fun i => (key.get! i).toUInt64)).put (BankOpen.recLen r) len.toUInt64
  (v.fill 17 (BankOpen.recPack r + ·) (fun i => tail[i]!)).fill 256 (r.lat + ·) (fun i => tail[17 + i]!)

/-- Zero in the words from `lo` below `hi`. -/
def Vec.zero (v : Vec) (lo hi : Nat) : Vec := v.fill (hi - lo) (lo + ·) fun _ => 0

/-- `BankOpen.stepCircuit` of the whole bank and its vector: the records its read old sides are, the
words of an opened old side's record that no row writes, every side's open chunks, every pair's
closed chaining values, the parent coordinates, the message words of the bank hash and of the parent
opening, the words of the sums and of the borrows nothing reads, then the frozen bank hash. Every
other word is written by the circuit's rows. With a `tag`, the files are
`solana_bank_step_open_<tag>.{shape,slcl,vec,slrn}`; the shape (`BankOpen.encode`) gives the key back
(`emitOpenKey`). `before` is how many steps come before it in its span. Returns the records the step adds, in the circuit's order: what a later step may
read. -/
def emitOpenStep (dir : System.FilePath) (b : Bank) (tag : String := "")
    (before : Nat := 0) (read : Change → Option (Nat × Nat) := fun _ => none) : IO (Array (ByteArray × ByteArray)) := do
  let (s, flat) := openShape b read
  let c := BankOpen.stepCircuit s
  let stem := if tag.isEmpty then "solana_bank_step_open" else s!"solana_bank_step_open_{tag}"
  let shape : ByteArray := ⟨(BankOpen.encode s).toArray⟩
  unless BankOpen.openShapeOk before s do throw (IO.userError "the bank's shape does not check")
  IO.FS.writeBinFile (dir / s!"{stem}.shape") shape
  IO.FS.writeBinFile (dir / s!"{stem}.slcl") (encodeCircuit c)
  let h ← IO.FS.Handle.mk (dir / s!"{stem}.vec") .write
  let mut v := (Vec.empty.bankHash b 0).fill 256 (accWord BankStep.parentAccA) (packedWord b.parent)
  v := v.fill 528 (BankStep.openMsgAt (BankOpen.openBase s)) (beWord (sha256Padded (b.parentInner ++ b.parent)))
  v := (v.zero BankStep.changesBase BankOpen.headBase).zero (BankOpen.headBase + BankOpen.headWords * s.records) (BankOpen.latBase s)
  if s.count != 0 then v := v.zero (BankOpen.borrowBase s + 4 * (s.count - 1)) (BankOpen.bodyBase s)
  let mut (at_, P, O, a, after) := (0, BankOpen.readRec s, BankOpen.openRec s, BankOpen.addRec s, BankOpen.bodyBase s)
  let mut added : Array (ByteArray × ByteArray) := #[]
  for ((form, _), x) in s.groups.zip (BankOpen.stepPlace s) do
    v ← (v.zero after x.p.cvb).drain h
    after := x.p.cvb + x.n * x.slot
    for k in [0:x.n] do
      let ch := b.changes[flat[at_]!]!
      at_ := at_ + 1
      let p := BankOpen.placeOne form P O a (x.p.cvb + k * x.slot)
      -- The words of a head that hold nothing, and the packed address of a record that is not the
      -- change's address.
      let spare (v : Vec) (r : BankOpen.RecAt) : Vec :=
        if r.head == p.sb then v.zero (if form.paired then r.head + 55 else BankOpen.recDiff r.head) (r.head + BankOpen.headWords)
        else v.zero (BankOpen.recKey r.head) (r.head + BankOpen.headWords)
      if let some x := ch.old then
        if let some r := p.read then v ← (spare (v.record r ch.key x.size (recordTail x)) r).drain h
        if let some (l, r, body) := p.old then
          if ch.new.isSome then v := v.zero r.head (BankOpen.recLen r)
          v := spare ((v.put (BankOpen.recLen r) 0).zero (BankOpen.recTail r) (BankOpen.recKey r.head)) r
          v ← (v.side x (p.side false l body)).drain h
        if p.change.paired then v ← (v.closed x (p.skel true x.size) (Blake3.chunks x.size) p.cvb).drain h
      if let (some x, some (l, r, body)) := (ch.new, p.new) then
        v ← ((spare v r).side x (p.side true l body)).drain h
        added := added.push (ch.key, x)
      v ← (v.zero p.next (x.p.cvb + (k + 1) * x.slot)).drain h
      (P, O, a) := (P.on form.reads, O.on form.opens, a.on form.adds)
  h.write (v.finish b.frozen)
  let largest := s.groups.foldl (fun m g => max m g.2) 0
  IO.println s!"bank step with tree openings {tag}, {s.count} changes in {s.groups.length} forms (the commonest {largest} times), {s.adds} records added, {s.reads} old sides read, {s.opens} opened; shape {shape.size} bytes: {stats c}"
  emitRun (dir / s!"{stem}.slrn") c (Dsig.Compiler.SlabCall.arxFns (BankOpen.stepCalls s)) v.words
  return added

open PanZk.Solana.FoldJoin in
open PanZk.Solana.Fold (stateWords tagAt h0At hAt kAt nAt firstAt lastAt accAt) in
/-- A close of the bank for `FoldJoin.joinCircuit`: the left state is the chain begun
at the parent bank hash, the right state the bank's run of changes (their number, first and last
address, the sum of their lattice contributions), the joined state the chain of one bank ending at
the frozen bank hash. Then the selectors, the shared adder, the opened parent vector and the
message words of the opening and of the bank hash; then the frozen bank hash. -/
def emitJoin (dir : System.FilePath) (b : Bank) : IO Unit := do
  let c := joinCircuit
  let (some first, some last) := (b.changes[0]?, b.changes.back?)
    | throw (IO.userError "a bank with no change has no run to close")
  let delta := addLanes b.child b.parent (sub := true)
  let chain (v : Vec) (state k : Nat) (h : ByteArray) : Vec :=
    let v := ((v.put (state + tagAt) 1).fill 8 (state + h0At + ·) (beWord b.parentHash)).fill 8
      (state + hAt + ·) (beWord h)
    v.put (state + kAt) k.toUInt64
  -- Registers are written in word order within each state, so each state is a few runs; every
  -- word of the three states the runs skip is zero.
  let zero (v : Vec) (state : Nat) (written : Nat → Bool) : Vec := Id.run do
    let mut v := v
    for i in [0:stateWords] do
      unless written i do v := v.put (state + i) 0
    return v
  let isChain (i : Nat) : Bool := i == tagAt || (h0At ≤ i && i < h0At + 8) || (hAt ≤ i && i < hAt + 8) || i == kAt
  let isRun (i : Nat) : Bool := i == nAt || (firstAt ≤ i && i < firstAt + 8) || (lastAt ≤ i && i < lastAt + 8) ||
    (accAt ≤ i && i < accAt + 1024)
  let v := zero (chain Vec.empty (lW 0) 0 b.parentHash) (lW 0) isChain
  let v := (v.put (rW nAt) b.changes.size.toUInt64).fill 8 (rW firstAt + ·) (leWord first.key)
  let v := (v.fill 8 (rW lastAt + ·) (leWord last.key)).fill 1024 (rW accAt + ·) (lane delta)
  let v := zero v (rW 0) isRun
  let v := zero (chain v (oW 0) 1 b.frozen) (oW 0) isChain
  let v := (((((v.put fC 0).put fK (0 - 1)).put fH 0).put addX 0).put addY 1).put addS 1
  let v := v.fill 1024 (coord accX) (lane b.parent)
  let v := v.fill 528 openMsg (beWord (sha256Padded (b.parentInner ++ b.parent)))
  let v := v.bankHash b bankBase
  IO.FS.writeBinFile (dir / "solana_fold_join.vec") (v.finish b.frozen)
  IO.println s!"fold join: {c.numWords} words, {c.andRows.length} rows; closes {b.changes.size} changes"

end SolanaLift.Consensus
