import SolanaLift.Consensus.Emit
import PanZk.Solana.FoldStepRows

/-!
# The fold of captured banks as a script of Step and Join applications

`PanZk.Solana.Fold` is the machine the recursive cycle runs: one fixed Step program
(`FoldStep.stepCircuit`) and one fixed Join program (`FoldJoin.joinCircuit`), registered over the
constant start state of `Fold.stateWords` zero words (`Fold.dec` of it is an empty run of changes).
This module writes, from banks read by `Bank.load`, every application of a fold that ends in one
receipt, each with the words its vector places.

**The tree.** Every account change is a line of Step applications from the start state: open
the change, absorb each chunk of the old image with BLAKE3's merges, finish it, the same for the
new image, close. Each Step performs at most one action of each part, in the parts' order (begin,
open, absorb, merge, finish, close), so the actions are packed greedily: a Step ends when the next
action's part does not come after the last one it performs. The merges follow BLAKE3's tree: after
chunk `i` of a longer image, `tz (i + 1)` merges of equal subtrees when more chunks follow; after
the last chunk, the stack's entries are merged right to left, the last merge kept as the root.
The lines are joined left to right by Join `concat` (addresses increase); a line of one Step
begins a chain at the parent bank hash; Join `close` closes the bank on it (a bank with no change
closes the start state, an empty run); consecutive banks, each the child of the one before, are
joined by Join `chain`. Nothing depends on a bank's number of changes or its image sizes beyond
the machine's own bounds (`Fold.maxImage`, 65536 changes).

**Vectors** (`Emit`, "Vector format") place only words no row determines. A Step's are the
parts' private words at the words their layout functions name: each part's flag (all ones when it
acts), the begin's bank hash, the open's address and side flags, the absorb's 256 data words and
length (1 when it does not act: the length rows hold for every application), and the words of
the program no row reads (`unread`), as zero. Every Step vector places the same words. The input
state is the output of the application the record names; the test carries it. A Join's vector
places the joined state (every word: the registers its mode fixes, zero elsewhere), the
selectors, the shared adder, `accX`, and the message words of the opening and the bank hash. Its
two input states are the outputs of the two applications it names.

An addition row keeps its carries in the high half of the sum word, so a Step's accumulator words
hold their coordinates in the low 16 bits only; the Join reads exactly those (`FoldJoin.laneRow`),
so every word a vector places here follows from the bank: coordinates are lanes of lattice
vectors, addresses little-endian words, bank hashes big-endian words.

**The idle Step.** `Fold.Acts` holds of no action, and a Step in which no part acts satisfies
every row and returns its input registers. `emitFoldIdle` writes that Step's vector. A recursion
node applies the Step program a fixed number of times (`Program::repeated`); the prover groups a
line's Steps into nodes and fills the last one with idle Steps, so a script names only the Steps
that act and does not depend on the number to a node.

## Script format

Little-endian `u64`s. The header: `magic` (`"SOLFOLD1"`), `Fold.stateWords`. Then one record per
application, numbered from 0 in file order:

    kind (1 Step, 2 Join),  left,  right,  byte length,  vector

A Step's `left` is the application whose output state it starts from, `leaf` (all ones) for the
start state, and its `right` is 0; a Join's `left` and `right` are its children (`leaf` too). Then
`0`, the byte length and a vector of the root's state words as the bank says they are: a test
compares the root's state with it, an accumulator word on its low 16 bits.
-/

namespace SolanaLift.Consensus

open PanZk.Solana.Fold (stateWords tagAt h0At hAt kAt nAt firstAt lastAt accAt)
open PanZk.Solana.FoldStep (beginB openB absorbB mergeB finishB closeB dataW lcW)
open PanZk.Solana.FoldJoin (oW fC fK fH addX addY addS accX openMsg bankBase)
open PanZk.Zkvm.WordCompile (WordCircuit WordLin)

set_option autoImplicit false

/-! ## Words -/

/-- A part's flag when it acts: `FoldRows.msk` reads bit 63, the Join's `boolRow` wants all ones. -/
def on : UInt64 := 0 - 1

@[inline] def flag (b : Bool) : UInt64 := if b then on else 0

/-- The record index of the start state. -/
def leaf : UInt64 := 0 - 1

/-- `n` zero bytes. -/
def zeroBytes (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

/-- Data word `g` of a chunk: bytes `4 g .. 4 g + 3` of `img[off, off + len)`, zero past its end. -/
@[inline] def chunkWord (img : ByteArray) (off len g : Nat) : UInt64 :=
  let byte (p : Nat) : UInt64 := if p < len then byteAt img (off + p) else 0
  byte (4 * g) ||| byte (4 * g + 1) <<< 8 ||| byte (4 * g + 2) <<< 16 ||| byte (4 * g + 3) <<< 24

/-- Byte strings in lexicographic order, as `Fold` orders addresses. -/
def ltBytes (a b : ByteArray) : Bool := Id.run do
  for i in [0:min a.size b.size] do
    if a.get! i != b.get! i then return a.get! i < b.get! i
  return a.size < b.size

/-- Mark the words a linear form reads. -/
def markRead (seen : ByteArray) (l : WordLin) : ByteArray :=
  l.terms.foldl (fun s t => if t.1 < s.size then s.set! t.1 1 else s) seen

/-- The words of `c` from `lo` on that no row reads. No row determines them, so a vector places
them (zero) beside the private words. -/
def unread (c : WordCircuit) (lo : Nat) : Array Nat := Id.run do
  let mut seen := zeroBytes c.numWords
  for r in c.andRows do
    seen := markRead (markRead (markRead seen r.a) r.b) r.c
  let mut out := #[]
  for i in [lo:c.numWords] do
    if seen.get! i == 0 then out := out.push i
  return out

/-- Zero at each of `ws`. -/
def Vec.zeros (v : Vec) (ws : Array Nat) : Vec := Id.run do
  let mut v := v
  for i in ws do v := v.put i 0
  return v

/-! ## A Step application -/

/-- The parts of the Step program, in the order it runs them. -/
def pBegin : Nat := 1
def pOpen : Nat := 2
def pAbsorb : Nat := 3
def pMerge : Nat := 4
def pFinish : Nat := 5
def pClose : Nat := 6

/-- The actions of one Step application; `last` is the last part that acts (0: none yet). -/
structure Step where
  /-- Begin a chain of banks at this bank hash. -/
  begin : Option ByteArray := none
  /-- Open the change at this address, with an old and a new image as the flags say. -/
  opens : Option (ByteArray × Bool × Bool) := none
  /-- Absorb `img[off, off + len)`; kept as the root when `root`, else pushed. -/
  chunk : Option (ByteArray × Nat × Nat × Bool) := none
  /-- Merge the two top subtrees: 1 pushes the parent, 2 keeps it as the root. -/
  merge : Nat := 0
  /-- Finish the image: 1 the old one, 2 the new one. -/
  finish : Nat := 0
  close : Bool := false
  last : Nat := 0

/-- The vector of a Step: every part's private words, then the unread words. -/
def Step.vec (s : Step) (unreadWords : Array Nat) : ByteArray :=
  let (bf, h) := match s.begin with | some h => (on, h) | none => (0, ByteArray.empty)
  let v := (Vec.empty.put beginB bf).fill 8 (beginB + 1 + ·) (beWord h)
  let (of, key, o, n) := match s.opens with
    | some (k, o, n) => (on, k, o, n) | none => (0, ByteArray.empty, false, false)
  let v := (((v.put openB of).fill 8 (openB + 1 + ·) (leWord key)).put (openB + 9)
    (if o then 1 else 0)).put (openB + 10) (if n then 1 else 0)
  let (pf, rf, img, off, len) := match s.chunk with
    | some (img, off, len, root) => (flag !root, flag root, img, off, len)
    | none => (0, 0, ByteArray.empty, 0, 1)
  let v := ((v.put absorbB pf).put (absorbB + 1) rf).fill 256 (dataW absorbB) (chunkWord img off len)
  let v := v.put (lcW absorbB) len.toUInt64
  let v := (v.put mergeB (flag (s.merge == 1))).put (mergeB + 1) (flag (s.merge == 2))
  let v := (v.put finishB (flag (s.finish == 1))).put (finishB + 1) (flag (s.finish == 2))
  let v := v.put closeB (flag s.close)
  (v.zeros unreadWords).finish .empty

/-! ## The registers a Join application fixes -/

/-- A run of closed changes: their number, first and last address, the sum of their lattice
contributions. -/
structure Run where
  n : Nat
  first : ByteArray
  last : ByteArray
  acc : ByteArray

/-- A chain of `k` banks from bank hash `h0` to `h`. -/
structure Chain where
  h0 : ByteArray
  h : ByteArray
  k : Nat

def Run.words (r : Run) : Array UInt64 := Id.run do
  let mut s := Array.replicate stateWords (0 : UInt64)
  s := s.set! nAt r.n.toUInt64
  for j in [0:8] do
    s := (s.set! (firstAt + j) (leWord r.first j)).set! (lastAt + j) (leWord r.last j)
  for i in [0:1024] do
    s := s.set! (accAt + i) (lane r.acc i)
  return s

def Chain.words (c : Chain) : Array UInt64 := Id.run do
  let mut s := Array.replicate stateWords (0 : UInt64)
  s := (s.set! tagAt 1).set! kAt c.k.toUInt64
  for j in [0:8] do
    s := (s.set! (h0At + j) (beWord c.h0 j)).set! (hAt + j) (beWord c.h j)
  return s

/-- A Join vector: the joined state, the selectors (concatenate, close, chain), the adder
`x + y`, the coordinates `accX`, the opening of `inner32 ‖ accX` and the bank hash message of
`inner72` and the vector `child`; then the unread words. -/
def joinVec (out : Array UInt64) (mode : Nat) (x y : Nat) (accx inner32 inner72 child : ByteArray)
    (unreadWords : Array Nat) : ByteArray :=
  let v := Vec.empty.fill stateWords (oW ·) (fun i => out[i]!)
  let v := (((v.put fC (flag (mode == 0))).put fK (flag (mode == 1))).put fH (flag (mode == 2)))
  let v := ((v.put addX x.toUInt64).put addY y.toUInt64).put addS (x + y).toUInt64
  let v := v.fill 1024 (coord accX) (lane accx)
  let v := v.fill 528 openMsg (beWord (sha256Padded (inner32 ++ accx)))
  ((v.hashMsg inner72 child bankBase).zeros unreadWords).finish .empty

/-! ## Writing the script -/

structure Gen where
  h : IO.FS.Handle
  buf : ByteArray
  apps : Nat
  stepUnread : Array Nat
  joinUnread : Array Nat
  /-- The application the next Step of the line starts from. -/
  input : UInt64
  /-- The Step being filled. -/
  cur : Step
  steps : Nat
  joins : Nat

abbrev GenM := StateT Gen IO

def flushBuf (force : Bool) : GenM Unit := do
  let g ← get
  if force || g.buf.size ≥ 65536 then
    g.h.write g.buf
    set { g with buf := ByteArray.emptyWithCapacity 131072 }

/-- Append a record; its index. -/
def record (kind left right : UInt64) (vec : ByteArray) : GenM UInt64 := do
  let g ← get
  let buf := pushU64 (pushU64 (pushU64 (pushU64 g.buf kind) left) right) vec.size.toUInt64 ++ vec
  set { g with buf, apps := g.apps + 1 }
  flushBuf false
  return g.apps.toUInt64

/-- Write the Step being filled, if any action is in it; the line continues from it. -/
def flushStep : GenM Unit := do
  let g ← get
  if g.cur.last != 0 then
    let i ← record 1 g.input 0 (g.cur.vec g.stepUnread)
    modify fun g => { g with input := i, cur := {}, steps := g.steps + 1 }

/-- Perform an action of part `p`, in this Step if no later part acts in it yet. -/
def act (p : Nat) (f : Step → Step) : GenM Unit := do
  if (← get).cur.last ≥ p then flushStep
  modify fun g => { g with cur := { f g.cur with last := p } }

def trailingZeros (t : Nat) : Nat := Id.run do
  let mut t := t
  let mut z := 0
  while t != 0 && t % 2 == 0 do
    t := t / 2
    z := z + 1
  return z

def popCount (t : Nat) : Nat := Id.run do
  let mut t := t
  let mut c := 0
  while t != 0 do
    c := c + t % 2
    t := t / 2
  return c

/-- Absorb an image chunk by chunk with BLAKE3's merges, then finish it. -/
def absorbImage (img : ByteArray) (old : Bool) : GenM Unit := do
  let count := (img.size + 1023) / 1024
  if count == 1 then
    act pAbsorb fun s => { s with chunk := some (img, 0, img.size, true) }
  else
    for i in [0:count] do
      let off := 1024 * i
      act pAbsorb fun s => { s with chunk := some (img, off, min 1024 (img.size - off), false) }
      if i + 1 < count then
        for _ in [0:trailingZeros (i + 1)] do act pMerge fun s => { s with merge := 1 }
      else
        -- The stack holds `popCount i + 1` subtrees: merge them right to left.
        for _ in [0:popCount i - 1] do act pMerge fun s => { s with merge := 1 }
        act pMerge fun s => { s with merge := 2 }
  act pFinish fun s => { s with finish := if old then 1 else 2 }

/-- The line of one change from the start state; the index of its last Step. -/
def changeLine (c : Change) : GenM UInt64 := do
  modify fun g => { g with input := leaf, cur := {} }
  act pOpen fun s => { s with opens := some (c.key, c.old.isSome, c.new.isSome) }
  if let some x := c.old then absorbImage x true
  if let some x := c.new then absorbImage x false
  act pClose fun s => { s with close := true }
  flushStep
  return (← get).input

/-- Concatenate two runs. -/
def concat (li : UInt64) (l : Run) (ri : UInt64) (r : Run) : GenM (UInt64 × Run) := do
  let acc := addLanes l.acc r.acc
  let out : Run := ⟨l.n + r.n, l.first, r.last, acc⟩
  let g ← get
  let i ← record 2 li ri (joinVec out.words 0 l.n r.n l.acc (zeroBytes 32) (zeroBytes 72) acc g.joinUnread)
  modify fun g => { g with joins := g.joins + 1 }
  return (i, out)

/-- The lines of `changes` (addresses increasing) concatenated left to right. With no change the
run is the start state itself (`leaf`): no change, and every coordinate zero. -/
def runFold (changes : Array Change) : GenM (UInt64 × Run) := do
  let mut acc : Option (UInt64 × Run) := none
  for c in changes do
    if let some (_, r) := acc then
      unless ltBytes r.last c.key do throw (IO.userError "the changes' addresses do not increase")
    let i ← changeLine c
    let r : Run := ⟨1, c.key, c.key, c.delta⟩
    acc ← match acc with
      | none => pure (some (i, r))
      | some (pi, pr) => some <$> concat pi pr i r
  return acc.getD (leaf, ⟨0, ByteArray.empty, ByteArray.empty, zeroBytes 2048⟩)

/-- A bank closed on a chain begun at its parent bank hash: the chain of one bank. -/
def bankFold (b : Bank) : GenM (UInt64 × Chain) := do
  unless b.changes.size ≤ 65536 do throw (IO.userError "a close takes at most 65536 changes")
  let (ri, r) ← runFold b.changes
  unless addLanes b.parent r.acc == b.child do
    throw (IO.userError "the run's lattice contributions do not reach the bank's vector")
  modify fun g => { g with input := leaf, cur := {} }
  act pBegin fun s => { s with begin := some b.parentHash }
  flushStep
  let bi := (← get).input
  let out : Chain := ⟨b.parentHash, b.frozen, 1⟩
  let g ← get
  let i ← record 2 bi ri (joinVec out.words 1 0 1 b.parent b.parentInner b.inner b.child g.joinUnread)
  modify fun g => { g with joins := g.joins + 1 }
  return (i, out)

/-- Chain two chains that meet. -/
def chainJoin (li : UInt64) (l : Chain) (ri : UInt64) (r : Chain) : GenM (UInt64 × Chain) := do
  unless l.h == r.h0 do throw (IO.userError "the banks are not consecutive")
  let out : Chain := ⟨l.h0, r.h, l.k + r.k⟩
  let zero := zeroBytes 2048
  let g ← get
  let i ← record 2 li ri (joinVec out.words 2 l.k r.k zero (zeroBytes 32) (zeroBytes 72) zero g.joinUnread)
  modify fun g => { g with joins := g.joins + 1 }
  return (i, out)

/-- The words of the root's state a test compares: a run's registers or a chain's. -/
def expectRun (r : Run) : ByteArray :=
  let v := (((Vec.empty.put nAt r.n.toUInt64).fill 8 (firstAt + ·) (leWord r.first)).fill 8
    (lastAt + ·) (leWord r.last)).fill 1024 (accAt + ·) (lane r.acc)
  v.finish .empty

def expectChain (c : Chain) : ByteArray :=
  let v := (((Vec.empty.put tagAt 1).fill 8 (h0At + ·) (beWord c.h0)).fill 8 (hAt + ·)
    (beWord c.h)).put kAt c.k.toUInt64
  v.finish .empty

/-- `"SOLFOLD1"` as a little-endian `u64`. -/
def magic : UInt64 := 0x31444C4F464C4F53

/-- Write a script to `path`: `body` writes the records and returns the root's expected words. -/
def writeScript (path : System.FilePath) (body : GenM ByteArray) : IO Unit := do
  let h ← IO.FS.Handle.mk path .write
  let g : Gen :=
    { h, buf := pushU64 (pushU64 (ByteArray.emptyWithCapacity 131072) magic) stateWords.toUInt64,
      apps := 0, stepUnread := unread PanZk.Solana.FoldStep.stepCircuit (2 * stateWords),
      joinUnread := unread PanZk.Solana.FoldJoin.joinCircuit (3 * stateWords),
      input := leaf, cur := {}, steps := 0, joins := 0 }
  let (expect, g) ← (do
      let e ← body
      let g ← get
      set { g with buf := pushU64 (pushU64 (pushU64 (pushU64 g.buf 0) 0) 0) e.size.toUInt64 ++ e }
      flushBuf true
      return e).run g
  IO.println s!"{path.fileName.getD ""}: {g.steps} Step and {g.joins} Join applications, \
    {expect.size} bytes of expected state"

/-! ## What is written -/

/-- The largest image of a change. -/
def Change.largest (c : Change) : Nat :=
  max (match c.old with | some x => x.size | none => 0) (match c.new with | some x => x.size | none => 0)

/-- The light script: the bank's smallest change and its smallest change with an image of more
than two chunks (so the Steps push chunks, merge equal subtrees and keep a root), each a line,
joined by one `concat`. -/
def emitFoldLight (dir : System.FilePath) (b : Bank) : IO Unit := do
  let mut small : Option Nat := none
  let mut multi : Option Nat := none
  for i in [0:b.changes.size] do
    let s := b.changes[i]!.largest
    if small.all (fun j => s < b.changes[j]!.largest) then small := some i
    if s > 2048 && multi.all (fun j => s < b.changes[j]!.largest) then multi := some i
  let (some a, some m) := (small, multi)
    | throw (IO.userError "the bank has no change with an image of more than two chunks")
  let picked := if a < m then #[b.changes[a]!, b.changes[m]!] else #[b.changes[m]!, b.changes[a]!]
  writeScript (dir / "solana_fold_light.script") do
    let (_, r) ← runFold picked
    return expectRun r

/-- The idle Step's vector: no part acts. It places the words every Step vector places. -/
def emitFoldIdle (dir : System.FilePath) : IO Unit := do
  let v := ({} : Step).vec (unread PanZk.Solana.FoldStep.stepCircuit (2 * stateWords))
  IO.FS.writeBinFile (dir / "solana_fold_step_idle.vec") v
  IO.println s!"solana_fold_step_idle.vec: {v.size} bytes"

/-- The fold of consecutive banks into one chain, written to `solana_fold_<k>.script` for `k`
banks. -/
def emitFold (dir : System.FilePath) (banks : Array Bank) : IO Unit := do
  writeScript (dir / s!"solana_fold_{banks.size}.script") do
    let mut acc : Option (UInt64 × Chain) := none
    for b in banks do
      let (i, c) ← bankFold b
      acc ← match acc with
        | none => pure (some (i, c))
        | some (li, l) => some <$> chainJoin li l i c
    let some (_, c) := acc | throw (IO.userError "no bank to fold")
    return expectChain c

end SolanaLift.Consensus
