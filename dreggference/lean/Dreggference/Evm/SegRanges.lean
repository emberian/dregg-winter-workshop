-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Census

/-!
# Range operations of recorded frames (`evm-seg-cost --ranges`)

Over every frame of the recorded blocks, each instruction that moves a byte range: the copies
into memory (`CALLDATACOPY`, `CODECOPY`, `RETURNDATACOPY`, `EXTCODECOPY`, `MCOPY`, a call's output
written back) and the reads of a memory range (`KECCAK256`, `LOG`, `RETURN`, `REVERT`, a call's
arguments, a creation's init code). Per kind:

* (a) the length histogram, in bytes and in 32-byte words, and how many lengths are not a literal
  of the basic block (the range nodes of the lifter);
* (b) whether the source is read-only for the frame (call data, code, return data, another
  account's code) or the frame's own memory, and for a memory source what wrote its words: nothing
  in the frame, scalar stores (`MSTORE`, `MSTORE8`), one earlier range write, or a mix;
* (c) per range write, its destination against the frame's earlier writes: fresh, exactly one
  earlier range write's range, partial overlap with earlier range writes, or over scalar stores;
  whether it is aligned (offset and length multiples of 32); the range writes per frame;
* (d) per range write, how its words are read afterwards in the frame: by `MLOAD` only, as runs
  only (hashed, logged, returned or reverted, passed as call arguments or init code, copied
  again by `MCOPY`), both, or never.

Memory is tracked at 32-byte word granularity: a word belongs to its last writer. The module
also holds the stack arity table and the number formatting that `SegCost` uses.
-/

namespace Dreggference.Evm.SegRanges
open Jaune Recording Census

/-! ## Stack arity and number formatting (shared with `SegCost`) -/

/-- Words an instruction byte takes from the stack and leaves on it (`DUP`, `SWAP`, `POP` and
`JUMPDEST` are handled as moves). `none` for a byte the walk does not know. -/
def arity (b : Nat) : Option (Nat × Nat) :=
  if b == 0x00 then some (0, 0)
  else if b ≥ 0x01 && b ≤ 0x07 then some (2, 1)
  else if b == 0x08 || b == 0x09 then some (3, 1)
  else if b == 0x0a || b == 0x0b then some (2, 1)
  else if b ≥ 0x10 && b ≤ 0x14 then some (2, 1)
  else if b == 0x15 || b == 0x19 || b == 0x1e then some (1, 1)
  else if (b ≥ 0x16 && b ≤ 0x18) || (b ≥ 0x1a && b ≤ 0x1d) then some (2, 1)
  else if b == 0x20 then some (2, 1)
  else if b == 0x31 || b == 0x35 || b == 0x3b || b == 0x3f || b == 0x40 || b == 0x49 then some (1, 1)
  else if b == 0x37 || b == 0x39 || b == 0x3e then some (3, 0)
  else if b == 0x3c then some (4, 0)
  else if b ≥ 0x30 && b ≤ 0x4b then some (0, 1)
  else if b == 0x51 || b == 0x54 || b == 0x5c then some (1, 1)
  else if b == 0x52 || b == 0x53 || b == 0x55 || b == 0x5d || b == 0x57 then some (2, 0)
  else if b == 0x56 then some (1, 0)
  else if b == 0x5e then some (3, 0)
  else if b ≥ 0x58 && b ≤ 0x5a then some (0, 1)
  else if b ≥ 0x5f && b ≤ 0x7f then some (0, 1)
  else if b ≥ 0xa0 && b ≤ 0xa4 then some (b - 0xa0 + 2, 0)
  else if b == 0xf0 then some (3, 1)
  else if b == 0xf1 || b == 0xf2 then some (7, 1)
  else if b == 0xf4 || b == 0xfa then some (6, 1)
  else if b == 0xf5 then some (4, 1)
  else if b == 0xf3 || b == 0xfd then some (2, 0)
  else if b == 0xfe then some (0, 0)
  else if b == 0xff then some (1, 0)
  else none

def fmt (n : Nat) : String :=
  if n < 1000 then toString n
  else
    let r := toString (n % 1000)
    fmt (n / 1000) ++ "," ++ String.ofList (List.replicate (3 - r.length) '0') ++ r
decreasing_by omega

def quant (xs : Array Nat) : String :=
  if xs.isEmpty then "-" else
    let s := xs.qsort (· < ·)
    let at_ (q : Nat) := s[min (s.size - 1) (s.size * q / 100)]!
    s!"{at_ 50}/{at_ 90}/{s[s.size - 1]!}/{fmt (xs.foldl (· + ·) 0)}"

/-! ## The census -/


/-- Bytes histogram buckets (upper bounds; the last is open). -/
def byteBuckets : List (String × Nat) :=
  [("0", 0), ("1-31", 31), ("32", 32), ("33-64", 64), ("65-128", 128), ("129-256", 256),
   ("257-1024", 1024), ("1025-4096", 4096), (">4096", 0)]

def wordBuckets : List (String × Nat) :=
  [("0", 0), ("1", 1), ("2", 2), ("3-4", 4), ("5-8", 8), ("9-32", 32), ("33-128", 128), (">128", 0)]

def bucketOf (bs : List (String × Nat)) (n : Nat) : Nat := Id.run do
  let mut i := 0
  for (_, hi) in bs do
    if i + 1 == bs.length then return i
    if n ≤ hi then return i
    i := i + 1
  return i

/-- Per kind of range operation. -/
structure RStat where
  n : Nat := 0
  bytes : Nat := 0
  words : Nat := 0
  maxLen : Nat := 0
  byteH : Array Nat := Array.replicate byteBuckets.length 0
  wordH : Array Nat := Array.replicate wordBuckets.length 0
  /-- Lengths that are not a literal of the basic block. -/
  symLen : Nat := 0
  /-- Read-only source (call data, code, return data, other code). -/
  srcRO : Nat := 0
  /-- Frame memory source, by what wrote its words: none, scalar stores, one range write, mixed. -/
  srcNone : Nat := 0
  srcScalar : Nat := 0
  srcOneRange : Nat := 0
  srcMixed : Nat := 0
  /-- Range writes: destination fresh / one earlier range exactly / partial over ranges / over
  scalar stores; aligned. -/
  dstFresh : Nat := 0
  dstSame : Nat := 0
  dstPartial : Nat := 0
  dstScalar : Nat := 0
  dstAligned : Nat := 0
  /-- Range writes by how they are read afterwards: never, MLOAD only, runs only, both. -/
  rdNever : Nat := 0
  rdWord : Nat := 0
  rdRun : Nat := 0
  rdBoth : Nat := 0
  /-- Range writes read as runs, by reader kind: KECCAK256, LOG, RETURN/REVERT, call arguments or
  init code, MCOPY source. -/
  byReader : Array Nat := Array.replicate 5 0
deriving Inhabited

def RStat.len (s : RStat) (n : Nat) (lit : Bool) : RStat :=
  { s with n := s.n + 1, bytes := s.bytes + n, words := s.words + (n + 31) / 32, maxLen := max s.maxLen n,
           byteH := s.byteH.modify (bucketOf byteBuckets n) (· + 1),
           wordH := s.wordH.modify (bucketOf wordBuckets ((n + 31) / 32)) (· + 1),
           symLen := s.symLen + (if lit then 0 else 1) }

/-- A range write of the frame: its kind, destination, length, and the readers seen
(bit 0 KECCAK256, 1 LOG, 2 RETURN/REVERT, 3 call arguments or init code, 4 MCOPY source, 5 MLOAD). -/
structure RWrite where
  kind : String
  off : Nat
  len : Nat
  readers : Nat := 0

/-- The frame's memory at word granularity: word index to owner (0 scalar store, `i + 1` range
write `i`). -/
structure RFrame where
  owner : Std.HashMap Nat Nat := {}
  writes : Array RWrite := #[]

/-- At most this many words of one range are walked (a census bound; lengths past it are rare). -/
def wordCap : Nat := 1 <<< 16

def wordsOf (off len : Nat) : List Nat :=
  if len == 0 then [] else List.range' (off / 32) (min wordCap ((off + len - 1) / 32 - off / 32 + 1))

/-- The owners of a range's words: `none` for words never written. -/
def RFrame.owners (f : RFrame) (off len : Nat) : List (Option Nat) := (wordsOf off len).map (f.owner[·]?)

def RFrame.scalar (f : RFrame) (off len : Nat) : RFrame :=
  { f with owner := (wordsOf off len).foldl (fun m w => m.insert w 0) f.owner }

/-- A run read of `[off, off + len)` by the reader bit `bit`: marks the range writes it reads, and
classifies the source words. -/
def RFrame.runRead (f : RFrame) (off len bit : Nat) : RFrame × String :=
  let os := f.owners off len
  let rs := (os.filterMap id).filter (· != 0) |>.eraseDups
  let anyScalar := os.any (· == some 0)
  let anyNone := os.any (·.isNone)
  let cls := if os.all (·.isNone) then "none"
    else if rs.isEmpty && !anyNone then "scalar"
    else if rs.length == 1 && !anyScalar && !anyNone then "one"
    else if rs.isEmpty then "scalar"
    else "mixed"
  let ws := rs.foldl (fun ws r => ws.modify (r - 1) fun w => { w with readers := w.readers ||| (1 <<< bit) }) f.writes
  ({ f with writes := ws }, cls)

/-- A range write: classify its destination, then own its words. -/
def RFrame.rangeWrite (f : RFrame) (kind : String) (off len : Nat) : RFrame × String :=
  let os := f.owners off len
  let rs := (os.filterMap id).filter (· != 0) |>.eraseDups
  let cls := if os.all (·.isNone) then "fresh"
    else if os.any (· == some 0) then "scalar"
    else if rs.length == 1 && os.all (·.isSome) &&
        (f.writes[rs.head! - 1]?.map (fun w => w.off == off && w.len == len)).getD false then "same"
    else "partial"
  let id := f.writes.size + 1
  ({ owner := (wordsOf off len).foldl (fun m w => m.insert w id) f.owner,
     writes := f.writes.push { kind, off, len } }, cls)

def RStat.src (s : RStat) (cls : String) : RStat :=
  match cls with
  | "none" => { s with srcNone := s.srcNone + 1 }
  | "scalar" => { s with srcScalar := s.srcScalar + 1 }
  | "one" => { s with srcOneRange := s.srcOneRange + 1 }
  | _ => { s with srcMixed := s.srcMixed + 1 }

def RStat.dst (s : RStat) (cls : String) (aligned : Bool) : RStat :=
  let s := { s with dstAligned := s.dstAligned + (if aligned then 1 else 0) }
  match cls with
  | "fresh" => { s with dstFresh := s.dstFresh + 1 }
  | "same" => { s with dstSame := s.dstSame + 1 }
  | "partial" => { s with dstPartial := s.dstPartial + 1 }
  | _ => { s with dstScalar := s.dstScalar + 1 }

abbrev RStats := Std.HashMap String RStat

def RStats.bump (m : RStats) (k : String) (f : RStat → RStat) : RStats := m.insert k (f (m.getD k {}))

/-- The census of one frame: per kind statistics, and the number of range writes. -/
def rangeFrame (fr : FrameRec) (m : RStats) : RStats × Nat := Id.run do
  let code := fr.ctx.code
  let mut m := m
  let mut f : RFrame := {}
  let mut lits : List (Option Nat) := []
  let mut prevJump := true
  for i in [0:fr.runs.size] do
    let some r := fr.runs[i]? | continue
    let b := if r.pc < code.size then (code.get! r.pc).toNat else 0
    if prevJump || b == 0x5b then lits := []
    prevJump := b == 0x56 || b == 0x57
    let s := (r.state.machine.stack.take 8).toArray.map (·.toNat)
    let g (j : Nat) := s.getD j 0
    let litAt (j : Nat) : Bool := (lits.getD j none).isSome
    let rd := (fr.runs[i + 1]?.map (·.state.machine.returnData.length)).getD 0
    -- Literal tracking within the basic block, as `formCRange` does.
    let lits' : List (Option Nat) :=
      if b ≥ 0x5f && b ≤ 0x7f then
        (match r.getOp with | some (.next (.push bs _)) => some (Jaune.Bytes.toNat bs) | _ => none) :: lits
      else if b ≥ 0x80 && b ≤ 0x8f then lits.getD (b - 0x80) none :: lits
      else if b ≥ 0x90 && b ≤ 0x9f then
        let n := b - 0x8f
        let a := (lits ++ List.replicate (n + 1 - min (n + 1) lits.length) none).toArray
        ((a.set! 0 a[n]!).set! n a[0]!).toList
      else
        let (a, p) := (arity b).getD (0, 0)
        let a := if b == 0x50 then 1 else a
        List.replicate p none ++ lits.drop a
    -- Reads of memory ranges.
    let runRead (kind : String) (off len bit : Nat) (lit : Bool) (m : RStats) (f : RFrame) : RStats × RFrame :=
      let (f, cls) := f.runRead off len bit
      (m.bump kind fun st => (st.len len lit).src cls, f)
    let rangeWr (kind : String) (off len : Nat) (lit ro : Bool) (m : RStats) (f : RFrame) : RStats × RFrame :=
      let (f, cls) := f.rangeWrite kind off len
      (m.bump kind fun st =>
        let st := (st.len len lit).dst cls (off % 32 == 0 && len % 32 == 0)
        if ro then { st with srcRO := st.srcRO + 1 } else st, f)
    if b == 0x51 then
      -- MLOAD: mark the range writes it reads.
      let os := f.owners (g 0) 32
      let rs := (os.filterMap id).filter (· != 0) |>.eraseDups
      f := { f with writes := rs.foldl (fun ws r => ws.modify (r - 1) fun w => { w with readers := w.readers ||| 32 }) f.writes }
    else if b == 0x52 then f := f.scalar (g 0) 32
    else if b == 0x53 then f := f.scalar (g 0) 1
    else if b == 0x20 then (m, f) := runRead "KECCAK256" (g 0) (g 1) 0 (litAt 1) m f
    else if b ≥ 0xa0 && b ≤ 0xa4 then (m, f) := runRead "LOG" (g 0) (g 1) 1 (litAt 1) m f
    else if b == 0xf3 then (m, f) := runRead "RETURN" (g 0) (g 1) 2 (litAt 1) m f
    else if b == 0xfd then (m, f) := runRead "REVERT" (g 0) (g 1) 2 (litAt 1) m f
    else if b == 0x37 then (m, f) := rangeWr "CALLDATACOPY" (g 0) (g 2) (litAt 2) true m f
    else if b == 0x39 then (m, f) := rangeWr "CODECOPY" (g 0) (g 2) (litAt 2 && litAt 1) true m f
    else if b == 0x3e then (m, f) := rangeWr "RETURNDATACOPY" (g 0) (g 2) (litAt 2 && litAt 1) true m f
    else if b == 0x3c then (m, f) := rangeWr "EXTCODECOPY" (g 1) (g 3) (litAt 3 && litAt 2) true m f
    else if b == 0x5e then
      (m, f) := runRead "MCOPY source" (g 1) (g 2) 4 (litAt 2) m f
      (m, f) := rangeWr "MCOPY" (g 0) (g 2) (litAt 2) false m f
    else if b == 0xf1 || b == 0xf2 || b == 0xf4 || b == 0xfa then
      let k := if b == 0xf1 || b == 0xf2 then 3 else 2
      (m, f) := runRead "call arguments" (g k) (g (k + 1)) 3 (litAt (k + 1)) m f
      (m, f) := rangeWr "call output" (g (k + 2)) (min (g (k + 3)) rd) (litAt (k + 3)) true m f
    else if b == 0xf0 || b == 0xf5 then (m, f) := runRead "CREATE init code" (g 1) (g 2) 3 (litAt 2) m f
    lits := lits'
  -- How each range write was read.
  for w in f.writes do
    let word := w.readers &&& 32 != 0
    let run := w.readers &&& 31 != 0
    m := m.bump w.kind fun st =>
      let st := if !word && !run then { st with rdNever := st.rdNever + 1 }
        else if word && !run then { st with rdWord := st.rdWord + 1 }
        else if run && !word then { st with rdRun := st.rdRun + 1 }
        else { st with rdBoth := st.rdBoth + 1 }
      { st with byReader := (List.range 5).foldl (fun a j =>
          if w.readers &&& (1 <<< j) != 0 then a.modify j (· + 1) else a) st.byReader }
  return (m, f.writes.size)

def kinds : List String :=
  ["CALLDATACOPY", "CODECOPY", "RETURNDATACOPY", "EXTCODECOPY", "MCOPY", "call output",
   "KECCAK256", "LOG", "RETURN", "REVERT", "call arguments", "CREATE init code", "MCOPY source"]

def isWriteKind (k : String) : Bool := k ∈ ["CALLDATACOPY", "CODECOPY", "RETURNDATACOPY", "EXTCODECOPY", "MCOPY", "call output"]

def printRanges (m : RStats) (perFrame : Array Nat) : IO Unit := do
  IO.println s!"(a) LENGTHS: kind | executions | bytes | words | largest | lengths not a block literal | bytes histogram [{", ".intercalate (byteBuckets.map (·.1))}] | words histogram [{", ".intercalate (wordBuckets.map (·.1))}]"
  for k in kinds do
    let some s := m[k]? | continue
    IO.println s!"   {k} | {fmt s.n} | {fmt s.bytes} | {fmt s.words} | {fmt s.maxLen} | {fmt s.symLen} | {s.byteH.toList} | {s.wordH.toList}"
  IO.println "(b) SOURCES: kind | read-only (call data, code, return data, other code) | frame memory whose words were: never written in the frame, scalar stores only, one earlier range write, mixed"
  for k in kinds do
    let some s := m[k]? | continue
    if isWriteKind k && k != "MCOPY" then
      IO.println s!"   {k} | {fmt s.srcRO} | -"
    else
      IO.println s!"   {k} | 0 | {fmt s.srcNone}, {fmt s.srcScalar}, {fmt s.srcOneRange}, {fmt s.srcMixed}"
  IO.println "(c) DESTINATIONS of range writes (word granularity): kind | fresh | exactly one earlier range write's range | partial overlap with earlier range writes | over scalar stores | aligned (offset and length multiples of 32)"
  for k in kinds do
    if !isWriteKind k then continue
    let some s := m[k]? | continue
    IO.println s!"   {k} | {fmt s.dstFresh} | {fmt s.dstSame} | {fmt s.dstPartial} | {fmt s.dstScalar} | {fmt s.dstAligned}"
  IO.println s!"   range writes per frame (frames that ran code: {fmt perFrame.size}; p50/p90/max/sum): {quant perFrame}; frames with none: {fmt (perFrame.filter (· == 0)).size}"
  IO.println "(d) READS of each range write's words afterwards in the frame: kind | never | MLOAD only | as runs only | both | read as a run by KECCAK256, LOG, RETURN/REVERT, call args/init code, MCOPY"
  for k in kinds do
    if !isWriteKind k then continue
    let some s := m[k]? | continue
    IO.println s!"   {k} | {fmt s.rdNever} | {fmt s.rdWord} | {fmt s.rdRun} | {fmt s.rdBoth} | {s.byReader.toList}"

/-- `evm-seg-cost --ranges <recording dir>...`. -/
def runRanges (dirs : List String) : IO UInt32 := do
  let mut all : RStats := {}
  let mut allPer : Array Nat := #[]
  for d in dirs do
    let r ← load d
    let state ← liftE "pre-state" (preState r)
    let ref ← IO.mkRef (({} : RStats), (#[] : Array Nat))
    let _ ← replay r state (fun _ ev => modify (·.note ev)) (fun _ => ({} : Acc))
      fun (_ : TxRun) (acc : Acc) => do
        for fr in acc.frames do
          if !fr.ranCode || fr.ctx.code.size == 0 then continue
          let (m, per) ← ref.get
          let (m, n) := rangeFrame fr m
          ref.set (m, per.push n)
    let (m, per) ← ref.get
    IO.println s!"\n=== block {r.number}: range operations of the recorded frames ==="
    printRanges m per
    all := m.fold (fun a k v => a.bump k fun s =>
      { s with n := s.n + v.n, bytes := s.bytes + v.bytes, words := s.words + v.words, maxLen := max s.maxLen v.maxLen,
               byteH := (s.byteH.zip v.byteH).map (fun (x, y) => x + y), wordH := (s.wordH.zip v.wordH).map (fun (x, y) => x + y),
               symLen := s.symLen + v.symLen, srcRO := s.srcRO + v.srcRO, srcNone := s.srcNone + v.srcNone,
               srcScalar := s.srcScalar + v.srcScalar, srcOneRange := s.srcOneRange + v.srcOneRange,
               srcMixed := s.srcMixed + v.srcMixed, dstFresh := s.dstFresh + v.dstFresh, dstSame := s.dstSame + v.dstSame,
               dstPartial := s.dstPartial + v.dstPartial, dstScalar := s.dstScalar + v.dstScalar,
               dstAligned := s.dstAligned + v.dstAligned, rdNever := s.rdNever + v.rdNever, rdWord := s.rdWord + v.rdWord,
               rdRun := s.rdRun + v.rdRun, rdBoth := s.rdBoth + v.rdBoth,
               byReader := (s.byReader.zip v.byReader).map (fun (x, y) => x + y) }) all
    allPer := allPer ++ per
  if dirs.length > 1 then
    IO.println s!"\n=== all {dirs.length} blocks ==="
    printRanges all allPer
  return 0

end Dreggference.Evm.SegRanges
