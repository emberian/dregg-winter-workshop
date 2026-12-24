-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Cost.GasRun
import Dreggference.Evm.P3NativeFold
import Dreggference.Evm.P3Merkle
import Dreggference.Evm.P3ExitRing
import Dreggference.Evm.P3ExitTranscript
import Dreggference.Evm.P3ExitConstraints
import Dreggference.Evm.P3ExitPCS
import Dreggference.Evm.P3NativeRing
import Dreggference.Evm.P3NativeTranscript
import Dreggference.Evm.P3NativeConstraints
import Dreggference.Evm.P3NativePCS

/-!
# The opening verifiers' gas under Jaune

The S03 and ExitP openings are each verified by one PCS module that calls five others: the
transcript (which calls the ring's short entry), the ring switch, the Merkle kernel, the fold and
the terminal constraints. `measure` deploys the six compiled `EvmProg`s in one world, calls the
PCS with synthetic calldata of the deployed shape, and reports each module's gas inclusive of its
children, summed over its calls, as `p3-exit-private-fund.mjs` sums `callTracer` frames by
address (so the ring's two calls are one row, and the transcript's row includes the ring's short
entry).

The calldata is random bytes in the PCS's layout, the public request last. The transcript
derives the query indices from it, so the Merkle kernel sees indices with the stratification
and repetitions of a real proof; `measure` runs twice, the second time with exactly as many
sibling digests as the Merkle kernel consumed on those indices. Every value check (transcript
grinding, Merkle roots and repeated leaves, ring and constraint equalities) is taken on its
passing side by `GasRun` (`flips` reports how many per module); `foldGenuine` and
`merkleGenuine` run the fold and the Merkle kernel with no check forced, on inputs that pass
(Merkle roots computed by the kernel itself), and `independence` compares two fills.
-/

namespace Dreggference.Evm.Cost.OpeningGas
open Jaune Dreggference.Evm EvmDsl GasRun

/-! ## Deterministic bytes -/

def splitmix (x : UInt64) : UInt64 × UInt64 :=
  let x := x + 0x9e3779b97f4a7c15
  let z := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (x, z ^^^ (z >>> 31))

/-- `n` pseudorandom bytes from `seed`. -/
def randomBytes (seed : UInt64) (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  let mut st := seed
  while out.size < n do
    let (s, z) := splitmix st
    st := s
    for i in [0:8] do
      if out.size < n then out := out.push (z >>> (8 * i).toUInt64).toUInt8
  return out

def be32 (x : Nat) : ByteArray := ⟨#[(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]⟩

def setWord (b : ByteArray) (offset value : Nat) : ByteArray := Id.run do
  let mut b := b
  for i in [0:32] do
    b := b.set! (offset + i) (value >>> (8 * (31 - i))).toUInt8
  return b

/-! ## Calldata gas -/

def zeros (b : ByteArray) : Nat := b.foldl (fun n x => if x == 0 then n + 1 else n) 0

/-- EIP-2028 calldata gas of `b`: 16 per nonzero byte, 4 per zero byte. -/
def calldataGas (b : ByteArray) : Nat := 16 * (b.size - zeros b) + 4 * zeros b

/-- EIP-7623 floor tokens' gas of `b`: 40 per nonzero byte, 10 per zero byte. -/
def floorGas (b : ByteArray) : Nat := 40 * (b.size - zeros b) + 10 * zeros b

/-! ## Query indices as the transcripts draw them -/

/-- The strata of `positions` in `P3ExitTranscript`/`P3NativeTranscript`: for each set bit `d`
of `count`, from the highest, `2^d` positions, the `j`-th in the `j`-th of `2^d` equal slices of
a domain of `2^height`. -/
def strata (count height : Nat) : List (Nat × Nat) :=
  (List.range 6).reverse.flatMap fun d =>
    if count.testBit d then (List.range (2^d)).map fun j => (height - d, j) else []

/-- Stratified indices from `seed`, in transcript order. -/
def stratified (seed : UInt64) (count height : Nat) : List Nat :=
  let r := randomBytes seed (8 * count)
  (strata count height).zipIdx.map fun ((width, j), k) =>
    let v := (List.range 8).foldl (fun a i => a + (r.get! (8 * k + i)).toNat * 256^i) 0
    j * 2^width + v % 2^width

/-- Sibling digests a pruned path over the distinct `indices` consumes in a tree of `height`:
at each level, one per node whose pair is absent. -/
def siblingCount (height : Nat) (indices : List Nat) : Nat := Id.run do
  let mut level := indices.eraseDups
  let mut n := 0
  for _ in [0:height] do
    n := n + (level.filter fun x => !level.contains (x ^^^ 1)).length
    level := (level.map (· / 2)).eraseDups
  return n

/-! ## The fold and the Merkle kernel on their own -/

def compiled (p : EvmProg) : ByteArray :=
  match p.compile with
  | .ok code => code
  | .error _ => ByteArray.empty

def addr (i : Nat) : Address := Nat.toAddress (0x5000 + i)

/-- A fold layout: `P3NativeFold.framed big drawBytes trees`. -/
structure Fold where
  big : Bool
  drawBytes : Nat
  trees : List (Nat × Nat × Nat × Nat × Nat)

def Fold.prog (f : Fold) : EvmProg := P3NativeFold.framed f.big f.drawBytes f.trees

/-- Fold calldata: random draws, stratified indices below each tree's `2^bits`, random rows. -/
def Fold.calldata (f : Fold) (seed : UInt64) : ByteArray := Id.run do
  let mut b := randomBytes seed f.drawBytes
  for (t, i) in f.trees.zipIdx do
    for x in stratified (seed + 1 + i.toUInt64) t.1 t.2.2.2.1 do b := b ++ be32 x
  let base := (f.trees.head?.map fun t => t.2.2.1).getD 16
  for (t, i) in f.trees.zipIdx do
    let width := if i == 0 then 8 * base else 24 * t.2.2.1
    b := b ++ randomBytes (seed + 100 + i.toUInt64) (t.1 * width)
  return b

/-- Gas of the fold, no check forced: whether it finished, its gas and its flips (0). -/
def Fold.gas (f : Fold) (seed : UInt64 := 1) : Bool × Nat :=
  let o := run (deploy [(addr 0, compiled f.prog)]) (addr 0) (f.calldata seed) false
  (o.finished, gasAt o (addr 0))

/-- A Merkle layout: `P3Merkle.framed salted frontier trees`, trees (height, queries, row bytes). -/
structure Merkle where
  salted : Bool
  frontier : Nat
  trees : List (Nat × Nat × Nat)

def Merkle.prog (m : Merkle) : EvmProg := P3Merkle.framed m.salted m.frontier m.trees

def Merkle.siblingOffset (m : Merkle) : Nat :=
  let counts := (m.trees.map fun t => t.2.1).sum
  (if m.salted then 64 * counts else 0) + m.trees.length * 32 + (m.trees.map fun t => t.2.1 * (t.2.2 + 4)).sum

/-- Merkle calldata on stratified indices, with each tree's root and exactly the siblings the
pruned paths consume; a repeated index repeats its row and salt. -/
def Merkle.calldata (m : Merkle) (seed : UInt64) (roots : List Nat) : ByteArray × Nat := Id.run do
  let mut b := ByteArray.empty
  let mut siblings := 0
  for (t, i) in m.trees.zipIdx do
    let (height, count, width) := t
    let idx := stratified (seed + 1 + i.toUInt64) count height
    b := b ++ setWord (ByteArray.mk (Array.replicate 32 0)) 0 (roots.getD i 0)
    for x in idx do b := b ++ randomBytes (x.toUInt64 * 7919 + i.toUInt64) width
    if m.salted then
      for x in idx do b := b ++ randomBytes (x.toUInt64 * 104729 + i.toUInt64 + 17) 64
    for x in idx do b := b ++ be32 x
    siblings := siblings + siblingCount height idx
  return (b ++ randomBytes (seed + 1000) (32 * siblings), siblings)

/-- The Merkle kernel on inputs that pass: each run that stops at a root check gives that tree's
root (the kernel's own frontier top), which the next run supplies. Finished, gas, siblings. -/
def Merkle.gas (m : Merkle) (seed : UInt64 := 1) : Bool × Nat × Nat := Id.run do
  let world := deploy [(addr 0, compiled m.prog)]
  let mut roots : List Nat := []
  for _ in [0:m.trees.length + 1] do
    let (cd, k) := m.calldata seed roots
    let o := run world (addr 0) cd false
    if o.finished then return (true, gasAt o (addr 0), k)
    match o.final with
    | some s => roots := roots ++ [bytesToNatBE (s.machine.memory.read (m.frontier + 32) 32).1]
    | none => return (false, gasAt o (addr 0), k)
  return (false, 0, 0)

/-- What `P3Merkle`'s loops do on one tree's indices in transcript order: repeated leaves,
scan steps of the sorted insertion (each also moves one 64-byte frontier entry), parent hashes,
parents that read a sibling digest, and the largest frontier. -/
structure TreeCounts where
  repeats : Nat
  steps : Nat
  parents : Nat
  siblings : Nat
  frontier : Nat
  deriving Repr

/-- One level of the pruned path over a sorted frontier: parents, parents that read a sibling
digest, and the parent level. -/
def pairUp : List Nat → Nat × Nat × List Nat
  | a :: b :: rest =>
    if b == (a ^^^ 1) then let (p, s, up) := pairUp rest; (p + 1, s, a / 2 :: up)
    else let (p, s, up) := pairUp (b :: rest); (p + 1, s + 1, a / 2 :: up)
  | [a] => (1, 1, [a / 2])
  | [] => (0, 0, [])

def treeCounts (height : Nat) (indices : List Nat) : TreeCounts := Id.run do
  let mut front : Array Nat := #[]
  let mut repeats := 0
  let mut steps := 0
  for x in indices do
    let larger := (front.filter (· > x)).size
    if front.contains x then
      repeats := repeats + 1
      steps := steps + larger
    else
      steps := steps + larger
      front := (front.push x).qsort (· < ·)
  let size := front.size
  let mut parents := 0
  let mut siblings := 0
  let mut level := front.toList
  for _ in [0:height] do
    let (p, s, up) := pairUp level
    parents := parents + p
    siblings := siblings + s
    level := up
  return ⟨repeats, steps, parents, siblings, size⟩

/-- The counts of every tree of `m` on the indices `Merkle.calldata m seed` draws. -/
def Merkle.counts (m : Merkle) (seed : UInt64) : List TreeCounts :=
  m.trees.zipIdx.map fun ((height, count, _), i) =>
    treeCounts height (stratified (seed + 1 + i.toUInt64) count height)

/-! ## The whole opening: PCS and its five modules -/

/-- One opening verifier: six programs, the PCS's calldata before the siblings, its trailing
public request, the Merkle layout it passes on, and the module labels of `osaka.json`. -/
structure Opening where
  labels : List String
  progs : List EvmProg
  head : Nat
  request : Nat
  merkle : Merkle

/-- Programs in the order ring, transcript, Merkle, fold, constraints, PCS. -/
def Opening.world (o : Opening) : State :=
  deploy (o.progs.zipIdx.map fun (p, i) => (addr i, compiled p))

def Opening.calldata (o : Opening) (seed : UInt64) (siblings : Nat) : ByteArray :=
  randomBytes seed o.head ++ randomBytes (seed + 7) (32 * siblings) ++ randomBytes (seed + 9) o.request

structure Result where
  finished : Bool
  siblings : Nat
  calldata : ByteArray
  outcome : Outcome

/-- Run the PCS twice: once to learn how many siblings the Merkle kernel consumes on the
transcript's indices, then with exactly that many. -/
def Opening.measure (o : Opening) (seed : UInt64 := 1) : Result :=
  let world := o.world
  let first := run world (addr 5) (o.calldata seed 0)
  let k := match wordAt first (addr 2) 0x320 with
    | some p => (p - o.merkle.siblingOffset) / 32
    | none => 0
  let cd := o.calldata seed k
  let out := run world (addr 5) cd
  ⟨out.finished, k, cd, out⟩

/-- Each frame's address index (0..5 in `Opening.world` order), depth, inclusive gas and gas less
its children's, in exit order. -/
def Result.frames (r : Result) : List (Nat × Nat × Nat × Nat) :=
  let fs := r.outcome.frames.toList
  fs.zipIdx.map fun (f, i) =>
    let inner := ((fs.take i).reverse.takeWhile (·.depth > f.depth)).filter (·.depth == f.depth + 1)
    let k := (List.range 6).find? (fun a => addr a == f.address) |>.getD 99
    (k, f.depth, f.gas, f.gas - (inner.map (·.gas)).sum)

/-- Inclusive gas, calls and forced checks per label, in ring, transcript, Merkle, fold,
constraints, PCS order. -/
def Result.rows (r : Result) : List (Nat × Nat × Nat) :=
  (List.range 6).map fun i => (gasAt r.outcome (addr i), callsAt r.outcome (addr i), flippedAt r.outcome (addr i))

/-! ### ExitP at the (5, 4) opening over 2^14-word shares -/

def exitMerkleAt (n0 n1 : Nat) : Merkle := ⟨true, 0x800, [(18, n0, 256), (17, n1, 384)]⟩

def exitMerkle : Merkle := exitMerkleAt 23 17

/-- ExitP's opening verifier for `n0` first-tree and `n1` final-tree queries after `bits0` and
`bits1` bits of grinding (`P3ExitPCS.profileAt` and the modules it calls). -/
def exitAt (n0 n1 bits0 bits1 : Nat) : Opening :=
  { labels := ["exit_ring", "exit_transcript", "exit_merkle", "exit_fold", "exit_constraints", "exit_pcs"]
    progs := [P3ExitRing.prog, P3ExitTranscript.profileAt n0 n1 bits0 bits1 (0x5000 + 0) true,
      P3Merkle.exitAt n0 n1, P3NativeFold.exitAt n0 n1, P3ExitConstraints.progAt n0 n1,
      P3ExitPCS.profileAt n0 n1 (0x5000 + 0) (0x5000 + 1) (0x5000 + 2) (0x5000 + 3) (0x5000 + 4) false true]
    head := 8072 + n0 * 256 + n1 * 384 + 64 * (n0 + n1)
    request := 352
    merkle := exitMerkleAt n0 n1 }

/-- The ExitP opening that the gas figures are of: 23 and 17 queries after 15 and 13 bits. It meets Plonky3's own
estimate of 104 bits and no tier of ours; over a field of 192 bits no query count does (`OpeningFormula`). -/
def exitP : Opening := exitAt 23 17 15 13

/-! ### S03 (rate 8, three trees) -/

def s03Merkle : Merkle := ⟨true, 0x600, [(21, 27, 128), (19, 22, 384), (18, 17, 384)]⟩

/-- The S03 transcript binds the spend key; any 32-byte constant compiles to code of the same gas. -/
def s03Key : Nat := 2^255 + 0x5303

def s03 : Opening :=
  let m : P3NativePCS.Modules := ⟨true, 21, 27, 22, 17, 0x5000, 0x5001, 0x5002, 0x5003, 0x5004⟩
  { labels := ["ring", "transcript", "merkle", "fold", "constraints", "pcs"]
    progs := [P3NativeRing.prog true, P3NativeTranscript.profile 8 0x5000 s03Key,
      P3Merkle.profile true 21 27 22 17, P3NativeFold.prog 8, P3NativeConstraints.prog 8,
      P3NativePCS.profile true m false]
    head := 3864 + 3624 + 27 * 128 + 39 * 384 + 64 * 66
    request := 352
    merkle := s03Merkle }

end Dreggference.Evm.Cost.OpeningGas
