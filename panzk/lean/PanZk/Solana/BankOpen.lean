import PanZk.Solana.TreeSlab
import Dsig.Compiler.SlabGroup

/-!
# One Solana bank whose images are hashed by BLAKE3 tree openings

`BankStep.stepCircuit` hashes every changed image whole. `stepCircuit` here hashes every side of
a change by a tree opening (`TreeSlab.sideRows`): a change whose two images have one length is a
pair opening of the chunks it names (`Change.opened`, typically the chunks that differ) and the
chunks of the address, sharing the chaining values of every other subtree between its two sides;
any other side is opened whole. A 131 KB image changed in a few bytes is then hashed in a few
chunks, the parents above them and the root, on each side, instead of twice whole.

The rows

* hash every side's opening and its root into the side's record, which holds its lattice hash;
* read the address bytes from the open chunks of each side into the change's address words;
* for a pair, check that the two root outputs differ at the root output word `Change.diff`;
* add every new side's lattice words to the parent's vector and subtract every old side's;
* check that every address is another: a sorted list of them increases strictly;
* hash the result into Agave's bank hash (`BankSlab.bankRows`).

## Laid out by form, not by address

A slot's 1,500 to 1,900 changes have only 130 to 200 forms (`Change`: the lengths, the chunks opened,
the differing word). The circuit is a function of the forms and how many there are of each
(`Shape.groups`), and writes one form once: `n` copies are one uniform row block and strided call
families (`Dsig.Compiler.SlabGroup`). Every stride is a power of two, for which the receiver
evaluates a family as one band whatever its count: the bodies of a group lie in slots of a power of
two (`placeGroup`), and the records are two arrays of 64 and 256 words a record (`RecAt`).

A satisfying trace says of copy `k` of a form what the form's rows say of copy `0` on the trace that
copy sees (`Shape.view`: word `x` of copy `0` read where copy `k` has it). So what is proved of one
change (`changeRows_sound`) is proved for any trace and applied to every copy (`copy_change`), and
nothing is proved about how the emitter moves with its bases.

The regions from `headBase`: the heads of the records, their lattice words, the running sums (one
record's lattice words each: the parent's vector, then every added record's added, then every other
one's subtracted: two blocks, whatever the changes are), the addresses in order, their borrows, the
bodies. Records come in three runs: the added ones, the read ones, the opened old sides'.

**The order of the addresses.** The groups are in no order of address, and `Solana.Root.Shape` asks for
tables in order. `Shape.order` lists the changes by address; the rows copy each change's address,
packed in four words, to its place in the sorted list and check that each is below the next
(`belowRows`). The order lists every change once (`Shape.Ok`), so the changes in that order are the
changes, no two of one address (`ordered_perm`, `ordered_keys`), and the sums, which do not depend on
an order, are theirs.

## Records, and old sides read from an earlier step's

A record is a head of `recordWords` words (the 32 address bytes a word each, the image length, the 13
packed root inputs (`LatticeSlab.packRows`: chaining value and message pairs, block length and
flags), the packed chaining value of the image's rightmost chunk) and its 256 lattice words, four
coordinates a word. A new side's is written by its own rows: the address by its key rows, the packed
inputs by its pack rows, the lattice words by its root compressions, in place.

A change may READ its old side instead of opening it (`Change.read`): the old side is a record an
earlier step of the span added, committed again among this step's read records, in the order the
reading changes have them. Its lattice words are subtracted in place, with no opening, no address
rows and no compressions; the record's length word is the old length; its address words are the
change's (with no new side they are the change's address words themselves, checked to be bytes); and
for a pair, the record's packed root inputs and the new side's differ in the word holding
`Change.diff`. The step's circuit says nothing of where a read record comes from. What binds it is the
earlier step's opening of it: `Shape.picks` names the step and the record, the seam of the span ties the
words, and `Solana.Carried` keeps such tables good (`Solana.BankKey.readings_good`). A read pair keeps
the new side's opening as it is (the same chunks, the same closed chaining values, now read by the new
side alone).

`stepCircuit_sound` states what a trace holds of every side: an opened side by its opening
(`sideTree`: the image's shape, its last chunk open, an output, the change's address as its last 32
bytes: `SideOk`), a pair's openings sharing every closed chaining value and having different outputs
(`ChangeOk`); a read side as `ReadOk` (the record's length word is the old length, its address words
are the change's, and for a pair the output its packed root inputs hold, `recOut`, is not the new
side's); and of every new side, that its record holds its address, its length, packed root inputs from
which `recOut` reads back its output, and the lattice hash of that output (`ChangeOk.after`). Liveness
of the images is not checked here: what binds the openings to the chain's images is `Solana.Root`,
which compares a chain of such steps with the chain of the images themselves (`Solana.OpenStep` makes
a satisfying trace a `Solana.Root.Step`).

## Chunks hashed from a block, and the inherited rightmost chunk (decision 1b)

A pair hashes an opened chunk before the last that holds no address byte from the block
`Change.parts` names (`Change.partFrom`, a `TreeSlab.Skel.part` node): from eight words holding the
chunk's chaining value after its first blocks, shared by the two sides like a closed value, and its
bytes from that block on. `Blake3.part_binds` makes such a value the image's own, in every chunk but
the rightmost, whose length the opening's rightmost chunk binds.

A record also holds the chaining value of its image's rightmost chunk (`recTail`, four packed words). A pair of one length whose image has more than one chunk
and its address in the rightmost chunk may inherit that chunk (`Change.grafted`): the new side's
skeleton closes it (`Skel.graft`), its value tied by rows to the read record's tail or to the
opened old side's rightmost chunk's chaining value (`tailRows`). Such a side has no key rows and its
opening is not `Spine`; `ChangeOk.graft` (`GraftOk`) states what it holds, and
`Solana.OpenStep.new_bound` binds its record through `Solana.Carried.good_graft`. Every added record
gets its new side's rightmost chunk's chaining value as its tail (`ChangeOk.after`).
-/

namespace PanZk.Solana.BankOpen

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabCall (copies copies_sat copyCalls copyCalls_sat strided strided_sat shifted shifted_zero)
open PanZk.Passkey.Sha256Slab (u wd andRow_eq)
open PanZk.Solana.LatticeSlab
open PanZk.Solana.TreeSlab
open PanZk.Solana.Blake3 (Output Tree chunks chunkSize chunkOutput)
open PanZk.Solana.BankStep (Bytes imgByte byteRow byteRow_sound ltRows ltRows_sound D lex_of_D_lt
  Increasing maxImage shl32_eq parentAccA changesBase laneRaw cbase)
open PanZk.Solana.LatticePack (laneOf_lt coordOf accWord PInstSat)
open Dsig.Compiler.SlabArx (SlabArxCircuit)
open PanZk.Solana.Blake3Arx (InstSat)

set_option autoImplicit false

/-! ## The table's shape -/

/-- One row of the change table: the image length on each side (`none`: absent), and for two
images of one length the chunks its pair opening opens besides the address's, and a root output
word (`0 .. 23`: chaining value, then message block) where the two root outputs differ. -/
structure Change where
  old : Option Nat
  new : Option Nat
  opened : List Nat
  diff : Nat
  /-- The old side is a record an earlier step wrote, read instead of opened. -/
  read : Bool := false
  /-- Opened chunks a pair hashes from a later block: the chunk and its first block hashed
  (`Change.partFrom`). -/
  parts : List (Nat × Nat) := []
  /-- The new side's rightmost chunk is inherited from the old side (`Change.grafted`). -/
  graft : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Both images present, of one length: a pair opening. -/
def Change.paired (c : Change) : Bool :=
  match c.old, c.new with
  | some l, some l' => l == l'
  | _, _ => false

/-- The chunks holding the last 32 bytes of an image of `len` bytes. -/
def keyChunks (len : Nat) : List Nat := [(len - 32) / 1024, (len - 1) / 1024]

/-- The chunks a side opens: a pair's `opened` and its address's; any other side every chunk. -/
def Change.isOpen (c : Change) (len j : Nat) : Bool :=
  !c.paired || c.opened.contains j || (keyChunks len).contains j

/-- The block from which a pair hashes its opened chunk `j`: the one `Change.parts` names, `1 .. 15`,
for a chunk before the last that holds no address byte; `0` (from its first block) otherwise. -/
def Change.partFrom (c : Change) (len j : Nat) : Nat :=
  if c.paired && decide (j + 1 < chunks len) && !(keyChunks len).contains j then
    match c.parts.lookup j with
    | some k => if k < 16 then k else 0
    | none => 0
  else 0

def Change.skel (c : Change) (len : Nat) : Skel := Skel.of (c.isOpen len) (c.partFrom len) (chunks len) 0

/-- `n` flags, those `l` names set. -/
def marks (n : Nat) (l : List Nat) : Array Bool := l.foldl (·.setIfInBounds · true) (Array.replicate n false)

/-- `n` numbers: `k` at `j` for the first `(j, k)` of `l`, `0` where there is none. -/
def firsts (n : Nat) (l : List (Nat × Nat)) : Array Nat := l.foldr (fun x a => a.setIfInBounds x.1 x.2) (Array.replicate n 0)

theorem marks_get (n : Nat) (l : List Nat) (j : Nat) (hj : j < n) : (marks n l)[j]! = l.contains j := by
  have go : ∀ (l : List Nat) (a : Array Bool), a.size = n →
      (l.foldl (·.setIfInBounds · true) a)[j]! = (a[j]! || l.contains j) := by
    intro l
    induction l with
    | nil => intro a _; simp
    | cons x l ih =>
      intro a sz
      rw [List.foldl_cons, ih _ (by simpa using sz), List.contains_cons]
      by_cases e : j = x
      · subst e; simp [sz, hj]
      · have e' : x ≠ j := fun h => e h.symm
        simp [sz, hj, e', show (j == x) = false by simpa using e]
  rw [marks, go l _ (by simp)]
  simp [hj]

theorem firsts_get (n : Nat) (l : List (Nat × Nat)) (j : Nat) (hj : j < n) :
    (firsts n l)[j]! = (l.lookup j).getD 0 ∧ (firsts n l).size = n := by
  induction l with
  | nil => simp [firsts, hj]
  | cons x l ih =>
    obtain ⟨i, k⟩ := x
    have e : firsts n ((i, k) :: l) = (firsts n l).setIfInBounds i k := rfl
    rw [e, List.lookup_cons]
    refine ⟨?_, by simpa using ih.2⟩
    by_cases h : j = i
    · subst h; simp [ih.2, hj]
    · have h' : i ≠ j := fun x => h x.symm
      rw [show (j == i) = false by simpa using h, ← ih.1]
      simp [ih.2, hj, h']

/-- `Change.skel` with the chunks a change names looked up in arrays: linear in the image's chunks
and the change's lists, where `isOpen` and `partFrom` search the lists for every chunk. What runs
(`Change.skel_eq_fast`). -/
def Change.skelFast (c : Change) (len : Nat) : Skel :=
  let n := chunks len
  if c.paired then
    let key := keyChunks len
    let op := marks n c.opened
    let pt := firsts n c.parts
    Skel.of (fun j => op[j]! || key.contains j)
      (fun j => if decide (j + 1 < n) && !key.contains j then (let k := pt[j]!; if k < 16 then k else 0) else 0) n 0
  else Skel.of (fun _ => true) (fun _ => 0) n 0

@[csimp] theorem Change.skel_eq_fast : @Change.skel = @Change.skelFast := by
  funext c len
  unfold Change.skel Change.skelFast
  cases hp : c.paired
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Skel.of_congr _ _ fun j _ _ => by simp [Change.isOpen, Change.partFrom, hp]
  · simp only [↓reduceIte]
    refine Skel.of_congr _ _ fun j _ hj => ?_
    have hj : j < chunks len := by omega
    rw [marks_get _ _ _ hj, (firsts_get _ _ _ hj).1]
    refine ⟨by simp [Change.isOpen, hp], ?_⟩
    simp only [Change.partFrom, hp, Bool.true_and]
    split
    · cases c.parts.lookup j <;> simp
    · rfl

/-- The new side of a pair of `len` bytes inherits its rightmost chunk (decision 1b): the change
asks for it, the image has more than one chunk, and its address lies in the rightmost chunk. -/
def Change.grafted (c : Change) (len : Nat) : Bool :=
  c.graft && c.paired && decide (1 < chunks len) && decide ((len - 32) / 1024 = (len - 1) / 1024)

/-- The skeleton of the new side (`nw`) or the old side: a grafted new side has its rightmost chunk
closed. -/
def Change.skelAt (c : Change) (nw : Bool) (len : Nat) : Skel :=
  if nw && c.grafted len then (c.skel len).graft else c.skel len

structure Change.WF (c : Change) : Prop where
  present : c.old ≠ none ∨ c.new ≠ none
  old : ∀ l, c.old = some l → 73 ≤ l ∧ l ≤ maxImage
  new : ∀ l, c.new = some l → 73 ≤ l ∧ l ≤ maxImage
  diff : c.diff < 24
  /-- Only an old side is read. -/
  readOld : c.read = true → c.old ≠ none

/-! ### Records -/

/-- Where a record lies: its head words and its lattice words. The heads of the records are one array,
`headWords` a record, and their lattice words another, `latWords` a record: both strides are powers of
two, for which the receiver evaluates a family of copies as one band (`Dsig.Verifier.WiringC`). -/
structure RecAt where
  head : Nat
  lat : Nat
  deriving Repr, DecidableEq, Inhabited

/-- A head: the address bytes a word each, the length (`recLen`), the packed root inputs (`recPack`)
and the packed chaining value of the image's rightmost chunk (`recTail`): `recordWords` words, what a
later step reads. Then words of the step's own: the address packed in four words (`recKey`), a pair's
difference carry (`recDiff`), and nine that hold nothing. -/
def headWords : Nat := 64
def recordWords : Nat := 32 + 1 + 13 + 4
def latWords : Nat := 256
def recLen (r : RecAt) : Nat := r.head + 32
def recPack (r : RecAt) : Nat := r.head + 33
def recTail (r : RecAt) : Nat := r.head + 46
def recKey (h : Nat) : Nat := h + 50
def recDiff (h : Nat) : Nat := h + 54

/-- The record `k` records on. -/
def RecAt.on (r : RecAt) (k : Nat) : RecAt := ⟨r.head + headWords * k, r.lat + latWords * k⟩

/-- The chaining value four packed words from `t` hold: the low half, then the high half, of each. -/
def tailOf (w : Nat → BitVec 64) (t : Nat) : Blake3.W8 :=
  Vector.ofFn fun i : Fin 8 => UInt32.ofBitVec (LatticePack.hv (w (t + i.val / 2)) i.val)

/-- The four words from `t` pack the low halves of the eight words from `src`. -/
def packTail (src t : Nat) : List SlabAndRow :=
  (List.range 4).map fun j => LatticePack.packRow (src + 2 * j) (src + 2 * j + 1) (t + j)

/-- Lattice coordinate `i` the record from `r` holds: lane `i mod 4` of its lattice word `i / 4`. -/
def readLat (w : Nat → BitVec 64) (r : RecAt) (i : Nat) : Nat := LatticePack.laneOf (w (r.lat + i / 4)) (i % 4)

/-- The output packed root inputs from `pb` hold (`LatticeSlab.packRows`): the chaining value and
message block from the halves of words `pb .. pb + 11`, the block length from the low half of word
`pb + 12` and the flags from its high half without the root flag; counter 0, as every root output
has (`out_clean`). -/
def recOut (w : Nat → BitVec 64) (pb : Nat) : Output :=
  ⟨Vector.ofFn fun i : Fin 8 => UInt32.ofBitVec (LatticePack.hv (w (pb + i.val / 2)) i.val),
   Vector.ofFn fun i : Fin 16 => UInt32.ofBitVec (LatticePack.hv (w (pb + 4 + i.val / 2)) i.val),
   0, UInt32.ofBitVec (LatticePack.hv (w (pb + 12)) 0),
   UInt32.ofBitVec (LatticePack.hv (w (pb + 12)) 1) &&& ~~~Blake3.rootFlag⟩

/-- The words from `pb` pack the root inputs of `o`, as the packed root compressions read them
(the hypotheses of `LatticePack.rootPInsts_lanes`). -/
structure PackOf (w : Nat → BitVec 64) (pb : Nat) (o : Output) : Prop where
  cv : ∀ i : Fin 8, LatticePack.hv (w (pb + i.val / 2)) i.val = o.cv[i].toBitVec
  msg : ∀ i : Fin 16, LatticePack.hv (w (pb + 4 + i.val / 2)) i.val = o.block[i].toBitVec
  len : LatticePack.hv (w (pb + 12)) 0 = o.len.toBitVec
  flags : LatticePack.hv (w (pb + 12)) 1 = (o.flags ||| Blake3.rootFlag).toBitVec

/-- A word holds a byte. -/
def byteCheck (x : Nat) : SlabAndRow := ⟨wd x, SlabLin.const 255#64, wd x⟩

/-- A side placed: its length, its record, and where its body begins. -/
abbrev Side := Nat × RecAt × Nat

/-- A change placed: the closed chaining values of a pair from `cvb`; an opened old side; a read
old side's record; the new side and its record `arec`; the address words `sb .. sb + 31`; the first
word after its body. -/
structure Placed where
  change : Change
  cvb : Nat
  old : Option Side
  read : Option RecAt
  new : Option Side
  arec : RecAt
  sb : Nat
  next : Nat
  deriving Inhabited

/-- The closed subtrees of a skeleton. -/
def cvCount : Skel → Nat
  | .chunk => 0
  | .join l r => cvCount l + cvCount r
  | .closed => 1
  | .part _ => 1

/-- The skeleton of the new side (`nw`) or the old side of a placed change. -/
def Placed.skel (p : Placed) (nw : Bool) (l : Nat) : Skel := p.change.skelAt nw l

/-- A change placed with its body from `b`, its read old side's record at `P`, its opened old side's
at `O` and its new side's at `a`. The body: a pair's closed chaining values, an opened old side, the
new side. The address words are the new side's record's, or the old side's when there is no new
side. -/
def placeOne (c : Change) (P O a : RecAt) (b : Nat) : Placed :=
  let bo := b + 8 * (match c.old with | some l => cvCount (c.skelAt true l) | none => 0)
  let rd : Option RecAt := if c.read then some P else none
  let old : Option Side := match rd, c.old with
    | none, some l => some (l, O, bo)
    | _, _ => none
  let nb := match rd, c.old with
    | none, some l => sideEnd l (c.skelAt false l) bo
    | _, _ => bo
  let e := match c.new with | some l => sideEnd l (c.skelAt true l) nb | none => nb
  let sb := match c.new, rd with
    | some _, _ => a.head
    | none, some r => r.head
    | none, none => O.head
  ⟨c, b, old, rd, c.new.map (·, a, nb), a, sb, e⟩

/-- The records of one change: read old sides, opened old sides, new sides (each `0` or `1`). -/
def Change.reads (c : Change) : Nat := if c.read then 1 else 0
def Change.opens (c : Change) : Nat := if c.read then 0 else if c.old.isSome then 1 else 0
def Change.adds (c : Change) : Nat := if c.new.isSome then 1 else 0

/-- Changes of one form and how many there are of it. -/
abbrev Group := Change × Nat

/-- The sum of `f` over the changes of the groups. -/
def total (f : Change → Nat) (gs : List Group) : Nat := (gs.map fun g => g.2 * f g.1).sum

/-- `b` rounded up to a multiple of `m`. -/
def alignUp (m b : Nat) : Nat := if m = 0 then b else (b + m - 1) / m * m

/-- A group placed: its copy `0`, how many copies there are, and how far apart their bodies lie. -/
structure Copies where
  p : Placed
  n : Nat
  slot : Nat
  deriving Inhabited

/-- One group: the bodies of two copies or more lie a power of two apart, from a multiple of it. -/
def placeGroup (g : Group) (P O a : RecAt) (b : Nat) : Copies :=
  let size := (placeOne g.1 P O a 0).next
  if g.2 = 1 then ⟨placeOne g.1 P O a b, 1, size⟩
  else
    let slot := size.nextPowerOfTwo
    ⟨placeOne g.1 P O a (alignUp slot b), g.2, slot⟩

/-- Every group: its records follow the ones of the groups before it, and so do its bodies. -/
def place : List Group → RecAt → RecAt → RecAt → Nat → List Copies
  | [], _, _, _, _ => []
  | g :: gs, P, O, a, b =>
    let x := placeGroup g P O a b
    x :: place gs (P.on (g.2 * g.1.reads)) (O.on (g.2 * g.1.opens)) (a.on (g.2 * g.1.adds)) (x.p.cvb + x.n * x.slot)

/-- `place` after the groups of `out`, the latest first: a loop, where `place` is a call a group, and
a shape's groups are the prover's. -/
def placeLoop : List Copies → List Group → RecAt → RecAt → RecAt → Nat → List Copies
  | out, [], _, _, _, _ => out.reverse
  | out, g :: gs, P, O, a, b =>
    let x := placeGroup g P O a b
    placeLoop (x :: out) gs (P.on (g.2 * g.1.reads)) (O.on (g.2 * g.1.opens)) (a.on (g.2 * g.1.adds)) (x.p.cvb + x.n * x.slot)

theorem placeLoop_eq : ∀ (gs : List Group) (out : List Copies) (P O a : RecAt) (b : Nat),
    placeLoop out gs P O a b = out.reverse ++ place gs P O a b
  | [], _, _, _, _, _ => by simp [placeLoop, place]
  | g :: gs, out, P, O, a, b => by simp [placeLoop, place, placeLoop_eq gs]

def placeRun (gs : List Group) (P O a : RecAt) (b : Nat) : List Copies := placeLoop [] gs P O a b

@[csimp] theorem place_eq_run : @place = @placeRun := by
  funext gs P O a b
  simp [placeRun, placeLoop_eq]

/-- The first word after the bodies. -/
def bodyEnd (b : Nat) (xs : List Copies) : Nat :=
  match xs.getLast? with
  | some x => x.p.cvb + x.n * x.slot
  | none => b

/-- **The shape of a bank step**, what its circuit is a function of: the changes by form, the order
of their addresses (`order[i]` is the change, numbered group by group, whose address is `i`th),
and for each read old side the record it is: record `index` that the step `back` steps earlier
wrote (`Solana.Carried`; the seam of a span checks it, the step's own circuit does not use it). -/
structure Shape where
  groups : List Group
  order : List Nat
  picks : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-! ### The regions from `changesBase` (module docs) -/

def Shape.count (s : Shape) : Nat := total (fun _ => 1) s.groups
def Shape.adds (s : Shape) : Nat := total Change.adds s.groups
def Shape.reads (s : Shape) : Nat := total Change.reads s.groups
def Shape.opens (s : Shape) : Nat := total Change.opens s.groups

/-- What a shape must satisfy for its circuit to say anything: its changes are well formed, the order
lists every change once, and every read old side names the record it is. -/
structure Shape.Ok (s : Shape) : Prop where
  changes : ∀ g ∈ s.groups, g.1.WF
  length : s.order.length = s.count
  covers : ∀ m, m < s.count → m ∈ s.order
  picks : s.picks.length = s.reads

/-- The records of a step: the added ones, the read ones, the opened old sides'. -/
def Shape.records (s : Shape) : Nat := s.adds + s.reads + s.opens

def headBase : Nat := alignUp headWords changesBase
def latBase (s : Shape) : Nat := alignUp latWords (headBase + headWords * s.records)
def sumBase (s : Shape) : Nat := latBase s + latWords * s.records
def sortBase (s : Shape) : Nat := sumBase s + latWords * (s.records + 1)
def borrowBase (s : Shape) : Nat := sortBase s + 4 * s.count
def bodyBase (s : Shape) : Nat := borrowBase s + 4 * s.count

/-- The first added, read and opened old side's record. -/
def addRec (s : Shape) : RecAt := ⟨headBase, latBase s⟩
def readRec (s : Shape) : RecAt := (addRec s).on s.adds
def openRec (s : Shape) : RecAt := (readRec s).on s.reads

def stepPlace (s : Shape) : List Copies := place s.groups (readRec s) (openRec s) (addRec s) (bodyBase s)

/-- The parent's opening: the 800 words after the bodies (`BankStep.openRowsAt`). -/
def openBase (s : Shape) : Nat := bodyEnd (bodyBase s) (stepPlace s)

/-- How far a word of copy `0` moves from copy to copy: a shared constant stays, a record's words move
by a record in each array (the lattice words from `L`, up to `S`), a body word by the slot. -/
def stride (L S slot x : Nat) : Nat :=
  if x < headBase then 0 else if x < L then headWords else if x < S then latWords else slot

/-- `stride` of a group of the shape. -/
def Shape.stride (s : Shape) (x : Copies) : Nat → Nat := BankOpen.stride (latBase s) (sumBase s) x.slot

/-! ## Rows of one change -/

def termInstsAt (p : Placed) (nw : Bool) : Option Side → List (List Nat × List Nat)
  | none => []
  | some (l, _, b) => sideInsts l (p.skel nw l) cbase p.cvb b

/-- The opening a side lays out. -/
def Placed.side (p : Placed) (nw : Bool) (l b : Nat) : Res := sideOf l (p.skel nw l) cbase p.cvb b

/-- The address words hold the side's last 32 bytes, read from its open chunks (a grafted new
side holds none: the old side's opening or record gives them). -/
def keyRows (p : Placed) (nw : Bool) : Option Side → List SlabAndRow
  | none => []
  | some (l, _, b) => if nw && p.change.grafted l then [] else
      let open_ := (p.side nw l b).chunks
      (List.range 32).map fun i => byteRow (chunkBase open_ ((l - 32 + i) / 1024)) ((l - 32 + i) % 1024) (p.sb + i)

/-- Root output word `d` of a side: chaining value word `d < 8`, else message word `d - 8`. -/
def outWord (o : OutLoc) (d : Nat) : Nat :=
  if h : d < 8 then o.cv ⟨d, h⟩ else if h' : d - 8 < 16 then o.msg ⟨d - 8, h'⟩ else 0

/-- Root output word `d` of an output. -/
def outVal (o : Output) (d : Nat) : UInt32 :=
  if h : d < 8 then o.cv[d] else if h' : d - 8 < 16 then o.block[d - 8] else 0

/-- `x` and `y` differ: the carry chain `c` of `x ⊕ y` plus all ones carries out of bit 63. -/
def neLinRows (x y : SlabLin) (c : Nat) : List SlabAndRow :=
  [carryRow (x.xor y) (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero c,
   SlabAndRow.eqLin (sr63 c) (SlabLin.const 1#64)]

/-- The 32-bit words `x` and `y` differ. -/
def neRows (x y c : Nat) : List SlabAndRow :=
  neLinRows (SlabLin.shift x (.sll 32)) (SlabLin.shift y (.sll 32)) c

/-- The packed root input word holding root output word `d` (`LatticeSlab.packRows`). -/
def packOf (d : Nat) : Nat := if d < 8 then d / 2 else 4 + (d - 8) / 2

/-- A pair's two root outputs differ at word `diff`: for a read old side, the record's packed root
input word holding it differs from the new side's. -/
def diffRows (p : Placed) : List SlabAndRow :=
  match p.read with
  | some r => match p.new with
    | some (_, rb', _) =>
      if p.change.paired then
        neLinRows (wd (recPack r + packOf p.change.diff)) (wd (recPack rb' + packOf p.change.diff)) (recDiff p.sb)
      else []
    | none => []
  | none =>
    match p.old, p.new with
    | some (l, _, b), some (l', _, b') =>
      if p.change.paired then
        neRows (outWord (p.side false l b).loc.outLoc p.change.diff) (outWord (p.side true l' b').loc.outLoc p.change.diff) (recDiff p.sb)
      else []
    | _, _ => []

/-- A record's length word holds `l`. -/
def lenRow (r : RecAt) (l : Nat) : SlabAndRow := SlabAndRow.eqLin (wd (recLen r)) (SlabLin.const (BitVec.ofNat 64 l))

/-- A new side's record's length. -/
def lenRows (p : Placed) : List SlabAndRow :=
  match p.change.new with | some l => [lenRow p.arec l] | none => []

/-- A read record's length, and its address words equal to the change's when a new side writes
those, else bytes. -/
def readRows (p : Placed) : List SlabAndRow :=
  match p.read, p.change.old with
  | some r, some l =>
    lenRow r l :: (if p.change.new.isSome then
      (List.range 32).map fun i => SlabAndRow.eqLin (wd (r.head + i)) (wd (p.sb + i))
    else (List.range 32).map fun i => byteCheck (r.head + i))
  | _, _ => []

/-- The eight words from `x` equal the eight from `y`. -/
def copy8 (x y : Nat) : List SlabAndRow := (List.range 8).map fun i => SlabAndRow.eqLin (wd (x + i)) (wd (y + i))

/-- Zero words. -/
def zeroRows (t n : Nat) : List SlabAndRow := (List.range n).map fun j => SlabAndRow.eqLin (wd (t + j)) (SlabLin.const 0#64)

/-- The tail of a new side's record: its rightmost chunk's chaining value (`Res.tl`) packed, or
zero for an image of one chunk. A grafted new side's closed rightmost value is tied to where it
comes from: a read record's tail, or the opened old side's rightmost chunk's chaining value; and a
grafted read pair's address words, which no key row writes, are checked to be bytes. -/
def tailRows (p : Placed) : List SlabAndRow :=
  match p.new with
  | none => []
  | some (l, _, b) =>
    (if 1 < chunks l then packTail (p.side true l b).tl (recTail p.arec) else zeroRows (recTail p.arec) 4) ++
    if p.change.grafted l then
      match p.read, p.old with
      | some r, _ => packTail (p.side true l b).tl (recTail r) ++ (List.range 32).map fun i => byteCheck (p.sb + i)
      | none, some (l', _, b') => copy8 (p.side true l b).tl (p.side false l' b').tl
      | none, none => []
    else []

/-- The records' rows. -/
def recRows (p : Placed) : List SlabAndRow := lenRows p ++ readRows p ++ tailRows p


/-- The address `sb .. sb + 31` packed big-endian in the four words from `kb`. -/
def keyPack (sb kb : Nat) : List SlabAndRow :=
  (List.range 4).map fun j => SlabAndRow.eqLin (wd (kb + j))
    ⟨0#64, (List.range 8).map fun t => (sb + 8 * j + t, .sll (UInt8.ofNat (56 - 8 * t)))⟩

/-- A side's rows but its lattice term, which the sums add (`sumBlock`). -/
def termAt (p : Placed) (nw : Bool) : Option Side → List SlabAndRow
  | none => []
  | some (l, rb, b) => sideRows l (p.skel nw l) cbase p.cvb (recPack rb) b

def changeRows (p : Placed) : List SlabAndRow :=
  termAt p false p.old ++ termAt p true p.new ++ keyRows p false p.old ++ keyRows p true p.new ++
    diffRows p ++ recRows p ++ keyPack p.sb (recKey p.sb)

def changeInsts (p : Placed) : List (List Nat × List Nat) :=
  termInstsAt p false p.old ++ termInstsAt p true p.new

/-- Low bits below a multiple of a power of two are added by `xor`. -/
theorem xor_low (a b k : Nat) (h : b < 2 ^ k) : (2 ^ k * a) ^^^ b = 2 ^ k * a + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add a h, Nat.testBit_two_pow_mul]
  by_cases l : i < k
  · simp [l, show ¬ k ≤ i by omega]
  · have : b.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [l, show k ≤ i by omega, this]

theorem shl_nat {x : BitVec 64} (h : x.toNat < 256) (k : Nat) (hk : k ≤ 56) : (x <<< k).toNat = x.toNat * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  calc x.toNat * 2 ^ k < 256 * 2 ^ k := Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos k)
    _ ≤ 256 * 2 ^ 56 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)
    _ = 2 ^ 64 := by decide

/-- Eight bytes shifted to their places and added by `xor` are the number they are, first byte highest. -/
theorem xor_bytes (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 64) (h0 : x0.toNat < 256) (h1 : x1.toNat < 256)
    (h2 : x2.toNat < 256) (h3 : x3.toNat < 256) (h4 : x4.toNat < 256) (h5 : x5.toNat < 256) (h6 : x6.toNat < 256)
    (h7 : x7.toNat < 256) :
    (0#64 ^^^ x0 <<< 56 ^^^ x1 <<< 48 ^^^ x2 <<< 40 ^^^ x3 <<< 32 ^^^ x4 <<< 24 ^^^ x5 <<< 16 ^^^ x6 <<< 8 ^^^ x7 <<< 0).toNat =
      256 * (256 * (256 * (256 * (256 * (256 * (256 * x0.toNat + x1.toNat) + x2.toNat) + x3.toNat) + x4.toNat) +
        x5.toNat) + x6.toNat) + x7.toNat := by
  have step : ∀ (k a b : Nat), b < 256 → (2 ^ (k + 8) * a) ^^^ (b * 2 ^ k) = 2 ^ k * (256 * a + b) := by
    intro k a b hb
    rw [xor_low _ _ _ (by rw [Nat.pow_add, Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos k)),
      Nat.pow_add, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm b]
  simp only [BitVec.toNat_xor, shl_nat h0 56 (by decide), shl_nat h1 48 (by decide), shl_nat h2 40 (by decide),
    shl_nat h3 32 (by decide), shl_nat h4 24 (by decide), shl_nat h5 16 (by decide), shl_nat h6 8 (by decide),
    shl_nat h7 0 (by decide), BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_xor]
  rw [Nat.mul_comm x0.toNat, step 48 _ _ h1, step 40 _ _ h2, step 32 _ _ h3, step 24 _ _ h4, step 16 _ _ h5, step 8 _ _ h6,
    step 0 _ _ h7]
  simp

/-- **The packed address.** On bytes, word `j` is the number its eight bytes are, first byte highest. -/
theorem keyPack_sound {w : Nat → BitVec 64} {sb kb : Nat} (h : ∀ r ∈ keyPack sb kb, r.Sat w)
    (hb : ∀ i, i < 32 → (w (sb + i)).toNat < 256) (j : Nat) (hj : j < 4) :
    (w (kb + j)).toNat = ((List.range 8).map fun t => (w (sb + 8 * j + t)).toNat).foldl (fun a b => 256 * a + b) 0 := by
  have e := (eqLin_sat_iff w _ _).1 (h _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
  rw [eval_word] at e
  have b : ∀ t, t < 8 → (w (sb + 8 * j + t)).toNat < 256 := fun t ht => by
    rw [Nat.add_assoc]; exact hb _ (by omega)
  rw [e]
  refine (xor_bytes _ _ _ _ _ _ _ _ (b 0 (by decide)) (b 1 (by decide)) (b 2 (by decide)) (b 3 (by decide))
    (b 4 (by decide)) (b 5 (by decide)) (b 6 (by decide)) (b 7 (by decide))).trans ?_
  simp [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]

/-! ## What the rows of one change say -/

/-- The address bytes the change's words hold. -/
def keyWords (w : Nat → BitVec 64) (p : Placed) : Bytes :=
  (List.range 32).map fun i => UInt8.ofNat (w (p.sb + i)).toNat

/-- A side's length and the opening the trace holds. -/
def sideTree (w : Nat → BitVec 64) (p : Placed) (nw : Bool) : Option Side → Option (Nat × Tree)
  | none => none
  | some (l, _, b) => some (l, (p.side nw l b).tree w)

def Placed.oldSide (w : Nat → BitVec 64) (p : Placed) : Option (Nat × Tree) := sideTree w p false p.old
def Placed.newSide (w : Nat → BitVec 64) (p : Placed) : Option (Nat × Tree) := sideTree w p true p.new

/-- An opening as a step holds it: the shape of an image of `l` bytes, its last chunk open, an
output, the change's address as its last 32 bytes. -/
structure SideOk (w : Nat → BitVec 64) (p : Placed) (l : Nat) (t : Tree) : Prop where
  fits : t.Fits l (chunks l) 0
  spine : t.Spine
  out : ∃ o, t.out (chunks l) 0 = some o
  key : ∀ i, i < 32 → t.byteAt (chunks l) 0 (l - 32 + i) = (keyWords w p)[i]?
  len : 73 ≤ l ∧ l ≤ maxImage

/-- A grafted new side as a step holds it: the shape of an image of `l` bytes and an output, the
change a pair of length `l` whose image has more than one chunk and its address in the rightmost
chunk, and the opening's rightmost node a closed chunk of value `v`: the tail of the read record,
or the chaining value of the opened old side's rightmost chunk. -/
structure GraftOk (w : Nat → BitVec 64) (p : Placed) (l : Nat) (t : Tree) : Prop where
  fits : t.Fits l (chunks l) 0
  out : ∃ o, t.out (chunks l) 0 = some o
  len : 73 ≤ l ∧ l ≤ maxImage
  old : p.change.old = some l
  multi : 1 < chunks l
  keyLast : (l - 32) / 1024 = (l - 1) / 1024
  tail : ∃ v, t.lastClosed (chunks l) = some v ∧
    (∀ r, p.read = some r → v = tailOf w (recTail r)) ∧
    (p.read = none → ∃ t₀, p.oldSide w = some (l, t₀) ∧ ∃ c, t₀.chunkAt (chunks l) 0 (chunks l - 1) = some c ∧
      (chunkOutput c (chunks l - 1)).chain = v)

/-- A read old side as a step holds it: the record from `r` has the change's old length and the
change's address words, and for a pair the output its packed root inputs hold is not the new
side's. -/
structure ReadOk (w : Nat → BitVec 64) (p : Placed) (r : RecAt) : Prop where
  len : ∃ l, p.change.old = some l ∧ w (recLen r) = BitVec.ofNat 64 l ∧ 73 ≤ l ∧ l ≤ maxImage
  key : ∀ i, i < 32 → w (r.head + i) = w (p.sb + i)
  differ : ∀ l t' o, p.change.old = some l → p.newSide w = some (l, t') → t'.out (chunks l) 0 = some o →
    recOut w (recPack r) ≠ o

/-- Lattice coordinate `i` of a side's output, `0` for an absent side. -/
def latOpt (x : Option (Nat × Tree)) (i : Fin 1024) : Int :=
  match x with
  | none => 0
  | some (l, t) => match t.out (chunks l) 0 with
    | some o => (o.lat i).val
    | none => 0

/-- Lattice coordinate `i` the old side subtracts: a read record's, or the opened side's. -/
def oldLat (w : Nat → BitVec 64) (p : Placed) (i : Fin 1024) : Int :=
  match p.read with
  | some r => readLat w r i.val
  | none => latOpt (p.oldSide w) i

/-- Lattice coordinate `i` the record of a side holds, `0` when there is none. -/
def sideLat (w : Nat → BitVec 64) (x : Option Side) (i : Nat) : Nat :=
  match x with
  | some (_, r, _) => readLat w r i
  | none => 0

/-- Lattice coordinate `i` the record of a change's removed side holds, `0` when none is removed. -/
def remLat (w : Nat → BitVec 64) (p : Placed) (i : Nat) : Nat :=
  match p.read with
  | some r => readLat w r i
  | none => sideLat w p.old i

structure ChangeOk (w : Nat → BitVec 64) (p : Placed) : Prop where
  present : p.oldSide w ≠ none ∨ p.newSide w ≠ none ∨ p.read ≠ none
  old : ∀ l t, p.oldSide w = some (l, t) → SideOk w p l t
  new : ∀ l t, p.newSide w = some (l, t) → p.change.grafted l = false → SideOk w p l t
  graft : ∀ l t, p.newSide w = some (l, t) → p.change.grafted l = true → GraftOk w p l t
  pair : ∀ l t t', p.oldSide w = some (l, t) → p.newSide w = some (l, t') → p.change.grafted l = false →
    Tree.Pair t t'
  differ : ∀ l t t', p.oldSide w = some (l, t) → p.newSide w = some (l, t') →
    t.out (chunks l) 0 ≠ t'.out (chunks l) 0
  bytes : ∀ i, i < 32 → (w (p.sb + i)).toNat < 256
  read : ∀ r, p.read = some r → ReadOk w p r
  /-- A new side's after record: the change's address words, the new length, packed root inputs
  holding the opening's output, its lattice hash, and (over more than one chunk) the opening's
  rightmost chunk's chaining value as its tail. -/
  after : ∀ l t, p.newSide w = some (l, t) → p.sb = p.arec.head ∧ w (recLen p.arec) = BitVec.ofNat 64 l ∧
    ∃ o, t.out (chunks l) 0 = some o ∧ recOut w (recPack p.arec) = o ∧
      (∀ i : Fin 1024, readLat w p.arec i.val = (o.lat i).val) ∧
      (1 < chunks l → t.lastCv (chunks l) 0 = some (tailOf w (recTail p.arec)))
  /-- What the records of the change's sides hold is what the sides add and subtract. -/
  sums : ∀ i : Fin 1024, (sideLat w p.new i.val : Int) = latOpt (p.newSide w) i ∧ (remLat w p i.val : Int) = oldLat w p i
  /-- The packed address. -/
  packed : ∀ j, j < 4 → (w (recKey p.sb + j)).toNat =
    ((List.range 8).map fun t => (w (p.sb + 8 * j + t)).toNat).foldl (fun a b => 256 * a + b) 0

theorem chunks_le (l : Nat) (h : l ≤ maxImage) : chunks l ≤ 2 ^ 32 := by
  unfold chunks maxImage at *; split <;> omega

theorem chunks_pos (l : Nat) : 1 ≤ chunks l := by unfold chunks; split <;> omega

theorem chunkSize_full {len j : Nat} (h : j + 1 < chunks len) : chunkSize len j = 1024 := by
  unfold chunks at h; unfold chunkSize; split at h <;> omega

theorem partFrom_lt (c : Change) (len j : Nat) : c.partFrom len j ≠ 0 → 64 * c.partFrom len j < chunkSize len j := by
  unfold Change.partFrom
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [chunkSize_full hc.1.2]
    split
    · split <;> intro h <;> omega
    · intro h; omega
  · intro h; omega

theorem partFrom_last (c : Change) (l : Nat) : c.partFrom l (chunks l - 1) = 0 := by
  have := chunks_pos l
  unfold Change.partFrom
  rw [if_neg]
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  intro _ h; omega

theorem key_chunk (l i : Nat) (hi : i < 32) : (l - 32 + i) / 1024 ∈ keyChunks l := by
  have : (l - 32 + i) / 1024 = (l - 32) / 1024 ∨ (l - 32 + i) / 1024 = (l - 1) / 1024 := by omega
  rcases this with e | e <;> simp [keyChunks, e]

theorem partFrom_key (c : Change) (l i : Nat) (hi : i < 32) : c.partFrom l ((l - 32 + i) / 1024) = 0 := by
  unfold Change.partFrom
  rw [if_neg]
  simp [key_chunk l i hi]

theorem skel_fits (c : Change) (l : Nat) : (c.skel l).Fits l (chunks l) 0 :=
  Skel.of_fits _ _ l (partFrom_lt c l) _ _ (chunks_pos l)

theorem last_open (c : Change) (l : Nat) (hl : 73 ≤ l) : c.isOpen l (chunks l - 1) = true := by
  have : chunks l - 1 = (l - 1) / 1024 := by unfold chunks; split <;> omega
  simp [Change.isOpen, keyChunks, this]

theorem skel_spine (c : Change) (l : Nat) (hl : 73 ≤ l) : (c.skel l).Spine :=
  Skel.of_spine _ _ _ _ (chunks_pos l) (by simpa using last_open c l hl) (by simpa using partFrom_last c l)

theorem skel_root (c : Change) (l : Nat) (hl : 73 ≤ l) : c.skel l ≠ .closed :=
  Skel.of_root _ _ _ (chunks_pos l) (last_open c l hl) (partFrom_last c l)

theorem key_open (c : Change) (l i : Nat) (hi : i < 32) : c.isOpen l ((l - 32 + i) / 1024) = true := by
  simp [Change.isOpen, key_chunk l i hi]

theorem grafted_spec {c : Change} {l : Nat} (h : c.grafted l = true) :
    c.paired = true ∧ 1 < chunks l ∧ (l - 32) / 1024 = (l - 1) / 1024 := by
  simp only [Change.grafted, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

theorem paired_old {c : Change} {l : Nat} (h : c.paired = true) (hn : c.new = some l) : c.old = some l := by
  unfold Change.paired at h
  rw [hn] at h
  split at h
  · rename_i l1 l2 e1 e2
    cases e2
    simp only [beq_iff_eq] at h
    rw [e1, h]
  · cases h

theorem skelAt_plain {c : Change} {nw : Bool} {l : Nat} (h : nw = false ∨ c.grafted l = false) :
    c.skelAt nw l = c.skel l := by
  unfold Change.skelAt; rcases h with h | h <;> simp [h]

theorem skelAt_graft {c : Change} {l : Nat} (h : c.grafted l = true) : c.skelAt true l = (c.skel l).graft := by
  simp [Change.skelAt, h]

theorem skelAt_ok (c : Change) (nw : Bool) (l : Nat) (hl : 73 ≤ l) :
    (c.skelAt nw l).Fits l (chunks l) 0 ∧ c.skelAt nw l ≠ .closed := by
  cases hg : (nw && c.grafted l) with
  | true =>
    simp only [Bool.and_eq_true] at hg
    rw [hg.1, skelAt_graft hg.2]
    exact ⟨Skel.graft_fits _ _ _ _ (skel_fits c l),
      Skel.graft_join (skel_fits c l) (by have := (grafted_spec hg.2).2.1; omega) (skel_spine c l hl)⟩
  | false =>
    rw [skelAt_plain (by cases nw <;> simp_all)]
    exact ⟨skel_fits c l, skel_root c l hl⟩

def termRootAt : Option Side → List (List Nat × List Nat)
  | none => []
  | some (_, rb, _) => sideRootInsts cbase (recPack rb) rb.lat

/-- **A side, whatever its skeleton.** Its opening has the image's shape and an output its root
words carry, its record holds that output's lattice hash, and over more than one chunk
the words `Res.tl` carry its rightmost chunk's chaining value. -/
theorem side_core (w : Nat → BitVec 64) (hcb : ∀ r ∈ constRows cbase, r.Sat w) (p : Placed) (nw : Bool)
    (l : Nat) (rb : RecAt) (b : Nat) (hl : 73 ≤ l ∧ l ≤ maxImage)
    (h : ∀ r ∈ termAt p nw (some (l, rb, b)), r.Sat w)
    (hb : ∀ y ∈ termInstsAt p nw (some (l, rb, b)), InstSat w y) (hp : ∀ y ∈ termRootAt (some (l, rb, b)), PInstSat w y) :
    ((p.side nw l b).tree w).Fits l (chunks l) 0 ∧
    (∃ o, ((p.side nw l b).tree w).out (chunks l) 0 = some o ∧ OutInv w (p.side nw l b).loc.outLoc o ∧
      ∀ i : Fin 1024, readLat w rb i.val = (o.lat i).val) ∧
    (2 ≤ chunks l → ∀ v, ((p.side nw l b).tree w).lastCv (chunks l) 0 = some v →
      CvInv w (fun i => (p.side nw l b).tl + i.val) v) :=
  have ok := skelAt_ok p.change nw l hl.1
  sideRows_sound l (p.skel nw l) cbase p.cvb (by omega) (chunks_le l hl.2) ok.1 ok.2 (recPack rb) rb.lat b w hcb h hb hp

/-- A side whose skeleton is the change's own (an old side, or a new side that is not grafted). -/
theorem side_plain {p : Placed} {nw : Bool} {l b : Nat} (h : nw = false ∨ p.change.grafted l = false) :
    p.side nw l b = sideOf l (p.change.skel l) cbase p.cvb b := by
  simp only [Placed.side, Placed.skel, skelAt_plain h]

theorem keyRows_plain {p : Placed} {nw : Bool} {l b : Nat} {rb : RecAt} (h : nw = false ∨ p.change.grafted l = false) :
    keyRows p nw (some (l, rb, b)) = (List.range 32).map fun i =>
      byteRow (chunkBase (p.side nw l b).chunks ((l - 32 + i) / 1024)) ((l - 32 + i) % 1024) (p.sb + i) := by
  have : (nw && p.change.grafted l) = false := by rcases h with h | h <;> simp [h]
  simp only [keyRows, this, Bool.false_eq_true, ↓reduceIte]

/-- **One side with the change's own skeleton** is as `SideOk` says. -/
theorem side_sound (w : Nat → BitVec 64) (hcb : ∀ r ∈ constRows cbase, r.Sat w) (p : Placed) (nw : Bool)
    (l : Nat) (rb : RecAt) (b : Nat) (hl : 73 ≤ l ∧ l ≤ maxImage) (hpl : nw = false ∨ p.change.grafted l = false)
    (h : ∀ r ∈ termAt p nw (some (l, rb, b)), r.Sat w)
    (hk : ∀ r ∈ keyRows p nw (some (l, rb, b)), r.Sat w)
    (hb : ∀ y ∈ termInstsAt p nw (some (l, rb, b)), InstSat w y) (hp : ∀ y ∈ termRootAt (some (l, rb, b)), PInstSat w y) :
    SideOk w p l ((p.side nw l b).tree w) := by
  obtain ⟨fits, ⟨o, ho, _, _⟩, _⟩ := side_core w hcb p nw l rb b hl h hb hp
  have sp := side_plain (b := b) hpl
  rw [keyRows_plain hpl] at hk
  refine ⟨fits, ?_, ⟨o, ho⟩, fun i hi => ?_, hl⟩
  · rw [sp]; exact side_spine w _ _ _ _ _ (skel_spine _ l hl.1)
  · have m := chunkBase_mem (side_has l (p.change.isOpen l) (p.change.partFrom l) cbase p.cvb b
      ((l - 32 + i) / 1024) (by unfold chunks; split <;> omega) (key_open _ l i hi) (partFrom_key _ l i hi))
    have e := side_byte w l (p.change.skel l) cbase p.cvb b (l - 32 + i) (skel_fits _ l) (by omega) m
    have row := byteRow_sound (hk _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
    simp only [sp] at row ⊢
    rw [e, keyWords, List.getElem?_map, List.getElem?_range hi, Option.map_some, row]

theorem outWord_val (w : Nat → BitVec 64) (ol : OutLoc) (o : Output) (inv : OutInv w ol o) (d : Nat)
    (hd : d < 24) : u (w (outWord ol d)) = outVal o d := by
  unfold outWord outVal
  by_cases lo : d < 8
  · simp only [lo, ↓reduceDIte]; exact inv.cv ⟨d, lo⟩
  · simp only [lo, ↓reduceDIte, show d - 8 < 16 by omega]; exact inv.msg ⟨d - 8, by omega⟩

theorem differ_of (w : Nat → BitVec 64) (x y c : Nat)
    (h : ∀ r ∈ neRows x y c, r.Sat w) : u (w x) ≠ u (w y) := by
  intro same
  simp only [neRows, neLinRows, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
  have cr := (carryRow_spec (fun i hi => by rw [eval_zero]; exact zero_bits i hi) h.1).1
  have t := (eqLin_sat_iff w _ _).1 h.2
  rw [eval_sr63, eval_const] at t
  have z := shl32_eq same
  rw [t, eval_xor, eval_shift, eval_shift, eval_sll _ _ (by decide), eval_sll _ _ (by decide)] at cr
  simp only [show (32 : UInt8).toNat = 32 from rfl] at cr
  rw [z, BitVec.xor_self, eval_const, eval_zero] at cr
  simp at cr

theorem termAt_sound (w : Nat → BitVec 64) (hcb : ∀ r ∈ constRows cbase, r.Sat w) (p : Placed) (nw : Bool)
    (x : Option Side) (hx : ∀ l rb b, x = some (l, rb, b) → 73 ≤ l ∧ l ≤ maxImage)
    (h : ∀ r ∈ termAt p nw x, r.Sat w) (hk : ∀ r ∈ keyRows p nw x, r.Sat w)
    (hb : ∀ y ∈ termInstsAt p nw x, InstSat w y) (hp : ∀ y ∈ termRootAt x, PInstSat w y) :
    ∀ l t, sideTree w p nw x = some (l, t) → (nw = false ∨ p.change.grafted l = false) → SideOk w p l t := by
  match x, hx, h, hk, hb, hp with
  | none, _, _, _, _, _ => intro l t e; simp [sideTree] at e
  | some (l, rb, b), hx, h, hk, hb, hp =>
    intro l' t e hpl
    simp only [sideTree, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact side_sound w hcb p nw l rb b (hx l rb b rfl) hpl h hk hb hp

/-- An opened side's record holds the lattice hash of its opening's output. -/
theorem side_lat (w : Nat → BitVec 64) (hcb : ∀ r ∈ constRows cbase, r.Sat w) (p : Placed) (nw : Bool) (l : Nat) (rb : RecAt) (b : Nat)
    (hl : 73 ≤ l ∧ l ≤ maxImage) (h : ∀ r ∈ termAt p nw (some (l, rb, b)), r.Sat w)
    (hb : ∀ y ∈ termInstsAt p nw (some (l, rb, b)), InstSat w y) (hp : ∀ y ∈ termRootAt (some (l, rb, b)), PInstSat w y)
    (i : Fin 1024) :
    (readLat w rb i.val : Int) = latOpt (some (l, (p.side nw l b).tree w)) i := by
  obtain ⟨_, ⟨o, ho, _, lat⟩, _⟩ := side_core w hcb p nw l rb b hl h hb hp
  simp only [latOpt, ho, lat i]

theorem side_sum (w : Nat → BitVec 64) (hcb : ∀ r ∈ constRows cbase, r.Sat w) (p : Placed) (nw : Bool)
    (x : Option Side) (hx : ∀ l rb b, x = some (l, rb, b) → 73 ≤ l ∧ l ≤ maxImage) (h : ∀ r ∈ termAt p nw x, r.Sat w)
    (hb : ∀ y ∈ termInstsAt p nw x, InstSat w y) (hp : ∀ y ∈ termRootAt x, PInstSat w y) (i : Fin 1024) :
    (sideLat w x i.val : Int) = latOpt (sideTree w p nw x) i := by
  match x, hx, h, hb, hp with
  | none, _, _, _, _ => rfl
  | some (l, rb, b), hx, h, hb, hp => exact side_lat w hcb p nw l rb b (hx l rb b rfl) h hb hp i

/-- A side's root output words carry its opening's output. -/
theorem side_root (w : Nat → BitVec 64) (hcb : ∀ r ∈ constRows cbase, r.Sat w) (p : Placed) (nw : Bool) (l : Nat) (rb : RecAt) (b : Nat)
    (hl : 73 ≤ l ∧ l ≤ maxImage) (h : ∀ r ∈ termAt p nw (some (l, rb, b)), r.Sat w)
    (hb : ∀ y ∈ termInstsAt p nw (some (l, rb, b)), InstSat w y) (hp : ∀ y ∈ termRootAt (some (l, rb, b)), PInstSat w y) :
    ∃ o, ((p.side nw l b).tree w).out (chunks l) 0 = some o ∧ OutInv w (p.side nw l b).loc.outLoc o := by
  obtain ⟨_, ⟨o, ho, inv, _⟩, _⟩ := side_core w hcb p nw l rb b hl h hb hp
  exact ⟨o, ho, inv⟩

theorem keyRows_bytes (w : Nat → BitVec 64) (p : Placed) (nw : Bool) (l : Nat) (rb : RecAt) (b : Nat)
    (hpl : nw = false ∨ p.change.grafted l = false)
    (hk : ∀ r ∈ keyRows p nw (some (l, rb, b)), r.Sat w) : ∀ i, i < 32 → (w (p.sb + i)).toNat < 256 := by
  rw [keyRows_plain hpl] at hk
  intro i hi
  rw [byteRow_sound (hk _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)), imgByte]
  exact Nat.mod_lt _ (by decide)

/-- Eight words carrying a chaining value hold it as `cvWords`. -/
theorem cvWords_of_inv {w : Nat → BitVec 64} {m : Nat} {v : Blake3.W8} (h : CvInv w (fun i => m + i.val) v) :
    v = cvWords m w := by
  apply Vector.ext; intro i hi
  simp only [cvWords, Vector.getElem_ofFn]
  exact (h ⟨i, hi⟩).symm

/-- Four words satisfying `packTail` of eight words hold their chaining value as `tailOf`. -/
theorem packTail_sound {w : Nat → BitVec 64} {src t : Nat} (h : ∀ r ∈ packTail src t, r.Sat w) :
    tailOf w t = cvWords src w := by
  apply Vector.ext; intro i hi
  simp only [tailOf, cvWords, Vector.getElem_ofFn]
  have pr := LatticePack.packRow_sound (h _ (List.mem_map.2 ⟨i / 2, List.mem_range.2 (by omega), rfl⟩))
  rw [hv_mod]
  rcases Nat.mod_two_eq_zero_or_one i with e | e
  · rw [e, pr.1, setWidth_u, show src + 2 * (i / 2) = src + i by omega]
  · rw [e, pr.2, setWidth_u, show src + 2 * (i / 2) + 1 = src + i by omega]

theorem copy8_sound {w : Nat → BitVec 64} {x y : Nat} (h : ∀ r ∈ copy8 x y, r.Sat w) : cvWords x w = cvWords y w := by
  apply Vector.ext; intro i hi
  simp only [cvWords, Vector.getElem_ofFn]
  have e := (eqLin_sat_iff w _ _).1 (h _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
  rw [eval_word, eval_word] at e
  rw [e]

/-! ### Records read and written -/

theorem hv_ext {x y : BitVec 64} (h0 : LatticePack.hv x 0 = LatticePack.hv y 0)
    (h1 : LatticePack.hv x 1 = LatticePack.hv y 1) : x = y := by
  simp only [LatticePack.hv, Nat.zero_mod, ↓reduceIte, Nat.one_mod, Nat.one_ne_zero] at h0 h1
  apply BitVec.eq_of_toNat_eq
  have a := congrArg BitVec.toNat h0
  have b := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at a b
  have hx := x.isLt
  have hy := y.isLt
  omega

/-- **Packed root inputs.** Words satisfying `packRows` of an output's words pack the output. -/
theorem packOf_rows (w : Nat → BitVec 64) (ol : OutLoc) (pb : Nat) (o : Output)
    (hrows : ∀ r ∈ packRows ol pb, r.Sat w) (inv : OutInv w ol o) : PackOf w pb o := by
  simp only [packRows, List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_singleton] at hrows
  have pc := fun k : Fin 4 => LatticePack.packRow_sound (hrows _ (.inl (.inl ⟨k, rfl⟩)))
  have pm := fun k : Fin 8 => LatticePack.packRow_sound (hrows _ (.inl (.inr ⟨k, rfl⟩)))
  have lf := (eqLin_sat_iff w _ _).1 (hrows _ (.inr rfl))
  rw [eval_word, eval_const] at lf
  have hlen : ol.len.toNat < 2 ^ 32 := ol.len.toNat_lt
  have hfl : (ol.flags ||| Blake3.rootFlag).toNat < 2 ^ 32 := (ol.flags ||| Blake3.rootFlag).toNat_lt
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
  · rw [hv_mod]
    have := pc ⟨i.val / 2, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one i.val with e | e
    · rw [e, this.1, setWidth_u, show (⟨2 * (i.val / 2), by omega⟩ : Fin 8) = i from Fin.ext (by simp only; omega),
        inv.cv i]
    · rw [e, this.2, setWidth_u, show (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin 8) = i from Fin.ext (by simp only; omega),
        inv.cv i]
  · rw [hv_mod]
    have := pm ⟨i.val / 2, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one i.val with e | e
    · rw [e, this.1, setWidth_u, show (⟨2 * (i.val / 2), by omega⟩ : Fin 16) = i from Fin.ext (by simp only; omega),
        inv.msg i]
    · rw [e, this.2, setWidth_u, show (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin 16) = i from Fin.ext (by simp only; omega),
        inv.msg i]
  · rw [lf, ← inv.len]
    apply BitVec.eq_of_toNat_eq
    simp [LatticePack.hv, lfVal]
  · rw [lf, ← inv.flags]
    unfold lfVal
    generalize (ol.flags ||| Blake3.rootFlag) = f at hfl ⊢
    apply BitVec.eq_of_toNat_eq
    simp [LatticePack.hv, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega

theorem flags_clean (f : UInt32) (h : f &&& Blake3.rootFlag = 0) :
    UInt32.ofBitVec ((f ||| Blake3.rootFlag).toBitVec) &&& ~~~Blake3.rootFlag = f := by
  have h' : f.toBitVec &&& 8#32 = 0#32 := by
    have := congrArg UInt32.toBitVec h; simpa [Blake3.rootFlag] using this
  apply UInt32.toBitVec_inj.1
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not, Blake3.rootFlag]
  show (f.toBitVec ||| 8#32) &&& ~~~8#32 = f.toBitVec
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb := congrArg (fun z => z.getLsbD i) h'
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases hf : f.toBitVec.getLsbD i <;> cases h8 : (8#32).getLsbD i <;> simp_all

/-- **`recOut` reads back a root output** from words packing it. -/
theorem recOut_eq {w : Nat → BitVec 64} {pb : Nat} {o : Output} (h : PackOf w pb o) (c0 : o.counter = 0)
    (cl : o.flags &&& Blake3.rootFlag = 0) : recOut w pb = o := by
  obtain ⟨cv, block, counter, len, flags⟩ := o
  simp only at c0 cl
  subst c0
  have hcv : (Vector.ofFn fun i : Fin 8 => UInt32.ofBitVec (LatticePack.hv (w (pb + i.val / 2)) i.val)) = cv := by
    ext i hi
    simp only [Vector.getElem_ofFn]
    rw [h.cv ⟨i, hi⟩]
    rfl
  have hm : (Vector.ofFn fun i : Fin 16 => UInt32.ofBitVec (LatticePack.hv (w (pb + 4 + i.val / 2)) i.val)) = block := by
    ext i hi
    simp only [Vector.getElem_ofFn]
    rw [h.msg ⟨i, hi⟩]
    rfl
  have hl : UInt32.ofBitVec (LatticePack.hv (w (pb + 12)) 0) = len := by rw [h.len]
  have hf : UInt32.ofBitVec (LatticePack.hv (w (pb + 12)) 1) &&& ~~~Blake3.rootFlag = flags := by
    rw [h.flags]; exact flags_clean flags cl
  simp only [recOut, hcv, hm, hl, hf]

theorem chunkOut_clean : ∀ (cv : Blake3.W8) (first : Bool) (c : Nat) (bs : List (List UInt8)),
    (Blake3.chunkOut cv first c bs).counter = c ∧ (Blake3.chunkOut cv first c bs).flags &&& Blake3.rootFlag = 0
  | cv, first, c, [] => by cases first <;> exact ⟨rfl, by simp only [Blake3.chunkOut]; decide⟩
  | cv, first, c, [b] => by cases first <;> exact ⟨rfl, by simp only [Blake3.chunkOut]; decide⟩
  | cv, first, c, b :: b' :: bs => by
    rw [Blake3.chunkOut]; exact chunkOut_clean _ false c (b' :: bs)

/-- A root output (of an opening whose first chunk has counter 0) has counter 0 and no root
flag. -/
theorem out_clean {t : Tree} {n : Nat} {o : Output} (h : t.out n 0 = some o) :
    o.counter = 0 ∧ o.flags &&& Blake3.rootFlag = 0 := by
  cases t with
  | closed => simp [Tree.out] at h
  | chunk c =>
    simp only [Tree.out, Option.some.injEq] at h
    subst h
    exact chunkOut_clean _ true 0 _
  | join l r =>
    simp only [Tree.out, Option.some.injEq] at h
    subst h
    exact ⟨rfl, by simp only [Blake3.parentOutput]; decide⟩
  | part cv k bytes =>
    simp only [Tree.out, Option.some.injEq] at h
    subst h
    exact chunkOut_clean _ false 0 _

/-- Words whose `recOut` is `o` and words packing `o` agree at the packed word of root output
word `d < 24`. -/
theorem pack_word_eq (w : Nat → BitVec 64) (pr ps : Nat) (o : Output) (hr : recOut w pr = o)
    (hs : PackOf w ps o) (d : Nat) (hd : d < 24) : w (pr + packOf d) = w (ps + packOf d) := by
  have cvr : ∀ i : Fin 8, LatticePack.hv (w (pr + i.val / 2)) i.val = o.cv[i].toBitVec := by
    intro i; rw [← hr]; simp [recOut]
  have msr : ∀ i : Fin 16, LatticePack.hv (w (pr + 4 + i.val / 2)) i.val = o.block[i].toBitVec := by
    intro i; rw [← hr]; simp [recOut]
  unfold packOf
  by_cases lo : d < 8
  · simp only [lo, ↓reduceIte]
    have half (h : Nat) (hh : h < 2) : LatticePack.hv (w (pr + d / 2)) h = LatticePack.hv (w (ps + d / 2)) h := by
      have a := cvr ⟨2 * (d / 2) + h, by omega⟩
      have b := hs.cv ⟨2 * (d / 2) + h, by omega⟩
      simp only at a b
      rw [show (2 * (d / 2) + h) / 2 = d / 2 by omega, hv_mod, show (2 * (d / 2) + h) % 2 = h by omega] at a
      rw [show (2 * (d / 2) + h) / 2 = d / 2 by omega, hv_mod, show (2 * (d / 2) + h) % 2 = h by omega] at b
      rw [a, b]
    exact hv_ext (half 0 (by decide)) (half 1 (by decide))
  · simp only [lo, ↓reduceIte]
    have half (h : Nat) (hh : h < 2) :
        LatticePack.hv (w (pr + 4 + (d - 8) / 2)) h = LatticePack.hv (w (ps + 4 + (d - 8) / 2)) h := by
      have a := msr ⟨2 * ((d - 8) / 2) + h, by omega⟩
      have b := hs.msg ⟨2 * ((d - 8) / 2) + h, by omega⟩
      simp only at a b
      rw [show (2 * ((d - 8) / 2) + h) / 2 = (d - 8) / 2 by omega, hv_mod,
        show (2 * ((d - 8) / 2) + h) % 2 = h by omega] at a
      rw [show (2 * ((d - 8) / 2) + h) / 2 = (d - 8) / 2 by omega, hv_mod,
        show (2 * ((d - 8) / 2) + h) % 2 = h by omega] at b
      rw [a, b]
    rw [show pr + (4 + (d - 8) / 2) = pr + 4 + (d - 8) / 2 by omega,
      show ps + (4 + (d - 8) / 2) = ps + 4 + (d - 8) / 2 by omega]
    exact hv_ext (half 0 (by decide)) (half 1 (by decide))

theorem lenRow_sound {w : Nat → BitVec 64} {r : RecAt} {l : Nat} (h : (lenRow r l).Sat w) :
    w (recLen r) = BitVec.ofNat 64 l := by
  have e := (eqLin_sat_iff w _ _).1 h
  rwa [eval_word, eval_const] at e

theorem byteCheck_sound {w : Nat → BitVec 64} {x : Nat} (h : (byteCheck x).Sat w) : (w x).toNat < 256 := by
  have e := andRow_eq h
  rw [eval_word, eval_const] at e
  have le := Nat.and_le_right (n := (w x).toNat) (m := (255#64).toNat)
  rw [e, BitVec.toNat_and]
  have : (255#64).toNat = 255 := rfl
  omega

theorem neLin_ne (w : Nat → BitVec 64) (x y : SlabLin) (c : Nat) (h : ∀ r ∈ neLinRows x y c, r.Sat w) :
    x.eval w ≠ y.eval w := by
  intro same
  simp only [neLinRows, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
  have cr := (carryRow_spec (fun i hi => by rw [eval_zero]; exact zero_bits i hi) h.1).1
  have t := (eqLin_sat_iff w _ _).1 h.2
  rw [eval_sr63, eval_const] at t
  rw [t, eval_xor, same, BitVec.xor_self, eval_const, eval_zero] at cr
  simp at cr

/-- **A new side's record.** Its packed root inputs hold its opening's output, read back by
`recOut`, and its lattice words that output's lattice hash. -/
theorem side_record (w : Nat → BitVec 64) (hcb : ∀ r ∈ constRows cbase, r.Sat w) (p : Placed) (nw : Bool) (l : Nat) (rb : RecAt) (b : Nat)
    (hl : 73 ≤ l ∧ l ≤ maxImage)
    (h : ∀ r ∈ termAt p nw (some (l, rb, b)), r.Sat w)
    (hb : ∀ y ∈ termInstsAt p nw (some (l, rb, b)), InstSat w y) (hp : ∀ y ∈ termRootAt (some (l, rb, b)), PInstSat w y) :
    ∃ o, ((p.side nw l b).tree w).out (chunks l) 0 = some o ∧ PackOf w (recPack rb) o ∧
      ∀ i : Fin 1024, readLat w rb i.val = (o.lat i).val := by
  obtain ⟨o, ho, inv⟩ := side_root w hcb p nw l rb b hl h hb hp
  have rows : ∀ r ∈ packRows (p.side nw l b).loc.outLoc (recPack rb), r.Sat w := fun r hr =>
    h r (List.mem_append_right _ hr)
  exact ⟨o, ho, packOf_rows w _ _ o rows inv,
    rootP_sound w cbase (const_word cbase w hcb) _ (recPack rb) rb.lat rows hp o inv⟩

/-- A new side's rightmost chunk value: over more than one chunk, its opening gives its rightmost
chunk's chaining value as the eight words `Res.tl` hold it, whether the rightmost chunk is open
or (grafted) closed. -/
theorem side_lastCv (w : Nat → BitVec 64) (hcb : ∀ r ∈ constRows cbase, r.Sat w) (p : Placed) (l : Nat) (rb : RecAt) (b : Nat)
    (hl : 73 ≤ l ∧ l ≤ maxImage)
    (h : ∀ r ∈ termAt p true (some (l, rb, b)), r.Sat w)
    (hb : ∀ y ∈ termInstsAt p true (some (l, rb, b)), InstSat w y) (hp : ∀ y ∈ termRootAt (some (l, rb, b)), PInstSat w y)
    (multi : 1 < chunks l) :
    ((p.side true l b).tree w).lastCv (chunks l) 0 = some (cvWords (p.side true l b).tl w) := by
  obtain ⟨fits, _, tl⟩ := side_core w hcb p true l rb b hl h hb hp
  cases g : p.change.grafted l with
  | true =>
    have e : p.side true l b = sideOf l (p.change.skel l).graft cbase p.cvb b := by
      simp only [Placed.side, Placed.skel, skelAt_graft g]
    rw [e]
    exact Tree.lastCv_of_lastClosed _ _ _
      (side_lastClosed w l _ cbase p.cvb b (skel_spine _ l hl.1) (skel_fits _ l))
  | false =>
    have sp := side_plain (nw := true) (b := b) (.inr g)
    obtain ⟨c, _, hv⟩ := Tree.spine_lastCv l _ _ 0 (by rw [sp]; exact side_spine w _ _ _ _ _ (skel_spine _ l hl.1)) fits
    rw [hv, cvWords_of_inv (tl (by omega) _ hv)]

/-- The `after` field of `ChangeOk`, from a new side's rows and the record rows. -/
theorem after_of (w : Nat → BitVec 64) (hcb : ∀ r ∈ constRows cbase, r.Sat w) (c : Change) (hc : c.WF)
    (P O a : RecAt) (b : Nat) 
    (hn : ∀ r ∈ termAt (placeOne c P O a b) true (placeOne c P O a b).new, r.Sat w)
    (hbn : ∀ y ∈ termInstsAt (placeOne c P O a b) true (placeOne c P O a b).new, InstSat w y)
    (hpn : ∀ y ∈ termRootAt (placeOne c P O a b).new, PInstSat w y)
    (hrec : ∀ r ∈ recRows (placeOne c P O a b), r.Sat w) :
    ∀ l t, (placeOne c P O a b).newSide w = some (l, t) →
      (placeOne c P O a b).sb = (placeOne c P O a b).arec.head ∧
      w (recLen (placeOne c P O a b).arec) = BitVec.ofNat 64 l ∧
      ∃ o, t.out (chunks l) 0 = some o ∧ recOut w (recPack (placeOne c P O a b).arec) = o ∧
        (∀ i : Fin 1024, readLat w (placeOne c P O a b).arec i.val = (o.lat i).val) ∧
        (1 < chunks l → t.lastCv (chunks l) 0 = some (tailOf w (recTail (placeOne c P O a b).arec))) := by
  intro l t e
  let p := placeOne c P O a b
  obtain ⟨nb, pnew⟩ : ∃ nb, p.new = c.new.map fun l => (l, a, nb) := ⟨_, rfl⟩
  cases en : c.new with
  | none =>
    change sideTree w p true p.new = some (l, t) at e
    rw [pnew, en] at e
    simp [sideTree] at e
  | some l' =>
    change sideTree w p true p.new = some (l, t) at e
    have pn : p.new = some (l', a, nb) := by rw [pnew, en]; rfl
    rw [pn] at e
    simp only [sideTree, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have psb : p.sb = a.head := by simp [p, placeOne, en]
    have parec : p.arec = a := rfl
    have len : w (recLen a) = BitVec.ofNat 64 l' :=
      lenRow_sound (hrec _ (List.mem_append_left _ (List.mem_append_left _ (by simp [lenRows, p, placeOne, en]))))
    have hn' : ∀ r ∈ termAt p true (some (l', a, nb)), r.Sat w := by rw [← pn]; exact hn
    have hbn' : ∀ y ∈ termInstsAt p true (some (l', a, nb)), InstSat w y := by rw [← pn]; exact hbn
    have hpn' : ∀ y ∈ termRootAt (some (l', a, nb)), PInstSat w y := by rw [← pn]; exact hpn
    obtain ⟨o, ho, pk, lat⟩ := side_record w hcb p true l' a nb (hc.new l' en) hn' hbn' hpn'
    have cl := out_clean ho
    refine ⟨psb, len, o, ho, recOut_eq pk cl.1 cl.2, fun i => ?_, fun multi => ?_⟩
    · exact lat i
    · have ht : ∀ x ∈ packTail (p.side true l' nb).tl (recTail p.arec), x.Sat w := by
        intro x hx
        refine hrec x (List.mem_append_right _ ?_)
        show x ∈ tailRows p
        unfold tailRows
        rw [pn]
        simp only [multi, ↓reduceIte]
        exact List.mem_append_left _ hx
      rw [packTail_sound ht]
      exact side_lastCv w hcb p l' a nb (hc.new l' en) hn' hbn' hpn' multi

/-- A change whose old side is opened (or absent). -/
theorem changeRows_sound_open (w : Nat → BitVec 64) (hcb : ∀ r ∈ constRows cbase, r.Sat w) (c : Change)
    (hc : c.WF) (nr : c.read = false) (P O a : RecAt) (b : Nat)
    (h : ∀ r ∈ changeRows (placeOne c P O a b), r.Sat w)
    (hb : ∀ y ∈ changeInsts (placeOne c P O a b), InstSat w y)
    (hpo : ∀ y ∈ termRootAt (placeOne c P O a b).old, PInstSat w y)
    (hpn : ∀ y ∈ termRootAt (placeOne c P O a b).new, PInstSat w y) : ChangeOk w (placeOne c P O a b) := by
  let p := placeOne c P O a b
  have pc : p.change = c := rfl
  have hr0 : p.read = none := by simp [p, placeOne, nr]
  have pold : p.old = c.old.map fun l => (l, O, b + 8 * cvCount (c.skelAt true l)) := by
    cases e : c.old <;> simp [p, placeOne, nr, e]
  have pnew : ∃ nb, p.new = c.new.map fun l => (l, a, nb) := ⟨_, rfl⟩
  simp only [changeRows, List.mem_append] at h
  have ho : ∀ r ∈ termAt p false p.old, r.Sat w := fun r hr => h r (.inl (.inl (.inl (.inl (.inl (.inl hr))))))
  have hn : ∀ r ∈ termAt p true p.new, r.Sat w := fun r hr => h r (.inl (.inl (.inl (.inl (.inl (.inr hr))))))
  have hko : ∀ r ∈ keyRows p false p.old, r.Sat w := fun r hr => h r (.inl (.inl (.inl (.inl (.inr hr)))))
  have hkn : ∀ r ∈ keyRows p true p.new, r.Sat w := fun r hr => h r (.inl (.inl (.inl (.inr hr))))
  have hd : ∀ r ∈ diffRows p, r.Sat w := fun r hr => h r (.inl (.inl (.inr hr)))
  have hrec : ∀ r ∈ recRows p, r.Sat w := fun r hr => h r (.inl (.inr hr))
  have hkp : ∀ r ∈ keyPack p.sb (recKey p.sb), r.Sat w := fun r hr => h r (.inr hr)
  have hbo : ∀ y ∈ termInstsAt p false p.old, InstSat w y := fun y hy => hb y (List.mem_append_left _ hy)
  have hbn : ∀ y ∈ termInstsAt p true p.new, InstSat w y := fun y hy => hb y (List.mem_append_right _ hy)
  have lo : ∀ l rb b', p.old = some (l, rb, b') → 73 ≤ l ∧ l ≤ maxImage := by
    intro l rb b' e
    rw [pold, Option.map_eq_some_iff] at e
    obtain ⟨l', e', q⟩ := e
    cases q
    exact hc.old _ e'
  have ln : ∀ l rb b', p.new = some (l, rb, b') → 73 ≤ l ∧ l ≤ maxImage := by
    intro l rb b' e
    obtain ⟨nb, en⟩ := pnew
    rw [en, Option.map_eq_some_iff] at e
    obtain ⟨l', e', q⟩ := e
    cases q
    exact hc.new _ e'
  have so := termAt_sound w hcb p false p.old lo ho hko hbo hpo
  have sn := termAt_sound w hcb p true p.new ln hn hkn hbn hpn
  -- A new side and its length.
  have newOf : ∀ l t, p.newSide w = some (l, t) → c.new = some l ∧ ∃ nb, p.new = some (l, a, nb) ∧
      t = (p.side true l nb).tree w := by
    intro l t e
    change sideTree w p true p.new = some (l, t) at e
    obtain ⟨nb, en⟩ := pnew
    cases cn : c.new with
    | none => rw [en, cn] at e; cases e
    | some l' =>
      rw [en, cn] at e
      simp only [Option.map_some, sideTree, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨rfl, nb, by rw [en, cn]; rfl, rfl⟩
  have bytes : ∀ i, i < 32 → (w (p.sb + i)).toNat < 256 := ?_
  refine ⟨?_, fun l t e => so l t e (.inl rfl), fun l t e g => sn l t e (.inr g), ?_, ?_, ?_, bytes, ?_,
    after_of w hcb c hc P O a b hn hbn hpn hrec, fun i => ⟨?_, ?_⟩, keyPack_sound hkp bytes⟩
  · rcases hc.present with o | n
    · left
      show sideTree w p false p.old ≠ none
      rw [pold]
      cases e : c.old with
      | none => exact absurd e o
      | some l => simp [sideTree]
    · right; left
      obtain ⟨nb, en⟩ := pnew
      show sideTree w p true p.new ≠ none
      rw [en]
      cases e : c.new with
      | none => exact absurd e n
      | some l => simp [sideTree]
  · -- A grafted new side: its closed rightmost value is the old opening's rightmost chunk's.
    intro l t e g
    obtain ⟨cn, nb, pn, rfl⟩ := newOf l t e
    obtain ⟨paired, multi, keyLast⟩ := grafted_spec g
    have co : c.old = some l := paired_old paired cn
    let bo := b + 8 * cvCount (c.skelAt true l)
    have po : p.old = some (l, O, bo) := by rw [pold, co]; rfl
    have hl := hc.new l cn
    have hn' : ∀ r ∈ termAt p true (some (l, a, nb)), r.Sat w := by
      rw [← pn]; exact hn
    have hbn' : ∀ y ∈ termInstsAt p true (some (l, a, nb)), InstSat w y := by rw [← pn]; exact hbn
    have hpn' : ∀ y ∈ termRootAt (some (l, a, nb)), PInstSat w y := by rw [← pn]; exact hpn
    obtain ⟨fits, ⟨o, ho', _, _⟩, _⟩ := side_core w hcb p true l a nb hl hn' hbn' hpn'
    have ho'' : ∀ r ∈ termAt p false (some (l, O, bo)), r.Sat w := by rw [← po]; exact ho
    have hbo' : ∀ y ∈ termInstsAt p false (some (l, O, bo)), InstSat w y := by rw [← po]; exact hbo
    have hpo' : ∀ y ∈ termRootAt (some (l, O, bo)), PInstSat w y := by rw [← po]; exact hpo
    obtain ⟨fo, _, tlo⟩ := side_core w hcb p false l O bo hl ho'' hbo' hpo'
    have spo := side_plain (nw := false) (b := bo) (p := p) (l := l) (.inl rfl)
    obtain ⟨c₀, hc₀, hv₀⟩ := Tree.spine_lastCv l _ _ 0
      (by rw [spo]; exact side_spine w _ _ _ _ _ (skel_spine _ l hl.1)) fo
    have cp : ∀ x ∈ copy8 (p.side true l nb).tl (p.side false l bo).tl, x.Sat w := by
      intro x hx
      refine hrec x (List.mem_append_right _ ?_)
      show x ∈ tailRows p
      unfold tailRows
      rw [pn]
      simp only [show p.change.grafted l = true from g, ↓reduceIte, hr0, po]
      exact List.mem_append_right _ hx
    have gc : c.grafted l = true := g
    have e1 : p.side true l nb = sideOf l (c.skel l).graft cbase p.cvb nb := by
      simp only [Placed.side, Placed.skel, pc, skelAt_graft gc]
    simp only [Nat.zero_add] at hc₀ hv₀
    refine ⟨fits, ⟨o, ho'⟩, hl, co, multi, keyLast, cvWords (p.side true l nb).tl w, ?_, fun r e => ?_, fun _ => ?_⟩
    · rw [e1]; exact side_lastClosed w l _ cbase p.cvb nb (skel_spine _ l hl.1) (skel_fits _ l)
    · rw [hr0] at e; cases e
    · refine ⟨_, by show sideTree w p false p.old = _; rw [po]; rfl, c₀, by simpa using hc₀, ?_⟩
      have := cvWords_of_inv (tlo (by omega) _ hv₀)
      rw [copy8_sound cp, ← this]
  · intro l t t' eo en g
    change sideTree w p false p.old = some (l, t) at eo
    change sideTree w p true p.new = some (l, t') at en
    match e1 : p.old, e2 : p.new, eo, en with
    | some (l1, r1, b1), some (l2, r2, b2), eo, en =>
      simp only [sideTree, Option.some.injEq, Prod.mk.injEq] at eo en
      obtain ⟨h1, rfl⟩ := eo
      obtain ⟨h2, rfl⟩ := en
      subst h2; subst h1
      rw [side_plain (.inl rfl), side_plain (.inr g)]
      exact side_pair w l1 (p.change.skel l1) cbase p.cvb b1 b2
  · intro l t t' eo en
    change sideTree w p false p.old = some (l, t) at eo
    change sideTree w p true p.new = some (l, t') at en
    match e1 : p.old, e2 : p.new, eo, en, hd with
    | some (l1, r1, b1), some (l2, r2, b2), eo, en, hd =>
      simp only [sideTree, Option.some.injEq, Prod.mk.injEq] at eo en
      obtain ⟨h1, rfl⟩ := eo
      obtain ⟨h2, rfl⟩ := en
      subst h2; subst h1
      have paired : p.change.paired = true := by
        have e1' := e1
        rw [pold, Option.map_eq_some_iff] at e1'
        obtain ⟨nb, en'⟩ := pnew
        have e2' := e2
        rw [en', Option.map_eq_some_iff] at e2'
        obtain ⟨_, e1'', q1⟩ := e1'
        obtain ⟨_, e2'', q2⟩ := e2'
        simp only [Prod.mk.injEq] at q1 q2
        obtain ⟨rfl, -⟩ := q1
        obtain ⟨rfl, -⟩ := q2
        simp [p, placeOne, Change.paired, e1'', e2'']
      simp only [diffRows, hr0, e1, e2, paired, ↓reduceIte] at hd
      have ne := differ_of w _ _ _ hd
      obtain ⟨o, ho', io⟩ := side_root w hcb p false l1 r1 b1 (lo l1 r1 b1 e1)
        (by rw [← e1]; exact ho) (by rw [← e1]; exact hbo) (by rw [← e1]; exact hpo)
      obtain ⟨o', hn', io'⟩ := side_root w hcb p true l1 r2 b2 (ln l1 r2 b2 e2)
        (by rw [← e2]; exact hn) (by rw [← e2]; exact hbn) (by rw [← e2]; exact hpn)
      rw [ho', hn']
      intro same
      have := Option.some.inj same
      subst this
      exact ne (by rw [outWord_val w _ _ io _ (by have := hc.diff; simpa [p, placeOne] using this),
        outWord_val w _ _ io' _ (by have := hc.diff; simpa [p, placeOne] using this)])
  · intro r e
    rw [hr0] at e
    cases e
  · exact side_sum w hcb p true p.new ln hn hbn hpn i
  · have := side_sum w hcb p false p.old lo ho hbo hpo i
    show ((match p.read with | some r => readLat w r i.val | none => sideLat w p.old i.val : Nat) : Int) = oldLat w p i
    rw [oldLat, hr0]
    exact this
  · intro i hi
    rcases hc.present with o | n
    · cases e : p.old with
      | none => exact absurd (by simpa [pold] using e) o
      | some x =>
        obtain ⟨l, r', b'⟩ := x
        exact keyRows_bytes w p false l r' b' (.inl rfl) (by rw [← e]; exact hko) i hi
    · by_cases oo : c.old = none
      · cases e : p.new with
        | none =>
          obtain ⟨nb, en⟩ := pnew
          exact absurd (by simpa [en] using e) n
        | some x =>
          obtain ⟨l, r', b'⟩ := x
          have g : p.change.grafted l = false := by
            cases g : p.change.grafted l with
            | false => rfl
            | true =>
              have := (grafted_spec g).1
              simp [pc, Change.paired, oo] at this
          exact keyRows_bytes w p true l r' b' (.inr g) (by rw [← e]; exact hkn) i hi
      · obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 oo
        have e : p.old = some (l, O, b + 8 * cvCount (c.skelAt true l)) := by
          rw [pold, hl]; rfl
        exact keyRows_bytes w p false l _ _ (.inl rfl) (by rw [← e]; exact hko) i hi

/-- A change whose old side is read from a record. -/
theorem changeRows_sound_read (w : Nat → BitVec 64) (hcb : ∀ r ∈ constRows cbase, r.Sat w) (c : Change)
    (hc : c.WF) (hk : c.read = true) (P O a : RecAt) (b : Nat)
    (h : ∀ r ∈ changeRows (placeOne c P O a b), r.Sat w)
    (hb : ∀ y ∈ changeInsts (placeOne c P O a b), InstSat w y)
    (hpo : ∀ y ∈ termRootAt (placeOne c P O a b).old, PInstSat w y)
    (hpn : ∀ y ∈ termRootAt (placeOne c P O a b).new, PInstSat w y) : ChangeOk w (placeOne c P O a b) := by
  let p := placeOne c P O a b
  obtain ⟨l, hl⟩ : ∃ l, c.old = some l := Option.ne_none_iff_exists'.1 (hc.readOld hk)
  let r := P
  let bo := b + 8 * cvCount (c.skelAt true l)
  have pc : p.change = c := rfl
  have pread : p.read = some r := by simp [p, placeOne, hk, r]
  have pold : p.old = none := by simp [p, placeOne, hk]
  obtain ⟨nb, pnew⟩ : ∃ nb, p.new = c.new.map fun l => (l, a, nb) := ⟨_, rfl⟩
  simp only [changeRows, List.mem_append] at h
  have hn : ∀ x ∈ termAt p true p.new, x.Sat w := fun x hx => h x (.inl (.inl (.inl (.inl (.inl (.inr hx))))))
  have hkn : ∀ x ∈ keyRows p true p.new, x.Sat w := fun x hx => h x (.inl (.inl (.inl (.inr hx))))
  have hd : ∀ x ∈ diffRows p, x.Sat w := fun x hx => h x (.inl (.inl (.inr hx)))
  have hrec : ∀ x ∈ recRows p, x.Sat w := fun x hx => h x (.inl (.inr hx))
  have hkp : ∀ x ∈ keyPack p.sb (recKey p.sb), x.Sat w := fun x hx => h x (.inr hx)
  have hbn : ∀ y ∈ termInstsAt p true p.new, InstSat w y := fun y hy => hb y (List.mem_append_right _ hy)
  have ln : ∀ l rb b', p.new = some (l, rb, b') → 73 ≤ l ∧ l ≤ maxImage := by
    intro l rb b' e
    rw [pnew, Option.map_eq_some_iff] at e
    obtain ⟨l', e', q⟩ := e
    cases q
    exact hc.new _ e'
  have sn := termAt_sound w hcb p true p.new ln hn hkn hbn hpn
  have onone : p.oldSide w = none := by
    change sideTree w p false p.old = none
    rw [pold]; rfl
  have hrr : ∀ x ∈ lenRow r l :: (if c.new.isSome then
      (List.range 32).map fun i => SlabAndRow.eqLin (wd (r.head + i)) (wd (p.sb + i))
    else (List.range 32).map fun i => byteCheck (r.head + i)), x.Sat w := fun x hx =>
    hrec x (List.mem_append_left _ (List.mem_append_right _ (by simp only [readRows, pread, pc, hl]; exact hx)))
  have ht : ∀ x ∈ tailRows p, x.Sat w := fun x hx => hrec x (List.mem_append_right _ hx)
  have bytes : ∀ i, i < 32 → (w (p.sb + i)).toNat < 256 := ?_
  refine ⟨?_, ?_, fun l t e g => sn l t e (.inr g), ?_, ?_, ?_, bytes, ?_, after_of w hcb c hc P O a b hn hbn hpn hrec,
    fun i => ⟨?_, ?_⟩, keyPack_sound hkp bytes⟩
  · exact .inr (.inr (by rw [pread]; simp))
  · intro l t e; rw [onone] at e; cases e
  · -- A grafted new side: its closed rightmost value is the read record's tail.
    intro l2 t e g
    change sideTree w p true p.new = some (l2, t) at e
    cases cn : c.new with
    | none => rw [pnew, cn] at e; cases e
    | some l' =>
      have pn : p.new = some (l', a, nb) := by rw [pnew, cn]; rfl
      rw [pn] at e
      simp only [sideTree, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨hll, rfl⟩ := e
      rw [← hll] at g
      obtain ⟨paired, multi, keyLast⟩ := grafted_spec g
      have co : c.old = some l' := paired_old paired cn
      have hl' := hc.new l' cn
      have hn' : ∀ x ∈ termAt p true (some (l', a, nb)), x.Sat w := by
        rw [← pn]; exact hn
      have hbn' : ∀ y ∈ termInstsAt p true (some (l', a, nb)), InstSat w y := by rw [← pn]; exact hbn
      have hpn' : ∀ y ∈ termRootAt (some (l', a, nb)), PInstSat w y := by rw [← pn]; exact hpn
      obtain ⟨fits, ⟨o, ho', _, _⟩, _⟩ := side_core w hcb p true l' a nb hl' hn' hbn' hpn'
      have pt : ∀ x ∈ packTail (p.side true l' nb).tl (recTail r), x.Sat w := by
        intro x hx
        apply ht
        unfold tailRows
        rw [pn]
        simp only [show p.change.grafted l' = true from g, ↓reduceIte, pread]
        exact List.mem_append_right _ (List.mem_append_left _ hx)
      have gc : c.grafted l' = true := g
      have e1 : p.side true l' nb = sideOf l' (c.skel l').graft cbase p.cvb nb := by
        simp only [Placed.side, Placed.skel, pc, skelAt_graft gc]
      rw [← hll]
      refine ⟨fits, ⟨o, ho'⟩, hl', co, multi, keyLast, cvWords (p.side true l' nb).tl w, ?_, fun r' e => ?_,
        fun e => ?_⟩
      · rw [e1]; exact side_lastClosed w l' _ cbase p.cvb nb (skel_spine _ l' hl'.1) (skel_fits _ l')
      · rw [pread] at e
        obtain rfl := Option.some.inj e
        exact (packTail_sound pt).symm
      · rw [pread] at e; cases e
  · intro l t t' e; rw [onone] at e; cases e
  · intro l t t' e; rw [onone] at e; cases e
  · intro r' e
    rw [pread] at e
    obtain rfl := Option.some.inj e
    refine ⟨⟨l, hl, lenRow_sound (hrr _ List.mem_cons_self), hc.old l hl⟩, fun i hi => ?_, ?_⟩
    · cases en : c.new with
      | none =>
        have psb : p.sb = r.head := by simp [p, placeOne, en, hk, r]
        rw [psb]
      | some l' =>
        have row := hrr _ (List.mem_cons_of_mem _ (by
          simp only [en, Option.isSome_some, ↓reduceIte]
          exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
        have e := (eqLin_sat_iff w _ _).1 row
        rwa [eval_word, eval_word] at e
    · intro l' t' o el en hout
      rw [pc, hl] at el
      obtain rfl := Option.some.inj el
      change sideTree w p true p.new = some (l, t') at en
      cases cn : c.new with
      | none => rw [pnew, cn] at en; cases en
      | some l2 =>
        have pn : p.new = some (l2, a, nb) := by rw [pnew, cn]; rfl
        rw [pn] at en
        simp only [sideTree, Option.some.injEq, Prod.mk.injEq] at en
        obtain ⟨hl2, rfl⟩ := en
        rw [hl2] at cn pn hout
        have paired : c.paired = true := by simp [Change.paired, hl, cn]
        have hd' : ∀ x ∈ neLinRows (wd (recPack r + packOf c.diff)) (wd (recPack a + packOf c.diff)) (recDiff p.sb),
            x.Sat w := by
          simp only [diffRows, pread, pn, pc, paired, ↓reduceIte] at hd
          exact hd
        have ne := neLin_ne w _ _ _ hd'
        rw [eval_word, eval_word] at ne
        obtain ⟨o', ho', pk, -⟩ := side_record w hcb p true l a nb (hc.new l cn)
          (by rw [← pn]; exact hn) (by rw [← pn]; exact hbn) (by rw [← pn]; exact hpn)
        rw [ho'] at hout
        obtain rfl := Option.some.inj hout
        intro same
        exact ne (pack_word_eq w _ _ o' same pk c.diff hc.diff)
  · exact side_sum w hcb p true p.new ln hn hbn hpn i
  · show ((match p.read with | some r => readLat w r i.val | none => sideLat w p.old i.val : Nat) : Int) = oldLat w p i
    rw [oldLat, pread]
  · intro i hi
    cases en : c.new with
    | none =>
      have psb : p.sb = r.head := by simp [p, placeOne, en, hk, r]
      rw [psb]
      exact byteCheck_sound (hrr _ (List.mem_cons_of_mem _ (by
        simp only [en, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))
    | some l' =>
      have pn : p.new = some (l', a, nb) := by rw [pnew, en]; rfl
      cases g : p.change.grafted l' with
      | false => exact keyRows_bytes w p true l' a nb (.inr g) (by rw [← pn]; exact hkn) i hi
      | true =>
        apply byteCheck_sound
        apply ht
        unfold tailRows
        rw [pn]
        simp only [g, ↓reduceIte, pread]
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))

theorem changeRows_sound (w : Nat → BitVec 64) (hcb : ∀ r ∈ constRows cbase, r.Sat w) (c : Change)
    (hc : c.WF) (P O a : RecAt) (b : Nat)
    (h : ∀ r ∈ changeRows (placeOne c P O a b), r.Sat w)
    (hb : ∀ y ∈ changeInsts (placeOne c P O a b), InstSat w y)
    (hpo : ∀ y ∈ termRootAt (placeOne c P O a b).old, PInstSat w y)
    (hpn : ∀ y ∈ termRootAt (placeOne c P O a b).new, PInstSat w y) : ChangeOk w (placeOne c P O a b) := by
  cases hk : c.read with
  | false => exact changeRows_sound_open w hcb c hc hk P O a b h hb hpo hpn
  | true => exact changeRows_sound_read w hcb c hc hk P O a b h hb hpo hpn

/-! ## The circuit of one bank -/

/-- The rows of the groups of one change; the other groups are uniform blocks (`groupBlocks`). -/
def groupFixed (s : Shape) : List SlabAndRow :=
  (stepPlace s).flatMap fun x => if x.n = 1 then changeRows x.p else []

def groupBlocks (s : Shape) : List UniformRowBlock :=
  let L := latBase s
  let S := sumBase s
  ((stepPlace s).filter fun x => x.n != 1).map fun x => copies (stride L S x.slot) x.n (changeRows x.p)

/-- `n` words from `dst` equal `n` words from `src`: one row block of `n` equality rows. -/
def copyBlock (dst src n : Nat) : UniformRowBlock :=
  ⟨n, 0, [.affine dst 1, .affine src 1], [SlabAndRow.eqLin (wd 0) (wd 1)], []⟩

/-- The lattice words of `n` records from `term` added to, or subtracted from, the running sums from
`sum`, each sum a record after the one it starts from. -/
def sumBlock (add : Bool) (sum term n : Nat) : UniformRowBlock :=
  ⟨latWords * n, 0, [.affine sum 1, .affine term 1, .affine (sum + latWords) 1], LatticePack.laneTemplate add, []⟩

/-- The running sums: the parent's vector, then every added record's added and every other one's
subtracted. -/
def sumBlocks (s : Shape) : List UniformRowBlock :=
  [copyBlock (sumBase s) parentAccA.1 latWords,
   sumBlock true (sumBase s) (addRec s).lat s.adds,
   sumBlock false (sumBase s + latWords * s.adds) (readRec s).lat (s.reads + s.opens)]

/-- The blocks that have an instance. -/
def nonempty (bs : List UniformRowBlock) : List UniformRowBlock := bs.filter fun b => b.count != 0

theorem nonempty_sat {bs : List UniformRowBlock} {w : Nat → BitVec 64} (h : ∀ b ∈ nonempty bs, ∀ r ∈ b.unrollAnd, r.Sat w) :
    ∀ b ∈ bs, ∀ r ∈ b.unrollAnd, r.Sat w := by
  intro b hb r hr
  by_cases e : b.count = 0
  · simp [UniformRowBlock.unrollAnd, e] at hr
  · exact h b (List.mem_filter.2 ⟨hb, by simpa using e⟩) r hr

/-- The child's vector: the last sum. -/
def stepAcc (s : Shape) : Nat × Nat := (sumBase s + latWords * s.records, 1)

/-- The packed address of every change, numbered group by group. -/
def keyWordsAt (s : Shape) : List Nat :=
  (stepPlace s).flatMap fun x => (List.range x.n).map fun k => recKey x.p.sb + headWords * k

/-- The addresses in the order the shape gives: four words each, copies of the changes' own. -/
def sortRows (s : Shape) : List SlabAndRow :=
  let at_ := (keyWordsAt s).toArray
  let to := sortBase s
  s.order.zipIdx.flatMap fun (m, i) =>
    (List.range 4).map fun j => SlabAndRow.eqLin (wd (to + 4 * i + j)) (wd (at_.getD m 0 + j))

/-- The four words from `x` are below the four from `y`, by the borrows from `c`. -/
def belowRows (x y c : Nat) : List SlabAndRow :=
  ltRows ((List.range 4).map fun j => (wd (x + j), wd (y + j))) c ++ [SlabAndRow.eqLin (sr63 c) (SlabLin.const 1#64)]

/-- Every address of the sorted list is below the next. -/
def sortBlock (s : Shape) : UniformRowBlock :=
  copies (fun _ => 4) (s.count - 1) (belowRows (sortBase s) (sortBase s + 4) (borrowBase s))

/-- Every compression below a root. -/
def groupCalls (s : Shape) : List Dsig.Compiler.SlabCall.Family :=
  let L := latBase s
  let S := sumBase s
  (stepPlace s).flatMap fun x => copyCalls (stride L S x.slot) x.n (changeInsts x.p)

/-- The root compressions of `n` records from `r`. -/
def rootFamilies (s : Shape) (r : RecAt) (n : Nat) : List Dsig.Compiler.SlabCall.Family :=
  let L := latBase s
  let S := sumBase s
  if n = 0 then [] else strided (stride L S 0) n (sideRootInsts cbase (recPack r) r.lat)

/-- The root compressions: of the added records and of the opened old sides' records. -/
def rootCalls (s : Shape) : List Dsig.Compiler.SlabCall.Family :=
  rootFamilies s (addRec s) s.adds ++ rootFamilies s (openRec s) s.opens

open Dsig.Compiler.SlabCall (arxCo arxCoPacked ofArxBlock) in
/-- **The circuit of the bank of shape `s`** (module docs). Public words as `BankStep.stepCircuit`:
the 18 inner message words (parent bank hash, signature count, last blockhash) and the 8 words of
the bank hash; the parent's vector is opened from the parent bank hash, the child's is bound by
the bank hash. -/
def stepCircuit (s : Shape) : Dsig.Compiler.SlabCall.Circuit where
  base :=
    { numWords := openBase s + 800
      pubIoWords := (List.range 18).map (BankSlab.innerMsg 0) ++
        (List.range 8).map (BankSlab.digestBase 0 + ·)
      andRows := constRows cbase ++ groupFixed s ++ sortRows s ++ BankStep.bankFixed ++
        BankStep.openFixedAt (openBase s)
      blocks := nonempty (groupBlocks s ++ sumBlocks s ++ [sortBlock s]) ++
        [BankStep.linkBlock (stepAcc s) 56, BankStep.linkBlock parentAccA (openBase s + 16)] }
  calls := [⟨arxCo 32 Blake3Arx.prog, groupCalls s⟩,
    ofArxBlock ⟨32, Dsig.Curves.Sha256Arx.prog, BankSlab.bankInsts 0 ++ BankStep.openInstsAt (openBase s)⟩,
    ⟨arxCoPacked Blake3Arx.prog, rootCalls s⟩]

/-! ## What the rows of the circuit say -/

theorem alignUp_ge (m b : Nat) : b ≤ alignUp m b := by
  unfold alignUp
  split
  · exact Nat.le_refl _
  · next h =>
    have e := Nat.div_add_mod (b + m - 1) m
    have l := Nat.mod_lt (b + m - 1) (Nat.pos_of_ne_zero h)
    rw [Nat.mul_comm] at e
    omega

theorem RecAt.on_on (r : RecAt) (i j : Nat) : (r.on i).on j = r.on (i + j) := by
  simp only [RecAt.on, Nat.mul_add, Nat.add_assoc]

theorem RecAt.on_zero (r : RecAt) : r.on 0 = r := by simp [RecAt.on]

/-- One copy of a group: the group and the copy's number. -/
abbrev Copy := Copies × Nat

/-- The trace a copy sees. -/
def Shape.view (s : Shape) (w : Nat → BitVec 64) (y : Copy) : Nat → BitVec 64 := shifted (s.stride y.1) y.2 w

/-- Every change, numbered group by group. -/
def copiesOf (xs : List Copies) : List Copy := xs.flatMap fun x => (List.range x.n).map fun k => (x, k)

/-- The changes in the order of their addresses. -/
def Shape.ordered (s : Shape) : List Copy := s.order.map fun m => (copiesOf (stepPlace s)).getD m default

/-! ### Where the records of a group lie -/

/-- What the placement of the groups gives of one: its changes are the shape's, and its records are
runs of the three record regions. -/
structure PlaceOk (gs : List Group) (P O a : RecAt) (x : Copies) : Prop where
  one : ∃ g ∈ gs, ∃ P' O' a' b', x.p = placeOne g.1 P' O' a' b' ∧ x.n = g.2
  read : ∀ r, x.p.read = some r → ∃ m, r = P.on m ∧ m + x.n ≤ total Change.reads gs
  old : ∀ l r b, x.p.old = some (l, r, b) → ∃ m, r = O.on m ∧ m + x.n ≤ total Change.opens gs
  new : ∀ l r b, x.p.new = some (l, r, b) → ∃ m, r = a.on m ∧ m + x.n ≤ total Change.adds gs

theorem total_cons (f : Change → Nat) (g : Group) (gs : List Group) : total f (g :: gs) = g.2 * f g.1 + total f gs := by
  simp [total]

theorem placeGroup_p (g : Group) (P O a : RecAt) (b : Nat) :
    (∃ b', (placeGroup g P O a b).p = placeOne g.1 P O a b') ∧ (placeGroup g P O a b).n = g.2 := by
  unfold placeGroup
  split
  · next h => exact ⟨⟨_, rfl⟩, h.symm⟩
  · exact ⟨⟨_, rfl⟩, rfl⟩

theorem placeOne_read {c : Change} {P O a : RecAt} {b : Nat} {r : RecAt} (h : (placeOne c P O a b).read = some r) :
    r = P ∧ c.reads = 1 := by
  simp only [placeOne] at h
  split at h
  · next e => cases h; simp [Change.reads, e]
  · cases h

theorem placeOne_old {c : Change} {P O a : RecAt} {b l b' : Nat} {r : RecAt}
    (h : (placeOne c P O a b).old = some (l, r, b')) : r = O ∧ c.opens = 1 := by
  simp only [placeOne] at h
  cases e : c.read <;> cases e' : c.old <;> simp [e, e'] at h
  simp [Change.opens, e, e', h.2.1]

theorem placeOne_new {c : Change} {P O a : RecAt} {b l b' : Nat} {r : RecAt}
    (h : (placeOne c P O a b).new = some (l, r, b')) : r = a ∧ c.adds = 1 := by
  simp only [placeOne, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨l', e, _, rfl, _⟩ := h
  simp [Change.adds, e]

theorem place_ok : ∀ (gs : List Group) (P O a : RecAt) (b : Nat), ∀ x ∈ place gs P O a b, PlaceOk gs P O a x
  | [], _, _, _, _, x, hx => absurd hx List.not_mem_nil
  | g :: gs, P, O, a, b, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨⟨b', e⟩, en⟩ := placeGroup_p g P O a b
      refine ⟨⟨g, List.mem_cons_self, _, _, _, _, e, en⟩, fun r h => ?_, fun l r b h => ?_, fun l r b h => ?_⟩
      · rw [e] at h
        obtain ⟨rfl, u⟩ := placeOne_read h
        exact ⟨0, (RecAt.on_zero _).symm, by rw [en, total_cons, u]; omega⟩
      · rw [e] at h
        obtain ⟨rfl, u⟩ := placeOne_old h
        exact ⟨0, (RecAt.on_zero _).symm, by rw [en, total_cons, u]; omega⟩
      · rw [e] at h
        obtain ⟨rfl, u⟩ := placeOne_new h
        exact ⟨0, (RecAt.on_zero _).symm, by rw [en, total_cons, u]; omega⟩
    · have ih := place_ok gs _ _ _ _ x hx
      obtain ⟨g', hg', rest⟩ := ih.one
      refine ⟨⟨g', List.mem_cons_of_mem _ hg', rest⟩, fun r h => ?_, fun l r b h => ?_, fun l r b h => ?_⟩
      · obtain ⟨m, e, le⟩ := ih.read r h
        exact ⟨_, e.trans (RecAt.on_on _ _ _), by rw [total_cons]; omega⟩
      · obtain ⟨m, e, le⟩ := ih.old l r b h
        exact ⟨_, e.trans (RecAt.on_on _ _ _), by rw [total_cons]; omega⟩
      · obtain ⟨m, e, le⟩ := ih.new l r b h
        exact ⟨_, e.trans (RecAt.on_on _ _ _), by rw [total_cons]; omega⟩

theorem step_ok (s : Shape) : ∀ x ∈ stepPlace s, PlaceOk s.groups (readRec s) (openRec s) (addRec s) x :=
  place_ok _ _ _ _ _

/-! ### The words a copy sees -/

theorem headBase_le (s : Shape) : headBase + headWords * s.records ≤ latBase s := alignUp_ge _ _

theorem view_const (s : Shape) (w : Nat → BitVec 64) (y : Copy) {x : Nat} (h : x < headBase) : s.view w y x = w x := by
  simp [Shape.view, shifted, Shape.stride, BankOpen.stride, h]

theorem stride_head {L S slot x : Nat} (h : headBase ≤ x) (l : x < L) : stride L S slot x = headWords := by
  unfold stride
  rw [ite_eq_right (by omega), ite_eq_left l]

theorem stride_lat {L S slot x : Nat} (h : headBase ≤ x) (l : L ≤ x) (u : x < S) : stride L S slot x = latWords := by
  unfold stride
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left u]

theorem view_head (s : Shape) (w : Nat → BitVec 64) (y : Copy) {m i : Nat} (hm : m < s.records) (hi : i < headWords) :
    s.view w y (((addRec s).on m).head + i) = w (((addRec s).on (m + y.2)).head + i) := by
  have := headBase_le s
  have hm' : headWords * (m + 1) ≤ headWords * s.records := Nat.mul_le_mul_left _ hm
  rw [Nat.mul_add_one] at hm'
  show w (headBase + headWords * m + i + y.2 * stride (latBase s) (sumBase s) y.1.slot (headBase + headWords * m + i)) =
    w (headBase + headWords * (m + y.2) + i)
  rw [stride_head (by omega) (by omega), Nat.mul_add, Nat.mul_comm y.2]
  exact congrArg w (by omega)

theorem view_lat (s : Shape) (w : Nat → BitVec 64) (y : Copy) {m i : Nat} (hm : m < s.records) (hi : i < latWords) :
    s.view w y (((addRec s).on m).lat + i) = w (((addRec s).on (m + y.2)).lat + i) := by
  have := headBase_le s
  have hm' : latWords * (m + 1) ≤ latWords * s.records := Nat.mul_le_mul_left _ hm
  rw [Nat.mul_add_one] at hm'
  show w (latBase s + latWords * m + i + y.2 * stride (latBase s) (sumBase s) y.1.slot (latBase s + latWords * m + i)) =
    w (latBase s + latWords * (m + y.2) + i)
  rw [stride_lat (by omega) (by omega) (by unfold sumBase; omega), Nat.mul_add, Nat.mul_comm y.2]
  exact congrArg w (by omega)

/-- Record `m` of the step's records, as a copy that moves with them sees it, is the record as many
records on as the copy's number. -/
structure SameRec (w w' : Nat → BitVec 64) (r r' : RecAt) : Prop where
  head : ∀ i, i < headWords → w (r.head + i) = w' (r'.head + i)
  lat : ∀ i, i < latWords → w (r.lat + i) = w' (r'.lat + i)

theorem view_rec (s : Shape) (w : Nat → BitVec 64) (y : Copy) {m : Nat} (hm : m < s.records) :
    SameRec (s.view w y) w ((addRec s).on m) ((addRec s).on (m + y.2)) :=
  ⟨fun _ hi => view_head s w y hm hi, fun _ hi => view_lat s w y hm hi⟩

theorem const_below : ∀ r ∈ constRows cbase, ∀ i ∈ Dsig.Compiler.SlabCall.rowWords r, i < changesBase := by
  have e : changesBase = cbase + (constCount + 8) := rfl
  intro r hr i hi
  simp only [constRows, List.mem_append, List.mem_map, List.mem_range] at hr
  rcases hr with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;>
    simp [Dsig.Compiler.SlabCall.rowWords, Dsig.Compiler.SlabCall.linWords, SlabAndRow.eqLin, SlabLin.word, SlabLin.const, SlabLin.zero, wd, SlabLin.xor] at hi <;>
    omega

theorem const_view (s : Shape) (w : Nat → BitVec 64) (y : Copy) (h : ∀ r ∈ constRows cbase, r.Sat w) :
    ∀ r ∈ constRows cbase, r.Sat (s.view w y) := fun r hr =>
  (Dsig.Compiler.SlabCall.row_sat_congr fun i hi =>
    view_const s w y (Nat.lt_of_lt_of_le (const_below r hr i hi) (alignUp_ge _ _))).2 (h r hr)

/-- The root compressions of a record hold of a trace when they hold of another that has the same
constants and the same record. -/
theorem roots_congr {w w' : Nat → BitVec 64} {r r' : RecAt} (hc : ∀ v, v < constCount → w' (cbase + v) = w (cbase + v))
    (e : SameRec w' w r' r) (h : ∀ x ∈ sideRootInsts cbase (recPack r) r.lat, PInstSat w x) :
    ∀ x ∈ sideRootInsts cbase (recPack r') r'.lat, PInstSat w' x := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  have base := h _ (List.mem_map.2 ⟨t, ht, rfl⟩)
  have lt := List.mem_range.1 ht
  have hd : ∀ i, i < 13 → w' (recPack r' + i) = w (recPack r + i) := fun i hi => by
    have := e.head (33 + i) (by unfold headWords; omega)
    simpa [recPack, Nat.add_assoc] using this
  have hi : (LatticePack.pinst (fun k => recPack r' + k.val) (fun k => recPack r' + 4 + k.val) (cbase + t) (recPack r' + 12) (r'.lat + 8 * t)).1.map w' =
      (LatticePack.pinst (fun k => recPack r + k.val) (fun k => recPack r + 4 + k.val) (cbase + t) (recPack r + 12) (r.lat + 8 * t)).1.map w := by
    simp only [LatticePack.pinst, List.map_append, List.map_ofFn, List.map_cons, List.map_nil]
    congr 1
    · congr 1
      · congr 1; funext k; exact hd k.val (by omega)
      · congr 1; funext k
        have := hd (4 + k.val) (by omega)
        simpa [Nat.add_assoc] using this
    · rw [hc t (by unfold constCount; omega), hd 12 (by decide)]
  have ho : (LatticePack.pinst (fun k => recPack r' + k.val) (fun k => recPack r' + 4 + k.val) (cbase + t) (recPack r' + 12) (r'.lat + 8 * t)).2.map w' =
      (LatticePack.pinst (fun k => recPack r + k.val) (fun k => recPack r + 4 + k.val) (cbase + t) (recPack r + 12) (r.lat + 8 * t)).2.map w := by
    simp only [LatticePack.pinst, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have := e.lat (8 * t + j) (by have := List.mem_range.1 hj; unfold latWords; omega)
    simpa [Nat.add_assoc] using this
  unfold PInstSat at base ⊢
  exact (congrArg _ ho).trans (base.trans (congrArg _ (congrArg _ hi.symm)))

/-! ### Every copy's change -/

theorem copy_mem {xs : List Copies} {y : Copy} : y ∈ copiesOf xs ↔ y.1 ∈ xs ∧ y.2 < y.1.n := by
  simp only [copiesOf, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x, hx, k, hk, rfl⟩; exact ⟨hx, hk⟩
  · rintro ⟨hx, hk⟩; exact ⟨_, hx, _, hk, rfl⟩

theorem readRec_on (s : Shape) (m : Nat) : (readRec s).on m = (addRec s).on (s.adds + m) := RecAt.on_on _ _ _

theorem openRec_on (s : Shape) (m : Nat) : (openRec s).on m = (addRec s).on (s.adds + s.reads + m) := by
  rw [openRec, RecAt.on_on, readRec_on, Nat.add_assoc]

/-- The rows and calls of one bank, as the copies see them. -/
theorem copy_change (s : Shape) (hs : s.Ok) (w : Nat → BitVec 64) (hc : ∀ r ∈ constRows cbase, r.Sat w)
    (hf : ∀ r ∈ groupFixed s, r.Sat w) (hb : ∀ b ∈ groupBlocks s, ∀ r ∈ b.unrollAnd, r.Sat w)
    (hi : Dsig.Compiler.SlabCall.CallBlock.Sat ⟨Dsig.Compiler.SlabCall.arxCo 32 Blake3Arx.prog, groupCalls s⟩ w)
    (hr : Dsig.Compiler.SlabCall.CallBlock.Sat ⟨Dsig.Compiler.SlabCall.arxCoPacked Blake3Arx.prog, rootCalls s⟩ w) :
    ∀ y ∈ copiesOf (stepPlace s), ChangeOk (s.view w y) y.1.p := by
  intro y hy
  obtain ⟨hx, hk⟩ := copy_mem.1 hy
  obtain ⟨x, k⟩ := y
  simp only at hx hk
  have ok := step_ok s x hx
  obtain ⟨g, hg, P', O', a', b', ep, -⟩ := ok.one
  have rows : ∀ r ∈ changeRows x.p, r.Sat (s.view w (x, k)) := by
    by_cases n1 : x.n = 1
    · have k0 : k = 0 := by omega
      subst k0
      rw [Shape.view, shifted_zero]
      exact fun r hr => hf r (List.mem_flatMap.2 ⟨x, hx, by simp only [n1, ↓reduceIte]; exact hr⟩)
    · exact (copies_sat (s.stride x) x.n (changeRows x.p) w).1
        (hb _ (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simpa using n1⟩, rfl⟩)) k hk
  have insts : ∀ i ∈ changeInsts x.p, InstSat (s.view w (x, k)) i := by
    intro i hi'
    have := (copyCalls_sat _ (s.stride x) x.n (changeInsts x.p) w).1
      ((Dsig.Compiler.SlabCall.calls_flatMap _ _ _ w).1 hi x hx) k hk i hi'
    have e : ∀ l : List Nat, (l.map (s.view w (x, k))).map (·.setWidth 32) = l.map (Dsig.Compiler.SlabArx.low 32 (s.view w (x, k))) := fun l => by
      simp [Dsig.Compiler.SlabArx.low, Function.comp_def]
    show i.2.map (Dsig.Compiler.SlabArx.low 32 _) = Blake3Arx.prog.eval (i.1.map (Dsig.Compiler.SlabArx.low 32 _))
    rw [← e, ← e]
    exact this
  -- Record `m` of a run whose root compressions `rootFamilies` writes, as this copy sees it.
  have root : ∀ (m0 n m : Nat), m0 + n ≤ s.records → m + x.n ≤ n →
      Dsig.Compiler.SlabCall.CallBlock.Sat ⟨Dsig.Compiler.SlabCall.arxCoPacked Blake3Arx.prog, rootFamilies s ((addRec s).on m0) n⟩ w →
      ∀ i ∈ sideRootInsts cbase (recPack ((addRec s).on (m0 + m))) ((addRec s).on (m0 + m)).lat, PInstSat (s.view w (x, k)) i := by
    intro m0 n m le lm sat
    rw [rootFamilies, ite_eq_right (by omega)] at sat
    have sat := (strided_sat _ _ _ _ w).1 sat (m + k) (by omega)
    have e : SameRec (s.view w (x, k)) (s.view w (⟨x.p, x.n, 0⟩, m + k)) ((addRec s).on (m0 + m)) ((addRec s).on m0) := by
      have a := view_rec s w (x, k) (m := m0 + m) (by omega)
      have b := view_rec s w (⟨x.p, x.n, 0⟩, m + k) (m := m0) (by omega)
      rw [show m0 + m + k = m0 + (m + k) by omega] at a
      exact ⟨fun i hi => (a.head i hi).trans (b.head i hi).symm, fun i hi => (a.lat i hi).trans (b.lat i hi).symm⟩
    refine roots_congr (fun v hv => ?_) e fun i hi => (Dsig.Compiler.SlabCall.packed_eval _ (by decide) _ _).1 (sat i hi)
    have hb : cbase + v < headBase := by
      have : changesBase ≤ headBase := alignUp_ge _ _
      have : changesBase = cbase + constWords := rfl
      have : constWords = constCount + 8 := rfl
      omega
    rw [view_const s w _ hb, view_const s w _ hb]
  have hr := (Dsig.Compiler.SlabCall.calls_sat_append _ _ _ w).1 hr
  have wf := hs.changes g hg
  have rn : s.adds + s.reads + s.opens = s.records := rfl
  rw [ep] at rows insts ⊢
  refine changeRows_sound _ (const_view s w _ hc) g.1 wf P' O' a' b' rows insts (fun i hi' => ?_) (fun i hi' => ?_)
  · cases e : (placeOne g.1 P' O' a' b').old with
    | none => rw [e] at hi'; cases hi'
    | some z =>
      obtain ⟨l, r, b⟩ := z
      obtain ⟨m, rfl, le⟩ := ok.old l r b (by rw [ep]; exact e)
      rw [e] at hi'
      change i ∈ sideRootInsts cbase (recPack ((openRec s).on m)) ((openRec s).on m).lat at hi'
      rw [openRec_on] at hi'
      refine root (s.adds + s.reads) s.opens m (by omega) le ?_ i hi'
      have h2 := hr.2
      rwa [show openRec s = (addRec s).on (s.adds + s.reads) from by rw [← RecAt.on_zero (openRec s), openRec_on, Nat.add_zero]] at h2
  · cases e : (placeOne g.1 P' O' a' b').new with
    | none => rw [e] at hi'; cases hi'
    | some z =>
      obtain ⟨l, r, b⟩ := z
      obtain ⟨m, rfl, le⟩ := ok.new l r b (by rw [ep]; exact e)
      rw [e] at hi'
      change i ∈ sideRootInsts cbase (recPack ((addRec s).on m)) ((addRec s).on m).lat at hi'
      refine root 0 s.adds m (by omega) le ?_ i (by rwa [Nat.zero_add])
      rw [RecAt.on_zero]; exact hr.1

/-! ### The sums -/

theorem copyBlock_sound (dst src n : Nat) (w : Nat → BitVec 64)
    (h : ∀ r ∈ (copyBlock dst src n).unrollAnd, r.Sat w) : ∀ i, i < n → w (dst + i) = w (src + i) := by
  intro i hi
  have row := (UniformRowBlock.instAnd_sat _ i w _).1 (h _ (List.mem_flatMap.2
    ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨_, List.mem_singleton_self _, rfl⟩⟩))
  have e := (eqLin_sat_iff _ _ _).1 row
  rw [eval_word, eval_word, LatticePack.view_affine _ i w 0 dst 1 rfl,
    LatticePack.view_affine _ i w 1 src 1 rfl] at e
  simpa using e

/-- The lattice words one block adds: each sum is the one before it plus (or minus) its record. -/
theorem sumBlock_sound (add : Bool) (sum term n : Nat) (w : Nat → BitVec 64)
    (h : ∀ r ∈ (sumBlock add sum term n).unrollAnd, r.Sat w) (i : Nat) (hi : i < 1024) : ∀ k, k ≤ n →
    (coordOf w (sum + latWords * k, 1) i : Int) = ((coordOf w (sum, 1) i : Int) + (if add then 1 else -1) *
      ((List.range k).map fun j => (LatticePack.laneOf (w (term + latWords * j + i / 4)) (i % 4) : Int)).sum) % 65536
  | 0, _ => by
    have := laneOf_lt (w (accWord (sum, 1) (i / 4))) (i % 4)
    simp only [Nat.mul_zero, Nat.add_zero, List.range_zero, List.map_nil, List.sum_nil, Int.mul_zero, Int.add_zero, coordOf]
    omega
  | k + 1, hk => by
    have ih := sumBlock_sound add sum term n w h i hi k (by omega)
    have lt : latWords * k + i / 4 < latWords * n := by
      have := Nat.mul_le_mul_left latWords hk
      rw [Nat.mul_add_one] at this
      have : i / 4 < latWords := by unfold latWords; omega
      omega
    have tm := (UniformRowBlock.instAnd_sat (sumBlock add sum term n) (latWords * k + i / 4) w (LatticePack.laneRow add 0 1 2)).1
      (h _ (List.mem_flatMap.2 ⟨_, List.mem_range.2 lt, List.mem_map.2 ⟨_, List.mem_singleton_self _, rfl⟩⟩))
    have s := LatticePack.laneRow_sound add 0 1 2 _ tm (i % 4) (by omega)
    rw [LatticePack.view_affine _ _ w 2 (sum + latWords) 1 rfl, LatticePack.view_affine _ _ w 0 sum 1 rfl,
      LatticePack.view_affine _ _ w 1 term 1 rfl] at s
    simp only [coordOf, accWord, Nat.one_mul, Nat.mul_one] at s ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [show sum + latWords * (k + 1) + i / 4 = sum + latWords + (latWords * k + i / 4) by rw [Nat.mul_add_one]; omega, s,
      show sum + (latWords * k + i / 4) = sum + latWords * k + i / 4 by omega, ih,
      show term + (latWords * k + i / 4) = term + latWords * k + i / 4 by omega]
    cases add <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem zero_sum {α : Type} (l : List α) : (l.map fun _ => (0 : Int)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa using ih

/-- The sum of `f` over the records of one kind, group by group. -/
theorem kind_sum (f : RecAt → Int) (kind : Change → Nat) (at_ : Copies → Option RecAt) (base : RecAt → RecAt → RecAt → RecAt)
    (hb : ∀ P O a (g : Group), base (P.on (g.2 * g.1.reads)) (O.on (g.2 * g.1.opens)) (a.on (g.2 * g.1.adds)) =
      (base P O a).on (g.2 * kind g.1))
    (hk : ∀ P O a b (g : Group), (kind g.1 = 1 ∧ at_ (placeGroup g P O a b) = some (base P O a)) ∨
      (kind g.1 = 0 ∧ at_ (placeGroup g P O a b) = none)) :
    ∀ (gs : List Group) (P O a : RecAt) (b : Nat),
    ((copiesOf (place gs P O a b)).map fun y => ((at_ y.1).elim 0 fun r => f (r.on y.2))).sum =
      ((List.range (total kind gs)).map fun k => f ((base P O a).on k)).sum
  | [], _, _, _, _ => by simp [place, copiesOf, total]
  | g :: gs, P, O, a, b => by
    have ih := kind_sum f kind at_ base hb hk gs (P.on (g.2 * g.1.reads)) (O.on (g.2 * g.1.opens)) (a.on (g.2 * g.1.adds))
      ((placeGroup g P O a b).p.cvb + (placeGroup g P O a b).n * (placeGroup g P O a b).slot)
    rw [place, copiesOf, List.flatMap_cons, List.map_append, List.sum_append, ← copiesOf, ih, hb, total_cons, List.range_add,
      List.map_append, List.sum_append, List.map_map, List.map_map, (placeGroup_p g P O a b).2]
    congr 1
    · rcases hk P O a b g with ⟨k1, e⟩ | ⟨k0, e⟩
      · simp only [k1, Nat.mul_one, Function.comp_def, e, Option.elim]
      · simp only [k0, Nat.mul_zero, Function.comp_def, e, Option.elim]
        exact zero_sum _
    · simp only [Function.comp_def, RecAt.on_on]

/-- The record of a side. -/
def recOf? (x : Option Side) : Option RecAt := x.map (·.2.1)

theorem adds_sum (s : Shape) (f : RecAt → Int) :
    ((copiesOf (stepPlace s)).map fun y => ((recOf? y.1.p.new).elim 0 fun r => f (r.on y.2))).sum =
      ((List.range s.adds).map fun k => f ((addRec s).on k)).sum := by
  refine kind_sum f Change.adds (fun x => recOf? x.p.new) (fun _ _ a => a) (fun _ _ _ _ => rfl) (fun P O a b g => ?_) _ _ _ _ _
  obtain ⟨⟨b', e⟩, -⟩ := placeGroup_p g P O a b
  rw [e]
  cases h : g.1.new <;> simp [Change.adds, recOf?, placeOne, h]

theorem reads_sum (s : Shape) (f : RecAt → Int) :
    ((copiesOf (stepPlace s)).map fun y => (y.1.p.read.elim 0 fun r => f (r.on y.2))).sum =
      ((List.range s.reads).map fun k => f ((readRec s).on k)).sum := by
  refine kind_sum f Change.reads (fun x => x.p.read) (fun P _ _ => P) (fun _ _ _ _ => rfl) (fun P O a b g => ?_) _ _ _ _ _
  obtain ⟨⟨b', e⟩, -⟩ := placeGroup_p g P O a b
  rw [e]
  cases h : g.1.read <;> simp [Change.reads, placeOne, h]

theorem opens_sum (s : Shape) (f : RecAt → Int) :
    ((copiesOf (stepPlace s)).map fun y => ((recOf? y.1.p.old).elim 0 fun r => f (r.on y.2))).sum =
      ((List.range s.opens).map fun k => f ((openRec s).on k)).sum := by
  refine kind_sum f Change.opens (fun x => recOf? x.p.old) (fun _ O _ => O) (fun _ _ _ _ => rfl) (fun P O a b g => ?_) _ _ _ _ _
  obtain ⟨⟨b', e⟩, -⟩ := placeGroup_p g P O a b
  rw [e]
  cases h : g.1.read <;> cases h' : g.1.old <;> simp [Change.opens, recOf?, placeOne, h, h']

theorem readLat_view (s : Shape) (w : Nat → BitVec 64) (y : Copy) {m : Nat} (hm : m < s.records) (i : Nat) (hi : i < 1024) :
    readLat (s.view w y) ((addRec s).on m) i = readLat w (((addRec s).on m).on y.2) i := by
  unfold readLat
  rw [view_lat s w y hm (by unfold latWords; omega), RecAt.on_on]

theorem sum_map_sub {α : Type} (l : List α) (f g : α → Int) : (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_add {α : Type} (l : List α) (f g : α → Int) : (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- **The child's vector** is the parent's plus what every new side's record holds minus what every
removed one's does. -/
theorem sums_sound (s : Shape) (w : Nat → BitVec 64) (h : ∀ b ∈ sumBlocks s, ∀ r ∈ b.unrollAnd, r.Sat w) (i : Fin 1024) :
    (coordOf w (stepAcc s) i.val : Int) = ((coordOf w parentAccA i.val : Int) +
      ((copiesOf (stepPlace s)).map fun y =>
        (sideLat (s.view w y) y.1.p.new i.val : Int) - remLat (s.view w y) y.1.p i.val).sum) % 65536 := by
  have hi := i.isLt
  have h1 := h _ (List.mem_cons_self ..)
  have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h3 := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have start : coordOf w (sumBase s, 1) i.val = coordOf w parentAccA i.val := by
    simp only [coordOf, accWord, Nat.one_mul]
    rw [copyBlock_sound _ _ _ w h1 _ (by unfold latWords; omega)]
    simp [parentAccA]
  have a := sumBlock_sound true _ _ _ w h2 i.val hi s.adds (Nat.le_refl _)
  have b := sumBlock_sound false _ _ _ w h3 i.val hi (s.reads + s.opens) (Nat.le_refl _)
  rw [start] at a
  rw [show sumBase s + latWords * s.adds + latWords * (s.reads + s.opens) = sumBase s + latWords * s.records by
    unfold Shape.records; rw [Nat.add_assoc, ← Nat.mul_add, ← Nat.add_assoc s.adds], a] at b
  -- The records' values, copy by copy.
  have hn : ((copiesOf (stepPlace s)).map fun y => (sideLat (s.view w y) y.1.p.new i.val : Int)).sum =
      ((List.range s.adds).map fun k => (readLat w ((addRec s).on k) i.val : Int)).sum := by
    rw [← adds_sum s fun r => (readLat w r i.val : Int)]
    congr 1
    refine List.map_congr_left fun y hy => ?_
    obtain ⟨hx, hk⟩ := copy_mem.1 hy
    cases e : y.1.p.new with
    | none => rfl
    | some z =>
      obtain ⟨l, r, c⟩ := z
      obtain ⟨m, rfl, le⟩ := (step_ok s _ hx).new l r c e
      simp only [sideLat, recOf?, Option.map_some, Option.elim]
      rw [readLat_view s w y (by unfold Shape.records; unfold Shape.adds; omega) _ hi]
  have hr : ((copiesOf (stepPlace s)).map fun y => (remLat (s.view w y) y.1.p i.val : Int)).sum =
      ((List.range (s.reads + s.opens)).map fun k => (readLat w ((readRec s).on k) i.val : Int)).sum := by
    rw [List.range_add, List.map_append, List.sum_append, ← reads_sum s fun r => (readLat w r i.val : Int), List.map_map,
      show ((List.range s.opens).map ((fun k => (readLat w ((readRec s).on k) i.val : Int)) ∘ fun x => s.reads + x)) =
        (List.range s.opens).map fun k => (readLat w ((openRec s).on k) i.val : Int) from
        List.map_congr_left fun k _ => by simp only [Function.comp_apply, openRec, RecAt.on_on],
      ← opens_sum s fun r => (readLat w r i.val : Int), ← sum_map_add]
    congr 1
    refine List.map_congr_left fun y hy => ?_
    obtain ⟨hx, hk⟩ := copy_mem.1 hy
    have po := step_ok s _ hx
    cases e : y.1.p.read with
    | some r =>
      obtain ⟨m, rfl, le⟩ := po.read r e
      have no : y.1.p.old = none := by
        obtain ⟨g, _, P', O', a', b', ep, -⟩ := po.one
        rw [ep] at e ⊢
        have := (placeOne_read e).2
        have hread : g.1.read = true := by
          unfold Change.reads at this; split at this <;> simp_all
        simp [placeOne, hread]
      simp only [remLat, e, no, recOf?, Option.map_none, Option.elim, Int.add_zero]
      rw [readRec_on, readLat_view s w y (by unfold Shape.records; unfold Shape.reads; omega) _ hi]
    | none =>
      simp only [remLat, e, Option.elim, Int.zero_add]
      cases e' : y.1.p.old with
      | none => rfl
      | some z =>
        obtain ⟨l, r, c⟩ := z
        obtain ⟨m, rfl, le⟩ := po.old l r c e'
        simp only [sideLat, recOf?, Option.map_some]
        rw [openRec_on, readLat_view s w y (by unfold Shape.records; unfold Shape.opens; omega) _ hi]
  rw [sum_map_sub, hn, hr]
  simp only [↓reduceIte, Bool.false_eq_true] at b
  have e1 : ((List.range s.adds).map fun j => (LatticePack.laneOf (w ((addRec s).lat + latWords * j + i.val / 4)) (i.val % 4) : Int)) =
      (List.range s.adds).map fun k => (readLat w ((addRec s).on k) i.val : Int) := rfl
  have e2 : ((List.range (s.reads + s.opens)).map fun j => (LatticePack.laneOf (w ((readRec s).lat + latWords * j + i.val / 4)) (i.val % 4) : Int)) =
      (List.range (s.reads + s.opens)).map fun k => (readLat w ((readRec s).on k) i.val : Int) := rfl
  rw [e1, e2] at b
  show (coordOf w (sumBase s + latWords * s.records, 1) i.val : Int) = _
  rw [b]
  omega

/-! ### The order of the addresses -/

/-- The number bytes are, first byte highest. -/
def numB : List Nat → Nat
  | [] => 0
  | x :: xs => x * 256 ^ xs.length + numB xs

theorem numB_lt : ∀ (xs : List Nat), (∀ x ∈ xs, x < 256) → numB xs < 256 ^ xs.length
  | [], _ => by simp [numB]
  | x :: xs, h => by
    have ih := numB_lt xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    have := Nat.mul_le_mul_right (256 ^ xs.length) (show x + 1 ≤ 256 by omega)
    rw [numB, List.length_cons, Nat.pow_succ]
    rw [Nat.add_mul] at this
    omega

theorem numB_append (xs ys : List Nat) : numB (xs ++ ys) = numB xs * 256 ^ ys.length + numB ys := by
  induction xs with
  | nil => simp [numB]
  | cons x xs ih =>
    rw [List.cons_append, numB, ih, numB, List.length_append, Nat.pow_add, Nat.add_mul, Nat.mul_assoc]; omega

theorem numB_foldl (xs : List Nat) (a : Nat) : xs.foldl (fun a b => 256 * a + b) a = a * 256 ^ xs.length + numB xs := by
  induction xs generalizing a with
  | nil => simp [numB]
  | cons x xs ih =>
    rw [List.foldl_cons, ih, numB, List.length_cons, Nat.pow_succ, Nat.add_mul,
      show 256 * a * 256 ^ xs.length = a * (256 ^ xs.length * 256) by rw [Nat.mul_comm 256 a, Nat.mul_assoc, Nat.mul_comm 256]]
    omega

/-- Byte strings of one length are in the order of the numbers they are. -/
theorem lex_of_numB_lt : ∀ (xs ys : List UInt8), xs.length = ys.length →
    numB (xs.map UInt8.toNat) < numB (ys.map UInt8.toNat) → xs < ys
  | [], [], _, h => by simp [numB] at h
  | [], _ :: _, len, _ => by simp at len
  | _ :: _, [], len, _ => by simp at len
  | x :: xs, y :: ys, len, h => by
    have len' : xs.length = ys.length := by simpa using len
    have bx := numB_lt (xs.map UInt8.toNat) (by intro z hz; obtain ⟨u, _, rfl⟩ := List.mem_map.1 hz; exact u.toNat_lt)
    have by' := numB_lt (ys.map UInt8.toNat) (by intro z hz; obtain ⟨u, _, rfl⟩ := List.mem_map.1 hz; exact u.toNat_lt)
    simp only [List.map_cons, numB, List.length_map, len'] at h bx by'
    rcases Nat.lt_trichotomy x.toNat y.toNat with l | e | g
    · exact List.Lex.rel (UInt8.lt_iff_toNat_lt.2 l)
    · have e' : x = y := UInt8.toNat_inj.1 e
      subst e'
      exact List.Lex.cons (lex_of_numB_lt xs ys len' (by omega))
    · exfalso
      have := Nat.mul_le_mul_right (256 ^ ys.length) (show y.toNat + 1 ≤ x.toNat from g)
      rw [Nat.add_mul] at this
      omega

/-- The number four words are, first word highest. -/
def num4 (f : Nat → Nat) : Nat := D ((List.range 4).map f)

/-- A change's packed address is the number its address is. -/
theorem packed_num {w : Nat → BitVec 64} {p : Placed} (ok : ChangeOk w p) :
    num4 (fun j => (w (recKey p.sb + j)).toNat) = numB ((keyWords w p).map UInt8.toNat) := by
  have e : (keyWords w p).map UInt8.toNat = (List.range 32).map fun i => (w (p.sb + i)).toNat := by
    rw [keyWords, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    simp only [Function.comp_apply, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (ok.bytes i (List.mem_range.1 hi))
  have split : (List.range 32).map (fun i => (w (p.sb + i)).toNat) =
      ((List.range 8).map fun t => (w (p.sb + 8 * 0 + t)).toNat) ++ (((List.range 8).map fun t => (w (p.sb + 8 * 1 + t)).toNat) ++
        (((List.range 8).map fun t => (w (p.sb + 8 * 2 + t)).toNat) ++ ((List.range 8).map fun t => (w (p.sb + 8 * 3 + t)).toNat))) := by
    simp [show List.range 32 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] from rfl,
      show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  rw [e, split, numB_append, numB_append, numB_append]
  have q : ∀ j, j < 4 → (w (recKey p.sb + j)).toNat = numB ((List.range 8).map fun t => (w (p.sb + 8 * j + t)).toNat) := fun j hj => by
    rw [ok.packed j hj, numB_foldl]; simp
  rw [← q 0 (by decide), ← q 1 (by decide), ← q 2 (by decide), ← q 3 (by decide)]
  simp only [num4, show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, BankStep.D_cons, D, List.length_cons,
    List.length_nil, List.length_append, List.length_map, List.length_range]
  simp only [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  omega

theorem below_sound {w : Nat → BitVec 64} {x y c : Nat} (h : ∀ r ∈ belowRows x y c, r.Sat w) :
    num4 (fun j => (w (x + j)).toNat) < num4 (fun j => (w (y + j)).toNat) := by
  have chain := ltRows_sound w ((List.range 4).map fun j => (wd (x + j), wd (y + j))) c (by simp)
    (fun r hr => h r (List.mem_append_left _ hr))
  have top := (eqLin_sat_iff w _ _).1 (h _ (List.mem_append_right _ (List.mem_singleton_self _)))
  rw [eval_sr63, eval_const] at top
  rw [top] at chain
  have lt := chain.1 rfl
  simpa only [num4, List.map_map, Function.comp_def, eval_word] using lt

/-- Copy `m` of the step holds its packed address where `keyWordsAt` says. -/
theorem keyWordsAt_get (s : Shape) (hs : s.Ok) (w : Nat → BitVec 64) (m : Nat) (hm : m < (copiesOf (stepPlace s)).length) (j : Nat) (hj : j < 4) :
    w ((keyWordsAt s).toArray.getD m 0 + j) =
      s.view w ((copiesOf (stepPlace s)).getD m default) (recKey ((copiesOf (stepPlace s)).getD m default).1.p.sb + j) := by
  have e : keyWordsAt s = (copiesOf (stepPlace s)).map fun y => recKey y.1.p.sb + headWords * y.2 := by
    simp [keyWordsAt, copiesOf, List.map_flatMap, Function.comp_def]
  have hy : (copiesOf (stepPlace s)).getD m default = (copiesOf (stepPlace s))[m] := by
    simp [List.getD, List.getElem?_eq_getElem hm]
  have mem := List.getElem_mem hm
  rw [hy, show (keyWordsAt s).toArray.getD m 0 = recKey (copiesOf (stepPlace s))[m].1.p.sb + headWords * (copiesOf (stepPlace s))[m].2 by
    simp [e, hm]]
  generalize (copiesOf (stepPlace s))[m] = y at mem ⊢
  obtain ⟨hx, hk⟩ := copy_mem.1 mem
  -- The change's address is a record's.
  obtain ⟨m', hm', esb⟩ : ∃ m', m' + y.1.n ≤ s.records ∧ y.1.p.sb = ((addRec s).on m').head := by
    have po := step_ok s _ hx
    obtain ⟨g, hg, P', O', a', b', ep, -⟩ := po.one
    have wf := hs.changes g hg
    have u : s.records = s.adds + s.reads + s.opens := rfl
    have ur : s.reads = total Change.reads s.groups := rfl
    have ua : s.adds = total Change.adds s.groups := rfl
    have uo : s.opens = total Change.opens s.groups := rfl
    cases cn : g.1.new with
    | some l =>
      obtain ⟨m', e', le⟩ := po.new l a' _ (by rw [ep]; simp only [placeOne, cn, Option.map_some]; rfl)
      exact ⟨m', by omega, by rw [ep, ← e']; simp [placeOne, cn]⟩
    | none =>
      cases cr : g.1.read with
      | true =>
        obtain ⟨m', e', le⟩ := po.read P' (by rw [ep]; simp [placeOne, cr])
        rw [readRec_on] at e'
        exact ⟨s.adds + m', by omega, by rw [ep, ← e']; simp [placeOne, cn, cr]⟩
      | false =>
        obtain ⟨l, co⟩ := Option.ne_none_iff_exists'.1 (wf.present.resolve_right (fun h => h cn))
        obtain ⟨m', e', le⟩ := po.old l O' _ (by rw [ep]; simp only [placeOne, cr, co, Bool.false_eq_true, ↓reduceIte]; rfl)
        rw [openRec_on] at e'
        exact ⟨s.adds + s.reads + m', by omega, by rw [ep, ← e']; simp [placeOne, cn, cr]⟩
  rw [esb]
  have v := view_head s w y (m := m') (i := 50 + j) (by omega) (by unfold headWords; omega)
  simp only [recKey, RecAt.on, Nat.mul_add] at v ⊢
  rw [show (addRec s).head + headWords * m' + 50 + j = (addRec s).head + headWords * m' + (50 + j) by omega, v]
  congr 1; omega

theorem copies_length (s : Shape) : (copiesOf (stepPlace s)).length = s.count := by
  have : ∀ (gs : List Group) (P O a : RecAt) (b : Nat), (copiesOf (place gs P O a b)).length = total (fun _ => 1) gs := by
    intro gs
    induction gs with
    | nil => intros; rfl
    | cons g gs ih =>
      intro P O a b
      rw [place, copiesOf, List.flatMap_cons, List.length_append, ← copiesOf, ih, total_cons, List.length_map, List.length_range,
        (placeGroup_p g P O a b).2, Nat.mul_one]
  exact this _ _ _ _ _

/-- A list with as many members as a list without repeats, holding each of them, is its permutation. -/
theorem perm_of_covers : ∀ (r l : List Nat), r.Nodup → (∀ x ∈ r, x ∈ l) → l.length = r.length → l.Perm r
  | [], l, _, _, len => by rw [List.eq_nil_of_length_eq_zero len]
  | x :: r, l, nd, cov, len => by
    obtain ⟨nx, nr⟩ := List.nodup_cons.1 nd
    have hx := cov x List.mem_cons_self
    refine (List.perm_cons_erase hx).trans (List.Perm.cons x (perm_of_covers r _ nr (fun y hy => ?_) ?_))
    · exact (List.mem_erase_of_ne (by rintro rfl; exact nx hy)).2 (cov y (List.mem_cons_of_mem _ hy))
    · rw [List.length_erase_of_mem hx, len]; simp

theorem range_getD {α : Type} (l : List α) (d : α) : (List.range l.length).map (fun m => l.getD m d) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD, List.getElem?_eq_getElem h2]

theorem perm_sum {l l' : List Int} (h : l.Perm l') : l.sum = l'.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

/-- **The changes in address order are the changes**, each once. -/
theorem ordered_perm (s : Shape) (hs : s.Ok) : s.ordered.Perm (copiesOf (stepPlace s)) := by
  have p := perm_of_covers (List.range s.count) s.order List.nodup_range (fun m hm => hs.covers m (List.mem_range.1 hm))
    (by rw [hs.length, List.length_range])
  have := p.map fun m => (copiesOf (stepPlace s)).getD m default
  rwa [← copies_length s, range_getD] at this

/-- **Addresses increase strictly in the shape's order.** -/
theorem ordered_keys (s : Shape) (hs : s.Ok) (w : Nat → BitVec 64) (ok : ∀ y ∈ copiesOf (stepPlace s), ChangeOk (s.view w y) y.1.p)
    (hr : ∀ r ∈ sortRows s, r.Sat w) (hb : ∀ r ∈ (sortBlock s).unrollAnd, r.Sat w) :
    s.ordered.Pairwise fun y z => keyWords (s.view w y) y.1.p < keyWords (s.view w z) z.1.p := by
  let N := fun i => num4 fun j => (w (sortBase s + 4 * i + j)).toNat
  have step : ∀ i, i + 1 < s.count → N i < N (i + 1) := by
    intro i hi
    have := (copies_sat (fun _ => 4) (s.count - 1) _ w).1 hb i (by omega)
    have lt := below_sound this
    simp only [shifted] at lt
    have e : ∀ c d, (∀ j, c + j + i * 4 = d + j) → num4 (fun j => (w (c + j + i * 4)).toNat) = num4 fun j => (w (d + j)).toNat :=
      fun c d h => by simp only [h]
    rw [e (sortBase s) (sortBase s + 4 * i) (fun j => by omega), e (sortBase s + 4) (sortBase s + 4 * (i + 1)) (fun j => by omega)] at lt
    exact lt
  have mono : ∀ d i, i + d + 1 < s.count → N i < N (i + d + 1) := by
    intro d
    induction d with
    | zero => intro i hi; exact step i hi
    | succ d ih => intro i hi; exact Nat.lt_trans (ih i (by omega)) (step (i + d + 1) hi)
  have len : s.ordered.length = s.count := by rw [Shape.ordered, List.length_map, hs.length]
  have at_ : ∀ i (hi : i < s.ordered.length), s.ordered[i] ∈ copiesOf (stepPlace s) ∧
      N i = numB ((keyWords (s.view w s.ordered[i]) s.ordered[i].1.p).map UInt8.toNat) := by
    intro i hi
    have mem := (ordered_perm s hs).mem_iff.1 (List.getElem_mem hi)
    refine ⟨mem, ?_⟩
    rw [← packed_num (ok _ mem)]
    have hio : i < s.order.length := by rw [hs.length, ← len]; exact hi
    have ho : s.ordered[i] = (copiesOf (stepPlace s)).getD s.order[i] default := by simp [Shape.ordered]
    have hm : s.order[i] < (copiesOf (stepPlace s)).length := by
      rw [copies_length]
      have p := perm_of_covers (List.range s.count) s.order List.nodup_range (fun m hm => hs.covers m (List.mem_range.1 hm))
        (by rw [hs.length, List.length_range])
      exact List.mem_range.1 (p.mem_iff.1 (List.getElem_mem hio))
    rw [ho]
    simp only [N, num4]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    rw [← keyWordsAt_get s hs w _ hm j (List.mem_range.1 hj)]
    have row := (eqLin_sat_iff w _ _).1 (hr _ (List.mem_flatMap.2 ⟨(s.order[i], i),
      List.mem_iff_getElem.2 ⟨i, by simpa using hio, by simp⟩, List.mem_map.2 ⟨j, hj, rfl⟩⟩))
    rw [eval_word, eval_word] at row
    rw [row]
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  refine lex_of_numB_lt _ _ (by simp [keyWords]) ?_
  rw [← (at_ i hi).2, ← (at_ j hj).2]
  have := mono (j - i - 1) i (by omega)
  rwa [show i + (j - i - 1) + 1 = j by omega] at this

/-! ## The circuit -/

open Dsig.Compiler.SlabCall (ofArxBlock ofArxBlock_sat) in
/-- **What the emitted circuit of one bank says.** On every satisfying trace `w`, with every copy `y`
of a change seen through `s.view w y`: each change holds what `ChangeOk` says (openings of the images
of its lengths whose last chunks are open and hold the change's address as their last 32 bytes, a
pair's two openings sharing every closed chaining value and having different outputs, its records);
in the shape's order the changes are the shape's, once each, and their addresses increase strictly;
the child's coordinates are the parent's plus the lattice hash of every new opening's output minus
that of every old one's, modulo `2^16`; and the output is `SHA-256(SHA-256(inner) ‖ child vector)`. -/
theorem stepCircuit_sound (s : Shape) (hs : s.Ok) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (h : (stepCircuit s).Sat pubIo w) :
    (∀ y ∈ s.ordered, ChangeOk (s.view w y) y.1.p) ∧
    (s.ordered.Pairwise fun y z => keyWords (s.view w y) y.1.p < keyWords (s.view w z) z.1.p) ∧
    (∀ i : Fin 1024, (coordOf w (stepAcc s) i.val : Int) = ((coordOf w parentAccA i.val : Int) +
      (s.ordered.map fun y => latOpt (y.1.p.newSide (s.view w y)) i - oldLat (s.view w y) y.1.p i).sum) % 65536) ∧
    PanZk.Passkey.digestBytes (BankSlab.digestOf 0 w) =
      PanZk.Passkey.sha256 (PanZk.Passkey.sha256 (BankSlab.innerOf w 0) ++
        BankSlab.serialize (laneRaw w (stepAcc s))) := by
  have rows : ∀ r ∈ (stepCircuit s).base.andRows, r.Sat w := fun r hr =>
    h.1.2.2.1 r (List.mem_append_right _ hr)
  have blks : ∀ b ∈ (stepCircuit s).base.blocks, ∀ r ∈ b.unrollAnd, r.Sat w := fun b hb r hr =>
    h.1.2.2.1 r (List.mem_append_left _ (List.mem_flatMap.2 ⟨b, hb, hr⟩))
  have own := nonempty_sat (w := w) (bs := groupBlocks s ++ sumBlocks s ++ [sortBlock s]) fun b hb => blks b (List.mem_append_left _ hb)
  have last := fun b hb => blks b (List.mem_append_right _ hb)
  simp only [stepCircuit, List.mem_append] at rows own
  have ok := copy_change s hs w (fun r hr => rows r (.inl (.inl (.inl (.inl hr)))))
    (fun r hr => rows r (.inl (.inl (.inl (.inr hr))))) (fun b hb => own b (.inl (.inl hb)))
    (h.2 _ (List.mem_cons_self ..))
    (h.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))))
  have perm := ordered_perm s hs
  refine ⟨fun y hy => ok y (perm.mem_iff.1 hy), ?_, fun i => ?_, ?_⟩
  · exact ordered_keys s hs w ok (fun r hr => rows r (.inl (.inl (.inr hr))))
      (own _ (.inr (List.mem_singleton_self _)))
  · rw [sums_sound s w (fun b hb => own b (.inl (.inr hb))) i]
    congr 2
    rw [perm_sum (perm.map _)]
    congr 1
    refine List.map_congr_left fun y hy => ?_
    rw [(ok y hy).sums i |>.1, (ok y hy).sums i |>.2]
  · exact BankStep.laneBankRows_sound _ 0 w
      (BankStep.bankRows_sat (stepAcc s) w (fun r hr => rows r (.inl (.inr hr)))
        (last _ (List.mem_cons_self ..)))
      (fun x hx => (ofArxBlock_sat _ w).1 (h.2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) x
        (List.mem_append_left _ hx))

open Dsig.Compiler.SlabCall (ofArxBlock ofArxBlock_sat) in
/-- **The circuit opens its parent**, as `BankStep.stepCircuit_opens`. -/
theorem stepCircuit_opens_at (s : Shape) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : (stepCircuit s).Sat pubIo w) :
    (BankSlab.innerOf w 0).take 32 =
      PanZk.Passkey.sha256 (BankStep.openInnerAt (openBase s) w ++ BankSlab.serialize (laneRaw w parentAccA)) :=
  BankStep.openRowsAt_sound_at (openBase s) w
    (BankStep.openRowsAt_sat _ w (fun r hr => h.1.2.2.1 r (List.mem_append_right _ (List.mem_append_right _ hr)))
      (fun r hr => h.1.2.2.1 r (List.mem_append_left _ (List.mem_flatMap.2 ⟨_,
        List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), hr⟩))))
    (fun x hx => (ofArxBlock_sat _ w).1 (h.2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) x
      (List.mem_append_right _ hx))

theorem stepCircuit_opens (s : Shape) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : (stepCircuit s).Sat pubIo w) :
    ∃ x : Bytes, x.length = 32 ∧ (BankSlab.innerOf w 0).take 32 =
      PanZk.Passkey.sha256 (x ++ BankSlab.serialize (laneRaw w parentAccA)) :=
  ⟨BankStep.openInnerAt (openBase s) w, BankStep.openInnerAt_length _ w, stepCircuit_opens_at s pubIo w h⟩

/-! ### What a copy's records are -/

/-- What a copy sees as its read record is one of the step's read records. -/
theorem copy_read {s : Shape} {w : Nat → BitVec 64} {y : Copy} (hy : y ∈ copiesOf (stepPlace s)) {r : RecAt} (e : y.1.p.read = some r) :
    ∃ k, k < s.reads ∧ SameRec (s.view w y) w r ((readRec s).on k) := by
  obtain ⟨hx, hk⟩ := copy_mem.1 hy
  obtain ⟨m, rfl, le⟩ := (step_ok s _ hx).read r e
  have u : s.records = s.adds + s.reads + s.opens := rfl
  have ur : s.reads = total Change.reads s.groups := rfl
  refine ⟨m + y.2, by omega, ?_⟩
  rw [readRec_on, readRec_on, ← Nat.add_assoc]
  exact view_rec s w y (by omega)

/-- Every added record is the new side's record of some copy, as that copy sees it. -/
theorem copy_added {s : Shape} {w : Nat → BitVec 64} {j : Nat} (hj : j < s.adds) :
    ∃ y ∈ copiesOf (stepPlace s), ∃ l b, y.1.p.new = some (l, y.1.p.arec, b) ∧
      SameRec (s.view w y) w y.1.p.arec ((addRec s).on j) := by
  have find : ∀ (gs : List Group) (P O a : RecAt) (b j : Nat), j < total Change.adds gs →
      ∃ x ∈ place gs P O a b, ∃ k, k < x.n ∧ ∃ l c, x.p.new = some (l, x.p.arec, c) ∧ x.p.arec.on k = a.on j := by
    intro gs
    induction gs with
    | nil => intro _ _ _ _ j hj; simp [total] at hj
    | cons g gs ih =>
      intro P O a b j hj
      rw [total_cons] at hj
      obtain ⟨⟨b', e⟩, en⟩ := placeGroup_p g P O a b
      by_cases h : j < g.2 * g.1.adds
      · cases cn : g.1.new with
        | none => simp [Change.adds, cn] at h
        | some l =>
          simp only [Change.adds, cn, Option.isSome_some, ↓reduceIte, Nat.mul_one] at h
          obtain ⟨nb, hn⟩ : ∃ nb, (placeOne g.1 P O a b').new = g.1.new.map fun l => (l, a, nb) := ⟨_, rfl⟩
          exact ⟨_, List.mem_cons_self, j, by rw [en]; exact h, l, nb, by rw [e, hn, cn]; rfl, by rw [e]; rfl⟩
      · obtain ⟨x, hx, k, hk, l, c, en', er⟩ := ih (P.on (g.2 * g.1.reads)) (O.on (g.2 * g.1.opens)) (a.on (g.2 * g.1.adds)) _
          (j - g.2 * g.1.adds) (by omega)
        refine ⟨x, List.mem_cons_of_mem _ hx, k, hk, l, c, en', ?_⟩
        rw [er, RecAt.on_on]
        congr 1; omega
  obtain ⟨x, hx, k, hk, l, c, en, er⟩ := find s.groups (readRec s) (openRec s) (addRec s) (bodyBase s) j hj
  refine ⟨(x, k), copy_mem.2 ⟨hx, hk⟩, l, c, en, ?_⟩
  obtain ⟨m, em, le⟩ := (step_ok s x hx).new l _ c en
  have v := view_rec s w (x, k) (m := m) (by
    have u : s.records = s.adds + s.reads + s.opens := rfl
    have ua : s.adds = total Change.adds s.groups := rfl
    omega)
  rw [← RecAt.on_on, ← em, er] at v
  exact v

end PanZk.Solana.BankOpen
