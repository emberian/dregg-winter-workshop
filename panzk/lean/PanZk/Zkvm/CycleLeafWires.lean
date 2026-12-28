-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleLeafRows
import PanZk.Zkvm.TransparentOpeningNative
import Dsig.Sheetpan.Gen

/-! # What ties a leaf's cells to the proof it checks

`CycleLeafRows` makes the rows of a verifier's programs over cells that hold the streams' values. This file wires those cells:

* stream 0, the absorbed words, and stream 1, the drawn ones: `events`, what the leaf's transcript replays, each word from the
  first cell that holds it. A word that another cell holds too is linked to the first, and a public word that is in a cell is pinned there.
* stream 3, the trees' sponges: a message word in a cell is the word that the Keccak instance of its block takes in, and a
  digest word the word that the instance leaves. The instances are the nodes' one after another, then each tree's leaves, block by
  block, a query each; the padding, the domain byte and the capacity are word rows.
* stream 4, the columns of the 64 values the opening absorbs: six levels of swaps a limb, in words of the leaf's own.
* stream 2, what a program takes as given: nothing ties it. A value that is one bit is a word and not a cell.
* stream 5, words of stream 3 alone: a word, read as an element of `GF(2^64)`, or a cell whose other words are linked to zero.

Piece-local segment 0 is the leaf's rows, 1 the Keccak table (`2^14` instances of 32 words, then their outputs), 2 the program's
words, and 3 more rows, of a quarter of the first's slots, for the programs that the first has no room for. A word that programs of both
read is linked. An *address* is a word of segment 0, or of segment 3 and then `2^20` more. Parameter 0 is the first instance the leaf may use, and parameters `1 + i` are where the program has the words of its state. -/

namespace PanZk.Zkvm.CycleLeafWires

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.CycleLeafRows
open PanZk.Zkvm.TransparentSheetpan (litRegion ceilLog2)
open PanZk.Zkvm.BinExtVole (limbOf)
open Dsig.BinField Dsig.Sheetpan Dsig.Sheetpan.Gen

set_option autoImplicit false

/-- What a leaf checks of a transparent proof over `GF(2^320)`, as `TransparentMachine.Child` says it of one over `GF(2^192)`. -/
structure Child where
  progs : List (List (VOp bin320))
  calls : List (Nat × Bool)
  sponges : List (List Nat × Nat)
  aliases : List (Option Nat)
  /-- The absorbed word the opening's 64 values start at. -/
  lanes : Nat
  /-- Pairs of absorbed words that are equal. -/
  wiring : List (Nat × Nat)
  /-- The absorbed words that are the leaf's state. -/
  stated : List Nat
  /-- Leaves a query opens: the trees. -/
  trees : Nat
  /-- The offsets of stream 2 at which a value is one word and four zeros: the bits. -/
  bits : List Nat := []

/-- The variables of the slots: `2^17` cells of eight words. -/
def slotVars : Nat := 17
def wordVars : Nat := slotVars + 3
/-- The slots of the second segment, and the address of its first word. -/
def moreVars : Nat := slotVars - 2
def more : Nat := 2 ^ wordVars
/-- Keccak instances of the table, and words of one. -/
def instances : Nat := 2 ^ 14
def rate : Nat := 17

inductive Ev where
  /-- Absorb `n` words of the rows' segment from `base` on. -/
  | absorb (base n : Nat)
  | word (w : BitVec 64)
  /-- Draw `n` words to `base`. -/
  | draw (base n : Nat)
  /-- The call ends and nothing is drawn. -/
  | close
  deriving Repr, Inhabited

/-- A word of stream 3 in the Keccak table: an instance, a lane of its state, and whether the instance takes it in, takes it in over
what the block before left, or leaves it. -/
inductive Side where | first | next | out
  deriving Repr, DecidableEq, Inhabited
structure Place3 where
  inst : Nat
  lane : Nat
  side : Side
  deriving Repr, Inhabited

/-- A sponge's words in stream 3, its domain byte, and its instances: the first, and how far on the next block's is. -/
structure Sponge where
  at_ : Nat
  words : Nat
  dom : Nat
  inst : Nat
  stride : Nat
  deriving Repr, Inhabited

/-- The sponges with their instances, the nodes' count, and of each tree the first instance and the words of a leaf. -/
def spongesOf (c : Child) : Array Sponge × Nat × Array (Nat × Nat) := Id.run do
  let sp := c.sponges.toArray
  let nodes := (sp.filter (·.2 == 0x1B)).size
  let leaves := sp.filter (·.2 != 0x1B)
  let q := leaves.size / max c.trees 1
  let mut firsts : Array (Nat × Nat) := #[]
  let mut at_ := nodes
  for s in [:c.trees] do
    let n := (leaves.getD s default).1.sum
    firsts := firsts.push (at_, n)
    at_ := at_ + (n / rate + 1) * q
  let mut out := #[]
  let mut word := 0
  let mut node := 0
  let mut leaf := 0
  for (blocks, dom) in sp do
    let n := blocks.sum
    if dom == 0x1B then
      out := out.push ⟨word, n, dom, node, 0⟩
      node := node + 1
    else
      out := out.push ⟨word, n, dom, (firsts.getD (leaf % c.trees) default).1 + leaf / c.trees, q⟩
      leaf := leaf + 1
    word := word + n + rate
  return (out, nodes, firsts)

/-- Every word of stream 3 in the table. -/
def places3 (sps : Array Sponge) : Array Place3 := Id.run do
  let mut out := #[]
  for s in sps do
    for j in [:s.words] do
      out := out.push ⟨s.inst + j / rate * s.stride, j % rate, if j < rate then .first else .next⟩
    for j in [:rate] do
      out := out.push ⟨s.inst + s.words / rate * s.stride, j, .out⟩
  return out

/-! ## The word rows -/

def wterm (w : Nat) (op : Nat := 0) : TWTerm := { word := .lit w, op := .lit op }
def wlin (ts : List TWTerm) (c : Nat := 0) : TWLin := { terms := ts.foldr (fun t r => .app (.one t) r) .nil, const := .lit c }

/-- `(a & b) ⊕ c ⊕ dst = 0` in the one lane. -/
def wrow (a b c : TWLin) (dst : Nat) : TWRow :=
  { start := 0, count := 1, a, b, c := { c with terms := .app (.one (wterm dst)) c.terms }, dst := some 0 }

/-- Word `w` is `x`. -/
def pin (w x : Nat) : TWRow := { start := 0, count := 1, c := wlin [wterm w] x }

/-- The words of the 64 columns of the 64 words `xs`: bit `u` of column `b` is bit `b` of word `u`. The words from `at_` on are the
levels': 32 differences and 64 words a level. -/
def transpose (xs : Array Nat) (at_ : Nat) : Array TWRow × Array Nat := Id.run do
  let mut rows := #[]
  let mut cur := xs
  let mut free := at_
  for level in [:6] do
    let s := 2 ^ (5 - level)
    -- The columns whose bit `s` is zero.
    let mask := ((List.range 64).filter fun b => !b.testBit (5 - level)).foldl (fun m b => m + 2 ^ b) 0
    let mut next := cur
    for i in [:64] do
      unless i.testBit (5 - level) do
        let (x, y, t) := (cur.getD i 0, cur.getD (i + s) 0, free)
        rows := rows.push (wrow (wlin [wterm x (2 + 256 * s), wterm y]) (wlin [] mask) {} t)
        rows := rows.push (wrow {} {} (wlin [wterm x, wterm t (1 + 256 * s)]) (free + 1))
        rows := rows.push (wrow {} {} (wlin [wterm y, wterm t]) (free + 2))
        next := (next.set! i (free + 1)).set! (i + s) (free + 2)
        free := free + 3
    cur := next
  return (rows, cur)

def transposeWords : Nat := 6 * 32 * 3

/-! ## The leaf -/

structure Leaf where
  piece : Tmpl
  events : Array Ev
  /-- For the witness: words of the segment from the first number on are those of a stream from an offset on, as many as the last says. -/
  fills : Array (Nat × Nat × Nat × Nat)
  sponges : Array Sponge
  /-- Slots of the two segments. -/
  slots : Nat × Nat
  rows : Nat
  instances : Nat
  links : Nat
  wordRows : Nat

def balanced {α : Type} (xs : Array α) : Many α := Id.run do
  let mut level := xs.map Many.one
  for _ in [:xs.size] do
    if level.size ≤ 1 then break
    level := (Array.range ((level.size + 1) / 2)).map fun i =>
      if 2 * i + 1 < level.size then Many.app (level.getD (2 * i) .nil) (level.getD (2 * i + 1) .nil) else level.getD (2 * i) .nil
  return level.getD 0 .nil

/-- Words of two segments that are equal, 256 pairs a rule. -/
def linkRules (srcSeg : Nat) (srcBase : Ex) (dstSeg : Nat) (dstBase : Ex) (pairs : Array (Ex × Ex)) : Array TItem :=
  (Array.range ((pairs.size + 255) / 256)).map fun i =>
    .link { srcSeg := .lit srcSeg, srcBase, dstSeg := .lit dstSeg, dstBase, copy := false,
            pairs := balanced (pairs.extract (256 * i) (256 * i + 256)) }

def wregion (seg vars : Nat) (rows : Array TWRow) : Array TItem :=
  if rows.isEmpty then #[] else #[.word { seg := .lit seg, laneVars := 0, wordVars := .lit vars, rows := balanced rows }]

/-- The segment of an address, and the word there. -/
def segOf (a : Nat) : Nat := if a < more then 0 else 3
def wordOf (a : Nat) : Nat := a % more

/-- Links from addresses to addresses, or to what `dst` says of the second number. -/
def linkAll (pairs : Array (Nat × Nat)) (dst : Option (Nat × Ex × (Nat → Ex))) : Array TItem :=
  match dst with
  | some (seg, base, at_) => #[0, 3].flatMap fun s =>
      linkRules s 0 seg base ((pairs.filter (segOf ·.1 == s)).map fun (a, b) => (.lit (wordOf a), at_ b))
  | none => #[(0, 0), (0, 3), (3, 0), (3, 3)].flatMap fun (s, t) =>
      linkRules s 0 t 0 ((pairs.filter fun p => segOf p.1 == s && segOf p.2 == t).map fun (a, b) => (.lit (wordOf a), .lit (wordOf b)))

/-- The programs for the two segments: the longest first, each into the first where it fits below `room` cells. -/
def split (room : Nat) (progs : List (List (VOp bin320))) : List (List (VOp bin320)) × List (List (VOp bin320)) :=
  let sized := (progs.zip (cellsOf progs)).toArray.qsort fun a b => a.2 > b.2
  let r := sized.foldl (fun (acc : Nat × List (List (VOp bin320)) × List (List (VOp bin320))) (p, n) =>
    if acc.1 + n ≤ room then (acc.1 + n, p :: acc.2.1, acc.2.2) else (acc.1, acc.2.1, p :: acc.2.2)) (0, [], [])
  (r.2.1.reverse, r.2.2.reverse)

/-- The padding and capacity of the sponges: word `n` of a last block has the domain byte and word 16 the closing bit, and the rest from
word 17 on, or from `n` on in a last block, is zero in a first block and what the block before left in another. -/
def padRows (nodes : Nat) (nodeWords : Nat) (leaves : Array (Nat × Nat)) (q : Nat) : Array TWRow := Id.run do
  let start (i : Nat) : Ex := .add (.param 0) (.lit i)
  let pad (n dom j : Nat) : Nat := (if j = n then dom else 0) ^^^ (if j = 16 then 2 ^ 63 else 0)
  let mut rows := #[]
  if 0 < nodes then
    for j in [nodeWords:25] do
      rows := rows.push { start := start 0, count := .lit nodes, c := wlin [wterm j] (pad nodeWords 0x1B j) }
  for (at_, n) in leaves do
    let last := n / rate
    for b in [:last + 1] do
      for j in [if b = last then n % rate else rate:25] do
        let prev : List TWTerm := if b = 0 then [] else [{ word := .lit j, lane := .shift (.lit instances) (.lit q) }]
        rows := rows.push { start := start (at_ + b * q), count := .lit q, c := wlin (wterm j :: prev) (if b = last then pad (n % rate) 0x1A j else 0) }
  return rows

/-- The leaf of `c` with programs of up to `room` cells in the first segment, counted before any word is packed. -/
def leafWith (room : Nat) (c : Child) : Except String Leaf := do
  let (sps, nodes, leaves) := spongesOf c
  let p3 := places3 sps
  let queries := (sps.size - nodes) / max c.trees 1
  let aliases := c.aliases.toArray
  -- Slot 0 is zero. After it: the words of stream 3 read alone, eight a slot; the columns' words; the cells.
  let alone (o : Nat) : Option Nat :=
    if (List.range' 1 4).all fun k => (aliases.getD (o + k) none).isNone then aliases.getD o none else none
  let mut singles : Std.HashMap Nat Nat := {}
  for i in [:aliases.size / 5] do
    if let some x := alone (5 * i) then
      unless singles.contains x do singles := singles.insert x (8 + singles.size)
  -- A bit is a word in each segment whose programs read it.
  let (here, there) := split room c.progs
  let given : Std.HashSet Nat := c.bits.foldl (·.insert ·) {}
  let bitsOf (progs : List (List (VOp bin320))) (at_ : Nat) : Std.HashMap Nat Nat :=
    progs.foldl (fun m p => p.foldl (fun m op => match op with
      | .input 2 off => if given.contains off && !m.contains off then m.insert off (at_ + m.size) else m
      | _ => m) m) {}
  let bits := bitsOf here (8 + singles.size)
  let colsAt := (8 + singles.size + bits.size + 7) / 8 * 8
  let base := (colsAt + 5 * transposeWords + 7) / 8
  -- The columns' words do not depend on where the lanes are.
  let finals := (Array.range 5).map fun l => (transpose (Array.replicate 64 0) (colsAt + l * transposeWords)).2
  let column (k : Nat) : Atom := let w := (finals.getD (k / 64) #[]).getD (k % 64) 0; ⟨w / 8, some (w % 8)⟩
  let place (s off : Nat) : Option Atom :=
    if s = 4 && off % 5 = 0 then some (column (off / 5))
    else if s = 2 then (bits[off]?).map fun w => ⟨w / 8, some (w % 8)⟩
    else if s = 5 then ((alone off).bind (singles[·]?)).map fun w => ⟨w / 8, some (w % 8)⟩
    else none
  let st := lowerAll place base here
  let moreBits := bitsOf there 0
  let st' := lowerAll (fun s off => if s = 2 then (moreBits[off]?).map fun w => ⟨w / 8, some (w % 8)⟩ else none) ((moreBits.size + 7) / 8) there
  unless st.next ≤ 2 ^ slotVars && st'.next ≤ 2 ^ moreVars do throw s!"{(st.next, st'.next)} slots"
  -- `(address, whether it is one word, stream, offset)` of the inputs that are atoms, and the constants handed on.
  let atomsOf (from_ : Nat) (st : LSt) := st.inputs.filterMap fun (f, x) => f.atoms.head?.map fun a => (from_ + a.word, a.gf.isSome, x)
  let inputs := atomsOf 0 st ++ atomsOf more st'
  let fixed := (st.inputs ++ st'.inputs).filterMap fun (f, s, off) => if f.atoms.isEmpty then some (f.const, s, off) else none
  unless fixed.all (·.2.1 == 2) do throw "a constant that nobody hands on"
  -- The first word of the segment that has each stream's word, and the words that have to be equal.
  let mut loc : Std.HashMap (Nat × Nat) Nat := {}
  let mut same : Array (Nat × Nat) := #[]
  let mut fills : Array (Nat × Nat × Nat × Nat) := #[]
  for (x, w) in singles.toArray.qsort (fun a b => a.2 < b.2) do
    loc := loc.insert (3, x) w
    fills := fills.push (w, 3, x, 1)
  for (w, one, s, off) in inputs do
    if s = 2 && one then
      fills := fills.push (w, 2, off, 1)
      -- The value's other words are zero, wherever else they are read.
      for (k, v) in [(0, w), (1, 0), (2, 0), (3, 0), (4, 0)] do
        match loc[(2, off + k)]? with
        | some v' => unless v' = v do same := same.push (v', v)
        | none => loc := loc.insert (2, off + k) v
    else if s ≤ 3 then
      if one then throw s!"input {s} {off} is one word"
      fills := fills.push (w, s, off, 5)
      for k in [:5] do
        match loc[(s, off + k)]? with
        | some v => same := same.push (v, w + k)
        | none => loc := loc.insert (s, off + k) (w + k)
    else if s = 5 then
      unless off + 5 ≤ aliases.size do throw s!"no word at {off} of the words alone"
      unless one do
        for k in [:5] do
          match aliases.getD (off + k) none with
          | none => same := same.push (0, w + k)
          | some x =>
            fills := fills.push (w + k, 3, x, 1)
            match loc[(3, x)]? with
            | some v => same := same.push (v, w + k)
            | none => loc := loc.insert (3, x) (w + k)
    else unless s = 4 && one do throw s!"stream {s} at {off}"
  -- The absorbed words: public, in a cell, or in a word of their own.
  let total := (c.calls.map (·.1)).sum
  let mut known : Std.HashMap Nat (BitVec 64) := {}
  let mut pins : Array (Nat × Nat) := (Array.range 8).map (·, 0)
  for (s, off, w) in st.words ++ st'.words do
    unless s = 0 && off < total do throw s!"a public word of stream {s} at {off}"
    match known[off]? with
    | some w' => unless w = w' do throw s!"absorbed word {off} is two public words"
    | none =>
      known := known.insert off w
      if let some v := loc[(0, off)]? then pins := pins.push (v, w.toNat)
  let mut free := 8 * st.next
  for off in [:total] do
    unless known.contains off || loc.contains (0, off) do
      loc := loc.insert (0, off) free
      fills := fills.push (free, 0, off, 1)
      free := free + 1
  let at0 (off : Nat) : Except String Nat :=
    match loc[(0, off)]? with | some v => .ok v | none => .error s!"absorbed word {off} is in no cell"
  for (i, w) in c.wiring do same := same.push (← at0 w, ← at0 i)
  let state ← c.stated.mapM at0
  for (c, _, off) in fixed do
    for k in [:5] do
      if let some v := loc[(2, off + k)]? then pins := pins.push (v, limbOf c k)
  -- The transcript.
  let mut events : Array Ev := #[]
  let mut pos := 0
  let mut block := 0
  for (len, drawn) in c.calls do
    for off in [pos:pos + len] do
      match known[off]? with
      | some w => events := events.push (.word w)
      | none =>
        let v ← at0 off
        match events.back? with
        | some (.absorb b n) => events := if off != pos && b + n == v then events.pop.push (.absorb b (n + 1)) else events.push (.absorb v 1)
        | _ => events := events.push (.absorb v 1)
    pos := pos + len
    if drawn then
      -- Every word that a call exposes has a place, read or not.
      for off in [rate * block:rate * block + rate] do
        let v := match loc[(1, off)]? with | some v => v | none => free
        if v = free then
          loc := loc.insert (1, off) free
          fills := fills.push (free, 1, off, 1)
          free := free + 1
        match events.back? with
        | some (.draw b n) => events := if off != rate * block && b + n == v then events.pop.push (.draw b (n + 1)) else events.push (.draw v 1)
        | _ => events := events.push (.draw v 1)
      block := block + 1
    else events := events.push .close
  if inputs.any fun (_, _, s, off) => s == 1 && off + 5 > rate * block then throw "a drawn word past the last call"
  -- The columns.
  let mut wordRows := (pins.filter (segOf ·.1 == 0)).map fun (w, x) => pin w x
  let moreRows := (pins.filter (segOf ·.1 == 3)).map fun (w, x) => pin (wordOf w) x
  for l in [:5] do
    let xs ← (List.range 64).mapM fun u => at0 (c.lanes + 5 * u + l)
    unless xs.all (segOf · == 0) do throw "the opening's values are not where its columns are"
    wordRows := wordRows ++ (transpose xs.toArray (colsAt + l * transposeWords)).1
  -- The trees.
  let mut ins : Array (Nat × Nat) := #[]
  let mut outs : Array (Nat × Nat) := #[]
  let mut nexts : Array TWRow := #[]
  for ((s, x), v) in (loc.toArray.filter (·.1.1 == 3)).qsort fun a b => a.1.2 < b.1.2 do
    unless s = 3 && x < p3.size do throw s!"word {x} of the sponges"
    let p := p3.getD x default
    let tree (i : Nat) : Ex := .add (.mul 32 (.add (.param 0) (.lit i))) (.lit p.lane)
    match p.side with
    | .first => ins := ins.push (v, 32 * p.inst + p.lane)
    | .out => outs := outs.push (v, 32 * p.inst + p.lane)
    | .next =>
      unless segOf v == 0 do throw "a leaf's symbols are not in the first segment"
      nexts := nexts.push
        { start := 0, count := 1, a := wlin [] (2 ^ 64 - 1)
          cross := some { seg := 0, word := .lit v, wordVars := .lit wordVars, laneVars := 0 }
          c := { terms := .app (.one { word := tree p.inst }) (.one { word := tree (p.inst + instances - queries) }) } }
  let first : Ex := .mul 32 (.param 0)
  let links := linkAll same none ++ linkAll ins (some (1, first, .lit)) ++
    linkAll outs (some (1, .add first (.lit (32 * instances)), .lit)) ++
    linkAll (state.toArray.mapIdx fun i v => (v, i)) (some (2, 0, fun i => .param (.lit (1 + i))))
  let nodeWords := (c.sponges.find? (·.2 == 0x1B)).elim 0 (·.1.sum)
  let pads := padRows nodes nodeWords leaves queries
  let slots := ((free + 7) / 8, st'.next)
  unless slots.1 ≤ 2 ^ slotVars && slots.2 ≤ 2 ^ moreVars do throw s!"{slots} slots"
  let rows := #[.region (litRegion (region slotVars st))] ++
    if there.isEmpty then #[] else #[.region (litRegion { region moreVars st' with seg := 3 })]
  return {
    piece := balanced (wregion 0 wordVars wordRows ++ wregion 3 (moreVars + 3) moreRows ++ rows ++ links ++
      #[.word { seg := 1, laneVars := 15, wordVars := 5, rows := balanced pads }] ++ wregion 1 wordVars nexts)
    events, fills, sponges := sps, slots, rows := st.rows.size + st'.rows.size
    instances := leaves.foldl (fun n (at_, w) => max n (at_ + (w / rate + 1) * queries)) nodes
    links := links.size, wordRows := wordRows.size + moreRows.size + nexts.size + pads.size }

/-- The leaf of `c`, with as much in the first segment as fits. -/
def leafOf (c : Child) : Except String Leaf :=
  let rec go : Nat → Except String Leaf → Except String Leaf
    | 0, last => last
    | n + 1, _ => match leafWith (2 ^ slotVars - 6000 + 2000 * n) c with
      | .ok l => .ok l
      | .error e => go n (.error e)
  go 14 (.error "no room was tried")

end PanZk.Zkvm.CycleLeafWires
