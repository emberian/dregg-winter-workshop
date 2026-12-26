-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachineSem

/-! # The descriptor of a child

`Child` is what the verifier (`TransparentMachineBook`) checks of a transparent proof, in the vocabulary of the last proof's
`Hashing`; `descriptor` writes it down as the words the regions read; and `describes` decides that words, read as the regions
read them, are a child's: the hypothesis of `machine_sound`, without which the emitter writes nothing. -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.TransparentRun
open Dsig.BinField

set_option autoImplicit false

def upTo (k n : Nat) : Nat := (n + k - 1) / k * k

/-- The words of a descriptor's head. Cells are in the main block. -/
structure Head where
  blocks : Nat
  /-- The descriptor's own cell. -/
  self : Nat
  /-- Word addresses: the calls, first and end; the absorbed words; the drawn ones. -/
  calls : Nat × Nat
  absorbed : Nat
  drawn : Nat
  /-- Cells: the segments' records, first and end; the first register; the out record. -/
  segs : Nat × Nat
  file : Nat
  out : Nat
  /-- Word addresses: the exports; the sponges' descriptors, first and end; the sponges; the first of the 64 values the
  opening absorbs; their columns. -/
  exports : Nat
  sponges : Nat × Nat
  trees : Nat
  lanes : Nat
  columns : Nat
  /-- The values of words of the sponges that are no word alone. -/
  packs : Nat
  /-- For whoever lays a block out: its end, a cell. -/
  stop : Nat
  deriving Repr

def Head.words (h : Head) : List Nat :=
  [magic + h.blocks, h.self, h.calls.1, h.calls.2, h.absorbed, h.drawn, h.segs.1, h.segs.2, h.file, h.out, h.exports,
    h.sponges.1, h.sponges.2, h.trees, h.lanes, h.columns, h.packs, h.stop, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The registers a segment takes. -/
def Seg.registers {F : ChallengeField} (s : Seg F) : Nat := s.loads.length + (s.gates.filter (!·.z)).length

/-- Zero, in a field that is named. -/
def zeroOf (F : ChallengeField) : F.E := 0

/-- **What the verifier checks of a child**, a transparent proof over `GF(2^192)`, in the vocabulary of `LastProofHashing`.
Its streams are the absorbed words (`0`), the drawn ones (`1`), the exports (`2`), the sponges of the opening's trees (`3`), the
columns of the opening's lanes (`4`) and words of stream `3` alone (`5`). -/
structure Child where
  /-- The duplex's calls, the opening's too. -/
  calls : List (Nat × Bool)
  /-- The programs' rows, the opening's too. -/
  segs : List (Seg bin192)
  /-- The sponges: the words of each one's blocks, and its domain byte. -/
  sponges : List (List Nat × Nat)
  /-- The words of stream `5`: a word of stream `3`, or zero. -/
  aliases : List (Option Nat)
  /-- The absorbed word the opening's first lane starts at. -/
  lanes : Nat
  /-- Pairs of absorbed words that are equal: the statement's in the header and in the wiring run. -/
  wiring : List (Nat × Nat)
  /-- The absorbed words that are the statement, which the out record has after the descriptor's name. -/
  stated : List Nat
  /-- The words of the exports. -/
  exports : Nat

/-- The values of stream `5` that are no word alone, by their first word. -/
def packedOffsets (a : Array (Option Nat)) : List Nat :=
  ((List.range (a.size / 3)).map (3 * ·)).filter fun o =>
    !((a.getD o none).isSome && (a.getD (o + 1) none).isNone && (a.getD (o + 2) none).isNone)

abbrev packsOf (aliases : List (Option Nat)) : List Nat := packedOffsets aliases.toArray

/-- The words of a block that are equal to others, or zero (`none`): the packed values' words, the statement's in the wiring run,
and the out record's. All are word addresses in the block. -/
def tiesWith (c : Child) (h : Head) (a : Array (Option Nat)) (packs : List Nat) : List (Nat × Option Nat) :=
  (packs.zipIdx.flatMap fun (o, p) => (List.range 3).map fun e =>
      (h.packs + 3 * p + e, (a.getD (o + e) none).map (h.trees + ·))) ++
    c.wiring.map (fun (i, w) => (h.absorbed + i, some (h.absorbed + w))) ++
    c.stated.zipIdx.map fun (i, j) => (2 * h.out + 4 + j, some (h.absorbed + i))

abbrev tiesOf (c : Child) (h : Head) : List (Nat × Option Nat) :=
  tiesWith c h c.aliases.toArray (packsOf c.aliases)

/-- **The descriptor** of a child, the words of its main block's start; `none` when a gate's register does not fit its word. -/
def descriptor (c : Child) : Option (List Nat) := do
  guard (c.segs.all fun s => s.gates.all (·.fits) && s.loads.length % 2 == 0 && s.gates.length % 2 == 0)
  let sum (l : List Nat) := l.foldl (· + ·) 0
  -- Store each gate sequence and constant in first-occurrence order. Only the arrays
  -- determine the layout. The maps are indices into it, never iterated for emission.
  let mut shared : Array (Array Gate) := #[]
  let mut gateIx : Std.HashMap (Array Gate) Nat := {}
  let mut offsets : Array Nat := #[]
  let mut gateCells := 0
  let key (x : bin192.E) := x.val.map (·.val)
  let mut consts := #[zeroOf bin192]
  let mut constIx := ({} : Std.HashMap (List Nat) Nat).insert (key (zeroOf bin192)) 0
  for s in c.segs do
    let gates := s.gates.toArray
    match gateIx[gates]? with
    | some off => offsets := offsets.push off
    | none =>
      gateIx := gateIx.insert gates gateCells
      shared := shared.push gates
      offsets := offsets.push gateCells
      gateCells := gateCells + gates.size / 2
    for l in s.loads do
      if let .const x := l then
        let k := key x
        unless constIx.contains k do
          constIx := constIx.insert k consts.size
          consts := consts.push x
  let aliases := c.aliases.toArray
  let positions := packedOffsets aliases
  let packs := positions.toArray
  -- Each packed offset occurs exactly once, at a multiple of three in the alias stream.
  let packIx := packs.zipIdx.foldl (init := Array.replicate aliases.size none) fun m (off, p) =>
    m.setIfInBounds off (some p)
  let nties := 3 * packs.size + c.wiring.length + c.stated.length
  -- Cells of the parts. The first record is of the ties.
  let callsAt := 16
  let spongesAt := callsAt + upTo 2 c.calls.length / 2
  let segsAt := spongesAt + upTo 2 c.sponges.length / 2
  let loadsAt := segsAt + 4 * (c.segs.length + 1)
  let gatesAt := loadsAt + 1 + sum (c.segs.map (·.loads.length / 2))
  let wordsAt := gatesAt + gateCells
  let constsAt := wordsAt + nties + sum (c.segs.map (·.words.length))
  let len := upTo 16 (2 * constsAt + 3 * consts.size)
  -- What follows the descriptor, as word addresses.
  let drawn := len + upTo 2 (sum (c.calls.map (·.1)))
  let exports := drawn + upTo 2 (17 * (c.calls.filter (·.2)).length)
  let trees := exports + upTo 2 c.exports
  let columns := trees + upTo 2 (sum (c.sponges.map fun p => sum p.1 + 17))
  let packsAt := columns + 192
  let out := upTo 2 ((packsAt + upTo 2 (3 * packs.size)) / 2)
  let file := upTo 2 (out + (4 + upTo 2 c.stated.length) / 2)
  let h : Head :=
    { blocks := len / 16, self := 0, calls := (2 * callsAt, 2 * callsAt + c.calls.length), absorbed := len, drawn,
      segs := (segsAt, loadsAt), file, out, exports, sponges := (2 * spongesAt, 2 * spongesAt + c.sponges.length), trees,
      lanes := len + c.lanes, columns, packs := packsAt, stop := file + 4 + 2 * sum (c.segs.map (·.registers)) }
  let load : Load bin192 → Option Nat
    | .const x => (constIx[key x]?).map fun i => 2 * constsAt + 3 * i
    | .word 0 off => some (len + off)
    | .word 1 off => some (drawn + off)
    | .word 2 off => some (exports + off)
    | .word 3 off => some (trees + off)
    | .word 4 off => if off % 3 = 0 then some (2 ^ 62 + columns + off / 3) else none
    | .word 5 off => match packIx.getD off none with
      | some p => some (packsAt + 3 * p)
      | none => (aliases.getD off none).map (2 ^ 62 + trees + ·)
    | .word _ _ => none
  let origin (st off : Nat) : Nat := match st with | 0 => len + off | 1 => drawn + off | 2 => exports + off | _ => trees + off
  let pad (a : Array Nat) (cell : Nat) : Array Nat := a ++ Array.replicate (2 * cell - a.size) 0
  let mut out : Array Nat := h.words.toArray ++ (c.calls.map fun (x : Nat × Bool) => x.1 + if x.2 then 256 else 0).toArray
  out := pad out spongesAt ++ (c.sponges.map fun (p : List Nat × Nat) => sum p.1 + p.2 * 2 ^ 32).toArray
  out := pad out segsAt ++ #[loadsAt, loadsAt + 1, 0, 0, wordsAt, wordsAt + nties, 0, 0]
  let mut l := loadsAt + 1
  let mut w := wordsAt + nties
  for s in c.segs, off in offsets do
    let g := gatesAt + off
    out := out ++ #[l, l + s.loads.length / 2, g, g + s.gates.length / 2, w, w + s.words.length, 0, 0]
    l := l + s.loads.length / 2
    w := w + s.words.length
  out := out ++ #[2 * constsAt, 2 * constsAt]
  for s in c.segs do out := out ++ (← s.loads.mapM load).toArray
  for g in shared do out := out ++ g.map Gate.word
  for (t, x) in tiesWith c h aliases positions do out := out ++ match x with | some a => #[2 ^ 62 + t, a] | none => #[t, 0]
  for s in c.segs do for (st, off, x) in s.words do out := out ++ #[origin st off, x.toNat]
  for x in consts do out := out ++ (x.val.map (·.val)).toArray
  out := pad out (len / 2)
  guard (out.size == len)
  return out.toList

/-! ## Reading a descriptor -/

/-- The word check `(t, w)` says that the block's word at the first of `T` is the one at the second, or zero. -/
def tieIs (t w : BitVec 64) (T : Nat × Option Nat) : Bool :=
  t.toNat % 2 ^ 48 == T.1 && match T.2 with
    | some a => t.getLsbD 62 && w.toNat % 2 ^ 48 == a
    | none => !t.getLsbD 62 && w == 0#64

/-- The checker observes just the descriptor's length and its zero-padded words.
Keeping one checker for both views also keeps malformed descriptors in the equivalence. -/
structure DescriptorView where
  length : Nat
  at' : Nat → BitVec 64

namespace DescriptorView

variable (D : DescriptorView)

def num (i : Nat) : Nat := (D.at' i).toNat

/-- Where the streams the programs read start in the main block. -/
def originOf : Nat → Nat
  | 0 => num D 4
  | 1 => num D 5
  | 2 => num D 10
  | _ => num D 13

/-- The words of `D`'s head that name places. -/
def headOf : Head :=
  { blocks := D.length / 16, self := num D 1, calls := (num D 2, num D 3), absorbed := num D 4, drawn := num D 5, segs := (num D 6, num D 7),
    file := num D 8, out := num D 9, exports := num D 10, sponges := (num D 11, num D 12), trees := num D 13, lanes := num D 14,
    columns := num D 15, packs := num D 16, stop := num D 17 }

/-- The load's word `w` is the load `l`. A constant is three words of the descriptor; a value of stream `5` is a word of the
sponges alone, or one of the packed values, which start at the words `packs` of the stream. -/
def loadIs (aliases : Array (Option Nat)) (packs : Array Nat) (w : BitVec 64) : Load bin192 → Bool
  | .const c => !w.getLsbD 62 && decide (w.toNat % 2 ^ 48 + 3 ≤ D.length) &&
      decide (extAt (F := bin192) (fun _ => at' D) 0 (w.toNat % 2 ^ 48) = c)
  | .word s off =>
    if s < 4 then !w.getLsbD 62 && w.toNat % 2 ^ 48 == originOf D s + off
    else if s = 4 then off % 3 == 0 && decide (off / 3 < 192) && w.getLsbD 62 && w.toNat % 2 ^ 48 == num D 15 + off / 3
    else s == 5 && decide (off + 3 ≤ aliases.size) && if w.getLsbD 62 then
        (match aliases.getD off none with | some a => w.toNat % 2 ^ 48 == num D 13 + a | none => false) &&
          (aliases.getD (off + 1) none).isNone && (aliases.getD (off + 2) none).isNone
      else
        let p := (w.toNat % 2 ^ 48 - num D 16) / 3
        w.toNat % 2 ^ 48 == num D 16 + 3 * p && packs[p]? == some off

/-- The record at cell `rec_` names cells below `D`'s end, and it loads something. -/
def recIs (rec_ : Nat) : Bool :=
  let c := fun i => num D (2 * rec_ + i)
  decide (2 * rec_ + 6 ≤ D.length) && decide (c 0 < c 1) && (List.range 6).all (fun i => decide (c i < 2 ^ 38)) &&
    decide (2 * c 1 ≤ D.length) && decide (2 * c 3 ≤ D.length) && decide (2 * c 5 ≤ D.length)

/-- The record at cell `rec_` is the segment `s`. -/
def segIs (aliases : Array (Option Nat)) (packs : Array Nat) (rec_ : Nat) (s : Seg bin192) : Bool :=
  let c := fun i => num D (2 * rec_ + i)
  recIs D rec_ && s.loads.length == 2 * (c 1 - c 0) &&
    (s.loads.zipIdx.all fun (l, j) => loadIs D aliases packs (at' D (2 * c 0 + j)) l) &&
    (List.range (2 * c 3 - 2 * c 2)).map (fun j => gateOf (at' D (2 * c 2 + j))) == s.gates &&
    s.words.length == c 5 - c 4 && s.words.zipIdx.all fun ((st, off, x), j) =>
      let t := at' D (2 * (c 4 + j))
      decide (st < 4) && !t.getLsbD 62 && t.toNat % 2 ^ 48 == originOf D st + off && at' D (2 * (c 4 + j) + 1) == x

/-- The record at cell `rec_` is of the ties `ts`: it has no gates. -/
def tiesIs (rec_ : Nat) (ts : List (Nat × Option Nat)) : Bool :=
  let c := fun i => num D (2 * rec_ + i)
  recIs D rec_ && c 2 == c 3 && c 1 == c 0 + 1 && ts.length == c 5 - c 4 && ts.zipIdx.all fun (T, j) =>
    tieIs (at' D (2 * (c 4 + j))) (at' D (2 * (c 4 + j) + 1)) T

/-- **`D` is the descriptor of `c`.** -/
def describes (c : Child) : Bool :=
  let a := c.aliases.toArray
  let positions := packedOffsets a
  let packs := positions.toArray
  D.length == 16 * (num D 0 % 4294967296) && decide (D.length < 2 ^ 38) && decide (32 ≤ D.length) &&
    (List.range 18).all (fun i => i == 0 || decide (num D i < 2 ^ 38)) &&
    -- The duplex's calls.
    decide (num D 2 < num D 3) && decide (num D 3 ≤ D.length) &&
    (List.range (num D 3 - num D 2)).map (fun j => callOf (at' D (num D 2 + j))) == c.calls && c.calls.all (·.1 ≤ 16) &&
    -- The sponges.
    decide (num D 11 < num D 12) && decide (num D 12 ≤ D.length) &&
    (let ds := (List.range (num D 12 - num D 11)).map fun j => at' D (num D 11 + j)
     ds.map lenOf == c.sponges.map (fun p => p.1.sum) && ds.map (fun d => (domOf d).toNat) == c.sponges.map Prod.snd &&
       decide (spongeWords ds < 2 ^ 38)) && c.sponges.all (·.2 < 256) &&
    -- The columns.
    num D 14 == num D 4 + c.lanes && num D 15 % 2 == 0 && c.aliases.length % 3 == 0 &&
    -- The segments: the ties, then the programs'.
    num D 7 == num D 6 + 4 * (c.segs.length + 1) && num D 8 % 2 == 0 &&
    decide (num D 8 + 4 + 2 * (c.segs.map fun s => s.loads.length + s.gates.length).sum < 2 ^ 38) &&
    tiesIs D (num D 6) (tiesWith c (headOf D) a positions) && c.segs.zipIdx.all fun (s, j) => segIs D a packs (num D 6 + 4 * (j + 1)) s

end DescriptorView

section Read

variable (D : List (BitVec 64))

def at' (i : Nat) : BitVec 64 := D.getD i 0#64
abbrev listView : DescriptorView := ⟨D.length, at' D⟩
abbrev num (i : Nat) : Nat := (listView D).num i
abbrev originOf : Nat → Nat := (listView D).originOf
abbrev headOf : Head := (listView D).headOf
abbrev loadIs (aliases : Array (Option Nat)) (packs : Array Nat) (w : BitVec 64) : Load bin192 → Bool :=
  (listView D).loadIs aliases packs w
abbrev recIs (rec_ : Nat) : Bool := (listView D).recIs rec_
abbrev segIs (aliases : Array (Option Nat)) (packs : Array Nat) (rec_ : Nat) (s : Seg bin192) : Bool :=
  (listView D).segIs aliases packs rec_ s
abbrev tiesIs (rec_ : Nat) (ts : List (Nat × Option Nat)) : Bool := (listView D).tiesIs rec_ ts

/-- **`D` is the descriptor of `c`.** -/
def describes (c : Child) : Bool := (listView D).describes c

/-- Cache the descriptor once before reading its records, loads, gates and words. -/
def describesFast (c : Child) : Bool :=
  let words := D.toArray
  DescriptorView.describes ⟨words.size, fun i => words.getD i 0#64⟩ c

end Read

@[csimp] theorem describes_eq_describesFast : describes = describesFast := by
  funext D c
  have read : at' D = fun i => D.toArray.getD i 0#64 := by
    funext i
    simp [at', Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  simp only [describes, listView, describesFast, List.size_toArray, read]

#assert_std_axioms PanZk.Zkvm.TransparentMachine.describes_eq_describesFast

end PanZk.Zkvm.TransparentMachine
