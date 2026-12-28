/-!
# `Dsig.Sheetpan.Regions`: structured regions of a `dsig-sheetpan` key, authored in Lean

A registered `dsig-sheetpan` key is a table layout together with rows over
it. This file defines those rows as data: extension-field rows
`A(l) * B(l) + C(l) = 0` over the lanes of a segment
(`RowBinExtRegion` in `dsig-sheetpan/src/structured.rs`) and word-range
equalities between segments (`LinkRangeRule`). A `Piece` is an ordered list
of them, written against piece-local segment numbers that the loader maps
to segments of the enclosing table.

A piece whose shape depends on registration values (how many public words
the child has, which slots its recorder chose) is written as a template in
`Dsig.Sheetpan.Gen`, evaluated at those values. `dsig-sheetpan` loads the
emitted template and evaluates it the same way; it has no second copy of the
rows. A row that names a destination term is also an assignment: the loader
fills that cell with `A * B + C'`, where `C'` is `C` without the term, so no
piece needs witness code of its own.

Besides extension-field rows a piece holds 64-bit word rows
`(A & B) ⊕ C = 0` (`StructWordRegion`), calls of declared coprocessors
(`Call`: instances whose output words the loader computes from their input
words and the key's coprocessor of that name checks; a Keccak-p instance is
the call `Perm.call`), statement words read from table words, and
assignment-only copies.

The meaning of a `Piece` over a field is in `Dsig.Sheetpan.RegionSem`.
-/

namespace Dsig.Sheetpan

set_option autoImplicit false

/-- Which lane a term reads, as a function of the lane the row is active on. -/
inductive LaneRef where
  /-- The row's own lane `l`. -/
  | same
  /-- Lane `l + d`. -/
  | shift (d : Int)
  /-- Lane `2 l + off`. -/
  | child (off : Int)
  /-- Lane `4 l + off`. -/
  | stride4 (off : Int)
  /-- A fixed lane, whatever `l` is. -/
  | fixed (lane : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The lane a reference resolves to. An out-of-range result is rejected by
    the loader, so the truncation of a negative value is never observed. -/
def LaneRef.resolve : LaneRef → Nat → Nat
  | .same, l => l
  | .shift d, l => ((l : Int) + d).toNat
  | .child off, l => ((2 * l : Nat) + off).toNat
  | .stride4 off, l => ((4 * l : Nat) + off).toNat
  | .fixed lane, _ => lane

/-- One term of an affine form: slot `slot` of the referenced lane under
    `frob` squarings. With `gf := some w` it reads only word `w` of the slot
    as a base-field element. -/
structure Term where
  slot : Nat
  frob : Nat := 0
  lane : LaneRef := .same
  gf : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- A constant of the extension field, as its five 64-bit limbs. -/
structure Limbs where
  c0 : UInt64 := 0
  c1 : UInt64 := 0
  c2 : UInt64 := 0
  c3 : UInt64 := 0
  c4 : UInt64 := 0
  deriving Repr, DecidableEq, Inhabited

/-- `const + Σ terms`. The loader requires the terms in the canonical order
    of `RowBinExtLin::canonicalize` and rejects any other. -/
structure Lin where
  terms : List Term := []
  const : Limbs := {}
  deriving Repr, DecidableEq, Inhabited

/-- The order `dsig-sheetpan` keeps terms in (`RowBinExtTerm`'s derived
    order: slot, squarings, lane reference, word). -/
def Term.key (t : Term) : List Int :=
  let lane : List Int := match t.lane with
    | .same => [0, 0] | .shift d => [1, d] | .child d => [2, d] | .stride4 d => [3, d]
    | .fixed l => [4, l]
  [(t.slot : Int), (t.frob : Int)] ++ lane ++ (match t.gf with | none => [0, 0] | some w => [1, (w : Int)])

/-- Drop adjacent equal pairs, left to right. -/
def cancelPairs : List Term → List Term
  | a :: b :: rest => if a = b then cancelPairs rest else a :: cancelPairs (b :: rest)
  | l => l

/-- `RowBinExtLin::canonicalize`: sort, then drop equal pairs. In
    characteristic 2 the form denotes the same value (`Lin.eval_canon`). -/
def Lin.canon (l : Lin) : Lin :=
  { l with terms := cancelPairs (l.terms.mergeSort fun a b => decide (a.key ≤ b.key)) }

def Lin.zero : Lin := {}
def Lin.same (slot : Nat) : Lin := { terms := [{ slot }] }
def Lin.fixed (lane : Nat) (slot : Nat := 0) (frob : Nat := 0) : Lin :=
  { terms := [{ slot, frob, lane := .fixed lane }] }

/-- The equation `a * b + c = 0` on lanes `start ≤ l < start + count`.
    When `dst = some i`, term `i` of `c` as written in its template, before
    any reordering (a whole slot, no squarings), is the cell the row defines
    on each active lane: the loader's assignment writes
    `a * b + (c without that term)` there. The equation is the same either
    way; `dst` only tells the prover where to write. -/
structure Row where
  start : Nat
  count : Nat
  a : Lin := {}
  b : Lin := {}
  c : Lin := {}
  dst : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- `2 ^ laneVars` lanes of `2 ^ slotVars` 512-bit slots over one segment.
    Slots whose bit is set in `packed` hold eight base-field words. In every
    other slot of lanes `tailStart ≤ l < tailEnd` the three high words are
    zero (`tailEnd = none` means every lane from `tailStart`). -/
structure Region where
  seg : Nat
  laneVars : Nat
  slotVars : Nat
  packed : UInt64 := 0
  minRowVars : Nat := 0
  tailStart : Nat := 0
  tailEnd : Option Nat := none
  rows : List Row := []
  deriving Repr, Inhabited

/-- For `i < count` and each `(a, b)` in `pairs`, word
    `srcBase + (i <<< srcStride) + a` of `srcSeg` equals word
    `dstBase + (i <<< dstStride) + b` of `dstSeg`. With `copy`, the loader's
    assignment writes the destination from the source at this point. -/
structure Link where
  srcSeg : Nat
  srcBase : Nat := 0
  srcStride : Nat := 0
  dstSeg : Nat
  dstBase : Nat := 0
  dstStride : Nat := 0
  count : Nat := 1
  pairs : List (Nat × Nat)
  copy : Bool := true
  deriving Repr, Inhabited

/-- For `i < count` and each `(u, v, w)` in `words`, word
    `aBase + (i <<< aStride) + u` of `aSeg` XOR word `bBase + (i <<< bStride) + v`
    of `bSeg` is word `cBase + (i <<< cStride) + w` of `cSeg`
    (`LinkTripleRule`). It assigns nothing. -/
structure XorLink where
  aSeg : Nat
  aBase : Nat := 0
  aStride : Nat := 0
  bSeg : Nat
  bBase : Nat := 0
  bStride : Nat := 0
  cSeg : Nat
  cBase : Nat := 0
  cStride : Nat := 0
  count : Nat := 1
  words : List (Nat × Nat × Nat)
  deriving Repr, Inhabited

/-- One term of a 64-bit word form (`StructWordTerm`): word `word` of the
    referenced lane under the shift whose `ShiftOp::pack` is `op`. -/
structure WTerm where
  word : Nat
  op : Nat := 0
  lane : LaneRef := .same
  deriving Repr, DecidableEq, Inhabited

/-- `const ⊕ terms` over 64-bit words (`StructWordLin`), with the terms in
    the order written. -/
structure WLin where
  terms : List WTerm := []
  const : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- A word of another segment added to `b` (`CrossSegMask`): on active lane
    `l` of its row, word `word` of lane `laneBase + (l - start)` of segment
    `seg` (`2 ^ laneVars` lanes of `2 ^ wordVars` words), under the shift
    packed as `op`. -/
structure Cross where
  seg : Nat
  word : Nat
  wordVars : Nat
  laneVars : Nat
  laneBase : Nat := 0
  op : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- `(a & (b ⊕ cross)) ⊕ c = 0` on lanes `start ≤ l < start + count`
    (`StructWordRow`). With `dst = some i`, term `i` of `c`, an unshifted
    word of the row's own lane read nowhere else in the row, is the word
    the loader's assignment writes. -/
structure WRow where
  start : Nat
  count : Nat
  a : WLin := {}
  b : WLin := {}
  c : WLin := {}
  dst : Option Nat := none
  cross : Option Cross := none
  deriving Repr, DecidableEq, Inhabited

/-- `2 ^ laneVars` lanes of `2 ^ wordVars` words over one segment
    (`StructWordRegion`). -/
structure WRegion where
  seg : Nat
  laneVars : Nat
  wordVars : Nat
  rows : List WRow := []
  deriving Repr, Inhabited

/-- `count` instances of a declared coprocessor on the words of segment
    `seg`. `tag` and `params` name the coprocessor; what a name enforces
    is given to `Call.Holds`, and a key accepts the names it has a
    coprocessor for. Instance `i < count` reads, for each `(base, len)` of
    `ins` in order, the `len` words from `base + i <<< stride`; its output
    words are those of `outs` likewise. The loader writes the output words
    from the input words at this point of the piece. -/
structure Call where
  seg : Nat
  tag : String
  params : List UInt8 := []
  ins : List (Nat × Nat)
  outs : List (Nat × Nat)
  stride : Nat := 0
  count : Nat := 1
  deriving Repr, Inhabited

/-- The name of the Keccak-p[1600,12] coprocessor of a key's tree segment. -/
def keccakP12 : String := "keccak-p12"

/-- `count` Keccak-p[1600,12] instances of segment `seg`: for `i < count`,
    the 25 words from `dst + i <<< stride` are the permutation of the 25
    words from `src + i <<< stride`. It is the call `Perm.call`. The loader
    writes the outputs and zeroes the words of each output after the 25th,
    up to 32; the key's Keccak coprocessor over the segment checks the
    permutation. -/
structure Perm where
  seg : Nat
  src : Nat
  dst : Nat
  stride : Nat := 0
  count : Nat := 1
  deriving Repr, Inhabited

def Perm.call (p : Perm) : Call :=
  { seg := p.seg, tag := keccakP12, ins := [(p.src, 25)], outs := [(p.dst, 25)],
    stride := p.stride, count := p.count }

/-- The Keccak-p instances a call is, if it is the call of some `Perm`. -/
def Call.asPerm (c : Call) : Option Perm :=
  match c.ins, c.outs with
  | [(src, 25)], [(dst, 25)] =>
    if c.tag = keccakP12 ∧ c.params = [] then
      some { seg := c.seg, src, dst, stride := c.stride, count := c.count }
    else none
  | _, _ => none

theorem Perm.asPerm_call (p : Perm) : p.call.asPerm = some p := by
  simp [Perm.call, Call.asPerm]

/-- Statement word `i` is word `w` of `seg`, for each `(i, w)` in `pairs`
    (`UnifiedStepSpec::dynamic_positions`). -/
structure Publish where
  seg : Nat
  pairs : List (Nat × Nat)
  deriving Repr, Inhabited

inductive Item where
  | link (l : Link)
  | region (r : Region)
  | word (r : WRegion)
  | call (c : Call)
  | publish (p : Publish)
  /-- An assignment only: the loader copies the link's destination words
      from its source words at this point and registers nothing. It orders
      the witness where a registered link's copy would come too early. -/
  | fill (l : Link)
  /-- An assignment only: the loader writes the destination words of these
      rows at this point and registers nothing. -/
  | assign (r : WRegion)
  | triple (t : XorLink)
  deriving Repr, Inhabited

/-- Keccak-p instances, as the call they are. -/
def Item.perm (p : Perm) : Item := .call p.call

/-- Rows and links in the order the key registers them, which is also the
    order in which the assignment fills the table. -/
structure Piece where
  items : List Item
  deriving Repr, Inhabited

def Piece.regions (p : Piece) : List Region :=
  p.items.filterMap fun | .region r => some r | _ => none

def Piece.links (p : Piece) : List Link :=
  p.items.filterMap fun | .link l => some l | _ => none

def Piece.triples (p : Piece) : List XorLink :=
  p.items.filterMap fun | .triple t => some t | _ => none

def Piece.words (p : Piece) : List WRegion :=
  p.items.filterMap fun | .word r => some r | _ => none

def Piece.calls (p : Piece) : List Call :=
  p.items.filterMap fun | .call c => some c | _ => none

/-- The Keccak-p instances among a piece's calls. -/
def Piece.perms (p : Piece) : List Perm :=
  p.items.filterMap fun | .call c => c.asPerm | _ => none

def Piece.publishes (p : Piece) : List Publish :=
  p.items.filterMap fun | .publish q => some q | _ => none

end Dsig.Sheetpan
