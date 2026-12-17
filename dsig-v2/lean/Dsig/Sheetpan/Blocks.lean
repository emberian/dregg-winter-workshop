import Dsig.Sheetpan.Work

/-!
# `Dsig.Sheetpan.Blocks`: uniform blocks of a registered cycle program

A cycle program may hold blocks: `count` instances of one row template,
instance `i` reading the `2 ^ k` words of slot `slot + i` of its
application's lane. `dsig-sheetpan/src/transition/prefix/work.rs` installs
this template after `Dsig.Sheetpan.Work.template`, over the same work
segment (piece-local segment 0), when the program has blocks; the work
template carries the flat rows, the ports and the digest.

Lane `c < copies` of the work segment (`2 ^ wordVars` words) is
application `c`. In one application, the slots of `2 ^ k` words are the
lanes of a word region with `wordVars := k` over the same segment: slot `s`
of application `c` is lane `c * 2 ^ (wordVars - k) + s`. So a block is one
word region, whatever `copies` is: its rows are the template rows once per
application, each active on the `count` lanes from the block's first slot
in that application. No instance is unrolled: the receiver pays per
template term and application, whatever `count` is. (A row is active on one
run of consecutive lanes, so the instances of two applications are two
rows.)

The parameters are `Reg.params`: a header of four words, then (`Work.encode`)
one list per block (its slot, `k`, count, number of rows, and the number of
rows of the blocks before it), then seven lists per row of every block in
order (`Row.lists`: the term words and `ShiftOp::pack` codes of `a`, `b` and
`c`, then the three constants). `Dsig.Sheetpan.BlocksSound.rows_hold`
states what a table satisfying the template holds.
-/

namespace Dsig.Sheetpan.Blocks

open Dsig.Sheetpan Dsig.Sheetpan.Gen
open Dsig.Sheetpan.Work (encode hd len el)
open Dsig.Sheetpan.Gates (manyDepth)

set_option autoImplicit false

/-- `count` instances of `rows`: instance `i` of application `c` reads the
    `2 ^ k` words from word `c * 2 ^ wordVars + (slot + i) * 2 ^ k` of the
    work segment, a term `(j, op)` its word `j`. -/
structure Block where
  slot : Nat
  k : Nat
  count : Nat
  rows : List Work.Row

/-- What a registration with blocks fixes: `copies` applications of
    `2 ^ wordVars` words over `2 ^ laneVars` lanes (as in `Work.Reg`), and
    the blocks. -/
structure Reg where
  copies : Nat
  wordVars : Nat
  laneVars : Nat
  blocks : List Block

def Block.none : Block := ⟨0, 0, 0, []⟩

/-- The rows of the blocks before block `i`. -/
def Reg.first (r : Reg) (i : Nat) : Nat := ((r.blocks.take i).map fun b => b.rows.length).sum

/-- Every block's rows, in order. -/
def Reg.rows (r : Reg) : List Work.Row := r.blocks.flatMap (·.rows)

def Reg.header (r : Reg) : List Nat := [r.copies, r.wordVars, r.laneVars, r.blocks.length]

/-- The list of block `i`. -/
def Reg.meta (r : Reg) (i : Nat) : List Nat :=
  let b := r.blocks.getD i Block.none
  [b.slot, b.k, b.count, b.rows.length, r.first i]

/-- The term words and codes of `a`, `b`, `c`, then the three constants. -/
def Row.lists (x : Work.Row) : List (List Nat) :=
  x.a.lists ++ x.b.lists ++ x.c.lists ++ [[x.a.const, x.b.const, x.c.const]]

def Reg.lists (r : Reg) : List (List Nat) :=
  (List.range r.blocks.length).map r.meta ++ r.rows.flatMap Row.lists

def Reg.params (r : Reg) : List Nat := encode r.header r.lists

/-! ## The template -/

def H : Nat := 4

def copies : Ex := hd 0
def wordVars : Ex := hd 1
def laneVars : Ex := hd 2
def blocks : Ex := hd 3

/-- Field `f` of block `i`. -/
def field (i : Ex) (f : Nat) : Ex := el H i (.lit f)

def slot (i : Ex) : Ex := field i 0
def k (i : Ex) : Ex := field i 1
def count (i : Ex) : Ex := field i 2
def rowCount (i : Ex) : Ex := field i 3

/-- The first list of row `j` of block `i`. -/
def rowList (i j : Ex) : Ex := blocks + 7 * (field i 4 + j)

/-- Form `side` of row `var 0` of block `var 2`. -/
def form (side : Nat) : TWLin :=
  { const := el H (rowList (.var 2) (.var 0) + 6) (.lit side),
    terms := .range (len H (rowList (.var 2) (.var 0) + .lit (2 * side)))
      (.one { word := el H (rowList (.var 3) (.var 1) + .lit (2 * side)) (.var 0),
              op := el H (rowList (.var 3) (.var 1) + .lit (2 * side + 1)) (.var 0) }) }

/-- Row `var 0` of block `var 2` in application `var 1`: active on the
    lanes of the block's instances. -/
def row : TWRow :=
  { start := .shl (.var 1) (wordVars - k (.var 2)) + slot (.var 2), count := count (.var 2),
    a := form 0, b := form 1, c := form 2 }

/-- Block `var 0`: the slots of `2 ^ k` words of the work segment as lanes,
    its rows once per application. -/
def region : TWRegion :=
  { seg := 0, laneVars := laneVars + wordVars - k (.var 0), wordVars := k (.var 0),
    rows := .range copies (.range (rowCount (.var 1)) (.one row)) }

/-- One word region per block. Piece-local segment 0 is the work segment. -/
def template : Tmpl := .range blocks (.one (.word region))

#guard manyDepth template ≤ 16

end Dsig.Sheetpan.Blocks
