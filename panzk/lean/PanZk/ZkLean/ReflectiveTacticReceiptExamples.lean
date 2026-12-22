import PanZk.ZkLean.ReflectiveTacticReceipt
import PanZk.ZkLean.ReflectiveTacticLratU64
import Dsig.Emit.TurboShake

/-!
# `PanZk.ZkLean.ReflectiveTacticReceiptExamples`: evaluated runs of the tactic book

`runRoot` evaluates `R_0` of `reflectiveTacticsSemBook` on a concrete arena with `evalSrc`: a call or
static read is answered by evaluating the region it names, a read or an allocation by the arena, a
hash by TurboSHAKE256 (12 rounds, one 64-byte block). The `#guard`s below check, on small instances
of every family,

* that an accepted run settles the digest `TacticProblem.statement` gives for the problem (so the
  hypotheses of `reflectiveReceipt_sound` are met by runs that exist), and
* that the same statement cells under a second header are, when the checker accepts them at all,
  settled as another problem: the root is not the digest of the first one.

The digest literals at the end are read by the Rust test
`reflective_stmt_digests_match_lean_statements`, which ties `compute_reflective_stmt_digest` and the
witness builders to `TacticProblem.statement`.
-/

namespace PanZk.ZkLean.ReflectiveTacticReceiptExamples

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.ZkLean.SemVmBook
open PanZk.ZkLean.ReflectiveTacticBooks

set_option autoImplicit false

abbrev Cells := Array (BitVec 64 × BitVec 64)

def leBytes (x : BitVec 64) : List UInt8 := (List.range 8).map fun i => UInt8.ofNat (x.toNat >>> (8 * i) % 256)

def ofLeBytes (bs : List UInt8) : BitVec 64 :=
  BitVec.ofNat 64 (bs.reverse.foldl (fun acc b => acc * 256 + b.toNat) 0)

/-- The one-block sponge of the books. -/
def ts12 (b : Block64) : Hash256 :=
  let ws := [b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2]
  let out := Dsig.Emit.turboShake256List (ws.flatMap leBytes) 0x1F 32
  let w := fun i => ofLeBytes ((out.drop (8 * i)).take 8)
  (w 0, w 1, w 2, w 3)

instance : Inhabited Outcome := ⟨⟨0#64, 0#64, 3#64, []⟩⟩

partial def runRegion (k a0 a1 fuel : BitVec 64) (cs : List (BitVec 64)) : StateM Cells Outcome := do
  let some src := reflectiveTacticsSemBook.srcs.find? (fun s => s.regionId == k.toNat) | return default
  let mut rs : List Reply := []
  repeat
    let o := evalSrc src a0 a1 fuel cs rs
    if o.log.length ≤ rs.length then return o
    let r : Reply ← match (o.log.getD rs.length (.read 0#64, [])).1 with
      | .read c => do let x := (← get).getD c.toNat (0#64, 0#64); pure [x.1, x.2]
      | .alloc cells => do
          let a ← get
          let a := if a.size % 2 == 0 then a else a.push (0#64, 0#64)
          set (cells.foldl (·.push ·) a)
          pure [BitVec.ofNat 64 a.size]
      | .hash [i0, i1, i2, i3, i4, i5, i6, i7] _ =>
          let h := ts12 (i0, i1, i2, i3, i4, i5, i6, i7)
          pure [h.1, h.2.1, h.2.2.1, h.2.2.2]
      | .call k' x y f c => do let o' ← runRegion k' x y f c; pure [o'.ret, o'.fuelOut, o'.status]
      | .look k' x y c => do let o' ← runRegion k' x y fuel c; pure [fuel, o'.ret, o'.fuelOut, o'.status]
      | _ => pure []
    rs := rs ++ [r]
  return default

/-- Arena: the request at cell 1, the statement cells from 2, the checker's witness cells, the tactic
header. Returns the settled root of an accepted run. -/
def runRoot (s : TacticStatement) (wit hdr : List (BitVec 64 × BitVec 64)) : Option Hash256 :=
  let tp := 2 + s.cells.length + wit.length
  let arena : Cells := ([(0#64, 0#64), (BitVec.ofNat 64 tp, 0#64)] ++ s.cells ++ wit ++
    [(2#64, BitVec.ofNat 64 s.cells.length)] ++ hdr).toArray
  let (o, arena) := (runRegion 0#64 1#64 (s.arg1 false) 65536#64 []).run arena
  let c := fun i => arena.getD i (0#64, 0#64)
  if o.status = 0#64 then
    some ((c o.ret.toNat).1, (c o.ret.toNat).2, (c (o.ret.toNat ^^^ 1)).1, (c (o.ret.toNat ^^^ 1)).2)
  else none

def w (n : Nat) : BitVec 64 := BitVec.ofNat 64 n
def pk (lo hi : Nat) : BitVec 64 := w (lo + hi * 2 ^ 32)
def cells1 (xs : List Nat) : List (BitVec 64 × BitVec 64) := xs.map fun x => (w x, 0#64)

/-- Whether an accepted run on `p`'s cells settles `p`'s digest. -/
def settles (p : TacticProblem) (root : Option Hash256) : Bool := root == some (p.statement.digest ts12)

/-! ### Farkas: cells `[c₀₀, c₁₀, c₀₁, c₁₁, b₀, b₁]`, multipliers from cell 8 -/

/-- `x - y ≤ -2`, `-x + y ≤ -1`. -/
def farkasUnsat : TacticProblem := .lin 2 [⟨[1, -1], -2⟩, ⟨[-1, 1], -1⟩]
/-- `x - y ≤ 2`, `-x + y ≤ 1`, satisfied by `x = y = 0`. -/
def farkasSat : TacticProblem := .lin 2 [⟨[1, -1], 2⟩, ⟨[-1, 1], 1⟩]
/-- `0 ≤ 1, 0 ≤ -1, 0 ≤ -1, 0 ≤ 1, 0 ≤ 2, 0 ≤ 1`: the cells of `farkasSat` as six right-hand sides. -/
def farkasReread : TacticProblem := .lin 0 ([1, -1, -1, 1, 2, 1].map fun b => ⟨[], b⟩)

#guard settles farkasUnsat (runRoot farkasUnsat.statement (cells1 [1, 1]) [(pk 2 2, w 8)])
#guard (runRoot farkasSat.statement (cells1 [1, 1]) [(pk 2 2, w 8)]).isNone
#guard farkasSat.statement.cells == farkasReread.statement.cells
#guard settles farkasReread (runRoot farkasSat.statement (cells1 [0, 1, 0, 0, 0, 0]) [(pk 0 6, w 8)])
#guard !settles farkasSat (runRoot farkasSat.statement (cells1 [0, 1, 0, 0, 0, 0]) [(pk 0 6, w 8)])

/-! ### LRAT -/

def amt (step var sign just : Nat) : BitVec 64 := w (step + var * 2 ^ 24 + sign * 2 ^ 48 + just * 2 ^ 49)

/-- `(x₀), (¬x₀)`: cells 2, 3 literals, 4, 5 clause table. -/
def lratUnsat : TacticProblem := .cnf [[0], [1]]
/-- `(x₀)`, satisfiable: cell 2 the literal, cell 3 the clause table. -/
def lratSat : TacticProblem := .cnf [[0]]

-- cell 6 the learned empty clause, 7..10 two assignment rows, 11 conflict table, 12..13 plan, 14 witness list
#guard settles lratUnsat (runRoot lratUnsat.statement
  [(0, 0), (amt 1 0 0 1, 0), (w 14, 0), (amt 1 0 0 2, w 1), (0, 0), (w 1, 0), (0, 0), (w 1, 0), (0, 0)]
  [(pk 2 1, pk 2 2), (w 7, w 11), (w 12, 0)])
-- the literal cell of `(x₀)` read as the pointer of an empty clause: accepted, and not as `(x₀)`
def lratRereadWit : List (BitVec 64 × BitVec 64) :=
  [(0, 0), (amt 1 0 0 1, w 1), (w 12, 0), (amt 1 0 0 2, w 1), (0, 0), (0, 0), (0, 0), (w 2, 0), (0, 0)]
#guard (runRoot lratSat.statement lratRereadWit [(pk 1 1, pk 1 2), (w 5, w 9), (w 10, 0)]).isNone
#guard (runRoot lratSat.statement lratRereadWit [(pk 2 1, pk 0 2), (w 5, w 9), (w 10, 0)]).isSome
#guard !settles lratSat (runRoot lratSat.statement lratRereadWit [(pk 2 1, pk 0 2), (w 5, w 9), (w 10, 0)])

/-! ### Sparse polynomials: generator `x₀`; the goal has a pointer and a length in the header -/

def pacMember : TacticProblem := .pac [[(1#64, 1)]] [(1#64, 1)]
/-- `1 ∉ ⟨x₀⟩`. -/
def pacNonMember : TacticProblem := .pac [[(1#64, 1)]] [(0#64, 1)]

-- cells 5..8 the step, 9 its plan, 10..13 the cancellation, 14 its plan, 15 the accumulator, 16.. steps
#guard settles pacMember (runRoot pacMember.statement
  [(0, 0), (w 3, w 1), (w 15, w 1), (0, packCoeff 1), (w 1, 0),
   (w 15, w 1), (w 4, w 1), (0, 0), (0, packCoeff (-1)), (w 3, 0), (w 1, packCoeff 1),
   (0, w 5), (w 9, 0), (w 10, w 14), (0, 0)]
  [(pk 1 4, pk 1 1), (w 16, 0)])
def pacRereadWit (len : Nat) : List (BitVec 64 × BitVec 64) :=
  [(0, 0), (w 4, w len), (0, 0), (0, packCoeff (-1)), (w 5, w 11), (0, 0), (w 1, 0)]
#guard (runRoot pacNonMember.statement (pacRereadWit 1) [(pk 1 4, pk 1 0), (w 9, 0)]).isNone
#guard (runRoot pacNonMember.statement (pacRereadWit 0) [(pk 1 4, pk 0 0), (w 9, 0)]).isSome
#guard !settles pacNonMember (runRoot pacNonMember.statement (pacRereadWit 0) [(pk 1 4, pk 0 0), (w 9, 0)])

/-! ### CRT mode: `(t + 1)² = t² + 2 t + 1` at `17` -/

def crtPoint : TacticProblem := .crt 17 [[1, 1]] [1, 2, 1]
-- cells 8, 9 the cofactor, 10 its descriptor, 11..13 the evaluation header
def crtRun (point : Nat) : Option Hash256 :=
  runRoot crtPoint.statement
    [(packCoeff 1, 0), (packCoeff 1, 0), (w 8, w 2), (w point, pk 1 3), (w 2, w 5), (w 10, 0)]
    [(pk 1 5, pk 3 0), (0, w 11)]
#guard settles crtPoint (crtRun 17)
-- another point is another statement
#guard (crtRun 18).isSome && !settles crtPoint (crtRun 18)

/-! ### Congruence closure -/

/-- `f, g, a, b, c, g a, g c, f (g a), f b` with `a = c`, `g c = b`; query `f (g a) = f b`. -/
def ccEntailed : TacticProblem :=
  .cc [.atom 0, .atom 1, .atom 2, .atom 3, .atom 4, .app 1 2, .app 1 4, .app 0 5, .app 0 3] [(2, 4), (6, 3)] 7 8
/-- Two atoms and `app 0 0`, no hypotheses, query `0 = 1`. -/
def ccUnrelated : TacticProblem := .cc [.atom 0, .atom 1, .app 0 0] [] 0 1

def ccw (rep rank why arg : Nat) : BitVec 64 × BitVec 64 := (w (rep + rank * 2 ^ 24 + why * 2 ^ 48), w arg)
#guard settles ccEntailed (runRoot ccEntailed.statement
  [ccw 0 0 0 0, ccw 1 0 0 0, ccw 4 1 1 0, ccw 3 0 0 0, ccw 4 0 0 0, ccw 3 2 2 6, ccw 3 1 1 2, ccw 8 3 2 8,
    ccw 8 0 0 0] [(pk 9 2, w 14)])
#guard (runRoot ccUnrelated.statement [ccw 0 0 0 0, ccw 0 1 1 0, ccw 2 0 0 0] [(pk 3 0, w 6)]).isNone
-- the application cell read as the hypothesis `1 = 0`: accepted, and not as `ccUnrelated`
#guard (runRoot ccUnrelated.statement [ccw 0 0 0 0, ccw 0 1 1 0] [(pk 2 1, w 6)]).isSome
#guard !settles ccUnrelated (runRoot ccUnrelated.statement [ccw 0 0 0 0, ccw 0 1 1 0] [(pk 2 1, w 6)])

/-! ### Digest literals -/

def digestHex (p : TacticProblem) : String :=
  let d := p.statement.digest ts12
  String.join (([d.1, d.2.1, d.2.2.1, d.2.2.2].flatMap leBytes).map PanZk.Zkvm.SemVmBookDigest.hexByte)

/-- The goal `(x₀ + x₁)²` over the generator `x₀ + x₁`. -/
def pacSquare : TacticProblem :=
  .pac [[(0x1#64, 1), (0x10000#64, 1)]] [(0x2#64, 1), (0x10001#64, 2), (0x20000#64, 1)]

def u64RoundtripDigestHex : String := "3f0a83174b4af15c6ccc5befb9477622dec18b1d2ae2e241b03f7c450af5807b"
def farkasUnsatDigestHex : String := "ba51a26f68a59023ee04c2b0c740e58898605e7f647f18428651abb80280ce87"
def pacSquareDigestHex : String := "677000054dfd285b2050a43058e3b54543aa8e59116e14cc0797f748b05b9009"
def crtPointDigestHex : String := "743b68797746ccb616dd8ffc82b6c9440b2a7afcefc30f263fdb8f329f4460d9"
def ccEntailedDigestHex : String := "773e710dabb3d3e4db729c54eb63255fcf12823e287a98ec119d898d4a37d413"

#guard digestHex (.cnf u64RoundtripNegCnf) == u64RoundtripDigestHex
#guard digestHex farkasUnsat == farkasUnsatDigestHex
#guard digestHex pacSquare == pacSquareDigestHex
#guard digestHex crtPoint == crtPointDigestHex
#guard digestHex ccEntailed == ccEntailedDigestHex

end PanZk.ZkLean.ReflectiveTacticReceiptExamples
