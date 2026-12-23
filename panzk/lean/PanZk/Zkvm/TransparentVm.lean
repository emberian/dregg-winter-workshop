import PanZk.Zkvm.TransparentRun

/-! # Writing a child's verifier against its transcript

`VM F` is the monad a coprocessor's transparent verifier is written in, for
proofs over the challenge field `F` (`bin320`: five words a value; `bin192`:
three). It
plays the part `dsig_slab::hidden::Algebra` and `BinTranscript` play in Rust:
`recv` is a value the prover sent (absorbed), `challenge` a drawn value, and
`mul`, `lin`, `assertZero` the verifier's arithmetic and checks. Running a
`VM` computation does not verify anything. It produces

* the `TransparentRun.VOp` program whose compiled region performs the checks,
* the duplex call schedule (`St.calls`): which words each permutation call
  absorbs and whether its output is drawn from.

The cursor mirrors `dsig_field::Duplex` word for word (`tickAbsorb` is
`Duplex::absorb`, `tickDraw` is `Duplex::draw`, `align` is `Duplex::align`),
so stream offsets are fixed when the book is emitted:

* stream 0 holds every absorbed word in order;
* stream 1 holds the 17 rate words of every drawn-from call, concatenated, so
  consecutive draws are consecutive words even across a call boundary;
* stream 2 holds what a run exports to the rest of the book (its table claims
  and public-matrix claims) and what it takes as given from there, each field
  value in `exportWords F = F.words + 1` words: its limbs, then a word no
  program reads. Both fields have an odd number of limbs, so every exports
  offset is a whole number of cells, and two runs whose programs differ only in
  where their exports start have equal programs relative to their origins. -/

namespace PanZk.Zkvm.TransparentVm

open PanZk.Zkvm.TransparentRun
open Dsig.BinField

set_option autoImplicit false

/-- The duplex position: `dsig_field::Duplex` without its state words. -/
structure Cursor where
  /-- Words absorbed so far. -/
  apos : Nat := 0
  /-- Words of the pending block. -/
  pend : Nat := 0
  squeezing : Bool := false
  /-- Next word of the current drawn-from call's output. -/
  spos : Nat := 0
  /-- Drawn-from calls so far. -/
  sblocks : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- **A structured operation**: steps `first ..< last` of a program are one computation, named by its kind and parameters, that
reads the values `args` (and the words of the streams its steps read) and leaves the values `outs` for the steps after it. The
steps are its meaning. A machine that knows the kind may run it as a loop instead (`dsig_solana_wire::semvm`), and nothing that
runs the steps reads this. -/
structure Mark where
  kind : Nat
  params : List Nat
  args : List Nat
  outs : List Nat
  first : Nat
  last : Nat
  deriving Repr, DecidableEq

structure St (F : ChallengeField) where
  /-- The program, last step first. -/
  rops : List (VOp F) := []
  nreg : Nat := 0
  cur : Cursor := {}
  /-- The duplex calls, last first: block length and whether drawn from. -/
  rcalls : List (Nat × Bool) := []
  /-- Next word of the exports stream. -/
  epos : Nat := 0
  /-- Absorbed words the program does not check, each with the word it must
  be (`absorbPinned`), last first. The emitter checks them in a step of their
  own. -/
  pins : List (Nat × BitVec 64) := []
  /-- Field values of the exports stream the program does not read, each with
  the constant it must be (`skipExport`), last first. The emitter requires the
  closing step to check each. -/
  consts : List (Nat × Bool) := []
  /-- The structured operations of the program, last first. -/
  marks : List Mark := []

variable {F : ChallengeField}

def St.prog (st : St F) : List (VOp F) := st.rops.reverse
def St.calls (st : St F) : List (Nat × Bool) := st.rcalls.reverse

abbrev VM (F : ChallengeField) := StateM (St F)

/-- A field value of the program under construction. -/
abbrev V := Nat

def value (op : VOp F) : VM F V :=
  modifyGet fun st => (st.nreg, { st with rops := op :: st.rops, nreg := st.nreg + 1 })

def check (op : VOp F) : VM F Unit := modify fun st => { st with rops := op :: st.rops }

/-- The kinds of structured operation. -/
inductive Kind where
  /-- `eq(x, i)` for every index `i` of the coordinates `args`, coordinate 0 the low bit. -/
  | table
  /-- Rounds of a sum-check of degree `params[0]` from the claim `args[0]`: the point, then the claim it leaves. -/
  | rounds
  /-- Rounds `(c0, c2)` of degree 2, likewise. -/
  | quads
  /-- The constants of a region's rows, by side (`TransparentRows.constants`): the `eq` of each row, `params[0]` of them, that of
  each bit of a word, and the weights of the second and third sides. -/
  | constants
  /-- The terms of a region's rows, by shift and side (`TransparentRows.weight`): the `eq` of each row, `params[0]` of them, that
  of each word, `params[1]`, the forms of the shifts, and the weights of the second and third sides. -/
  | rows
  /-- `eq(x, i)` for each index `i` of `params`. -/
  | index
  /-- A computation that occurs more than once: its steps, read from its own first words, are the same each time. -/
  | body
  /-- `eq` of the place of each piece of a layout's tiling at a point of the table (`TransparentClosing.pieceSelectors`). -/
  | selectors
  /-- The weight of a claim's point at a point of the table, through the tiling (`TransparentClosing.tilingWeight`). -/
  | tiling
  /-- `Σ_i β^i x_i`, the values and then `β`. -/
  | horner
  /-- `Σ_i x_i y_i`, the `x` and then the `y`. -/
  | dot
  /-- For each index `i` of `params` past the first the product of the first `params[0]` values and `eq(x, i)` at the others. -/
  | columns
  /-- The first value times each of the others. -/
  | scale
  /-- The first half of the values, each added to one of the second (`TransparentRows.halveTable`). -/
  | halve
  /-- `Σ_i β^i L_i(x)` for `n` weights on one segment that are words of a record: a batch's claims (`TransparentLinks.SegClaims.runs`), or
  the words one claim of a pointer link combines, `β` its `γ` (`TransparentLinks.columnsWeight`, `portsWeight`). The parameters are
  `e q n` and then the words `w p i`, `n` of each port `p`: `L_i(x) = low_i · Σ_p π_p · eq(x_≥6, w p i)`, where `low_i` is
  `eq(x_<6, 0)` when `i < e` and `eq(x_<6, τ)` otherwise. The values are the six of `τ`, the `q` of `π`, those of `x`, then `β`; `q = 0`
  is one port of weight one. `TransparentRuns` has the closed form of the sum over consecutive words. -/
  | runs
  deriving Repr, DecidableEq

/-- Run `m` and note that its steps are one structured operation. -/
def marked {α : Type} (kind : Kind) (params : List Nat) (args : List V) (outs : α → List V) (m : VM F α) : VM F α := do
  let first := (← get).rops.length
  let a ← m
  modify fun st => { st with marks := ⟨kind.ctorIdx, params, args, outs a, first, st.rops.length⟩ :: st.marks }
  return a

/-- `Duplex::absorb` on the position: the cursor after it and the call it
makes, `[(16, false)]` when it flushes a full block. -/
def Cursor.absorb (c : Cursor) : Cursor × List (Nat × Bool) :=
  let c := if c.squeezing then { c with squeezing := false, pend := 0, spos := 0 } else c
  if c.pend = 16 then ({ c with pend := 1, apos := c.apos + 1 }, [(16, false)])
  else ({ c with pend := c.pend + 1, apos := c.apos + 1 }, [])

/-- `Duplex::draw` on the position: the drawn word's offset in stream 1, the
cursor after it and the call it makes. -/
def Cursor.draw (c : Cursor) : Nat × Cursor × List (Nat × Bool) :=
  if !c.squeezing then
    (17 * c.sblocks, { c with pend := 0, squeezing := true, spos := 1, sblocks := c.sblocks + 1 }, [(c.pend, true)])
  else if c.spos = 17 then (17 * c.sblocks, { c with spos := 1, sblocks := c.sblocks + 1 }, [(0, true)])
  else (17 * (c.sblocks - 1) + c.spos, { c with spos := c.spos + 1 }, [])

/-- `Duplex::align` on the position: the cursor after it and the call it makes. -/
def Cursor.align (c : Cursor) : Cursor × List (Nat × Bool) :=
  ({ c with squeezing := false, pend := 0, spos := 0 },
    if !c.squeezing && c.pend > 0 then [(c.pend, false)] else [])

/-- `Duplex::absorb`: the absorbed word's offset in stream 0. -/
def tickAbsorb : VM F Nat := modifyGet fun st =>
  (st.cur.apos, { st with cur := st.cur.absorb.1, rcalls := st.cur.absorb.2.reverse ++ st.rcalls })

/-- `Duplex::draw`: the drawn word's offset in stream 1. -/
def tickDraw : VM F Nat := modifyGet fun st =>
  (st.cur.draw.1, { st with cur := st.cur.draw.2.1, rcalls := st.cur.draw.2.2.reverse ++ st.rcalls })

/-- `Duplex::align`. -/
def align : VM F Unit := modify fun st =>
  { st with cur := st.cur.align.1, rcalls := st.cur.align.2.reverse ++ st.rcalls }

/-- Absorb a word the schedule fixes (a header word, a run counter, a count). -/
def absorbConst (w : BitVec 64) : VM F Unit := do
  let off ← tickAbsorb
  check (.word 0 off w)

/-- Absorb a word the schedule fixes but that differs between runs whose
programs are otherwise equal (a run's index, a segment's index): the program
does not check it, so equal runs share one region, and `St.pins` records it
for the emitter's step of pinned words. -/
def absorbPinned (w : BitVec 64) : VM F Unit := do
  let off ← tickAbsorb
  modify fun st => { st with pins := (off, w) :: st.pins }

/-- Absorb `n` words this program does not constrain; their first offset. -/
def absorbFree (n : Nat) : VM F Nat := do
  let off := (← get).cur.apos
  for _ in List.range n do
    let _ ← tickAbsorb
  return off

/-- A field value the prover sent: `F.words` absorbed words. -/
def recv1 : VM F V := do
  let off ← absorbFree F.words
  value (.input 0 off)

def recv (n : Nat) : VM F (List V) := (List.range n).mapM fun _ => recv1

/-- Draw `n` words; the first one's offset in stream 1. -/
def drawWords (n : Nat) : VM F Nat := do
  let off ← tickDraw
  for _ in List.range (n - 1) do
    let _ ← tickDraw
  return off

/-- A drawn field value: `F.words` drawn words. -/
def challenge : VM F V := do
  let off ← drawWords F.words
  value (.input 1 off)

def challenges (n : Nat) : VM F (List V) := (List.range n).mapM fun _ => challenge

def const (c : F.E) : VM F V := value (.const c)
def lin (c : F.E) (ts : List (V × F.E)) : VM F V := value (.lin c ts)
def add (a b : V) : VM F V := lin 0 [(a, 1), (b, 1)]
def sum (xs : List V) : VM F V := lin 0 (xs.map fun x => (x, 1))
def scale (k : F.E) (a : V) : VM F V := lin 0 [(a, k)]
def mul (a b : V) : VM F V := value (.mul a b)
def assertZero (a : V) : VM F Unit := check (.zero a)
def assertEq (a b : V) : VM F Unit := do assertZero (← add a b)

/-- The words a field value takes in the exports stream: its limbs and one
unread word, so that every value starts on a cell. -/
def exportWords (F : ChallengeField) : Nat := F.words + 1

theorem exportWords_bin320 : exportWords bin320 = 6 := rfl
theorem exportWords_bin192 : exportWords bin192 = 4 := rfl

/-- A value of the field is drawn from one block of the duplex: at most 17 words, so the words of a value drawn after
an absorb are consecutive words of one call's output. Both fields proofs are made over are such. -/
class OneBlock (F : ChallengeField) : Prop where
  words_le : F.words ≤ 17

instance : OneBlock bin320 := ⟨by decide⟩
instance : OneBlock bin192 := ⟨by decide⟩

/-- The next field value of the exports stream, taken as given. -/
def given : VM F V := do
  let off ← modifyGet fun st => (st.epos, { st with epos := st.epos + exportWords F })
  value (.input 2 off)

/-- State that the next field value of the exports stream is `v`. -/
def export1 (v : V) : VM F Unit := do assertEq (← given) v

def «export» (vs : List V) : VM F Unit := vs.forM export1

/-- Pass the next field value of the exports stream, which must be the
constant `b`, without reading it: a coordinate of a lifted claim that the
closing step checks (`TransparentClosing.claimPoint`). `St.consts` records it,
and the emitter writes no book unless the closing step checks it. -/
def skipExport (b : Bool) : VM F Unit :=
  modify fun st => { st with epos := st.epos + exportWords F, consts := (st.epos, b) :: st.consts }

/-- `eq(x, y) = Π_i (1 + x_i + y_i)` in characteristic two. -/
def eqEval (xs ys : List V) : VM F V := do
  let mut acc ← const 1
  for (x, y) in xs.zip ys do
    acc ← mul acc (← lin 1 [(x, 1), (y, 1)])
  return acc

/-- `dsig_field`'s interpolation node `i` (`BinExt::domain_node`): the element `i` of the base field. -/
def node (i : Nat) : F.E := F.base i

theorem node_bin320 (i : Nat) : node (F := bin320) i = BinExt320.ofWords i 0 0 0 0 := rfl

/-- `1 / Π_{j ≠ i} (node i + node j)` over the nodes `0 .. d`. -/
def lagrangeWeights (F : ChallengeField) (d : Nat) : List F.E :=
  (List.range (d + 1)).map fun i =>
    F.inv (((List.range (d + 1)).filter (· != i)).foldl (fun acc j => acc * (node i + node j)) 1)

/-- `lagrangeWeights F d` for `d < 32`, each computed at its first use: an
inversion in `GF(2^320)` takes about half a second in the interpreter that runs
the emitter, and every round of a sum-check needs the weights of its degree. -/
def lagrangeThunks (F : ChallengeField) : Array (Thunk (List F.E)) :=
  (Array.range 32).map fun d => Thunk.mk fun _ => lagrangeWeights F d

theorem lagrangeThunks_get (F : ChallengeField) (d : Nat) (w : Thunk (List F.E))
    (h : (lagrangeThunks F)[d]? = some w) : w.get = lagrangeWeights F d := by
  unfold lagrangeThunks at h
  simp only [Array.getElem?_map, Array.getElem?_range, Option.map_eq_some_iff] at h
  obtain ⟨d', h1, rfl⟩ := h
  split at h1 <;> simp_all [Thunk.get]

/-- The thunks of the two fields proofs are made over, each array built once. -/
def lagrangeCache320 : Array (Thunk (List bin320.E)) := lagrangeThunks bin320
def lagrangeCache192 : Array (Thunk (List bin192.E)) := lagrangeThunks bin192

/-- Whether `F` is `G`, by their data: the modulus, the width and the generator. -/
def sameField (F G : ChallengeField) : Decidable (F = G) :=
  if h1 : F.m.low = G.m.low then
    if h2 : F.bits = G.bits then
      if h3 : F.generator.1 = G.generator.1 then
        isTrue (by
          obtain ⟨⟨fl, _⟩, _, _, _, ⟨fg, _⟩, _⟩ := F
          obtain ⟨⟨gl, _⟩, _, _, _, ⟨gg, _⟩, _⟩ := G
          dsimp only at h1 h2 h3
          subst h1 h2 h3
          rfl)
      else isFalse fun e => h3 (by subst e; rfl)
    else isFalse fun e => h2 (by subst e; rfl)
  else isFalse fun e => h1 (by subst e; rfl)

/-- `lagrangeWeights`, read from the field's cache when it holds the degree. -/
def cachedWeights (F : ChallengeField) (d : Nat) : List F.E :=
  match sameField F bin320 with
  | isTrue h => h ▸ (match lagrangeCache320[d]? with
    | some w => w.get
    | none => lagrangeWeights bin320 d)
  | isFalse _ =>
    match sameField F bin192 with
    | isTrue h => h ▸ (match lagrangeCache192[d]? with
      | some w => w.get
      | none => lagrangeWeights bin192 d)
    | isFalse _ => lagrangeWeights F d

theorem cachedWeights_eq (F : ChallengeField) (d : Nat) : cachedWeights F d = lagrangeWeights F d := by
  unfold cachedWeights
  split
  · next h _ =>
    subst h
    show (match lagrangeCache320[d]? with
      | some w => w.get
      | none => lagrangeWeights bin320 d) = _
    split
    · next w hw => exact lagrangeThunks_get bin320 d w hw
    · rfl
  · split
    · next h _ =>
      subst h
      show (match lagrangeCache192[d]? with
        | some w => w.get
        | none => lagrangeWeights bin192 d) = _
      split
      · next w hw => exact lagrangeThunks_get bin192 d w hw
      · rfl
    · rfl

/-- `dsig_field::sumcheck::reduce_round`: the round polynomial of degree `d`
with message `[p(0), p(node 2), .., p(node d)]` and `p(1) = claim + p(0)`,
evaluated at `r`. -/
def reduceRound (d : Nat) (claim : V) (msg : List V) (r : V) : VM F V := do
  let p1 ← add claim (msg.getD 0 0)
  let ys := [msg.getD 0 0, p1] ++ msg.drop 1
  let ds ← (List.range (d + 1)).mapM fun j => lin (node j) [(r, 1)]
  let ws := cachedWeights F d
  let mut terms : List (V × F.E) := []
  for i in List.range (d + 1) do
    let mut acc := ys.getD i 0
    for j in (List.range (d + 1)).filter (· != i) do
      acc ← mul acc (ds.getD j 0)
    terms := terms ++ [(acc, ws.getD i 0)]
  lin 0 terms

/-- `dsig_slab::hidden::verify_rounds` in the transparent mode: `vars` rounds
of degree `d` against `claim`; the point and the reduced claim. -/
def roundsSteps (claim : V) (vars d : Nat) : VM F (List V × V) := do
  let mut claim := claim
  let mut point : List V := []
  for _ in List.range vars do
    let msg ← recv d
    let r ← challenge
    claim ← reduceRound d claim msg r
    point := point ++ [r]
  return (point, claim)

/-- `dsig_slab::hidden::verify_quad_rounds`: messages `(c0, c2)` of
`g = c0 + c1 X + c2 X^2` with `c1 = claim + c2`, so
`g(r) = c0 + (claim + c2 + c2 r) r`. -/
def quadRoundsSteps (claim : V) (vars : Nat) : VM F (List V × V) := do
  let mut claim := claim
  let mut point : List V := []
  for _ in List.range vars do
    let c0 ← recv1
    let c2 ← recv1
    let r ← challenge
    let inner ← lin 0 [(claim, 1), (c2, 1), (← mul c2 r, 1)]
    claim ← add c0 (← mul inner r)
    point := point ++ [r]
  return (point, claim)

/-- `roundsSteps`, one structured operation. -/
def verifyRounds (claim : V) (vars d : Nat) : VM F (List V × V) :=
  marked .rounds [d, vars] [claim] (fun r => r.1 ++ [r.2]) (roundsSteps claim vars d)

/-- `quadRoundsSteps`, one structured operation. -/
def verifyQuadRounds (claim : V) (vars : Nat) : VM F (List V × V) :=
  marked .quads [vars] [claim] (fun r => r.1 ++ [r.2]) (quadRoundsSteps claim vars)

/-- Run `m` from the duplex position `cur`. -/
def build {α : Type} (cur : Cursor) (m : VM F α) : α × St F := m.run { cur }

end PanZk.Zkvm.TransparentVm
