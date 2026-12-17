import PanZk.Zkvm.TransparentRun

/-! # Writing a child's verifier against its transcript

`VM` is the monad a coprocessor's transparent verifier is written in. It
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
  value in six words (`exportWords`): its five limbs, then a word no program
  reads. Every exports offset is then a multiple of six, a whole number of
  cells, so two runs whose programs differ only in where their exports start
  have equal programs relative to their origins. -/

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

structure St where
  /-- The program, last step first. -/
  rops : List VOp := []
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

def St.prog (st : St) : List VOp := st.rops.reverse
def St.calls (st : St) : List (Nat × Bool) := st.rcalls.reverse

abbrev VM := StateM St

/-- A field value of the program under construction. -/
abbrev V := Nat

def value (op : VOp) : VM V :=
  modifyGet fun st => (st.nreg, { st with rops := op :: st.rops, nreg := st.nreg + 1 })

def check (op : VOp) : VM Unit := modify fun st => { st with rops := op :: st.rops }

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
def tickAbsorb : VM Nat := modifyGet fun st =>
  (st.cur.apos, { st with cur := st.cur.absorb.1, rcalls := st.cur.absorb.2.reverse ++ st.rcalls })

/-- `Duplex::draw`: the drawn word's offset in stream 1. -/
def tickDraw : VM Nat := modifyGet fun st =>
  (st.cur.draw.1, { st with cur := st.cur.draw.2.1, rcalls := st.cur.draw.2.2.reverse ++ st.rcalls })

/-- `Duplex::align`. -/
def align : VM Unit := modify fun st =>
  { st with cur := st.cur.align.1, rcalls := st.cur.align.2.reverse ++ st.rcalls }

/-- Absorb a word the schedule fixes (a header word, a run counter, a count). -/
def absorbConst (w : BitVec 64) : VM Unit := do
  let off ← tickAbsorb
  check (.word 0 off w)

/-- Absorb a word the schedule fixes but that differs between runs whose
programs are otherwise equal (a run's index, a segment's index): the program
does not check it, so equal runs share one region, and `St.pins` records it
for the emitter's step of pinned words. -/
def absorbPinned (w : BitVec 64) : VM Unit := do
  let off ← tickAbsorb
  modify fun st => { st with pins := (off, w) :: st.pins }

/-- Absorb `n` words this program does not constrain; their first offset. -/
def absorbFree (n : Nat) : VM Nat := do
  let off := (← get).cur.apos
  for _ in List.range n do
    let _ ← tickAbsorb
  return off

/-- A field value the prover sent: five absorbed words. -/
def recv1 : VM V := do
  let off ← absorbFree 5
  value (.input 0 off)

def recv (n : Nat) : VM (List V) := (List.range n).mapM fun _ => recv1

/-- Draw `n` words; the first one's offset in stream 1. -/
def drawWords (n : Nat) : VM Nat := do
  let off ← tickDraw
  for _ in List.range (n - 1) do
    let _ ← tickDraw
  return off

/-- A drawn field value: five drawn words. -/
def challenge : VM V := do
  let off ← drawWords 5
  value (.input 1 off)

def challenges (n : Nat) : VM (List V) := (List.range n).mapM fun _ => challenge

def const (c : BinExt320) : VM V := value (.const c)
def lin (c : BinExt320) (ts : List (V × BinExt320)) : VM V := value (.lin c ts)
def add (a b : V) : VM V := lin 0 [(a, 1), (b, 1)]
def sum (xs : List V) : VM V := lin 0 (xs.map fun x => (x, 1))
def scale (k : BinExt320) (a : V) : VM V := lin 0 [(a, k)]
def mul (a b : V) : VM V := value (.mul a b)
def assertZero (a : V) : VM Unit := check (.zero a)
def assertEq (a b : V) : VM Unit := do assertZero (← add a b)

/-- The words a field value takes in the exports stream: five limbs and one
unread word, so that every value starts on a cell. -/
def exportWords : Nat := 6

/-- The next field value of the exports stream, taken as given. -/
def given : VM V := do
  let off ← modifyGet fun st => (st.epos, { st with epos := st.epos + exportWords })
  value (.input 2 off)

/-- State that the next field value of the exports stream is `v`. -/
def export1 (v : V) : VM Unit := do assertEq (← given) v

def «export» (vs : List V) : VM Unit := vs.forM export1

/-- Pass the next field value of the exports stream, which must be the
constant `b`, without reading it: a coordinate of a lifted claim that the
closing step checks (`TransparentClosing.claimPoint`). `St.consts` records it,
and the emitter writes no book unless the closing step checks it. -/
def skipExport (b : Bool) : VM Unit :=
  modify fun st => { st with epos := st.epos + exportWords, consts := (st.epos, b) :: st.consts }

/-- `eq(x, y) = Π_i (1 + x_i + y_i)` in characteristic two. -/
def eqEval (xs ys : List V) : VM V := do
  let mut acc ← const 1
  for (x, y) in xs.zip ys do
    acc ← mul acc (← lin 1 [(x, 1), (y, 1)])
  return acc

/-- `dsig_field`'s interpolation node `i` (`BinExt::domain_node`). -/
def node (i : Nat) : BinExt320 := BinExt320.ofWords i 0 0 0 0

/-- `1 / Π_{j ≠ i} (node i + node j)` over the nodes `0 .. d`. -/
def lagrangeWeights (d : Nat) : List BinExt320 :=
  (List.range (d + 1)).map fun i =>
    BinExt320.inv (((List.range (d + 1)).filter (· != i)).foldl (fun acc j => acc * (node i + node j)) 1)

/-- `lagrangeWeights d` for `d < 32`, each computed once, at its first use: an
inversion in `BinExt320` takes about half a second in the interpreter that runs
the emitter, and every round of a sum-check needs the weights of its degree. -/
def lagrangeCache : Array (Thunk (List BinExt320)) :=
  (Array.range 32).map fun d => Thunk.mk fun _ => lagrangeWeights d

/-- `lagrangeWeights`, read from `lagrangeCache` when it holds the degree. -/
def cachedWeights (d : Nat) : List BinExt320 :=
  match lagrangeCache[d]? with
  | some w => w.get
  | none => lagrangeWeights d

theorem cachedWeights_eq (d : Nat) : cachedWeights d = lagrangeWeights d := by
  unfold cachedWeights lagrangeCache
  split
  · next w h =>
    simp only [Array.getElem?_map, Array.getElem?_range, Option.map_eq_some_iff] at h
    obtain ⟨d', h1, rfl⟩ := h
    split at h1 <;> simp_all [Thunk.get]
  · rfl

/-- `dsig_field::sumcheck::reduce_round`: the round polynomial of degree `d`
with message `[p(0), p(node 2), .., p(node d)]` and `p(1) = claim + p(0)`,
evaluated at `r`. -/
def reduceRound (d : Nat) (claim : V) (msg : List V) (r : V) : VM V := do
  let p1 ← add claim (msg.getD 0 0)
  let ys := [msg.getD 0 0, p1] ++ msg.drop 1
  let ds ← (List.range (d + 1)).mapM fun j => lin (node j) [(r, 1)]
  let ws := cachedWeights d
  let mut terms : List (V × BinExt320) := []
  for i in List.range (d + 1) do
    let mut acc := ys.getD i 0
    for j in (List.range (d + 1)).filter (· != i) do
      acc ← mul acc (ds.getD j 0)
    terms := terms ++ [(acc, ws.getD i 0)]
  lin 0 terms

/-- `dsig_slab::hidden::verify_rounds` in the transparent mode: `vars` rounds
of degree `d` against `claim`; the point and the reduced claim. -/
def verifyRounds (claim : V) (vars d : Nat) : VM (List V × V) := do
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
def verifyQuadRounds (claim : V) (vars : Nat) : VM (List V × V) := do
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

/-- Run `m` from the duplex position `cur`. -/
def build {α : Type} (cur : Cursor) (m : VM α) : α × St := m.run { cur }

end PanZk.Zkvm.TransparentVm
