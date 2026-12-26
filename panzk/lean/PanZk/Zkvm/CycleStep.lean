import PanZk.Zkvm.CycleBase
import PanZk.Zkvm.CyclePieces
import Dsig.Sheetpan.LineSound
import Dsig.Sheetpan.HeaderSound

/-! # The `step` field of `CycleSound.Residual`, for the registered Step keys

The Step key of a registration verifies one child and folds the claim the
child carries with the fresh claim of that verification. The Step key of a
tree registration carries, besides the child verifier, these Lean pieces
and circuits:

* `Work.template` (`work::step`) in one or more lanes. `block_field`
  applies `CycleWork.step_sound` to the child’s pinned frame and the
  statement. Each lane applies the registered relation and extends the
  digest. The size counts one Step for the whole block.
* the gate `CycleCounter.quadStepGate` over the counter segment
  (`cycle_key::build` lowers `quad_step_gate.wprg` row for row):
  `quadStepGate_sound` states the kind is 0 to 3, the digest the child is
  verified under is `pick4` of the kind among the Base and carried
  digests, the new size is the old plus one and the selector words are
  the kind's two bits;
* `Line.Fixed` (`cycle_key::build`): the gate's Base digest words are the
  registered Base digest and its unused words zero: `LineSound.fixed_words`;
* `Line.template` (`line_gate::build`), the fold's rows:
  `LineSound.eqs`;
* `Line.Bind` (`cycle::prepare`): the child's pinned kind and size are
  the gate's, its pinned carry is the fold's old claim, the selector
  coordinates are the gate's selector words: `LineSound.bound`,
  `flagged`;
* `Line.Answers` (`cycle::prepare`): the proposed weight and correction are
  the child verifier's: `LineSound.answered`;
* `Line.Publish` (`cycle::publish`): the statement's kind, carried
  digests, size and carry are the gate's kind, carried digest words, new
  size and the folded claim: `LineSound.published`, `published_digests`;
* `Header.template` (`dynamic_header::record`): the seven digest words the
  child verifier absorbs from the child's statement header are the
  counter's words from the gate's selected word, its raw pins the child's
  pins and its packed words `SFP1 ‖ digest ‖ pins`:
  `HeaderSound.absorbed_eq`, `headed`, `packed`.

A table on which they all hold is `StepKey.Holds`. The Step shells of the
experiment `stepped e k p perm sk R` are, by definition, the statements of
such tables (read as `Cycle::read` reads them) at the tape `t :: b :: past`
whose coins `t` and `b` are the table's fold challenge and projection
challenge, where the strategy `p` played the fresh point with the proposed
answers at `past` and the fold of the pinned carry with the fresh claim at
`b :: past`, and where `R` holds of the child's pinned statement, the
child verifier's queried coordinates as the main segment holds them at the
key's slots (`queried`) and the proposed answers, under the digest the
child verifier absorbs from the child's statement header
(`headerDigest`). The fresh point is not recorded: `fresh_of_bind` makes
it, from `Line.Bind`'s rows, a fresh point of the key's geometry over those
queried coordinates (`Fresh`: its first coordinates are them, each ladder
the successive squares of its tapped coordinate), and the field theorems
take the child equations at it from `R` through `Reads`. A statement read as
`Cycle::read` reads it carries the registration's Step, Join and Shared
digests (`carries`: `Cycle::public` writes them). The
coins are drawn by the key's transcript after the child's statement, the
fresh point, the proposed answers and the quotient are absorbed
(`Fold::record`, `close`); that a Step receipt the Slab verifier accepts is
such a shell is knowledge soundness of the Slab proof under the Step key
and Fiat–Shamir for its transcript, the assumptions outside `Residual`.

`step_field` is `Residual.step` for that experiment, with
`R := Hashed.Relation (portHash perm) sk.c sk.p sk.hs` and
`H := stepDigest perm`: every row fact of the field (the line fold `Rows`,
the selector coordinates, the size, `R`, `H`, that the old claim, the
size, the kind and the frame are the child's pinned statement and the
proposed answers the child verifier's, and that the digest the child
verifier absorbs is `k.digest` of the child's kind: `header_selected`,
`select`) is a theorem about the emitted pieces above; the play, the tape and `pending` are what the experiment's
shells are. `CycleBase.base_field` holds on the same experiment with Base
shells `CycleBase.baseShell` (the Step shells are under another digest,
`withShell_other`), so one experiment has both fields as theorems and the
last `example` fills them. `CycleJoin` adds the Join and shared-opening
Join shells to the same experiment and fills `join` and `shared`
(`CycleJoin.tree_base_step` carries `base` and `step` past them);
`CycleResolve`, `CycleUnified` and `CyclePool` fill `resolve` and
`resolve2`.

The Step key of a chain registration (`Gate::Chain`, a key list of a leaf
and a Step over the one selector coordinate 221, `cycle.rs` `Form::lo`)
carries the same pieces at its own parameters, with the gate
`CycleCounter.stepGate` (`stepGate_sound`: the kind is 0 or 1, the
selected digest the Base digest at 0 and the carried Step digest at 1, the
size the child's plus one) and a fold of degree 80, whose quotient has 79
coefficients. Its shells (`chainShell`) play that quotient with a zero
leading coefficient, which leaves every value of the fold unchanged
(`rows_pad`). `chain_step_field` is `Residual.step` and
`chain_base_field` `Residual.base` on one experiment (`chained`), and the
chain `example` fills `base`, `step`, and `join` and `shared`, which a
key list without Join keys does not ask for.

Not covered here: what `R` records, that the child verifier's equations
hold at the pinned statement, its queried coordinates and the proposed
answers. `CycleUnified.Parts.records` is that record for the cycle child
verifier and `CycleUnified.Parts.reads` its `Reads`; which of its
conjuncts are still recorded rather than read from rows is listed there.
-/

namespace PanZk.Zkvm.CycleStep

open PanZk.Zkvm.CycleSound PanZk.Zkvm.CycleCounter PanZk.Zkvm.CycleWork PanZk.Zkvm.CycleLanes
open PanZk.Zkvm.CycleKeyList (Selects selects_one selects_two selects_append)
open PanZk.Zkvm.LineFold
open PanZk.Zkvm.CycleBase (ι countOf ext5 carryOf)
open PanZk.Zkvm.CyclePieces (reading reading_lawful)
open Dsig.Sheetpan Dsig.Sheetpan.Gen
open Dsig.Sheetpan.WorkSound (pinAt)
open PanZk.Zkvm.WordCompile (WordCircuit)

set_option autoImplicit false

/-! ## The registered key -/

/-- The segments of a Step key's table its pieces read: besides the work,
    tree, main, counter, line, pin and claims segments, the child's
    statement header. -/
structure Segs where
  work : Seg
  tree : Seg
  main : Seg
  counter : Seg
  line : Seg
  pin : Seg
  claims : Seg
  header : Seg

/-- Piece-local segments from a list. -/
def segsOf (l : List Seg) : Nat → Seg := fun i => l.getD i fun _ => 0

/-- What a Step key registers besides the parts every key shares: the step
    program `c` under ports `p` with hash ports `hs` and the work layout `y`
    (one copy), the statement position of the head (`cycle::prepare`'s
    `base`), the first ladder coordinate and the three tapped coordinates,
    the binary powers of the transcript coordinate a fresh point of the
    registration carries (`lift`, `cycle::Form::lift`), the main slots of the child verifier's queried coordinates, the pin and
    claims words of its static correction and weight, the number of words
    of the child's statement (`npins`), the header segment's lane variables
    (`hvars`, its variables less six) and the counter segment's word
    variables (`cv`, its variables less six). -/
structure StepKey where
  c : WordCircuit
  p : Ports
  hs : List HashPort
  y : Layout
  base : Nat
  taps : Nat
  tap0 : Nat
  tap1 : Nat
  tap2 : Nat
  lift : Nat
  slots : List Nat
  static : Nat
  weight : Nat
  npins : Nat
  hvars : Nat
  cv : Nat

/-- The work piece (`work::step`). -/
def StepKey.work (k : StepKey) : Piece := Work.template.piece (reg k.c k.p k.hs false k.y).params

/-- The fold's rows at the registration's claim width (`cycle.rs` `WIDTH` =
    224) and `q` quotient coefficients: 80 in a tree (degree 81), 79 in a
    chain (degree 80). -/
def foldq (q : Nat) : Piece := Line.template.piece [224, q]

/-- A tree fold at quotient degree `deg`: `deg + 1` coefficients, 80 at
    the default play (line degree 81), 81 for a key list with a third
    selector of deferred maps (`Form::degree` 82). -/
def fold (deg : Nat := 79) : Piece := foldq (deg + 1)

/-- `cycle::prepare`'s parameters for the one child of a tree Step key:
    head 27 words, carry width 224, the slot words of `quadStepGate` (kind
    28, size 29, selectors 50 and 47), selector coordinates 220 and 221,
    the carried digests at counter words 0, 7 and 14, and the squarings of
    the three ladders (seven of the scale, one less than the transcript
    powers, fifteen of the squeeze). -/
def StepKey.bindParams (k : StepKey) : List Nat :=
  [k.y.pinWord, k.base, 27, 224, 1, 28, 29, 50, 47, 220, 221, 0, 7, 14, k.taps, k.tap0, k.tap1, k.tap2,
    k.slots.length, 7, k.lift - 1, 15] ++ k.slots

def StepKey.bind (k : StepKey) : Piece := Line.Bind.template.piece k.bindParams

def StepKey.answers (k : StepKey) : Piece := Line.Answers.template.piece [k.static, k.weight]

/-- `cycle::publish` for a tree Step key: the gate's kind word 46 and new
    size 41, the carried digests at counter words 0, 7 and 14. -/
def StepKey.publish (k : StepKey) : Piece := Line.Publish.template.piece [k.base, 46, 41, 27, 224, 1, 0, 7, 14]

/-- `dynamic_header::record` for the child, whose digest the gate selects
    at counter word `chosen`. -/
def StepKey.header (k : StepKey) (chosen : Nat) : Piece :=
  Header.template.piece [chosen, k.npins, k.hvars, k.y.pinWord]

/-- `cycle_key::build`'s parameters for `Line.Fixed` on a counter of `wv`
    word variables, a gate of `words` words whose Base digest words start at
    `bw`, and the registered Base digest `kb`. -/
def fixedPs (wv bw words : Nat) (kb : Digest) : List Nat :=
  [wv, bw, words] ++ (List.range 7).map fun m => if h : m < 7 then (kb ⟨m, h⟩).toNat else 0

/-- What a key fixes in its counter segment besides its gate's rows. -/
def fixed (wv bw words : Nat) (kb : Digest) : Piece := Line.Fixed.template.piece (fixedPs wv bw words kb)

/-- A table on which the tree Step key's pieces and gate hold, with
    statement words `x` and registered Base digest `kb`. -/
def StepKey.Holds (perm : List UInt64 → List UInt64) (k : StepKey) (kb : Digest) (s : Segs) (x : Nat → UInt64)
    (deg : Nat := 79) : Prop :=
  k.work.WordsHold ops (segsOf [s.work, s.tree, s.main]) ∧ k.work.Linked (segsOf [s.work, s.tree, s.main]) ∧
  k.work.Permuted perm (segsOf [s.work, s.tree, s.main]) ∧ k.work.Published (segsOf [s.work, s.tree, s.main]) x ∧
  quadStepGate.Sat (fun i => word (s.counter i)) ∧ (fixed k.cv 21 70 kb).WordsHold ops (segsOf [s.counter]) ∧
  (fold deg).Holds reading (segsOf [s.line]) ∧
  k.bind.Holds reading (segsOf [s.main, s.counter, s.line]) ∧
  k.bind.WordsHold ops (segsOf [s.main, s.counter, s.line]) ∧
  k.answers.Linked (segsOf [s.pin, s.claims, s.line]) ∧
  k.publish.Published (segsOf [s.counter, s.line]) x ∧
  (k.header 34).Linked (segsOf [s.counter, s.main, s.header]) ∧
  (k.header 34).WordsHold ops (segsOf [s.counter, s.main, s.header])

/-! ## What a Step shell reads from its table -/

/-- Lane `l` of a line segment. -/
def lane (w : Seg) (l : Nat) : E := Dsig.Sheetpan.LineSound.C reading w l

/-- The claim at lanes `o + i` of a line segment: 222 coordinates, the mix
    and the value. -/
def claimAt (w : Seg) (o : Nat) : Carry ι := ⟨fun i => lane w (o + i.val), lane w (o + 222), lane w (o + 223)⟩

/-- The quotient's `q` coefficients. -/
def quotq (w : Seg) (q : Nat) : List E := (List.range q).map fun i => lane w (Line.quot + i)

theorem quotq_length (w : Seg) (q : Nat) : (quotq w q).length = q := by simp [quotq]

/-- A tree fold's 80 coefficients. -/
def quot (w : Seg) (deg : Nat := 79) : List E := quotq w (deg + 1)

theorem quot_length (w : Seg) (deg : Nat := 79) : (quot w deg).length = deg + 1 := quotq_length w (deg + 1)

/-- A chain fold's 79 coefficients and a zero leading one: the quotient a
    chain shell plays. -/
def quotPad (w : Seg) : List E := quotq w 79 ++ [0]

theorem quotPad_length (w : Seg) : (quotPad w).length = 80 := by simp [quotPad, quotq_length]

/-- The kind a kind word names: 0 a leaf, 1 a Step, 2 a Join over closed
    receipts, 3 a shared-opening Join. -/
def kindOf (v : UInt64) : Kind :=
  if v = 0 then .base else if v = 1 then .step else if v = 2 then .join .closed else .join .shared

/-- The selector coordinates of a tree registration (`Form::hi`, `Form::lo`),
    the high bit first. -/
def treeSel : List ι := [221, 220]

/-- The selector coordinate of a chain registration (`Form::lo`). -/
def chainSel : List ι := [221]

/-- The seven digest words the child verifier absorbs from a header of a
    child with `n` statement words (`HeaderSound.absorbed`). -/
def headerDigest (h : Seg) (n : Nat) : Digest := fun m => word (HeaderSound.absorbed h n m.val)

namespace Segs

variable (s : Segs)

/-- Lane `l` of the line segment. -/
def C (l : Nat) : E := lane s.line l

/-- The fold challenge and the projection challenge. -/
def t : E := s.C Line.chal
def b : E := s.C (Line.fresh + 222)

/-- The fresh point and the fresh claim. -/
def point : ι → E := fun i => s.C (Line.fresh + i.val)
def fresh : Carry ι := claimAt s.line Line.fresh

/-- The quotient's 80 coefficients. -/
def quotient (deg : Nat := 79) : List E := quot s.line deg

theorem quotient_length (deg : Nat := 79) : (s.quotient deg).length = deg + 1 := quot_length s.line deg

/-- The child's statement words as its pins in the main segment hold them. -/
def pins (pw : Nat) : Nat → UInt64 := fun i => s.main (pinAt pw i)

end Segs

namespace StepKey

variable (k : StepKey) (s : Segs)

/-- The child's carry, size, kind and frame, read from its pins, for a head
    of 27 words (a tree). -/
def prev : Carry ι := carryOf (s.pins k.y.pinWord) (k.base + 27)
def old : Counter := countOf (s.pins k.y.pinWord) (k.base + 22)
def kind : Kind := kindOf (s.pins k.y.pinWord k.base)
def child : Frame := pinFrame s.main k.y.pinWord k.y.pos k.p.stateOut.length k.p.pub.length k.y.pad

/-- The child verifier's proposed weight and static correction. -/
def weightOf : E := ext5 s.claims k.weight
def corrOf : E := ext5 s.pin k.static

end StepKey

/-- The statement words from `base + 1` are the registration's Step, Join
    and Shared key digests: `Cycle::public` writes them into the statement
    a receipt is verified against. -/
def carries (k : KeyList ι) (x : Nat → UInt64) (base : Nat) : Prop :=
  ∀ m : Fin 7, word (x (base + 1 + m.val)) = k.digest .step m ∧
    word (x (base + 8 + m.val)) = k.digest (.join .closed) m ∧
    word (x (base + 15 + m.val)) = k.digest (.join .shared) m

/-- The digest the gate selects for a child from counter word `sel`: the
    seven words the child verifier's statement header is linked to
    (`Header.template`). -/
def selected (counter : Seg) (sel : Nat) : Digest := fun m => word (counter (sel + m.val))

/-! ## The fresh point a key's rows make of a child's queried coordinates -/

/-- The geometry of a registration's fresh points (`cycle.rs` `Form`,
    `Maps::power`): `nq` queried coordinates, the first ladder coordinate
    `taps` (`Form::taps`), the positions in the query of the three tapped
    coordinates (`alpha_in`, the transcript's `zeta`, the squeeze's `zeta`:
    `indices`) and the `lift` binary powers of the transcript coordinate.
    The scale's ladder has 8 entries and the squeeze's 16 (`ALPHA`,
    `SQUEEZE`). -/
structure Geo where
  nq : Nat
  taps : Nat
  tap0 : Nat
  tap1 : Nat
  tap2 : Nat
  lift : Nat
  deriving DecidableEq

namespace Geo

variable (g : Geo)

/-- The three tapped positions. -/
def taps3 : Nat × Nat × Nat := (g.tap0, g.tap1, g.tap2)

/-- Ladder `i`'s tapped coordinate, first coordinate and squarings
    (`Form::ladders`). -/
def tap : Nat → Nat
  | 0 => g.tap0
  | 1 => g.tap1
  | _ => g.tap2

def first : Nat → Nat
  | 0 => g.taps
  | 1 => g.taps + 7
  | _ => g.taps + 7 + (g.lift - 1)

def sq : Nat → Nat
  | 0 => 7
  | 1 => g.lift - 1
  | _ => 15

/-- What a registration's geometry satisfies: the tapped coordinates are
    queried ones (`indices` are positions in the query), the queried
    coordinates and the ladders lie in the point's 222 coordinates
    (`Form::ladders` ends the ladders at the selectors), and there is at
    least one transcript power (`LIFT`). -/
structure Fits : Prop where
  tap0 : g.tap0 < g.nq
  tap1 : g.tap1 < g.nq
  tap2 : g.tap2 < g.nq
  nq : g.nq ≤ 222
  ladders : g.taps + 7 + (g.lift - 1) + 15 ≤ 222
  lift : 1 ≤ g.lift

/-- Selector coordinates `pre` lie between the queried coordinates and the
    ladders, where `Line.Bind` makes every fresh point zero: the third
    selector of a key list that holds deferred maps (`cycle.rs` `Form`). -/
def Below (pre : List ι) : Prop := ∀ z ∈ pre, g.nq ≤ z.val ∧ z.val < g.taps

theorem below_nil : g.Below [] := fun _ h => nomatch h

end Geo

/-- Coordinate `j` of a point, zero past its 222 coordinates. -/
def coord (x : ι → E) (j : Nat) : E := if h : j < 222 then x ⟨j, h⟩ else 0

/-- **A fresh point of geometry `g` over the queried coordinates `q`**
    (`cycle::prepare`): its first `g.nq` coordinates are `q`, and each
    ladder coordinate is its tapped coordinate squared once more than the
    one before. -/
structure Fresh (g : Geo) (q : List E) (x : ι → E) : Prop where
  len : q.length = g.nq
  coords : ∀ j < g.nq, coord x j = q.getD j 0
  ladder : ∀ i < 3, ∀ k < g.sq i, coord x (g.first i + k) = coord x (g.tap i) ^ 2 ^ (k + 1)

/-- The child verifier's queried coordinates as a parent's table holds
    them: the extension value of the main segment at each of the key's
    slots. -/
def queried (main : Seg) (slots : List Nat) : List E := slots.map fun sl => ext5 main (8 * sl)

/-- What a parent's table records of a child for its verifier: the tape,
    the digest the child verifier absorbs, the anchor, the child's pinned
    statement, size and carry, the child verifier's queried coordinates
    (`queried`) and the proposed weight and correction. -/
abbrev Records (A : Type) : Type :=
  List E → Digest → A → Frame → Counter → Carry ι → List E → E → E → Prop

/-- `R` gives the child equations `P` at every fresh point of geometry `g`
    over the queried coordinates it records. -/
def Reads {A : Type} (g : Geo) (R : Records A)
    (P : List E → Digest → A → Frame → Counter → Carry ι → (ι → E) → E → E → Prop) : Prop :=
  ∀ tape d a f n y q x w c, Fresh g q x → R tape d a f n y q w c → P tape d a f n y x w c

/-- The geometry of a Step key's fresh point. -/
def StepKey.geo (k : StepKey) : Geo := ⟨k.slots.length, k.taps, k.tap0, k.tap1, k.tap2, k.lift⟩

/-- The Step shells: the statement of a table on which the Step key's
    pieces hold, read as `Cycle::read` reads it, at the tape whose last two
    coins are the table's challenges, where `play` played the table's fresh
    point and fold, and `R` holds of the child's pinned statement, the
    child verifier's queried coordinates in the main segment and the
    proposed answers, under the digest the child verifier absorbs from its
    header. -/
def stepShell {A : Type} {deg : Nat} (k : KeyList ι) (play : Play ι deg) (perm : List UInt64 → List UInt64)
    (sk : StepKey) (R : Records A) : List E → A → Frame → Counter → Carry ι → Prop :=
  fun tape a f n y => ∃ (s : Segs) (x : Nat → UInt64) (past : List E), sk.Holds perm (k.digest .base) s x deg ∧
    f = statementFrame x sk.y.pos sk.p.stateOut.length sk.p.pub.length sk.y.pad ∧
    n = countOf x (sk.base + 22) ∧ y = carryOf x (sk.base + 27) ∧ carries k x sk.base ∧
    tape = s.t :: s.b :: past ∧
    play past.reverse = .leaf s.point (sk.weightOf s) (sk.corrOf s) ∧
    play (s.b :: past).reverse = .fold (sk.prev s) s.fresh ⟨s.quotient deg⟩ (s.quotient_length deg) ∧
    R past (headerDigest s.header sk.npins) a (sk.child s) (sk.old s) (sk.prev s) (queried s.main sk.slots)
      (sk.weightOf s) (sk.corrOf s)

/-- The experiment `e` whose shells under key digest `kd` are `sh`. -/
def withShell {A : Type} (e : Experiment A ι) (kd : Digest)
    (sh : List E → A → Frame → Counter → Carry ι → Prop) : Experiment A ι :=
  { e with shell := fun tape d a f n y => (d = kd ∧ sh tape a f n y) ∨ (d ≠ kd ∧ e.shell tape d a f n y) }

/-- The experiment whose Step shells are `stepShell`. -/
def stepped {A : Type} {deg : Nat} (e : Experiment A ι) (k : KeyList ι) (play : Play ι deg) (perm : List UInt64 → List UInt64)
    (sk : StepKey) (R : Records A) : Experiment A ι :=
  withShell e (k.digest .step) (stepShell k play perm sk R)

/-! ## Cells -/

theorem C_eq (w : Seg) (l : Nat) : Dsig.Sheetpan.LineSound.C reading w l = ext5 w (8 * l) := by
  simp only [Dsig.Sheetpan.LineSound.C, cell, reading, ext5, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
  rw [Nat.mul_comm l 8]

theorem ext5_congr {x z : Nat → UInt64} {p q : Nat} (h : ∀ j < 5, x (p + j) = z (q + j)) :
    ext5 x p = ext5 z q := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
  have h3 := h 3 (by decide); have h4 := h 4 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [ext5, h0, h1, h2, h3, h4]

theorem ofWords_one : (Dsig.BinField.BinExt320.ofWords 1 0 0 0 0 : E) = 1 := by decide +kernel
theorem ofWords_zero : (Dsig.BinField.BinExt320.ofWords 0 0 0 0 0 : E) = 0 := by decide +kernel

theorem word_eq {u : UInt64} {n : Nat} (h : word u = BitVec.ofNat 64 n) : u = UInt64.ofNat n :=
  UInt64.toBitVec_inj.mp (h.trans rfl)

/-- The selector coordinate a selector word makes: limb zero the word, the
    others zero. -/
theorem selector {b : Prop} [Decidable b] (w : Seg) (l : Nat) (u : UInt64) (h0 : w (8 * l) = u) (hz : ∀ j, 1 ≤ j → j < 5 → w (8 * l + j) = 0)
    (hu : word u = (if b then 1#64 else 0#64)) : ext5 w (8 * l) = if b then 1 else 0 := by
  have h1 := hz 1 (by decide) (by decide); have h2 := hz 2 (by decide) (by decide)
  have h3 := hz 3 (by decide) (by decide); have h4 := hz 4 (by decide) (by decide)
  simp only [ext5, h0, h1, h2, h3, h4]
  by_cases hb : b
  · simp only [hb, ite_true] at hu ⊢
    obtain rfl := word_eq (n := 1) hu; exact ofWords_one
  · simp only [hb, ite_false] at hu ⊢
    obtain rfl := word_eq (n := 0) hu; exact ofWords_zero

/-! ## Claims on a line segment -/

theorem lane_eq (w : Seg) (l : Nat) : lane w l = ext5 w (8 * l) := C_eq w l

/-- Two lanes are equal when their five limbs are. -/
theorem lane_link {w v : Seg} {a b : Nat} (h : ∀ k < 5, w (8 * a + k) = v (8 * b + k)) : lane w a = lane v b := by
  rw [lane_eq, lane_eq]; exact ext5_congr h

/-- Two claims are equal when the limbs of their 224 lanes are. -/
theorem claim_link {w v : Seg} {a b : Nat} (h : ∀ j < 224, ∀ k < 5, w (8 * a + 8 * j + k) = v (8 * b + 8 * j + k)) :
    claimAt w a = claimAt v b := by
  have l : ∀ j < 224, lane w (a + j) = lane v (b + j) := fun j hj =>
    lane_link fun k hk => by rw [Nat.mul_add, Nat.mul_add]; exact h j hj k hk
  simp only [claimAt]
  congr 1
  · funext i; exact l i.val (by omega)
  · exact l 222 (by decide)
  · exact l 223 (by decide)

/-- A claim is the carry of statement words `x` from `p` when the limbs of
    its 224 lanes are those words. -/
theorem carry_link {w : Seg} {x : Nat → UInt64} {a p : Nat}
    (h : ∀ j < 224, ∀ k < 5, w (8 * a + 8 * j + k) = x (p + 5 * j + k)) : claimAt w a = carryOf x p := by
  have l : ∀ j < 224, lane w (a + j) = ext5 x (p + 5 * j) := fun j hj => by
    rw [lane_eq]; exact ext5_congr fun k hk => by rw [Nat.mul_add]; exact h j hj k hk
  simp only [claimAt, carryOf]
  congr 1
  · funext i; exact l i.val (by omega)
  · exact l 222 (by decide)
  · exact l 223 (by decide)

/-- **One fold's rows on its line.** For every quotient length `q` and every
    table whose rows satisfy the fold piece at `q` on line segment `w`, the
    lanes of `w` satisfy `Rows` between its old, fresh and folded claims at
    its weight, correction, challenge, quotient, Horner lanes and
    interpolated answer. `h` is discharged by `RowSimdBinExtCo` on the key
    `line_gate::build` registers. -/
theorem fold_rowsq (w : Seg) (q : Nat) (h : (foldq q).Holds reading (segsOf [w])) :
    Rows (claimAt w Line.old) (claimAt w Line.fresh) (claimAt w Line.out) (lane w Line.weight) (lane w Line.corr)
      (lane w Line.chal) (quotq w q) (fun i => lane w (Line.horner + i)) (lane w Line.line) := by
  have eqs : Dsig.Sheetpan.LineSound.Eqs (lane w) 224 q :=
    Dsig.Sheetpan.LineSound.eqs (ps := [224, q]) reading_lawful (by simp) h
  refine ⟨eqs.given, fun j => eqs.coords j.val (by omega), eqs.coords 222 (by decide), eqs.answer, ?_, ?_, ?_⟩
  · rw [quotq_length]; exact eqs.stop
  · intro i hi
    rw [quotq_length] at hi
    simp only [quotq, List.getElem_map, List.getElem_range]
    exact eqs.chain i hi
  · have := eqs.final
    show (lane w Line.chal + Dsig.BinField.sqIter (lane w Line.chal) 1) * lane w (Line.horner + 0) =
      lane w (Line.out + 223) + lane w Line.line
    rw [← this, Nat.add_zero]
    show (lane w Line.chal + lane w Line.chal * lane w Line.chal) * _ = _
    grind

/-- `fold_rowsq` at a tree fold's `deg + 1` coefficients. -/
theorem fold_rows (w : Seg) {deg : Nat} (h : (fold deg).Holds reading (segsOf [w])) :
    Rows (claimAt w Line.old) (claimAt w Line.fresh) (claimAt w Line.out) (lane w Line.weight) (lane w Line.corr)
      (lane w Line.chal) (quot w deg) (fun i => lane w (Line.horner + i)) (lane w Line.line) :=
  fold_rowsq w (deg + 1) h

/-- **A merge's rows.** For every table whose rows satisfy the fold piece on
    line segment `w`, `Rows` holds between its old, fresh and folded claims
    at weight the fresh claim's value and correction zero, the form of
    `Merges`: a merge projects no fresh query. `h` as in `fold_rows`. -/
theorem merge_rows (w : Seg) {deg : Nat} (h : (fold deg).Holds reading (segsOf [w])) :
    Rows (claimAt w Line.old) (claimAt w Line.fresh) (claimAt w Line.out) (claimAt w Line.fresh).val 0
      (lane w Line.chal) (quot w deg) (fun i => lane w (Line.horner + i)) (lane w Line.line) := by
  have r := fold_rows w h
  refine ⟨?_, r.coords, r.proj, r.answer, r.stop, r.horner, r.final⟩
  have := reading_lawful.char2 (claimAt w Line.fresh).val
  grind

/-- **A zero leading coefficient changes no row's value.** Rows with
    quotient `q` and Horner lanes `h` are rows with quotient `q ++ [0]` and
    the Horner lanes `h` up to `q.length`, zero above. -/
theorem rows_pad {a b out : Carry ι} {w c t s : E} {q : List E} {h : Nat → E}
    (r : Rows a b out w c t q h s) :
    Rows a b out w c t (q ++ [0]) (fun i => if i ≤ q.length then h i else 0) s := by
  refine ⟨r.fresh, r.coords, r.proj, r.answer, ?_, fun i hi => ?_, by simpa using r.final⟩
  · simp only [List.length_append, List.length_singleton, show ¬ q.length + 1 ≤ q.length by omega, ite_false]
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hq : i < q.length
  · have := r.horner i hq
    simp only [show i + 1 ≤ q.length by omega, show i ≤ q.length by omega, ite_true,
      List.getElem_append_left hq]
    exact this
  · have hi' : i = q.length := by omega
    subst hi'
    simp only [Nat.le_refl, ite_true, show ¬ q.length + 1 ≤ q.length by omega, ite_false, r.stop,
      List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
    grind

/-- **The tree selectors.** A fresh point whose selector lanes 220 and 221
    hold the gate's selector words of a kind word `kw` (0 to 3) selects
    the key of the kind that word names, over `treeSel`. -/
theorem flag_of (w : Seg) (kw lw hw : UInt64) (bLo : w ((Line.fresh + 220) * 8) = lw)
    (bHi : w ((Line.fresh + 221) * 8) = hw)
    (fLo : ∀ j, 1 ≤ j → j < 5 → w ((Line.fresh + 220 + 0) * 8 + j) = 0)
    (fHi : ∀ j, 1 ≤ j → j < 5 → w ((Line.fresh + 220 + 1) * 8 + j) = 0)
    (kinds : word kw = 0#64 ∨ word kw = 1#64 ∨ word kw = 2#64 ∨ word kw = 3#64)
    (hl : word lw = if word kw = 1#64 ∨ word kw = 3#64 then 1#64 else 0#64)
    (hh : word hw = if word kw = 2#64 ∨ word kw = 3#64 then 1#64 else 0#64) :
    Selects treeSel (fun i : ι => lane w (Line.fresh + i.val)) (kindOf kw).index := by
  have vlo := selector w (Line.fresh + 220) lw (by rw [Nat.mul_comm]; exact bLo)
    (fun j h1 h2 => by rw [Nat.mul_comm]; simpa using fLo j h1 h2) hl
  have vhi := selector w (Line.fresh + 221) hw (by rw [Nat.mul_comm]; exact bHi)
    (fun j h1 h2 => by rw [Nat.mul_comm]; simpa [Nat.add_assoc] using fHi j h1 h2) hh
  rw [← lane_eq] at vlo vhi
  rcases kinds with h | h | h | h <;>
    exact selects_two _ (220 : ι) (221 : ι) _ (by rw [word_eq h]; decide)
      (by show lane w (Line.fresh + 220) = _; rw [vlo, word_eq h]; simp [kindOf, Kind.index, word])
      (by show lane w (Line.fresh + 221) = _; rw [vhi, word_eq h]; simp [kindOf, Kind.index, word])

/-- **The chain selector.** A fresh point whose selector lane 221 holds a
    kind word `kw` (0 or 1, the chain gate's one selector) selects the key
    of the kind that word names, over `chainSel`. -/
theorem flag_one (w : Seg) (kw : UInt64) (bLo : w ((Line.fresh + 221) * 8) = kw)
    (fLo : ∀ j, 1 ≤ j → j < 5 → w ((Line.fresh + 221 + 0) * 8 + j) = 0)
    (kinds : word kw = 0#64 ∨ word kw = 1#64) :
    Selects chainSel (fun i : ι => lane w (Line.fresh + i.val)) (kindOf kw).index := by
  have v := selector (b := word kw = 1#64) w (Line.fresh + 221) kw (by rw [Nat.mul_comm]; exact bLo)
    (fun j h1 h2 => by rw [Nat.mul_comm]; simpa using fLo j h1 h2)
    (by rcases kinds with h | h <;> simp [h])
  rw [← lane_eq] at v
  rcases kinds with h | h <;>
    exact selects_one _ (221 : ι) _ (by rw [word_eq h]; decide)
      (by show lane w (Line.fresh + 221) = _; rw [v, word_eq h]; simp [kindOf, Kind.index, word])

/-- The registered Base digest at the gate's Base words: what `Line.Fixed`
    at `fixedPs wv bw words kb` gives, for every table satisfying its word
    rows. -/
theorem fixed_base (wv bw words : Nat) (kb : Digest) (c : Seg) (hW : (fixed wv bw words kb).WordsHold ops (segsOf [c])) :
    ∀ m : Fin 7, word (c (bw + m.val)) = kb m := by
  intro m
  have h := (Dsig.Sheetpan.LineSound.fixed_words ops ops_zero _ _ hW).1 m.val m.isLt
  have e : (fixedPs wv bw words kb).getD (3 + m.val) 0 = (kb m).toNat := by
    rw [show 3 + m.val = m.val + 1 + 1 + 1 by omega]
    simp [fixedPs, List.getD_eq_getElem?_getD]
  have e1 : (fixedPs wv bw words kb).getD 1 0 = bw := rfl
  rw [e, e1] at h
  have h' : c (bw + m.val) = UInt64.ofNat (kb m).toNat := h
  change (c (bw + m.val)).toBitVec = kb m
  rw [h']
  simp

/-- The digest `pick4` selects by a kind word 0 to 3 among a key list's
    Base, Step, Join and Shared digests is the digest of the kind that word
    names. -/
theorem pick_kind (k : KeyList ι) (v : UInt64)
    (kinds : word v = 0#64 ∨ word v = 1#64 ∨ word v = 2#64 ∨ word v = 3#64) (m : Fin 7) :
    pick4 (word v) (k.digest .base m) (k.digest .step m) (k.digest (.join .closed) m) (k.digest (.join .shared) m) =
      k.digest (kindOf v) m := by
  rcases kinds with h | h | h | h <;> rw [h] <;> rw [word_eq h] <;> simp [kindOf, pick4] <;> decide

/-- **The selected digest is the registered digest of the child's kind.**
    For every gate trace `w` whose words from `sel` are `pick4` of a kind
    word `v` (0 to 3) among the Base words from 21 and the carried Step,
    Join and Shared words from 0, 7 and 14, when the Base words are the
    registered Base digest (`Line.Fixed`) and the carried words the
    registered Step, Join and Shared digests (`Line.Publish` and the
    statement `Cycle::public` writes), the seven words from `sel` are
    `k.digest (kindOf v)`. -/
theorem select (k : KeyList ι) (w : Nat → Word) (v : UInt64) (sel : Nat)
    (kinds : word v = 0#64 ∨ word v = 1#64 ∨ word v = 2#64 ∨ word v = 3#64)
    (hsel : ∀ i < 7, w (sel + i) = pick4 (word v) (w (21 + i)) (w i) (w (7 + i)) (w (14 + i)))
    (hb : ∀ m : Fin 7, w (21 + m.val) = k.digest .base m) (hs : ∀ m : Fin 7, w m.val = k.digest .step m)
    (hj : ∀ m : Fin 7, w (7 + m.val) = k.digest (.join .closed) m)
    (hf : ∀ m : Fin 7, w (14 + m.val) = k.digest (.join .shared) m) :
    (fun m : Fin 7 => w (sel + m.val)) = k.digest (kindOf v) := by
  funext m
  rw [hsel m.val m.isLt, hb m, hs m, hj m, hf m, pick_kind k v kinds]

/-- **The chain gate's selected digest is the registered digest of the
    child's kind.** For every gate trace `w` whose words from 20 are the
    Base words from 13 at a kind word `v` of 0 and the carried Step words
    from 0 at 1 (`stepGate_sound`), when those are the registered Base and
    Step digests, the seven words from 20 are `k.digest (kindOf v)`. -/
theorem select_one (k : KeyList ι) (w : Nat → Word) (v : UInt64) (kinds : word v = 0#64 ∨ word v = 1#64)
    (hsel : ∀ i : Fin 7, w (20 + i.val) = if word v = 0#64 then w (13 + i.val) else w i.val)
    (hb : ∀ m : Fin 7, w (13 + m.val) = k.digest .base m) (hs : ∀ m : Fin 7, w m.val = k.digest .step m) :
    (fun m : Fin 7 => w (20 + m.val)) = k.digest (kindOf v) := by
  funext m
  rw [hsel m]
  rcases kinds with h | h
  · simp only [h, ite_true, hb m]
    rw [word_eq h]; simp [kindOf]
  · simp only [h, show (1#64 : Word) ≠ 0#64 by decide, ite_false, hs m]
    rw [word_eq h]; simp [kindOf]

/-- **The digest the child verifier absorbs is the selected one.** On every
    table whose links satisfy the header piece at `[chosen, n, hv, pw]`
    over the counter `c`, the child's main segment and its header `h`, the
    seven digest words absorbed from `h` are the counter's from `chosen`. -/
theorem header_selected (chosen n hv pw : Nat) (c mn h : Seg)
    (hL : (Header.template.piece [chosen, n, hv, pw]).Linked (segsOf [c, mn, h])) :
    headerDigest h n = selected c chosen := by
  funext m
  have := HeaderSound.absorbed_eq (ps := [chosen, n, hv, pw]) _ hL m.val m.isLt
  simp only [segsOf] at this
  simp only [headerDigest, selected]
  exact congrArg word (by simpa using this)

/-- The carried digest words of a Step or Join key's counter are the
    statement's (`Line.Publish` at a tree key's parameters), hence the
    registered ones on a statement `carries` describes. -/
theorem carried (k : KeyList ι) (c : Seg) (x : Nat → UInt64) (base : Nat) (hc : carries k x base)
    (hd : (∀ m < 7, x (base + 1 + m) = c (0 + m)) ∧
      ((1 : Nat) ≠ 0 → ∀ m < 7, x (base + 8 + m) = c (7 + m) ∧ x (base + 15 + m) = c (14 + m))) :
    (∀ m : Fin 7, word (c m.val) = k.digest .step m) ∧ (∀ m : Fin 7, word (c (7 + m.val)) = k.digest (.join .closed) m) ∧
      ∀ m : Fin 7, word (c (14 + m.val)) = k.digest (.join .shared) m := by
  refine ⟨fun m => ?_, fun m => ?_, fun m => ?_⟩
  · rw [← (hc m).1, hd.1 m.val m.isLt, Nat.zero_add]
  · rw [← (hc m).2.1, ((hd.2 (by decide)) m.val m.isLt).1]
  · rw [← (hc m).2.2, ((hd.2 (by decide)) m.val m.isLt).2]

/-- The carried Step digest words of a chain Step key's counter are the
    statement's (`Line.Publish` at a chain key's parameters), hence the
    registered one on a statement `carriesStep` describes. -/
theorem carriedStep (k : KeyList ι) (c : Seg) (x : Nat → UInt64) (base : Nat) (hc : ∀ m : Fin 7,
    word (x (base + 1 + m.val)) = k.digest .step m) (hd : ∀ m < 7, x (base + 1 + m) = c (0 + m)) :
    ∀ m : Fin 7, word (c m.val) = k.digest .step m := fun m => by
  rw [← hc m, hd m.val m.isLt, Nat.zero_add]

/-- **The fresh point from a key's rows.** For every geometry that fits
    (`Geo.Fits`) and every table whose rows and links satisfy `Line.Bind`
    at parameters ending in that geometry and the slots of the child
    verifier's queried coordinates (`cycle::prepare`'s, segments main,
    counter, line), the line's fresh point is a fresh point of `g` over the
    queried coordinates the main segment holds: `LineSound.bound` ties its
    first coordinates to the slots, `LineSound.ladders` squares the
    ladders. `h` is discharged by `RowSimdBinExtCo` and `StructuredLinkCo`
    on the key `cycle::prepare` registers. -/
theorem fresh_of_bind (g : Geo) (hg : g.Fits) (pre slots : List Nat) (hpre : pre.length = 14)
    (hn : slots.length = g.nq) (seg : Nat → Seg)
    (h : (Line.Bind.template.piece (pre ++ [g.taps, g.tap0, g.tap1, g.tap2, slots.length, 7, g.lift - 1, 15] ++
      slots)).Holds reading seg) :
    Fresh g (queried (seg 0) slots) fun i : ι => lane (seg 2) (Line.fresh + i.val) := by
  have bnd := Dsig.Sheetpan.LineSound.bound _ h.2
  have lad := Dsig.Sheetpan.LineSound.ladders reading_lawful seg h
  generalize hps : pre ++ [g.taps, g.tap0, g.tap1, g.tap2, slots.length, 7, g.lift - 1, 15] ++ slots = ps at bnd lad
  have gd : ∀ i, ps.getD (14 + i) 0 =
      ([g.taps, g.tap0, g.tap1, g.tap2, slots.length, 7, g.lift - 1, 15] ++ slots).getD i 0 := by
    intro i
    rw [← hps, List.append_assoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hpre, Nat.add_sub_cancel_left]
  have co : ∀ j, j < 222 → coord (fun i : ι => lane (seg 2) (Line.fresh + i.val)) j = lane (seg 2) (Line.fresh + j) := by
    intro j hj; simp [coord, hj]
  have hg0 := hg.tap0; have hg1 := hg.tap1; have hg2 := hg.tap2; have hgn := hg.nq; have hgl := hg.ladders
  refine ⟨by simp [queried, hn], fun j hj => ?_, fun i hi k hk => ?_⟩
  · rw [co j (by omega)]
    have h18 : ps.getD 18 0 = slots.length := by rw [show 18 = 14 + 4 from rfl, gd 4]; rfl
    have h22 : ps.getD (22 + j) 0 = slots.getD j 0 := by
      rw [show 22 + j = 14 + (8 + j) by omega, gd (8 + j), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp), show 8 + j - [g.taps, g.tap0, g.tap1, g.tap2, slots.length, 7,
          g.lift - 1, 15].length = j by simp]
    have q := bnd.query j (by rw [h18]; omega)
    rw [h22] at q
    have hj' : j < slots.length := by omega
    rw [lane_eq, show (queried (seg 0) slots).getD j 0 = ext5 (seg 0) (8 * slots.getD j 0) by
      simp [queried, List.getD_eq_getElem?_getD, hj']]
    exact ext5_congr fun m hm => by rw [Nat.mul_add]; exact q m hm
  · have g15 : ps.getD (15 + 0) 0 = g.tap0 := by rw [show 15 + 0 = 14 + 1 from rfl, gd 1]; rfl
    have g16 : ps.getD (15 + 1) 0 = g.tap1 := by rw [show 15 + 1 = 14 + 2 from rfl, gd 2]; rfl
    have g17 : ps.getD (15 + 2) 0 = g.tap2 := by rw [show 15 + 2 = 14 + 3 from rfl, gd 3]; rfl
    have g14 : ps.getD 14 0 = g.taps := by rw [show 14 = 14 + 0 from rfl, gd 0]; rfl
    have g19 : ps.getD 19 0 = 7 := by rw [show 19 = 14 + 5 from rfl, gd 5]; rfl
    have g20 : ps.getD 20 0 = g.lift - 1 := by rw [show 20 = 14 + 6 from rfl, gd 6]; rfl
    have g21 : ps.getD 21 0 = 15 := by rw [show 21 = 14 + 7 from rfl, gd 7]; rfl
    have f1 : Dsig.Sheetpan.LineSound.firstN ps 1 = g.taps + 7 := by
      simp only [Dsig.Sheetpan.LineSound.firstN, g14, show 19 + 0 = 19 from rfl, g19]
    have f2 : Dsig.Sheetpan.LineSound.firstN ps 2 = g.taps + 7 + (g.lift - 1) := by
      simp only [Dsig.Sheetpan.LineSound.firstN, g14, show 19 + 0 = 19 from rfl, show 19 + 1 = 20 from rfl, g19, g20]
    have hl : ∀ m, m < g.sq i → lane (seg 2) (Line.fresh + (g.first i + m)) =
        lane (seg 2) (Line.fresh + g.tap i) ^ 2 ^ (m + 1) := by
      intro m hm
      match i, hi with
      | 0, _ =>
        have := lad.ladder 0 (by decide) m (by rw [g19]; exact hm)
        rw [g15] at this
        simp only [Dsig.Sheetpan.LineSound.firstN, g14] at this
        rw [← Nat.add_assoc]; exact this
      | 1, _ =>
        have := lad.ladder 1 (by decide) m (by rw [show 19 + 1 = 20 from rfl, g20]; exact hm)
        rw [f1, g16] at this
        rw [← Nat.add_assoc]; exact this
      | 2, _ =>
        have := lad.ladder 2 (by decide) m (by rw [show 19 + 2 = 21 from rfl, g21]; exact hm)
        rw [f2, g17] at this
        rw [← Nat.add_assoc]; exact this
    have hf : g.first i + k < 222 := by
      match i, hi with
      | 0, _ => simp only [Geo.first, Geo.sq] at hk ⊢; omega
      | 1, _ => simp only [Geo.first, Geo.sq] at hk ⊢; omega
      | 2, _ => simp only [Geo.first, Geo.sq] at hk ⊢; omega
    have ht : g.tap i < 222 := by
      match i, hi with
      | 0, _ => simp only [Geo.tap]; omega
      | 1, _ => simp only [Geo.tap]; omega
      | 2, _ => simp only [Geo.tap]; omega
    rw [co _ hf, co _ ht]
    exact hl k hk

/-- **The zero coordinates of a fresh point.** On every table whose rows
    satisfy `Line.Bind` at a geometry's parameters, the fresh point's
    coordinates from the last queried one up to the ladders are zero. -/
theorem zero_of_bind (g : Geo) (pre slots : List Nat) (hpre : pre.length = 14)
    (hn : slots.length = g.nq) (seg : Nat → Seg)
    (h : (Line.Bind.template.piece (pre ++ [g.taps, g.tap0, g.tap1, g.tap2, slots.length, 7, g.lift - 1, 15] ++
      slots)).Holds reading seg) :
    ∀ j, g.nq ≤ j → j < g.taps → lane (seg 2) (Line.fresh + j) = 0 := by
  have lad := Dsig.Sheetpan.LineSound.ladders reading_lawful seg h
  generalize hps : pre ++ [g.taps, g.tap0, g.tap1, g.tap2, slots.length, 7, g.lift - 1, 15] ++ slots = ps at lad
  have gd : ∀ i, ps.getD (14 + i) 0 =
      ([g.taps, g.tap0, g.tap1, g.tap2, slots.length, 7, g.lift - 1, 15] ++ slots).getD i 0 := by
    intro i
    rw [← hps, List.append_assoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hpre, Nat.add_sub_cancel_left]
  have h18 : ps.getD 18 0 = g.nq := by rw [show 18 = 14 + 4 from rfl, gd 4, ← hn]; rfl
  have h14 : ps.getD 14 0 = g.taps := by rw [show 14 = 14 + 0 from rfl, gd 0]; rfl
  intro j h1 h2
  exact lad.zeros j (by rw [h18]; exact h1) (by rw [h14]; exact h2)

/-- **A tree Step with any positive number of copies.** Every Step shell
    of `stepped e k p perm sk` is on a tape `t :: b :: past` and exposes the
    child's pinned frame `g`, size `old`, kind `κ` and carry `prev`, the
    fresh point `x` and the proposed answers `w`, `c` with the line-fold
    equations of `Link`, size `old + 1`, a block of the registered relation
    with hash ports, extending the digest once per lane and publishing
    the last lane’s words, and `pending` of the child under the digest of its
    kind at the fresh point, which the rows make a fresh point of the key's
    geometry over the recorded queried coordinates (`fresh_of_bind`).

    Hypotheses: `hsel` says the key list's selector coordinates are the
    tree registration's (`cycle.rs` `Form::hi`, `Form::lo`) after `pre`,
    which `hpre` places in the key's zero coordinates (`Geo.Below`): `[]`
    for a registration of four keys, one selector for one with deferred
    maps. `hmul`, `hk`,
    `hs0`, `hlen` and `hports` are what `Program::from_bundle`,
    `Program::new` and `Program::repeated` check, as in
    `CycleWork.step_sound`. `hg` is the registration's geometry
    (`Form::ladders`, `indices`); `hR` says what `R` records gives `e`'s
    child equations at such a point (for the cycle child verifier,
    `CycleUnified.Parts.reads`; for any `e`, `R := fun … q w c => ∀ x,
    Fresh sk.geo q x → e.pending … x w c` satisfies it). -/
theorem block_field (perm : List UInt64 → List UInt64) {A : Type} (e : Experiment A ι) (k : KeyList ι)
    {deg : Nat} (p : Play ι deg) (sk : StepKey) (R : Records A) (pre : List ι) (hsel : k.sel = pre ++ treeSel)
    (hpre : sk.geo.Below pre)
    (hmul : sk.c.mulRows = []) (hk : 0 < sk.y.copies) (hs0 : 0 < sk.p.stateOut.length)
    (hlen : sk.p.stateIn.length = sk.p.stateOut.length) (hports : ∀ q ∈ sk.hs, q.output.length ≤ 17)
    (hg : sk.geo.Fits) (hR : Reads sk.geo R e.pending) :
    ∀ tape a f new out, (stepped e k p perm sk R).shell tape (k.digest .step) a f new out →
      ∃ t b past g old κ prev x w c, tape = t :: b :: past ∧
        Link k p past b t κ prev out x w c ∧
        value new = value old + 1 ∧
        Block (Hashed.Relation (portHash perm) sk.c sk.p sk.hs) (stepDigest perm) sk.y.copies g f ∧
        (stepped e k p perm sk R).pending past (k.digest κ) a g old prev x w c := by
  intro tape a f new out hsh
  rcases hsh with ⟨-, s, x, past, hH, rfl, rfl, rfl, hcar, htape, hleaf, hfold, hpend⟩ | ⟨hne, -⟩
  case inr => exact absurd rfl hne
  obtain ⟨hW, hL, hP, hX, hG, hFx, hF, hB, hBW, hA, hPub, hHL, -⟩ := hH
  have lanes := step_sound perm sk.c sk.p sk.hs sk.y (segsOf [s.work, s.tree, s.main]) x hmul hk hs0 hlen hports
    hW hL hP hX
  have rel := (step_iff (portHash perm) ⟨sk.c, sk.p, sk.hs, sk.y.copies⟩ (stepDigest perm)
    hlen hk _ _).1 lanes.1
  have bnd := Dsig.Sheetpan.LineSound.bound (ps := sk.bindParams) _ hB.2
  have flg := Dsig.Sheetpan.LineSound.flagged (ps := sk.bindParams) ops ops_zero _ hBW
  have ans := Dsig.Sheetpan.LineSound.answered [sk.static, sk.weight] _ hA
  have pub := Dsig.Sheetpan.LineSound.published [sk.base, 46, 41, 27, 224, 1, 0, 7, 14] _ x hPub
  have dig := carried k s.counter x sk.base hcar
    (Dsig.Sheetpan.LineSound.published_digests [sk.base, 46, 41, 27, 224, 1, 0, 7, 14] _ x hPub)
  have gate := quadStepGate_sound _ hG
  -- What the pieces tie, at this key's parameters.
  have bCarry : ∀ j < 224, ∀ i < 5, s.line (8 * j + i) = s.main (pinAt sk.y.pinWord (sk.base + 27 + (5 * j + i))) :=
    bnd.carry
  have bOld : ∀ i < 5, s.counter (29 + i) = s.main (pinAt sk.y.pinWord (sk.base + 27 - 5 + i)) := bnd.old
  have bKind : s.counter 28 = s.main (pinAt sk.y.pinWord sk.base) := bnd.kind
  have bLo : s.line ((Line.fresh + 220) * 8) = s.counter 50 := bnd.lo
  have bHi : s.line ((Line.fresh + 221) * 8) = s.counter 47 := bnd.hi (by simp [StepKey.bindParams])
  have fLo : ∀ j, 1 ≤ j → j < 5 → s.line ((Line.fresh + 220 + 0) * 8 + j) = 0 := flg 0 (by simp [StepKey.bindParams])
  have fHi : ∀ j, 1 ≤ j → j < 5 → s.line ((Line.fresh + 220 + 1) * 8 + j) = 0 := flg 1 (by simp [StepKey.bindParams])
  have aC : ∀ i < 5, s.line (8 * Line.corr + i) = s.pin (sk.static + i) := ans.1
  have aW : ∀ i < 5, s.line (8 * Line.weight + i) = s.claims (sk.weight + i) := ans.2
  have pSize : ∀ i < 5, x (sk.base + 27 - 5 + i) = s.counter (41 + i) := pub.2.1
  have pCarry : ∀ j < 224, ∀ i < 5, x (sk.base + 27 + 5 * j + i) = s.line (8 * Line.out + 8 * j + i) := pub.2.2
  -- The fold: its old claim is the pinned carry, its folded claim the
  -- statement's, its answers the child verifier's.
  have hprev : claimAt s.line Line.old = sk.prev s := carry_link fun j hj i hi => by
    simp only [Line.old, Nat.mul_zero, Nat.zero_add]
    rw [bCarry j hj i hi]; simp only [Segs.pins, Nat.add_assoc]
  have hout : claimAt s.line Line.out = carryOf x (sk.base + 27) := carry_link fun j hj i hi => (pCarry j hj i hi).symm
  have hw : lane s.line Line.weight = sk.weightOf s := by
    rw [lane_eq]; exact ext5_congr fun i hi => aW i hi
  have hc : lane s.line Line.corr = sk.corrOf s := by
    rw [lane_eq]; exact ext5_congr fun i hi => aC i hi
  have rows := fold_rows s.line hF
  rw [hprev, hout, hw, hc] at rows
  -- The size.
  have size : value (countOf x (sk.base + 22)) = value (sk.old s) + 1 := by
    have hn : countOf x (sk.base + 22) = fun i => word (s.counter (41 + i.val)) := by
      funext i
      simp only [countOf]
      rw [show sk.base + 22 + i.val = sk.base + 27 - 5 + i.val by omega, pSize i.val i.isLt]
    have ho : sk.old s = fun i => word (s.counter (29 + i.val)) := by
      funext i
      simp only [StepKey.old, countOf, Segs.pins]
      rw [show sk.base + 22 + i.val = sk.base + 27 - 5 + i.val by omega, bOld i.val i.isLt]
    rw [hn, ho]
    exact gate.2.2.1
  -- The selector coordinates.
  have flag : Selects k.sel s.point (sk.kind s).index := by
    obtain ⟨kinds, -, -, -, -, -, hl, hh, -⟩ := gate
    have f := flag_of s.line (s.counter 28) _ _ bLo bHi fLo fHi kinds hl hh
    rw [bKind] at f
    rw [hsel]
    exact selects_append pre (fun z hz => zero_of_bind sk.geo [sk.y.pinWord, sk.base, 27, 224, 1, 28, 29, 50, 47,
      220, 221, 0, 7, 14] sk.slots rfl rfl (segsOf [s.main, s.counter, s.line]) hB z.val (hpre z hz).1 (hpre z hz).2) f
  -- The digest the child verifier absorbs is the one the gate selects for the child.
  have hsel' : headerDigest s.header sk.npins = k.digest (sk.kind s) := by
    rw [header_selected 34 sk.npins sk.hvars sk.y.pinWord s.counter s.main s.header hHL]
    obtain ⟨kinds, sel, -⟩ := gate
    have hkw : word (s.counter 28) = word (s.pins sk.y.pinWord sk.base) := by
      simp only [Segs.pins]; rw [bKind]
    rw [hkw] at kinds sel
    exact select k (fun i => word (s.counter i)) _ 34 kinds sel (fixed_base sk.cv 21 70 (k.digest .base) s.counter hFx)
      dig.1 dig.2.1 dig.2.2
  rw [hsel'] at hpend
  -- The fresh point is the child verifier's queried coordinates with their ladders.
  have fr : Fresh sk.geo (queried s.main sk.slots) s.point :=
    fresh_of_bind sk.geo hg [sk.y.pinWord, sk.base, 27, 224, 1, 28, 29, 50, 47, 220, 221, 0, 7, 14] sk.slots rfl rfl
      (segsOf [s.main, s.counter, s.line]) hB
  exact ⟨s.t, s.b, past, sk.child s, sk.old s, sk.kind s, sk.prev s, s.point, sk.weightOf s, sk.corrOf s, htape,
    ⟨flag, hleaf, s.fresh, s.quotient deg, s.quotient_length deg, fun i => s.C (Line.horner + i), s.C Line.line, rfl, rfl,
      rows, hfold⟩, size, rel, hR _ _ _ _ _ _ _ _ _ _ fr hpend⟩

/-- One lane gives the original Step field of the tree induction. -/
theorem step_field (perm : List UInt64 → List UInt64) {A : Type} (e : Experiment A ι) (k : KeyList ι)
    {deg : Nat} (p : Play ι deg) (sk : StepKey) (R : Records A) (pre : List ι) (hsel : k.sel = pre ++ treeSel)
    (hpre : sk.geo.Below pre)
    (hmul : sk.c.mulRows = []) (hk1 : sk.y.copies = 1) (hs0 : 0 < sk.p.stateOut.length)
    (hlen : sk.p.stateIn.length = sk.p.stateOut.length) (hports : ∀ q ∈ sk.hs, q.output.length ≤ 17)
    (hg : sk.geo.Fits) (hR : Reads sk.geo R e.pending) :
    ∀ tape a f new out, (stepped e k p perm sk R).shell tape (k.digest .step) a f new out →
      ∃ t b past g old κ prev x w c, tape = t :: b :: past ∧
        Link k p past b t κ prev out x w c ∧
        value new = value old + 1 ∧
        Hashed.Relation (portHash perm) sk.c sk.p sk.hs g.state f.pub f.state ∧
        stepDigest perm g.digest f.pub f.state = f.digest ∧
        (stepped e k p perm sk R).pending past (k.digest κ) a g old prev x w c := by
  intro tape a f new out hsh
  obtain ⟨t,b,past,g,old,κ,prev,x,w,c,ht,link,n,block,pend⟩ :=
    block_field perm e k p sk R pre hsel hpre hmul (by omega) hs0 hlen hports hg hR tape a f new out hsh
  rw [hk1, Block.one] at block
  exact ⟨t,b,past,g,old,κ,prev,x,w,c,ht,link,n,block.1,block.2,pend⟩

#assert_std_axioms block_field step_field

/-- Shells under any other digest are `e`'s. -/
theorem withShell_other {A : Type} {e : Experiment A ι} {kd d : Digest}
    {sh : List E → A → Frame → Counter → Carry ι → Prop} (hne : d ≠ kd) {tape : List E} {a : A} {f : Frame}
    {n : Counter} {y : Carry ι} (h : (withShell e kd sh).shell tape d a f n y) : e.shell tape d a f n y := by
  rcases h with ⟨h, -⟩ | ⟨-, h⟩
  · exact absurd h hne
  · exact h

/-- `CycleBase.base_field` (lifted past the Step shells, whose digest
    differs) and `step_field` fill their fields of `Residual` for the
    registration whose Base and Step shells are the tables of its two keys:
    four fields remain. -/
example {A : Type} {J : List Word → List Word → List Word → List Word → Prop} {G : Combine}
    (perm : List UInt64 → List UInt64) (e : Experiment A ι) (k : KeyList ι) {deg : Nat} (p : Play ι deg)
    (b : CycleBase.BaseKey)
    (sk : StepKey) (R : Records A) (hs : 0 < b.p.stateOut.length) (hwidth : 224 ≤ b.leaf.getD 4 0)
    (hne : k.digest .base ≠ k.digest .step) (hsel : k.sel = treeSel) (hmul : sk.c.mulRows = [])
    (hk1 : sk.y.copies = 1) (hs0 : 0 < sk.p.stateOut.length) (hlen : sk.p.stateIn.length = sk.p.stateOut.length)
    (hports : ∀ q ∈ sk.hs, q.output.length ≤ 17) (hg : sk.geo.Fits) (hR : Reads sk.geo R e.pending)
    (h : Residual (Hashed.Relation (portHash perm) sk.c sk.p sk.hs) J (leafDigest perm) (stepDigest perm) G k p
      (stepped (CycleBase.registered e (k.digest .base) (fun _ => True) (CycleBase.baseShell perm b)) k p perm sk R)) :
    Residual (Hashed.Relation (portHash perm) sk.c sk.p sk.hs) J (leafDigest perm) (stepDigest perm) G k p
      (stepped (CycleBase.registered e (k.digest .base) (fun _ => True) (CycleBase.baseShell perm b)) k p perm sk R) :=
  { h with
    base := base_of_neutral fun tape a f n y h =>
      CycleBase.base_field perm e k b _ (fun _ _ => trivial) hs hwidth tape a f n y (withShell_other hne h)
    step := fun _ => step_field perm _ k p sk R [] hsel (Geo.below_nil _) hmul hk1 hs0 hlen hports hg hR }

/-! ## The Step key of a chain registration -/

namespace StepKey

variable (k : StepKey)

/-- `cycle::prepare`'s parameters for the child of a chain Step key: head
    13 words, carry width 224, no tree, the slot words of `stepGate` (kind
    7, size 8, and the kind word itself as the one selector), selector
    coordinate 221, the carried Step digest at counter word 0. -/
def chainBindParams : List Nat :=
  [k.y.pinWord, k.base, 13, 224, 0, 7, 8, 7, 0, 221, 0, 0, 0, 0, k.taps, k.tap0, k.tap1, k.tap2,
    k.slots.length, 7, k.lift - 1, 15] ++ k.slots

def chainBind : Piece := Line.Bind.template.piece k.chainBindParams

/-- `cycle::publish` for a chain Step key: the gate's constant-one word 33
    as the kind, new size 27, the carried Step digest at counter word 0. -/
def chainPublish : Piece := Line.Publish.template.piece [k.base, 33, 27, 13, 224, 0, 0, 0, 0]

/-- A table on which the chain Step key's pieces and gate hold, with
    statement words `x` and registered Base digest `kb`. -/
def ChainHolds (perm : List UInt64 → List UInt64) (kb : Digest) (s : Segs) (x : Nat → UInt64) : Prop :=
  k.work.WordsHold ops (segsOf [s.work, s.tree, s.main]) ∧ k.work.Linked (segsOf [s.work, s.tree, s.main]) ∧
  k.work.Permuted perm (segsOf [s.work, s.tree, s.main]) ∧ k.work.Published (segsOf [s.work, s.tree, s.main]) x ∧
  stepGate.Sat (fun i => word (s.counter i)) ∧ (fixed k.cv 13 39 kb).WordsHold ops (segsOf [s.counter]) ∧
  (foldq 79).Holds reading (segsOf [s.line]) ∧
  k.chainBind.Holds reading (segsOf [s.main, s.counter, s.line]) ∧
  k.chainBind.WordsHold ops (segsOf [s.main, s.counter, s.line]) ∧
  k.answers.Linked (segsOf [s.pin, s.claims, s.line]) ∧
  k.chainPublish.Published (segsOf [s.counter, s.line]) x ∧
  (k.header 20).Linked (segsOf [s.counter, s.main, s.header]) ∧
  (k.header 20).WordsHold ops (segsOf [s.counter, s.main, s.header])

variable (s : Segs)

/-- The child's carry and size read from its pins, for a head of 13 words
    (a chain). -/
def chainPrev : Carry ι := carryOf (s.pins k.y.pinWord) (k.base + 13)
def chainOld : Counter := countOf (s.pins k.y.pinWord) (k.base + 8)

end StepKey

/-- The statement words from `base + 1` are the registration's Step key
    digest: `Cycle::public` writes it into a chain statement. -/
def carriesStep (k : KeyList ι) (x : Nat → UInt64) (base : Nat) : Prop :=
  ∀ m : Fin 7, word (x (base + 1 + m.val)) = k.digest .step m

/-- The Step shells of a chain registration: as `stepShell`, for the chain
    key's pieces, with the fold's 79 quotient coefficients played under a
    zero leading one. -/
def chainShell {A : Type} (k : KeyList ι) (play : Play ι) (perm : List UInt64 → List UInt64)
    (sk : StepKey) (R : Records A) : List E → A → Frame → Counter → Carry ι → Prop :=
  fun tape a f n y => ∃ (s : Segs) (x : Nat → UInt64) (past : List E), sk.ChainHolds perm (k.digest .base) s x ∧
    f = statementFrame x sk.y.pos sk.p.stateOut.length sk.p.pub.length sk.y.pad ∧
    n = countOf x (sk.base + 8) ∧ y = carryOf x (sk.base + 13) ∧ carriesStep k x sk.base ∧
    tape = s.t :: s.b :: past ∧
    play past.reverse = .leaf s.point (sk.weightOf s) (sk.corrOf s) ∧
    play (s.b :: past).reverse = .fold (sk.chainPrev s) s.fresh ⟨quotPad s.line⟩ (quotPad_length s.line) ∧
    R past (headerDigest s.header sk.npins) a (sk.child s) (sk.chainOld s) (sk.chainPrev s)
      (queried s.main sk.slots) (sk.weightOf s) (sk.corrOf s)

/-- The experiment of a chain registration admitting starts `St`: its Base
    shells are the tables of the Base key `b`, its Step shells those of the
    chain Step key `sk`. -/
def chained {A : Type} (perm : List UInt64 → List UInt64) (e : Experiment A ι) (k : KeyList ι) (play : Play ι)
    (St : List Word → Prop) (b : CycleBase.BaseKey) (sk : StepKey) (R : Records A) : Experiment A ι :=
  withShell (CycleBase.registered e (k.digest .base) St (CycleBase.baseShell perm b)) (k.digest .step)
    (chainShell k play perm sk R)

/-- **`Residual.step` for the registered chain Step key.** Every Step shell
    of `chained perm e k p St b sk` is on a tape `t :: b :: past` and
    exposes the child's pinned frame, size, kind and carry, the fresh point
    and the proposed answers with the line-fold equations of `Link` over
    the one selector, size `old + 1`, the registered relation with hash
    ports, the digest `stepDigest perm`, and `pending` of the child under
    the digest of its kind.

    Hypotheses: `hsel` says the key list's selector coordinate is the chain
    registration's (`cycle.rs` `Form::lo`); the others are `step_field`'s. -/
theorem chain_step_field (perm : List UInt64 → List UInt64) {A : Type} (e : Experiment A ι) (k : KeyList ι)
    (p : Play ι) (St : List Word → Prop) (bk : CycleBase.BaseKey) (sk : StepKey) (R : Records A)
    (hsel : k.sel = chainSel)
    (hmul : sk.c.mulRows = []) (hk1 : sk.y.copies = 1) (hs0 : 0 < sk.p.stateOut.length)
    (hlen : sk.p.stateIn.length = sk.p.stateOut.length) (hports : ∀ q ∈ sk.hs, q.output.length ≤ 17)
    (hg : sk.geo.Fits) (hR : Reads sk.geo R e.pending) :
    ∀ tape a f new out, (chained perm e k p St bk sk R).shell tape (k.digest .step) a f new out →
      ∃ t b past g old κ prev x w c, tape = t :: b :: past ∧
        Link k p past b t κ prev out x w c ∧
        value new = value old + 1 ∧
        Hashed.Relation (portHash perm) sk.c sk.p sk.hs g.state f.pub f.state ∧
        stepDigest perm g.digest f.pub f.state = f.digest ∧
        (chained perm e k p St bk sk R).pending past (k.digest κ) a g old prev x w c := by
  intro tape a f new out hsh
  rcases hsh with ⟨-, s, x, past, hH, rfl, rfl, rfl, hcar, htape, hleaf, hfold, hpend⟩ | ⟨hne, -⟩
  case inr => exact absurd rfl hne
  obtain ⟨hW, hL, hP, hX, hG, hFx, hF, hB, hBW, hA, hPub, hHL, -⟩ := hH
  have rel := step_one perm sk.c sk.p sk.hs sk.y (segsOf [s.work, s.tree, s.main]) x hmul hk1 hs0 hlen hports
    hW hL hP hX
  have bnd := Dsig.Sheetpan.LineSound.bound (ps := sk.chainBindParams) _ hB.2
  have flg := Dsig.Sheetpan.LineSound.flagged (ps := sk.chainBindParams) ops ops_zero _ hBW
  have ans := Dsig.Sheetpan.LineSound.answered [sk.static, sk.weight] _ hA
  have pub := Dsig.Sheetpan.LineSound.published [sk.base, 33, 27, 13, 224, 0, 0, 0, 0] _ x hPub
  have pubd := (Dsig.Sheetpan.LineSound.published_digests [sk.base, 33, 27, 13, 224, 0, 0, 0, 0] _ x hPub).1
  have gate := stepGate_sound _ hG
  have bCarry : ∀ j < 224, ∀ i < 5, s.line (8 * j + i) = s.main (pinAt sk.y.pinWord (sk.base + 13 + (5 * j + i))) :=
    bnd.carry
  have bOld : ∀ i < 5, s.counter (8 + i) = s.main (pinAt sk.y.pinWord (sk.base + 13 - 5 + i)) := bnd.old
  have bKind : s.counter 7 = s.main (pinAt sk.y.pinWord sk.base) := bnd.kind
  have bLo : s.line ((Line.fresh + 221) * 8) = s.counter 7 := bnd.lo
  have fLo : ∀ j, 1 ≤ j → j < 5 → s.line ((Line.fresh + 221 + 0) * 8 + j) = 0 :=
    flg 0 (by simp [StepKey.chainBindParams])
  have aC : ∀ i < 5, s.line (8 * Line.corr + i) = s.pin (sk.static + i) := ans.1
  have aW : ∀ i < 5, s.line (8 * Line.weight + i) = s.claims (sk.weight + i) := ans.2
  have pSize : ∀ i < 5, x (sk.base + 13 - 5 + i) = s.counter (27 + i) := pub.2.1
  have pCarry : ∀ j < 224, ∀ i < 5, x (sk.base + 13 + 5 * j + i) = s.line (8 * Line.out + 8 * j + i) := pub.2.2
  have hprev : claimAt s.line Line.old = sk.chainPrev s := carry_link fun j hj i hi => by
    simp only [Line.old, Nat.mul_zero, Nat.zero_add]
    rw [bCarry j hj i hi]; simp only [Segs.pins, Nat.add_assoc]
  have hout : claimAt s.line Line.out = carryOf x (sk.base + 13) := carry_link fun j hj i hi => (pCarry j hj i hi).symm
  have hw : lane s.line Line.weight = sk.weightOf s := by
    rw [lane_eq]; exact ext5_congr fun i hi => aW i hi
  have hc : lane s.line Line.corr = sk.corrOf s := by
    rw [lane_eq]; exact ext5_congr fun i hi => aC i hi
  have rows := rows_pad (fold_rowsq s.line 79 hF)
  rw [hprev, hout, hw, hc] at rows
  have size : value (countOf x (sk.base + 8)) = value (sk.chainOld s) + 1 := by
    have hn : countOf x (sk.base + 8) = fun i => word (s.counter (27 + i.val)) := by
      funext i
      simp only [countOf]
      rw [show sk.base + 8 + i.val = sk.base + 13 - 5 + i.val by omega, pSize i.val i.isLt]
    have ho : sk.chainOld s = fun i => word (s.counter (8 + i.val)) := by
      funext i
      simp only [StepKey.chainOld, countOf, Segs.pins]
      rw [show sk.base + 8 + i.val = sk.base + 13 - 5 + i.val by omega, bOld i.val i.isLt]
    rw [hn, ho]
    exact gate.2.2.1
  have kinds : word (s.counter 7) = 0#64 ∨ word (s.counter 7) = 1#64 := gate.1
  have flag : Selects k.sel s.point (sk.kind s).index := by
    have f := flag_one s.line (s.counter 7) bLo fLo kinds
    rw [bKind] at f
    rw [hsel]
    exact f
  have hsel' : headerDigest s.header sk.npins = k.digest (sk.kind s) := by
    rw [header_selected 20 sk.npins sk.hvars sk.y.pinWord s.counter s.main s.header hHL]
    have hkw : word (s.counter 7) = word (s.pins sk.y.pinWord sk.base) := by
      simp only [Segs.pins]; rw [bKind]
    have sel := gate.2.1
    rw [hkw] at kinds sel
    exact select_one k (fun i => word (s.counter i)) _ kinds sel
      (fixed_base sk.cv 13 39 (k.digest .base) s.counter hFx)
      (carriedStep k s.counter x sk.base hcar pubd)
  rw [hsel'] at hpend
  have fr : Fresh sk.geo (queried s.main sk.slots) s.point :=
    fresh_of_bind sk.geo hg [sk.y.pinWord, sk.base, 13, 224, 0, 7, 8, 7, 0, 221, 0, 0, 0, 0] sk.slots rfl rfl
      (segsOf [s.main, s.counter, s.line]) hB
  exact ⟨s.t, s.b, past, sk.child s, sk.chainOld s, sk.kind s, sk.chainPrev s, s.point, sk.weightOf s, sk.corrOf s,
    htape, ⟨flag, hleaf, s.fresh, quotPad s.line, quotPad_length s.line, _, s.C Line.line, rfl, rfl, rows, hfold⟩,
    size, rel.1, rel.2, hR _ _ _ _ _ _ _ _ _ _ fr hpend⟩

/-- **`Residual.base` for the chain registration's Base key**, on the
    experiment that also has the chain Step shells: `CycleBase.base_field`,
    when the Base and Step key digests differ (`hne`). -/
theorem chain_base_field (perm : List UInt64 → List UInt64) {A : Type} (e : Experiment A ι) (k : KeyList ι)
    (p : Play ι) (b : CycleBase.BaseKey) (sk : StepKey) (R : Records A) (St : List Word → Prop)
    (hst : ∀ s, b.Allows perm s → St s)
    (hs : 0 < b.p.stateOut.length) (hwidth : 224 ≤ b.leaf.getD 4 0) (hne : k.digest .base ≠ k.digest .step) :
    ∀ tape a f n y, (chained perm e k p St b sk R).shell tape (k.digest .base) a f n y →
      ∃ s, (chained perm e k p St b sk R).start a s ∧
        f.state = s ∧ f.digest = leafDigest perm s ∧ value n = 0 ∧ y = neutral :=
  fun tape a f n y h => CycleBase.base_field perm e k b St hst hs hwidth tape a f n y (withShell_other hne h)

/-- A key list over the chain's one selector has no Join keys. -/
theorem chain_no_join (k : KeyList ι) (hsel : k.sel = chainSel) (o : Opening) : ¬ k.Has (.join o) := by
  cases o <;> simp [PanZk.Zkvm.CycleKeyList.KeyList.Has, Kind.index, hsel, chainSel]

/-- **Four fields of `Residual` for a chain registration.** On the
    experiment whose Base shells are the tables of its Base key and whose
    Step shells those of its chain Step key, `base` and `step` are
    `chain_base_field` and `chain_step_field`, and `join` and `shared` hold
    because the key list has no Join keys: replacing those fields of any
    instance typechecks, and `resolve` and `resolve2` remain. -/
example {A : Type} {G : Combine} (perm : List UInt64 → List UInt64) (e : Experiment A ι) (k : KeyList ι)
    (p : Play ι) (b : CycleBase.BaseKey) (sk : StepKey) (R : Records A) (hs : 0 < b.p.stateOut.length)
    (hwidth : 224 ≤ b.leaf.getD 4 0) (hne : k.digest .base ≠ k.digest .step) (hsel : k.sel = chainSel)
    (hmul : sk.c.mulRows = []) (hk1 : sk.y.copies = 1) (hs0 : 0 < sk.p.stateOut.length)
    (hlen : sk.p.stateIn.length = sk.p.stateOut.length) (hports : ∀ q ∈ sk.hs, q.output.length ≤ 17)
    (hg : sk.geo.Fits) (hR : Reads sk.geo R e.pending)
    (h : Residual (Hashed.Relation (portHash perm) sk.c sk.p sk.hs) (fun _ _ _ _ => False) (leafDigest perm)
      (stepDigest perm) G k p (chained perm e k p (fun _ => True) b sk R)) :
    Residual (Hashed.Relation (portHash perm) sk.c sk.p sk.hs) (fun _ _ _ _ => False) (leafDigest perm)
      (stepDigest perm) G k p (chained perm e k p (fun _ => True) b sk R) :=
  { h with
    base := base_of_neutral (chain_base_field perm e k p b sk R _ (fun _ _ => trivial) hs hwidth hne)
    step := fun _ => chain_step_field perm e k p _ b sk R hsel hmul hk1 hs0 hlen hports hg hR
    join := fun has => absurd has (chain_no_join k hsel .closed)
    shared := fun has => absurd has (chain_no_join k hsel .shared) }

#assert_std_axioms fold_rowsq fold_rows merge_rows rows_pad flag_of flag_one fixed_base select select_one
  header_selected fresh_of_bind zero_of_bind Geo.below_nil step_field chain_step_field chain_base_field chain_no_join

end PanZk.Zkvm.CycleStep
