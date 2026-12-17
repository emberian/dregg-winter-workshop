import PanZk.Zkvm.CycleBase
import PanZk.Zkvm.CyclePieces
import Dsig.Sheetpan.LineSound

/-! # The `step` field of `CycleSound.Residual`, for the registered Step key

The Step key of a tree registration verifies one child and folds the
claim the child carries with the fresh claim of that verification. Its
table carries, besides the child verifier, these Lean pieces and circuits:

* `Work.template` (`work::step`), one copy: `CycleWork.step_one` states
  that the child's pinned frame and the statement are related by the
  registered relation with hash ports, and the statement's digest is the
  block chain `stepDigest perm` of the child's;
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
  size and the folded claim: `LineSound.published`, `published_digests`.

A table on which they all hold is `StepKey.Holds`. The Step shells of the
experiment `stepped e k p perm sk` are, by definition, the statements of
such tables (read as `Cycle::read` reads them) at the tape `t :: b :: past`
whose coins `t` and `b` are the table's fold challenge and projection
challenge, where the strategy `p` played the fresh point with the proposed
answers at `past` and the fold of the pinned carry with the fresh claim at
`b :: past`, and where the child's pinned statement, the fresh point and
the proposed answers were recorded for verification (`e.pending`) under
the digest the gate selects for the child (`selected`), the seven words
the child verifier's statement header is linked to. A statement read as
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
proposed answers the child verifier's, and that the selected digest is
`k.digest` of the child's kind, `select`) is a theorem about the emitted
pieces above; the play, the tape and `pending` are what the experiment's
shells are. `base_field` is `CycleBase.base_field` on the same experiment
with Base shells `CycleBase.baseShell`, so one experiment has both fields
as theorems and the last `example` fills them. `CycleJoin` adds the Join
and shared-opening Join shells to the same experiment and fills `join`
and `shared`; `resolve` and `resolve2` remain assumed.

Not covered here: that the child verifier's equations hold at the pinned
statement, the queried coordinates (which `LineSound.bound` ties to the
fresh point's first coordinates) and the proposed answers, which is what
`pending` records and `resolve` consumes; and the chain registration's
Step key (`stepGate`, one selector), which a `Keys` with two selector
coordinates does not describe.
-/

namespace PanZk.Zkvm.CycleStep

open PanZk.Zkvm.CycleSound PanZk.Zkvm.CycleCounter PanZk.Zkvm.CycleWork PanZk.Zkvm.CycleLanes
open PanZk.Zkvm.LineFold
open PanZk.Zkvm.CycleBase (ι countOf ext5 carryOf)
open PanZk.Zkvm.CyclePieces (reading reading_lawful)
open Dsig.Sheetpan Dsig.Sheetpan.Gen
open Dsig.Sheetpan.WorkSound (pinAt)
open PanZk.Zkvm.WordCompile (WordCircuit)

set_option autoImplicit false

/-! ## The registered key -/

/-- The segments of a Step key's table its pieces read. -/
structure Segs where
  work : Seg
  tree : Seg
  main : Seg
  counter : Seg
  line : Seg
  pin : Seg
  claims : Seg

/-- Piece-local segments from a list. -/
def segsOf (l : List Seg) : Nat → Seg := fun i => l.getD i fun _ => 0

/-- What a Step key of a tree registration registers besides the parts
    every key shares: the step program `c` under ports `p` with hash ports
    `hs` and the work layout `y` (one copy), the statement position of the
    head (`cycle::prepare`'s `base`), the first ladder coordinate and the
    three tapped coordinates, the main slots of the child verifier's
    queried coordinates, and the pin and claims words of its static
    correction and weight. -/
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
  slots : List Nat
  static : Nat
  weight : Nat

/-- The work piece (`work::step`). -/
def StepKey.work (k : StepKey) : Piece := Work.template.piece (reg k.c k.p k.hs false k.y).params

/-- The fold's rows at the tree registration's claim width (`cycle.rs`
    `WIDTH` = 224) and quotient length (degree 81 less one). -/
def fold : Piece := Line.template.piece [224, 80]

/-- `cycle::prepare`'s parameters for the one child of a tree Step key:
    head 27 words, carry width 224, the slot words of `quadStepGate` (kind
    28, size 29, selectors 50 and 47), selector coordinates 220 and 221,
    the carried digests at counter words 0, 7 and 14. -/
def StepKey.bindParams (k : StepKey) : List Nat :=
  [k.y.pinWord, k.base, 27, 224, 1, 28, 29, 50, 47, 220, 221, 0, 7, 14, k.taps, k.tap0, k.tap1, k.tap2,
    k.slots.length] ++ k.slots

def StepKey.bind (k : StepKey) : Piece := Line.Bind.template.piece k.bindParams

def StepKey.answers (k : StepKey) : Piece := Line.Answers.template.piece [k.static, k.weight]

/-- `cycle::publish` for a tree Step key: the gate's kind word 46 and new
    size 41, the carried digests at counter words 0, 7 and 14. -/
def StepKey.publish (k : StepKey) : Piece := Line.Publish.template.piece [k.base, 46, 41, 27, 224, 1, 0, 7, 14]

/-- `cycle_key::build`'s parameters for `Line.Fixed` on a tree gate of
    `words` words (counter word variables 7, Base digest words from 21) and
    the registered Base digest `kb`. -/
def fixedPs (words : Nat) (kb : Digest) : List Nat :=
  [7, 21, words] ++ (List.range 7).map fun m => if h : m < 7 then (kb ⟨m, h⟩).toNat else 0

/-- What a key fixes in its counter segment besides its gate's rows. -/
def fixed (words : Nat) (kb : Digest) : Piece := Line.Fixed.template.piece (fixedPs words kb)

/-- A table on which the Step key's pieces and gate hold, with statement
    words `x` and registered Base digest `kb`. -/
def StepKey.Holds (perm : List UInt64 → List UInt64) (k : StepKey) (kb : Digest) (s : Segs) (x : Nat → UInt64) :
    Prop :=
  k.work.WordsHold ops (segsOf [s.work, s.tree, s.main]) ∧ k.work.Linked (segsOf [s.work, s.tree, s.main]) ∧
  k.work.Permuted perm (segsOf [s.work, s.tree, s.main]) ∧ k.work.Published (segsOf [s.work, s.tree, s.main]) x ∧
  quadStepGate.Sat (fun i => word (s.counter i)) ∧ (fixed 70 kb).WordsHold ops (segsOf [s.counter]) ∧
  fold.Holds reading (segsOf [s.line]) ∧
  k.bind.Holds reading (segsOf [s.main, s.counter, s.line]) ∧
  k.bind.WordsHold ops (segsOf [s.main, s.counter, s.line]) ∧
  k.answers.Linked (segsOf [s.pin, s.claims, s.line]) ∧
  k.publish.Published (segsOf [s.counter, s.line]) x

/-! ## What a Step shell reads from its table -/

/-- The kind a kind word names: 0 a leaf, 1 a Step, 2 a Join over closed
    receipts, 3 a shared-opening Join. -/
def kindOf (v : UInt64) : Kind :=
  if v = 0 then .base else if v = 1 then .step else if v = 2 then .join .closed else .join .shared

namespace Segs

variable (s : Segs)

/-- Lane `l` of the line segment. -/
def C (l : Nat) : E := Dsig.Sheetpan.LineSound.C reading s.line l

/-- The fold challenge and the projection challenge. -/
def t : E := s.C Line.chal
def b : E := s.C (Line.fresh + 222)

/-- The fresh point and the fresh claim. -/
def point : ι → E := fun i => s.C (Line.fresh + i.val)
def fresh : Carry ι := ⟨s.point, s.b, s.C (Line.fresh + 223)⟩

/-- The quotient's 80 coefficients. -/
def quotient : List E := (List.range 80).map fun i => s.C (Line.quot + i)

theorem quotient_length : s.quotient.length = 80 := by simp [quotient]

/-- The child's statement words as its pins in the main segment hold them. -/
def pins (pw : Nat) : Nat → UInt64 := fun i => s.main (pinAt pw i)

end Segs

namespace StepKey

variable (k : StepKey) (s : Segs)

/-- The child's carry, size, kind and frame, read from its pins. -/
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
def carries (k : Keys ι) (x : Nat → UInt64) (base : Nat) : Prop :=
  ∀ m : Fin 7, word (x (base + 1 + m.val)) = k.step m ∧ word (x (base + 8 + m.val)) = k.join m ∧
    word (x (base + 15 + m.val)) = k.shared m

/-- The digest the gate selects for a child from counter word `sel`: the
    seven words the child verifier's statement header is linked to
    (`dynamic_header::record`). -/
def selected (counter : Seg) (sel : Nat) : Digest := fun m => word (counter (sel + m.val))

/-- The Step shells: the statement of a table on which the Step key's
    pieces hold, read as `Cycle::read` reads it, at the tape whose last two
    coins are the table's challenges, where `play` played the table's fresh
    point and fold and the child's pinned statement was recorded for
    verification under the digest the gate selects for it. -/
def stepShell {A : Type} (e : Experiment A ι) (k : Keys ι) (play : Play ι) (perm : List UInt64 → List UInt64)
    (sk : StepKey) : List E → A → Frame → Counter → Carry ι → Prop :=
  fun tape a f n y => ∃ (s : Segs) (x : Nat → UInt64) (past : List E), sk.Holds perm k.base s x ∧
    f = statementFrame x sk.y.pos sk.p.stateOut.length sk.p.pub.length sk.y.pad ∧
    n = countOf x (sk.base + 22) ∧ y = carryOf x (sk.base + 27) ∧ carries k x sk.base ∧
    tape = s.t :: s.b :: past ∧
    play past.reverse = .leaf s.point (sk.weightOf s) (sk.corrOf s) ∧
    play (s.b :: past).reverse = .fold (sk.prev s) s.fresh ⟨s.quotient⟩ s.quotient_length ∧
    e.pending past (selected s.counter 34) a (sk.child s) (sk.old s) (sk.prev s) s.point (sk.weightOf s)
      (sk.corrOf s)

/-- The experiment `e` whose shells under key digest `kd` are `sh`. -/
def withShell {A : Type} (e : Experiment A ι) (kd : Digest)
    (sh : List E → A → Frame → Counter → Carry ι → Prop) : Experiment A ι :=
  { e with shell := fun tape d a f n y => (d = kd ∧ sh tape a f n y) ∨ (d ≠ kd ∧ e.shell tape d a f n y) }

/-- The experiment whose Step shells are `stepShell`. -/
def stepped {A : Type} (e : Experiment A ι) (k : Keys ι) (play : Play ι) (perm : List UInt64 → List UInt64)
    (sk : StepKey) : Experiment A ι :=
  withShell e k.step (stepShell e k play perm sk)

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

/-- The registered Base digest at the gate's Base words: what `Line.Fixed`
    at `fixedPs words kb` gives, for every table satisfying its word rows. -/
theorem fixed_base (words : Nat) (kb : Digest) (c : Seg) (hW : (fixed words kb).WordsHold ops (segsOf [c])) :
    ∀ m : Fin 7, word (c (21 + m.val)) = kb m := by
  intro m
  have h := (Dsig.Sheetpan.LineSound.fixed_words ops ops_zero _ _ hW).1 m.val m.isLt
  have e : (fixedPs words kb).getD (3 + m.val) 0 = (kb m).toNat := by
    rw [show 3 + m.val = m.val + 1 + 1 + 1 by omega]
    simp [fixedPs, List.getD_eq_getElem?_getD]
  have e1 : (fixedPs words kb).getD 1 0 = 21 := rfl
  rw [e, e1] at h
  have h' : c (21 + m.val) = UInt64.ofNat (kb m).toNat := h
  change (c (21 + m.val)).toBitVec = kb m
  rw [h']
  simp

/-- The digest `pick4` selects by a kind word 0 to 3 among four digests is
    the one `Kind.pick` selects by the kind that word names. -/
theorem pick_kind (v : UInt64) (kinds : word v = 0#64 ∨ word v = 1#64 ∨ word v = 2#64 ∨ word v = 3#64)
    (b s j f : Digest) (m : Fin 7) : pick4 (word v) (b m) (s m) (j m) (f m) = (kindOf v).pick b s j f m := by
  rcases kinds with h | h | h | h <;> rw [h] <;> rw [word_eq h] <;> simp [kindOf, pick4, Kind.pick] <;> decide

/-- **The selected digest is the registered digest of the child's kind.**
    For every gate trace `w` whose words from `sel` are `pick4` of a kind
    word `v` (0 to 3) among the Base words from 21 and the carried Step,
    Join and Shared words from 0, 7 and 14, when the Base words are the
    registered Base digest (`Line.Fixed`) and the carried words the
    registered Step, Join and Shared digests (`Line.Publish` and the
    statement `Cycle::public` writes), the seven words from `sel` are
    `k.digest (kindOf v)`. -/
theorem select (k : Keys ι) (w : Nat → Word) (v : UInt64) (sel : Nat)
    (kinds : word v = 0#64 ∨ word v = 1#64 ∨ word v = 2#64 ∨ word v = 3#64)
    (hsel : ∀ i < 7, w (sel + i) = pick4 (word v) (w (21 + i)) (w i) (w (7 + i)) (w (14 + i)))
    (hb : ∀ m : Fin 7, w (21 + m.val) = k.base m) (hs : ∀ m : Fin 7, w m.val = k.step m)
    (hj : ∀ m : Fin 7, w (7 + m.val) = k.join m) (hf : ∀ m : Fin 7, w (14 + m.val) = k.shared m) :
    (fun m : Fin 7 => w (sel + m.val)) = k.digest (kindOf v) := by
  funext m
  rw [hsel m.val m.isLt, hb m, hs m, hj m, hf m, pick_kind v kinds]
  rfl

/-- The carried digest words of a Step or Join key's counter are the
    statement's (`Line.Publish` at a tree key's parameters), hence the
    registered ones on a statement `carries` describes. -/
theorem carried (k : Keys ι) (c : Seg) (x : Nat → UInt64) (base : Nat) (hc : carries k x base)
    (hd : (∀ m < 7, x (base + 1 + m) = c (0 + m)) ∧
      ((1 : Nat) ≠ 0 → ∀ m < 7, x (base + 8 + m) = c (7 + m) ∧ x (base + 15 + m) = c (14 + m))) :
    (∀ m : Fin 7, word (c m.val) = k.step m) ∧ (∀ m : Fin 7, word (c (7 + m.val)) = k.join m) ∧
      ∀ m : Fin 7, word (c (14 + m.val)) = k.shared m := by
  refine ⟨fun m => ?_, fun m => ?_, fun m => ?_⟩
  · rw [← (hc m).1, hd.1 m.val m.isLt, Nat.zero_add]
  · rw [← (hc m).2.1, ((hd.2 (by decide)) m.val m.isLt).1]
  · rw [← (hc m).2.2, ((hd.2 (by decide)) m.val m.isLt).2]

/-- **`Residual.step` for the registered Step key.** Every Step shell of
    `stepped e k p perm sk` is on a tape `t :: b :: past` and exposes the
    child's pinned frame `g`, size `old`, kind `κ` and carry `prev`, the
    fresh point `x` and the proposed answers `w`, `c` with the line-fold
    equations of `Link`, size `old + 1`, the registered relation with hash
    ports from `g.state` to `f.state` publishing `f.pub`, the digest
    `stepDigest perm`, and `pending` of the child.

    Hypotheses: `hlo` and `hhi` say the keys' selector coordinates are the
    tree registration's (`cycle.rs` `Form::lo`, `Form::hi`); `hmul`,
    `hk1`, `hs0`, `hlen` and `hports` are what `Program::from_bundle`,
    `Program::new` and the Step key's one copy (`work::step`) check, as in
    `CycleWork.step_one`. -/
theorem step_field (perm : List UInt64 → List UInt64) {A : Type} (e : Experiment A ι) (k : Keys ι)
    (p : Play ι) (sk : StepKey) (hlo : k.lo = 220) (hhi : k.hi = 221)
    (hmul : sk.c.mulRows = []) (hk1 : sk.y.copies = 1) (hs0 : 0 < sk.p.stateOut.length)
    (hlen : sk.p.stateIn.length = sk.p.stateOut.length) (hports : ∀ q ∈ sk.hs, q.output.length ≤ 17) :
    ∀ tape a f new out, (stepped e k p perm sk).shell tape k.step a f new out →
      ∃ t b past g old κ prev x w c, tape = t :: b :: past ∧
        Link k p past b t κ prev out x w c ∧
        value new = value old + 1 ∧
        Hashed.Relation (portHash perm) sk.c sk.p sk.hs g.state f.pub f.state ∧
        stepDigest perm g.digest f.pub f.state = f.digest ∧
        (stepped e k p perm sk).pending past (k.digest κ) a g old prev x w c := by
  intro tape a f new out hsh
  rcases hsh with ⟨-, s, x, past, hH, rfl, rfl, rfl, hcar, htape, hleaf, hfold, hpend⟩ | ⟨hne, -⟩
  case inr => exact absurd rfl hne
  obtain ⟨hW, hL, hP, hX, hG, hFx, hF, hB, hBW, hA, hPub⟩ := hH
  have rel := step_one perm sk.c sk.p sk.hs sk.y (segsOf [s.work, s.tree, s.main]) x hmul hk1 hs0 hlen hports
    hW hL hP hX
  have eqs : Dsig.Sheetpan.LineSound.Eqs s.C 224 80 :=
    Dsig.Sheetpan.LineSound.eqs (ps := [224, 80]) reading_lawful (by decide) hF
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
  -- Cells of the line segment.
  have cell : ∀ l, s.C l = ext5 s.line (8 * l) := fun l => C_eq s.line l
  have hprev : ∀ j < 224, ext5 (s.pins sk.y.pinWord) (sk.base + 27 + 5 * j) = s.C j := fun j hj => by
    rw [cell]; refine ext5_congr fun i hi => ?_
    simp only [Segs.pins]; rw [Nat.add_assoc (sk.base + 27)]; exact (bCarry j hj i hi).symm
  have hout : ∀ j < 224, ext5 x (sk.base + 27 + 5 * j) = s.C (Line.out + j) := fun j hj => by
    rw [cell]; refine ext5_congr fun i hi => ?_
    rw [pCarry j hj i hi]; congr 1; simp only [Line.out, Line.cap]; omega
  have hw : sk.weightOf s = s.C Line.weight := by
    rw [cell]; exact ext5_congr fun i hi => (aW i hi).symm
  have hc : sk.corrOf s = s.C Line.corr := by
    rw [cell]; exact ext5_congr fun i hi => (aC i hi).symm
  -- The fold.
  have rows : Rows (sk.prev s) s.fresh (carryOf x (sk.base + 27)) (sk.weightOf s) (sk.corrOf s) s.t s.quotient
      (fun i => s.C (Line.horner + i)) (s.C Line.line) := by
    have co := eqs.coords
    simp only [Line.old, Nat.zero_add] at co
    refine ⟨?_, fun j => ?_, ?_, ?_, ?_, fun i hi => ?_, ?_⟩
    · have g := eqs.given
      rw [hw, hc]; exact g
    · have := co j.val (by have := j.isLt; omega)
      simp only [StepKey.prev, carryOf, Segs.fresh, Segs.point, Segs.t, hprev j.val (by omega),
        hout j.val (by omega)]
      exact this
    · have := co 222 (by decide)
      simp only [StepKey.prev, carryOf, Segs.fresh, Segs.b, Segs.t, hprev 222 (by decide), hout 222 (by decide)]
      exact this
    · have := eqs.answer
      simp only [Line.old, Nat.zero_add] at this
      simp only [StepKey.prev, carryOf, Segs.fresh, Segs.t, hprev 223 (by decide)]
      exact this
    · simp only [s.quotient_length]; exact eqs.stop
    · rw [s.quotient_length] at hi
      have := eqs.chain i hi
      simp only [Segs.quotient, List.getElem_map, List.getElem_range, Segs.t]
      exact this
    · have := eqs.final
      simp only [carryOf, hout 223 (by decide), Segs.t]
      rw [← this]
      show (s.C Line.chal + s.C Line.chal * s.C Line.chal) * _ = _
      grind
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
  have hkind : word (s.counter 28) = word (s.pins sk.y.pinWord sk.base) := by
    simp only [Segs.pins]; rw [bKind]
  have flag : s.point k.lo = (sk.kind s).lo ∧ s.point k.hi = (sk.kind s).hi := by
    obtain ⟨kinds, -, -, -, -, -, hl, hh, -⟩ := gate
    rw [hlo, hhi]
    simp only [Segs.point, cell]
    have vlo := selector s.line (Line.fresh + 220) (s.counter 50) (by rw [Nat.mul_comm]; exact bLo)
      (fun j h1 h2 => by rw [Nat.mul_comm]; simpa using fLo j h1 h2) hl
    have vhi := selector s.line (Line.fresh + 221) (s.counter 47) (by rw [Nat.mul_comm]; exact bHi)
      (fun j h1 h2 => by rw [Nat.mul_comm]; simpa [Nat.add_assoc] using fHi j h1 h2) hh
    show ext5 s.line (8 * (Line.fresh + 220)) = _ ∧ ext5 s.line (8 * (Line.fresh + 221)) = _
    rw [vlo, vhi, hkind]
    simp only [StepKey.kind]
    rw [hkind] at kinds
    generalize s.pins sk.y.pinWord sk.base = v at kinds ⊢
    rcases kinds with h | h | h | h <;> rw [word_eq h] <;> simp [kindOf, Kind.lo, Kind.hi, word] <;> decide
  -- The digest the gate selects for the child.
  have hsel : selected s.counter 34 = k.digest (sk.kind s) := by
    obtain ⟨kinds, sel, -⟩ := gate
    have hkw : word (s.counter 28) = word (s.pins sk.y.pinWord sk.base) := hkind
    rw [hkw] at kinds sel
    exact select k (fun i => word (s.counter i)) _ 34 kinds sel (fixed_base 70 k.base s.counter hFx)
      dig.1 dig.2.1 dig.2.2
  rw [hsel] at hpend
  exact ⟨s.t, s.b, past, sk.child s, sk.old s, sk.kind s, sk.prev s, s.point, sk.weightOf s, sk.corrOf s, htape,
    ⟨flag, hleaf, s.fresh, s.quotient, s.quotient_length, fun i => s.C (Line.horner + i), s.C Line.line, rfl, rfl,
      rows, hfold⟩, size, rel.1, rel.2, hpend⟩

/-- The theorem fills the `step` field of `Residual` for its experiment:
    replacing that field of any instance by it typechecks. -/
example {A : Type} {J : List Word → List Word → List Word → List Word → Prop} {L : Leaf} {G : Combine}
    (perm : List UInt64 → List UInt64) (e : Experiment A ι) (k : Keys ι) (p : Play ι) (sk : StepKey)
    (hlo : k.lo = 220) (hhi : k.hi = 221) (hmul : sk.c.mulRows = []) (hk1 : sk.y.copies = 1)
    (hs0 : 0 < sk.p.stateOut.length) (hlen : sk.p.stateIn.length = sk.p.stateOut.length)
    (hports : ∀ q ∈ sk.hs, q.output.length ≤ 17)
    (h : Residual (Hashed.Relation (portHash perm) sk.c sk.p sk.hs) J L (stepDigest perm) G k p
      (stepped e k p perm sk)) :
    Residual (Hashed.Relation (portHash perm) sk.c sk.p sk.hs) J L (stepDigest perm) G k p (stepped e k p perm sk) :=
  { h with step := step_field perm e k p sk hlo hhi hmul hk1 hs0 hlen hports }

/-- Shells under any other digest are `e`'s. -/
theorem withShell_other {A : Type} {e : Experiment A ι} {kd d : Digest}
    {sh : List E → A → Frame → Counter → Carry ι → Prop} (hne : d ≠ kd) {tape : List E} {a : A} {f : Frame}
    {n : Counter} {y : Carry ι} (h : (withShell e kd sh).shell tape d a f n y) : e.shell tape d a f n y := by
  rcases h with ⟨h, -⟩ | ⟨-, h⟩
  · exact absurd h hne
  · exact h

/-- **The Base field on the experiment with Step shells.** On the
    experiment whose Base shells are `CycleBase.baseShell` and whose Step
    shells are `stepShell`, the `base` field is `CycleBase.base_field`'s,
    when the two keys' digests differ (`hne`: the registration's Base and
    Step keys are distinct keys; their digests are hashes of different
    specs). The other hypotheses are `base_field`'s. -/
theorem base_field (perm : List UInt64 → List UInt64) {A : Type} (e : Experiment A ι) (k : Keys ι) (p : Play ι)
    (b : CycleBase.BaseKey) (sk : StepKey) (St : List Word → Prop) (hst : ∀ s, b.Allows perm s → St s)
    (hs : 0 < b.p.stateOut.length) (hwidth : 224 ≤ b.leaf.getD 4 0) (hne : k.base ≠ k.step) :
    ∀ tape a f n y,
      (stepped (CycleBase.registered e k.base St (CycleBase.baseShell perm b)) k p perm sk).shell tape k.base a f n y →
      ∃ s, (stepped (CycleBase.registered e k.base St (CycleBase.baseShell perm b)) k p perm sk).start a s ∧
        f.state = s ∧ f.digest = leafDigest perm s ∧ value n = 0 ∧ y = neutral :=
  fun tape a f n y h => CycleBase.base_field perm e k b St hst hs hwidth tape a f n y (withShell_other hne h)

/-- Both theorems fill their fields of `Residual` for the registration
    whose Base and Step shells are the tables of its two keys: four fields
    remain. -/
example {A : Type} {J : List Word → List Word → List Word → List Word → Prop} {G : Combine}
    (perm : List UInt64 → List UInt64) (e : Experiment A ι) (k : Keys ι) (p : Play ι) (b : CycleBase.BaseKey)
    (sk : StepKey) (hs : 0 < b.p.stateOut.length) (hwidth : 224 ≤ b.leaf.getD 4 0) (hne : k.base ≠ k.step)
    (hlo : k.lo = 220) (hhi : k.hi = 221) (hmul : sk.c.mulRows = []) (hk1 : sk.y.copies = 1)
    (hs0 : 0 < sk.p.stateOut.length) (hlen : sk.p.stateIn.length = sk.p.stateOut.length)
    (hports : ∀ q ∈ sk.hs, q.output.length ≤ 17)
    (h : Residual (Hashed.Relation (portHash perm) sk.c sk.p sk.hs) J (leafDigest perm) (stepDigest perm) G k p
      (stepped (CycleBase.registered e k.base (fun _ => True) (CycleBase.baseShell perm b)) k p perm sk)) :
    Residual (Hashed.Relation (portHash perm) sk.c sk.p sk.hs) J (leafDigest perm) (stepDigest perm) G k p
      (stepped (CycleBase.registered e k.base (fun _ => True) (CycleBase.baseShell perm b)) k p perm sk) :=
  { h with
    base := base_field perm e k p b sk _ (fun _ _ => trivial) hs hwidth hne
    step := step_field perm _ k p sk hlo hhi hmul hk1 hs0 hlen hports }

#assert_std_axioms step_field base_field

end PanZk.Zkvm.CycleStep
