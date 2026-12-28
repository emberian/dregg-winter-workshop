-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleVerified
import PanZk.Zkvm.CycleResidualSound
import PanZk.Zkvm.CycleDegree
import PanZk.Zkvm.KeyWeightCFits

/-! # A verified Base and its first successor

The four child keys are those of the unified verifier. A fifth map, with
zero correction, is the receiver's deferred calculation. It is selected
by the carry of a width-zero leaf. Every fresh child point instead selects
one of the four child keys. Both binary Join programs remain in the
experiment, even for a consumer asking specifically for a Step of size one.

The protocol boundary is a recorded, closed proof under a particular key
and statement. Extraction, including Fiat–Shamir and the correspondence of
the installed pieces to the tables, is explicit. The forest calculation
closes the algebraic pooled claims and accounts for its exceptional coins.
-/
namespace PanZk.Zkvm.CycleVerifiedStep

open CycleSound CycleCounter CycleWork LineFold CycleBase CycleVerified
open CycleStep (Geo StepKey treeSel)
open CyclePool (Pool ForestHeld ForestProof)
open CycleResidualSound (mapsAt forest exceptional OpeningLog)
open Dsig.Sheetpan (Seg)

set_option autoImplicit false

/-- Form::sel2, immediately before the three ladders. -/
def z (g : Geo) : ι := ⟨198 - g.lift, by omega⟩

structure Geometry (g : Geo) : Prop where
  lift : 16 ≤ g.lift ∧ g.lift ≤ 18
  taps : g.taps = 220 - 7 - (g.lift - 1) - 15
  query : g.nq ≤ 198 - g.lift
  indices : g.tap0 < g.nq ∧ g.tap1 < g.nq ∧ g.tap2 < g.nq

theorem Geometry.fits {g : Geo} (h : Geometry g) : g.Fits := by
  obtain ⟨_, _, _, _, _, _⟩ := h
  constructor <;> omega

theorem Geometry.below {g : Geo} (h : Geometry g) : g.Below [z g] := by
  intro i hi
  obtain rfl := List.mem_singleton.mp hi
  obtain ⟨_, _, _, _⟩ := h
  simp only [z]
  omega

/-- The receiver owns the rows, the statement they read from the work
segment, and the evaluator. Only point slots below the third selector are
read. Position 223 publishes the value consumed by those rows. -/
structure Recording where
  checks : List Word → Seg → Prop
  slots : List Nat
  valueSlot : Nat
  eval : (ι → E) → E

namespace Recording

def source (r : Recording) (g : Geo) (i : Nat) : Nat :=
  if i = 223 then r.valueSlot + 2 else if i = (z g).val then 1
  else if i < r.slots.length then r.slots.getD i 0 + 2 else 0

def params (r : Recording) (g : Geo) (pos : Nat) :=
  [4, pos, 3] ++ (List.range 224).map (r.source g)

theorem src (r : Recording) (g : Geo) (pos i : Nat) (hi : i < 224) :
    srcOf (r.params g pos) i = r.source g i := by
  change (([4,pos,3] ++ (List.range 224).map (r.source g)).getD (3 + i) 0) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp [hi]

/-- A verified leaf installs the carry piece alongside its own rows. Its
receiver segment is local segment zero of that piece. -/
def rows (r : Recording) (g : Geo) (b : BaseKey) (seg : Nat → Seg) (x : Nat → UInt64) : Prop :=
  ∃ segC, r.checks (b.p.stateOut.map fun i => word (seg 0 i)) (segC 0) ∧
    (Dsig.Sheetpan.Carry.template.piece (r.params g (carryAt b.leaf))).WordsHold ops segC ∧
    (Dsig.Sheetpan.Carry.template.piece (r.params g (carryAt b.leaf))).Published segC x

section Table
open Dsig.Sheetpan (Piece state25)

/-- Finite checks on the actual word rows and their statement copies. -/
def checked (p : Piece) (seg : Nat → Seg) (x : Nat → UInt64) : Bool :=
  (p.words.all fun reg => reg.rows.all fun row =>
    (List.range' row.start row.count).all fun i =>
      let a := row.a.eval ops reg.wordVars (seg reg.seg) i
      let b := row.b.eval ops reg.wordVars (seg reg.seg) i
      let c := row.c.eval ops reg.wordVars (seg reg.seg) i
      decide (((a &&& (b ^^^ row.crossVal ops seg i)) ^^^ c) = 0)) &&
  (p.publishes.all fun pub => pub.pairs.all fun q => decide (x q.1 = seg pub.seg q.2))

theorem checked_sound {p : Piece} {seg : Nat → Seg} {x : Nat → UInt64} (ok : checked p seg x = true) :
    p.WordsHold ops seg ∧ p.Published seg x := by
  simp only [checked, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  exact ⟨fun reg hr row h i a b => ok.1 reg hr row h i (List.mem_range'_1.mpr ⟨a,b⟩), ok.2⟩

/-- Work links and the permutation coprocessor are checked on the same
segments and at the addresses in the installed key. -/
def connected (p : Piece) (seg : Nat → Seg) : Bool :=
  (p.links.all fun l => (List.range l.count).all fun i => l.pairs.all fun q =>
    decide (seg l.srcSeg (l.srcBase + i * 2 ^ l.srcStride + q.1) =
      seg l.dstSeg (l.dstBase + i * 2 ^ l.dstStride + q.2))) &&
  (p.perms.all fun t => (List.range t.count).all fun i =>
    decide (state25 (seg t.seg) (t.dst + i * 2 ^ t.stride) =
      keccakP12 (state25 (seg t.seg) (t.src + i * 2 ^ t.stride))))

theorem tables (r : Recording) (g : Geo) (b : BaseKey) (seg segL segC : Nat → Seg)
    (x : Nat → UInt64)
    (work : checked b.work seg x = true) (links : connected b.work seg = true)
    (leaf : checked b.leafPiece segL x = true)
    (carry : checked (Dsig.Sheetpan.Carry.template.piece (r.params g (carryAt b.leaf))) segC x = true)
    (receiver : r.checks (b.p.stateOut.map fun i => word (seg 0 i)) (segC 0)) :
    b.Holds keccakP12 seg segL x ∧ r.rows g b seg x := by
  obtain ⟨hw,wp⟩ := checked_sound work
  obtain ⟨hl,lp⟩ := checked_sound leaf
  obtain ⟨hc,cp⟩ := checked_sound carry
  simp only [connected, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at links
  exact ⟨⟨hw, links.1, links.2, wp, hl, lp⟩, segC, receiver, hc, cp⟩

end Table

def point (r : Recording) (g : Geo) (w : Seg) : ι → E :=
  fun i => srcVal w (r.source g i.val)

/-- The deferred equality is *absent* from the table predicate above. -/
def approved (r : Recording) (g : Geo) (s : List Word) : Prop :=
  ∃ w, r.checks s w ∧ ext5 w (8 * r.valueSlot) = r.eval (r.point g w)

theorem selected (r : Recording) (g : Geo) (short : r.slots.length ≤ (z g).val) (w : Seg) :
    CycleKeyList.Selects ([z g] ++ treeSel) (r.point g w) 4 := by
  have hz : (z g).val ≤ 198 := Nat.sub_le _ _
  have lo : r.source g 220 = 0 := by
    simp [source, show 220 ≠ (z g).val by omega, show ¬ 220 < r.slots.length by omega]
  have hi : r.source g 221 = 0 := by
    simp [source, show 221 ≠ (z g).val by omega, show ¬ 221 < r.slots.length by omega]
  have top : r.source g (z g).val = 1 := by simp [source, show (z g).val ≠ 223 by omega]
  refine .inr ⟨?_, 0, rfl, .inl ⟨?_, .inl ⟨?_, rfl⟩⟩⟩
  · simp [point, top, srcVal]
  · change srcVal w (r.source g 221) = 0
    simp [hi, srcVal]
  · change srcVal w (r.source g 220) = 0
    simp [lo, srcVal]

/-- The tape absorbs the Base work ports. Prove their equality to the
public state from the publish rows, independently of any input loader. -/
theorem ports (b : BaseKey) (hs : 0 < b.p.stateOut.length) {seg segL x}
    (hold : b.Holds keccakP12 seg segL x) :
    (statementFrame x b.pos b.p.stateOut.length b.p.pub.length b.pad).state =
      b.p.stateOut.map fun i => word (seg 0 i) := by
  obtain ⟨hw, hl, hp, hx, _⟩ := hold
  let reg := baseReg b.c b.p b.start b.checkpoint b.pad b.pos b.wordVars b.instances b.first b.treeLaneVars
  have stated := (Dsig.Sheetpan.WorkSound.BaseSound.base_holds reg ops keccakP12 seg x ops_zero hs
    hw hl hp hx).1
  apply List.ext_getElem (by simp [statementFrame])
  intro j hj _
  have hj' : j < b.p.stateOut.length := by simpa [statementFrame] using hj
  have eq : x (b.pos + j) = (b.p.stateOut.map (seg 0)).getD j 0 := stated j hj'
  simp [statementFrame, eq, List.getD, List.getElem?_eq_getElem hj']

theorem admit (r : Recording) (g : Geo) (b : BaseKey) (k : KeyList ι)
    (short : r.slots.length ≤ (z g).val) (sel : k.sel = [z g] ++ treeSel)
    (slot : k.maps 4 = ⟨r.eval, fun _ => 0⟩)
    (hs : 0 < b.p.stateOut.length) {seg segL x} (hold : b.Holds keccakP12 seg segL x)
    (rows : r.rows g b seg x) (held : (carryOf x (carryAt b.leaf)).Holds k.blended) :
    r.approved g (statementFrame x b.pos b.p.stateOut.length b.p.pub.length b.pad).state := by
  obtain ⟨segs, checks, hw, hx⟩ := rows
  let pos := carryAt b.leaf
  rw [carry_claim (r.params g pos) segs x pos rfl hw hx] at held
  have pointEq : (carriedOf (segs 0) (r.params g pos)).x = r.point g (segs 0) := by
    funext i
    change srcVal _ (srcOf _ i.val) = _
    rw [r.src g pos _ (by omega)]
    rfl
  have pick := (k.at_index _ 4 (by rw [sel, pointEq]; exact r.selected g short _)).mp held
  unfold Claim.Holds at pick
  rw [pointEq, slot] at pick
  have valueEq : (carriedOf (segs 0) (r.params g pos)).val = ext5 (segs 0) (8 * r.valueSlot) := by
    simp only [carriedOf]
    rw [r.src g pos _ (by decide)]
    simp [source, srcVal]
  rw [ports b hs hold]
  refine ⟨segs 0, checks, ?_⟩
  rw [← valueEq, pick]
  dsimp only
  grind

end Recording

/-- The key data, recorded openings and the two-cut strategy. -/
structure Setup (A : Type) where
  P : Pool A ι (ForestHeld ι) E ForestProof
  idx : List ι
  seen : OpeningLog
  other : Prop
  ds : Nat → Digest
  zero : (mapsAt P (ds 0)).weight (fun _ => 0) = 0
  play : Play ι 80
  b : BaseKey
  sk : StepKey
  tree : CycleJoin.Tree

variable {A : Type}

namespace Setup

def keys (u : Setup A) (r : Recording) : KeyList ι where
  sel := [z u.P.g] ++ treeSel
  maps i := if i < 4 then mapsAt u.P (u.ds i)
    else if i = 4 then ⟨r.eval, fun _ => 0⟩ else ⟨fun _ => 0, fun _ => 0⟩
  digests := u.ds
  fans i := if i < 2 then i else 2
  zero := u.zero

def pool (u : Setup A) := forest u.P u.idx u.seen
def bad (u : Setup A) := exceptional u.P u.idx u.seen u.other
def seed (u : Setup A) := {u.pool.parts.verifier.alone with pooled := u.pool.pooled, openBad := u.bad}

def experiment (u : Setup A) (r : Recording) :=
  CycleJoin.treeExp keccakP12 (u.seed.verifying u.pool.parts.verifier) (u.keys r) u.play
    (r.approved u.P.g) (verifiedShell keccakP12 u.b (r.rows u.P.g u.b))
    (CycleStep.stepShell (u.keys r) u.play keccakP12 u.sk u.pool.parts.records)
    u.tree u.pool.parts.records

def step (u : Setup A) :=
  CycleLanes.Hashed.Relation (portHash keccakP12) u.sk.c u.sk.p u.sk.hs

def join (u : Setup A) := u.tree.j2.J keccakP12

open KeyWeightCSound (compact Env decKey Model)

/-- The decoded static key must come from the same digest as the child
verifier. The three tests are the checks in key_weight::Code::new. -/
def lookup (u : Setup A) (κ : Kind) : Prop :=
  ∃ sh, ∃ env : Env, u.P.key (u.ds κ.index) = some (sh, decKey env.w) ∧
    (decKey env.w).taps = u.P.g.taps3 ∧
    Dsig.Sheetpan.KeyWeightC.small (Model env) = true ∧
    (Dsig.Sheetpan.KeyWeightC.draws (Model env)).toNat = u.P.g.nq ∧
    Dsig.Sheetpan.KeyWeightC.refusal (Model env) (UInt64.ofNat u.P.g.lift) = 0

theorem validated (u : Setup A) {κ : Kind} (found : u.lookup κ) :
  ∃ sh key, u.P.key (u.ds κ.index) = some (sh, key) ∧ key.taps = u.P.g.taps3 ∧
    key.Fits compact (key.cycle u.P.g).rho.length ∧
    (key.cycle u.P.g).tauR.length + (key.cycle u.P.g).tauL.length +
      (key.cycle u.P.g).tauP.length ≤ compact.R := by
  obtain ⟨sh, env, hk, taps, sm, draws, refusal⟩ := found
  have small := KeyWeightCSound.small_sound sm
  have hd := (KeyWeightCSound.draws_eq (env := env) small).symm.trans draws
  obtain ⟨fit, ram, _⟩ := KeyWeightCSound.fits_sound _ small refusal
  refine ⟨sh, decKey env.w, hk, taps, ?_, ?_⟩
  · have rho (k : KeyWeight.Key) (h : k.draws = u.P.g.nq) :
        (k.cycle u.P.g).rho.length = k.layout.bitVars := by
      simp only [KeyWeight.Key.cycle, KeyWeight.Key.point, KeyWeight.slice, List.length_take,
        List.length_drop, CycleUnified.coordsCo, List.length_map, List.length_range]
      simp only [KeyWeight.Key.draws] at h
      omega
    rw [rho _ hd]
    exact fit
  · change _ ≤ 43
    simp only [KeyWeight.Key.cycle, KeyWeight.Key.point, KeyWeight.slice, List.length_take]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.min_le_left _ _) (Nat.min_le_left _ _))
      (Nat.min_le_left _ _)) ram

structure Layout (u : Setup A) (r : Recording) : Prop where
  geometry : Geometry u.P.g
  short : r.slots.length ≤ (z u.P.g).val
  distinct : CycleJoin.Distinct (u.keys r)
  found : ∀ κ, u.lookup κ
  width : u.b.leaf.getD 4 0 = 0
  state : 0 < u.b.p.stateOut.length
  same : u.b.p = u.sk.p
  copies : u.sk.y.copies = 1
  mul : u.sk.c.mulRows = []
  inputs : u.sk.p.stateIn.length = u.sk.p.stateOut.length
  ports : ∀ q ∈ u.sk.hs, q.output.length ≤ 17
  jstate : u.tree.j2.p.stateOut.length = u.b.p.stateOut.length
  jinputs : u.tree.j2.p.stateIn.length = 2 * u.tree.j2.p.stateOut.length
  jmul : u.tree.j2.c.mulRows = []
  jports : ∀ q ∈ u.tree.j2.hs, q.output.length ≤ 17
  binary : u.tree.j2.y.copies = 1
  shared : u.tree.j4.y.copies = 1
  gs : u.sk.geo = u.P.g
  gj : u.tree.j2.geo = u.P.g
  gp : u.tree.j4.geo = u.P.g

theorem index_lt (κ : Kind) : κ.index < 4 := by
  cases κ with
  | base | step => decide
  | join o => cases o <;> decide

theorem registered (u : Setup A) (r : Recording) (l : u.Layout r) :
    CycleUnified.Registered (u.keys r) u.pool.parts := by
  intro κ _ sh key hk
  change u.P.key (u.ds κ.index) = some (sh, key) at hk
  obtain ⟨s, k, h, taps, _⟩ := u.validated (l.found κ)
  rw [hk] at h
  cases h
  refine ⟨taps, ?_⟩
  change (u.keys r).maps κ.index = key.maps u.P.consts (key.cycle u.P.g)
  simp only [keys, ite_eq_left (index_lt κ), mapsAt, hk]

abbrev Extraction (u : Setup A) (r : Recording) :=
  CycleResolve.Extraction (u.keys r) u.pool.parts.verifier (u.experiment r)

/-- What remains for the knowledge extractor at each key. The Base case
returns segments with finite checks on their rows, links, permutations
and copies. None of the cases assumes the deferred equation or a history. -/
def witness (u : Setup A) (r : Recording) (κ : Kind) (tape : List E)
    (a : A) (f : Frame) (n : Counter) (y : Carry ι) : Prop :=
  match κ with
  | .base =>
    ∃ seg segL segC x,
      Recording.checked u.b.work seg x = true ∧ Recording.connected u.b.work seg = true ∧
      Recording.checked u.b.leafPiece segL x = true ∧
      Recording.checked (Dsig.Sheetpan.Carry.template.piece
        (r.params u.P.g (carryAt u.b.leaf))) segC x = true ∧
      r.checks (u.b.p.stateOut.map fun i => word (seg 0 i)) (segC 0) ∧
      f = statementFrame x u.b.pos u.b.p.stateOut.length u.b.p.pub.length u.b.pad ∧
      n = countOf x (sizeAt u.b.leaf) ∧ y = carryOf x (carryAt u.b.leaf)
  | .step => CycleStep.stepShell (u.keys r) u.play keccakP12 u.sk u.pool.parts.records tape a f n y
  | .join .closed =>
    CycleJoin.joinShell (u.keys r) u.play keccakP12 u.tree.j2 u.pool.parts.records tape a f n y
  | .join .shared =>
    CycleJoin.sharedShell u.seed (u.keys r) u.play keccakP12 u.tree.j4 tape a f n y

/-- Assemble extraction from the per-key table witnesses. Which proof a
parent records, and why its acceptance yields the indicated table or an
external failure, are the remaining knowledge and replay obligation. -/
theorem extract (u : Setup A) (r : Recording) (l : u.Layout r)
    (tables : ∀ (κ : Kind) tape a f n y π,
      u.P.recorded tape (u.ds κ.index) a f n y (CyclePool.heldOf π) →
      u.pool.parts.verifier.accepts (u.ds κ.index) π →
      u.other ∨ u.witness r κ tape a f n y) : u.Extraction r := by
  intro κ _ tape a f n y π rec ac
  rcases tables κ tape a f n y π rec ac with bad | found
  · exact .inl (.inl bad)
  right
  have d := l.distinct
  cases κ with
  | base =>
    obtain ⟨s, sl, sc, x, hw, hk, hl, hc, hr, hf, hn, hy⟩ := found
    obtain ⟨h, rows⟩ := r.tables u.P.g u.b s sl sc x hw hk hl hc hr
    exact .inr ⟨d.base_shared, .inr ⟨d.base_join, .inr ⟨d.base_step,
      .inl ⟨rfl, s, sl, x, h, rows, hf, hn, hy⟩⟩⟩⟩
  | step => exact .inr ⟨d.step_shared, .inr ⟨d.step_join, .inl ⟨rfl, found⟩⟩⟩
  | join op =>
    cases op with
    | closed => exact .inr ⟨d.join_shared, .inl ⟨rfl, found⟩⟩
    | shared => exact .inl ⟨rfl, found⟩

/-- All six fields. The pool assembler uses CycleJoin.tree_base_step
through CycleUnified and CycleResolve. No Step or Join case is disabled. -/
theorem residual (u : Setup A) (r : Recording) (l : u.Layout r) (ext : u.Extraction r) :
    Residual u.step u.join (leafDigest keccakP12) (stepDigest keccakP12) (joinDigest keccakP12)
      (u.keys r) u.play (u.experiment r) := by
  have hg := l.geometry.fits
  have below := l.geometry.below
  have bs := l.state
  have ss : 0 < u.sk.p.stateOut.length := l.same ▸ bs
  have js : 0 < u.tree.j2.p.stateOut.length := by rw [l.jstate]; exact bs
  let k := u.keys r
  let base := CycleBase.registered (u.seed.verifying u.pool.parts.verifier) (k.digest .base)
    (r.approved u.P.g) (verifiedShell keccakP12 u.b (r.rows u.P.g u.b))
  refine CyclePool.tree_residual (Rel := u.step) keccakP12 u.seed u.pool k u.play
    (r.approved u.P.g) (verifiedShell keccakP12 u.b (r.rows u.P.g u.b))
    (CycleStep.stepShell k u.play keccakP12 u.sk u.pool.parts.records) u.tree l.distinct
    (base_verified keccakP12 _ k u.play u.b _ _ (fun _ _ _ hold h =>
      r.admit u.P.g u.b k l.short rfl rfl bs hold h) bs)
    (fun _ => CycleStep.step_field keccakP12 base k u.play u.sk u.pool.parts.records [z u.P.g]
      rfl (l.gs ▸ below) l.mul l.copies ss l.inputs l.ports (l.gs ▸ hg) (l.gs ▸ u.pool.parts.reads hg))
    [z u.P.g] rfl (l.gj ▸ below) (l.gp ▸ below) l.jmul js l.jinputs l.jports
    (by rw [l.binary]; decide) (by rw [l.shared]; decide) ?_ ?_ hg l.gj (u.registered r l) rfl ext
    (CycleResidualSound.forest_closes u.P u.idx u.seen) (fun pf ms h bad => .inr ⟨(pf, ms), h.1, bad⟩)
  · unfold CycleJoin.JoinKey.fan
    rw [l.binary]
    rfl
  · unfold CycleJoin.JoinKey.fan
    rw [l.shared]
    rfl

#assert_std_axioms Recording.checked_sound Recording.tables Geometry.fits Geometry.below Recording.selected Recording.ports Recording.admit registered extract residual

section Bounds

open KeyWeightDegree CycleUnified

private theorem single (j : Nat) : SU (coordCo j) := by
  refine ⟨?_, Nat.le_refl _⟩
  change Bounded 1 (fun x : ι → E => CycleStep.coord x j)
  by_cases h : j < 222
  · simp only [CycleStep.coord, dite_eq_left h]
    exact LineFold.coord _
  · simp only [CycleStep.coord, dite_eq_right h]
    exact zero_bounded _

private theorem ladder (t f n : Nat) : GU (ladderCo t f n) := by
  have all : ∀ p ∈ ladderCo t f n, SU p := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact single _
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      exact single _
  exact ⟨fun p hp => (all p hp).1, fun p hp => (all p hp).2⟩

/-- All coordinates, including every lifted power, enter independently
after interpolation. Defaults of the decoded key are constants. -/
theorem cycle_ok (key : KeyWeight.Key) (g : Geo) : (key.cycle g).Ok := by
  have cs : GU (coordsCo g.nq) := by
    constructor <;> intro p hp <;> obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    · exact (single i).1
    · exact (single i).2
  have sl (a n : Nat) : GU (KeyWeight.slice (coordsCo g.nq) a n) :=
    ⟨(cs.1.drop a).take n, (cs.2.drop a).take n⟩
  have atD (j : Nat) : SU ((coordsCo g.nq).getD j zeroCo) := ⟨getD_good cs.1 j, cs.2.getD j⟩
  constructor <;> first | exact sl _ _ | exact atD _ | exact ladder _ _ _

theorem maps_bounded (u : Setup A) (r : Recording) (l : u.Layout r) (flat : Bounded 79 r.eval)
    (i : Nat) : Bounded 79 ((u.keys r).maps i).weight ∧ Bounded 78 ((u.keys r).maps i).correction := by
  simp only [keys]
  by_cases hi : i < 4
  · rw [ite_eq_left hi]
    obtain ⟨κ, rfl⟩ : ∃ κ : Kind, i = κ.index := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact ⟨.base, rfl⟩
      · exact ⟨.step, rfl⟩
      · exact ⟨.join .closed, rfl⟩
      · exact ⟨.join .shared, rfl⟩
    obtain ⟨_, key, hk, _, fit, ram⟩ := u.validated (l.found κ)
    rw [mapsAt, hk]
    exact CycleDegree.key_le compact _ (key_degree _ key compact _ (cycle_ok key u.P.g) fit ram)
  · rw [ite_eq_right hi]
    split
    · exact ⟨flat, zero_bounded _⟩
    · exact ⟨zero_bounded _, zero_bounded _⟩

end Bounds

end Setup

def one : Counter := fun i => if i.val = 0 then 1#64 else 0#64

theorem one_value : value one = 1 := by decide

namespace Setup

set_option exponentiation.threshold 321 in
/-- Two algebraic cuts under independent full-field coins. This count
does not include opening, transcript or leaf verification failures. -/
theorem line_count (u : Setup A) (r : Recording) (l : u.Layout r) (flat : Bounded 79 r.eval) :
    failures A u.step u.join (leafDigest keccakP12) (stepDigest keccakP12) (joinDigest keccakP12)
      (u.keys r) u.play .step one 2 Dsig.BinField.BinExt320.elems * 2^320 ≤
      164 * (2^320)^2 :=
  CycleDegree.full_field_of_maps _ _ _ _ _ _ (u.keys r) u.play .step one 2 (by change 3 + 77 ≤ 80; decide)
    (fun i _ => (u.maps_bounded r l flat i).1) (fun i _ => (u.maps_bounded r l flat i).2)

#assert_std_axioms cycle_ok maps_bounded one_value line_count

end Setup

open CycleKeyList (select)

/-- Maps::at interpolates the scalar answers (weight plus mix times
correction). The induction blends weight and correction separately. -/
theorem scalar (is : List ι) (m : Nat → Maps ι) (x : ι → E) (b : E) :
    select is (fun i q => (m i).weight q + b * (m i).correction q) x =
      select is (fun i => (m i).weight) x + b * select is (fun i => (m i).correction) x := by
  induction is generalizing m with
  | nil => rfl
  | cons i is ih =>
    simp only [select]
    rw [ih m, ih (fun j => m (j + 2 ^ is.length))]
    unfold lerp
    grind

def encoded (y : Carry ι) : List UInt64 :=
  (List.ofFn y.x ++ [y.mix, y.val]).flatMap fun v => v.val.map fun c => UInt64.ofNat c.val

/-- The receiver rebuilds the Step pins from its expected frame and the
decoded carry. The Step here needs no padding (four public words vs none
for Join). The seven-word key digests precede the five size words. -/
def pins (k : KeyList ι) (f : Frame) (y : Carry ι) : List Dsig.BinField.GF2_64 :=
  let work := (f.state ++ f.pub).map UInt64.ofBitVec ++ ofHash f.digest
  (CycleResidualSound.publicWords k work 1 ([1,0,0,0,0] ++ encoded y)).map
    fun w => Dsig.BinField.GF2_64.ofNat w.toNat

namespace Setup

/-- A closed proof at the receiver, before using extraction. The recording
binds the proof to this statement, anchor and two transcript draws. The
last check is a scalar evaluation at the point read from this receipt. -/
def accepted (u : Setup A) (r : Recording) (a : A) (f : Frame)
    (kind : Kind) (count : Counter) (b t : E) : Prop :=
  kind = .step ∧ count = one ∧ ∃ y : Carry ι, ∃ π : CycleUnified.ChildProof (ForestHeld ι × E),
    y.x 220 = 0 ∧ y.x 221 = 0 ∧ π.pins = pins (u.keys r) f y ∧
    u.pool.parts.verifier.recorded [t,b] ((u.keys r).digest kind) a f count y π ∧
    u.pool.parts.verifier.accepts ((u.keys r).digest kind) π ∧
    y.val = select (u.keys r).sel
      (fun i x => ((u.keys r).maps i).weight x + y.mix * ((u.keys r).maps i).correction x) y.x

theorem no_join (u : Setup A) (r : Recording) (a : A) (f : Frame) (o : Opening) (b t : E) :
    ¬ u.accepted r a f (.join o) one b t := fun h => nomatch h.1

/-- Only Base and slot zero survive the two checked zero selectors.
The third selector can be an arbitrary field element. -/
theorem terminal_maps (u : Setup A) (r : Recording) (y : Carry ι)
    (lo : y.x 220 = 0) (hi : y.x 221 = 0) :
    y.Holds (u.keys r).blended ↔
      y.val = lerp ((mapsAt u.P (u.ds 0)).weight y.x + y.mix * (mapsAt u.P (u.ds 0)).correction y.x)
        (r.eval y.x) (y.x (z u.P.g)) := by
  unfold Claim.Holds CycleKeyList.KeyList.blended
  dsimp only
  rw [← scalar _ (u.keys r).maps]
  simp only [keys, treeSel, List.cons_append, List.nil_append, select, lo, hi, lerp_zero]
  change y.val = lerp (_ + y.mix * _) (r.eval y.x + y.mix * 0) _ ↔ _
  have zero : r.eval y.x + y.mix * 0 = r.eval y.x := by grind
  rw [zero]
  rfl

/-- Producer for verify_one_step after decoding. The receiver chooses the
five count words. Replay and the other coprocessors are explicit inputs.
The algebraic opening is checked separately from the unified proof. -/
theorem terminal (u : Setup A) (r : Recording) (a : A) (f : Frame) (kind : Kind)
    (b t : E) (y : Carry ι) (π : CycleUnified.ChildProof (ForestHeld ι × E))
    (sh : Dsig.Verifier.UnifiedDyn.Shape) (k : KeyWeight.Key) (o : Dsig.Verifier.UnifiedDyn.Out E)
    (tag : kind.index = 1) (lo : y.x 220 = 0) (hi : y.x 221 = 0)
    (hk : u.P.key (u.ds 1) = some (sh, k))
    (statement : π.pins = pins (u.keys r) f y)
    (replay : u.P.recorded [t,b] (u.ds 1) a f one y (CyclePool.heldOf π))
    (unified : Dsig.Verifier.UnifiedDyn.dyn u.P.node u.P.inv u.P.emb sh π.priors
      (pins (u.keys r) f y) π.pf π.ch
      (k.correction u.P.consts (CycleUnified.native k k.taps u.P.g.lift o.coords))
      (k.weight u.P.consts (CycleUnified.native k k.taps u.P.g.lift o.coords)) = some o)
    (held : u.P.held (u.ds 1) π.rest.1 π.priors)
    (opening : π.rest.2 = ForestRound.pair π.rest.1.table π.rest.1.weight u.idx)
    (table : π.rest.2 = o.tableVal)
    (last : y.val = lerp
      ((mapsAt u.P (u.ds 0)).weight y.x + y.mix * (mapsAt u.P (u.ds 0)).correction y.x)
      (r.eval y.x) (y.x (z u.P.g))) :
    u.accepted r a f kind one b t := by
  have eq : kind = .step := by
    cases kind with
    | step => rfl
    | base => contradiction
    | join op => cases op <;> contradiction
  subst kind
  rw [← statement] at unified
  refine ⟨rfl, rfl, y, π, lo, hi, statement, replay, ⟨sh, k, o, hk, unified, held, opening, table⟩, ?_⟩
  rw [scalar _ (u.keys r).maps]
  exact (u.terminal_maps r y lo hi).mpr last

theorem decision (u : Setup A) (r : Recording) (ext : u.Extraction r)
    {a : A} {f : Frame} {kind : Kind} {count : Counter} {b t : E}
    (ok : u.accepted r a f kind count b t) (good : ¬ u.bad) :
    Decision (u.keys r) (u.experiment r) a f .step one [b,t] := by
  obtain ⟨rfl, rfl, y, π, _, _, _, rec, pass, last⟩ := ok
  have has : (u.keys r).Has .step := by change 1 < 2 ^ 3; decide
  rw [scalar _ (u.keys r).maps] at last
  exact ⟨has, y, (ext .step has [t,b] a f one y π rec pass).resolve_left good, last⟩

abbrev lineBad (u : Setup A) (r : Recording) (b t : E) :=
  LineFailure A u.step u.join (leafDigest keccakP12) (stepDigest keccakP12) (joinDigest keccakP12)
    (u.keys r) u.play .step one [b,t]

/-- The original tree theorem for a verified registration. -/
theorem tree_reaches (u : Setup A) (r : Recording) (l : u.Layout r) (ext : u.Extraction r)
    {a : A} {f : Frame} {kind : Kind} {count : Counter} {b t : E}
    (ok : u.accepted r a f kind count b t) (good : ¬ u.bad) (clean : ¬ u.lineBad r b t) :
    ∃ log : Log, log.size = 1 ∧ Run u.step u.join (r.approved u.P.g) log f.state ∧
      log.digest (leafDigest keccakP12) (stepDigest keccakP12) (joinDigest keccakP12) = f.digest := by
  have dec := u.decision r ext ok good
  obtain ⟨log, size, run, eq⟩ := CycleSound.reaches (u.residual r l ext) dec
    (fun fail => fail.elim clean (fun h => good h.1))
  exact ⟨log, size.trans one_value, run, eq⟩

end Setup

/-- A Join has at least two children, hence at least four link coins
before even counting the merge. A size-one log alone would not tell us
the root kind or identify its published words. -/
private theorem short_history {R : List Word → List Word → List Word → Prop}
    {J : List Word → List Word → List Word → List Word → Prop}
    {L : Leaf} {H : Compress} {G : Combine} {k : KeyList ι} {e : Experiment A ι} {a : A}
    {f : Frame} {y : Carry ι} {coins : List E} {n : Counter}
    (h : History R J L H G k e a coins n f y) (short : coins.length = 2) (size : value n = 1) :
    ∃ s, e.start a s ∧ R s f.pub f.state ∧ H (L s) f.pub f.state = f.digest := by
  cases h with
  | leaf => omega
  | join _ _ _ _ comb =>
    have := comb.two_le
    rw [List.length_map] at this
    rw [List.length_append, drawn_length] at short
    omega
  | step prev inc rel digest _ =>
    simp only [List.length_cons] at short
    cases prev with
    | leaf s _ st state dg _ =>
      rw [state] at rel
      rw [dg] at digest
      exact ⟨s, st, rel, digest⟩
    | step => omega
    | join _ _ _ _ comb =>
      have := comb.two_le
      rw [List.length_map] at this
      rw [List.length_append, drawn_length] at short
      omega

namespace Setup

/-- Keep the witness of History used in CycleSound.reaches until the
two cuts have been inverted. This yields the actual public words and
does not require an injectivity axiom for the digest. -/
theorem first_step (u : Setup A) (r : Recording) (l : u.Layout r) (ext : u.Extraction r)
    {a : A} {f : Frame} {kind : Kind} {count : Counter} {b t : E}
    (ok : u.accepted r a f kind count b t) (good : ¬ u.bad) (clean : ¬ u.lineBad r b t) :
    ∃ s, r.approved u.P.g s ∧ u.step s f.pub f.state ∧
      stepDigest keccakP12 (leafDigest keccakP12 s) f.pub f.state = f.digest := by
  obtain ⟨has, y, sh, last⟩ := u.decision r ext ok good
  have hist : History u.step u.join (leafDigest keccakP12) (stepDigest keccakP12)
      (joinDigest keccakP12) (u.keys r) (u.experiment r) a [t,b] one f y :=
    Classical.byContradiction fun no =>
      clean ⟨u.experiment r, a, f, y, u.residual r l ext, good, has, sh, last, no⟩
  exact short_history hist rfl one_value

#assert_std_axioms scalar no_join terminal_maps terminal decision tree_reaches first_step

end Setup
end PanZk.Zkvm.CycleVerifiedStep
