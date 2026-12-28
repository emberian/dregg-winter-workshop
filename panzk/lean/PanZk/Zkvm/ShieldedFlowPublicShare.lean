-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ShieldedFlowAggregate

/-!
# The public base-venue Flow share receiver

The data at the receiver are the share, the four shown polynomials and the
72 authenticated evaluations. Root grids, weights and line polynomials
are public computations. We check their defining equations so the receiver
can use the tables already computed by `verify_flow_share`.

`Code` and `Deal` occur only in the mathematical interpretation. An
installed commitment must describe correctly shared rows. No verifier
input contains those rows, a secret key, a noise polynomial or a seed for
generating a seat's private randomness.
-/

namespace PanZk.Zkvm.ShieldedFlowPublic

open PanZk.Pool.FlowCurve
open PanZk.Zkvm.ShieldedFlowShares
open PanZk.Zkvm.ShieldedFlowAggregate
open PanZk.Zkvm.FlowShareCheck
open Dsig.Spine.PrimeField (PField PrimeModulus)
open Dsig.Piop (UniPoly)
open Dsig.Piop.CommRingOps (zero add mul)
open Dsig.Compiler.SlabKeccak (le8)

set_option autoImplicit false

/-- The 26 committed row values and two blinds at a single queried place. -/
structure Cell (q : Nat) where
  vals : List (PField q)
  blind : Fin 2 → PField q

def Cell.words {q : Nat} (c : Cell q) :=
  (c.vals ++ (List.finRange 2).map c.blind).map PField.val

structure Sample where
  query : Query
  lo : Cell q0
  hi : Cell q1

def Sample.valid (root : Words) (z : Sample) :=
  decide (z.lo.vals.length = 26 ∧ z.hi.vals.length = 26) &&
    z.query.auth root (interleaved z.lo.words z.hi.words)

structure PublicRound (q : Nat) where
  weights : List (PField q)
  lines : List (UniPoly (PField q))
  shown : UniPoly (PField q)

structure Column (q : Nat) where
  generator : Nat
  roots : List (PField q)
  places : List (PField q)
  round : Fin 2 → PublicRound q

structure Answer where
  id : Nat
  venue : Words
  seq : Nat
  value : CrtPoly
  slotRoot : Words
  path : List Words
  samples : List Sample
  lo : Column q0
  hi : Column q1
  blocks : Nat

section Prime

variable {q : Nat} [PrimeModulus q]

def Column.rootTable (p : Column q) :=
  let g := powMod p.generator ((q-1)/256) q
  (List.range 256).map fun i => (PField.ofNat (powMod g i q) : PField q)

def Column.placeTable (p : Column q) :=
  let g := powMod p.generator ((q-1)/2048) q
  (List.range 2048).map fun i => (PField.ofNat (p.generator * powMod g i q) : PField q)

def Column.point (p : Column q) (z : Sample) :=
  p.places.getD z.query.place.val (PField.ofNat 0)

def Column.gridOk (p : Column q) (zs : List Sample) :=
  let g := p.generator
  decide (2 ≤ g ∧ g < q ∧ powMod g ((q-1)/2) q = q - 1 ∧
    (∀ j ∈ List.range g, 2 ≤ j → powMod j ((q-1)/2) q ≠ q - 1) ∧
    p.roots = p.rootTable ∧ p.places = p.placeTable ∧
    p.roots.length = 256 ∧ p.roots.Nodup ∧ p.places.length = 2048 ∧ p.places.Nodup ∧
    zs.length = 72 ∧ ∀ z ∈ zs, p.point z ∈ p.places)

def dot (vs : List (PField q)) (ls : List (UniPoly (PField q))) (b x : PField q) :=
  (vs.zip ls).foldr (fun pair acc => add (mul pair.1 (pair.2.eval x)) acc) b

/-- Check a public polynomial against the actual reply, and its point
values against exactly the supplied columns. -/
def Column.check (p : Column q) (zs : List Sample) (read : Sample → Cell q)
    (actual : Limb q) :=
  p.gridOk zs && (List.finRange 2).all fun j =>
    let r := p.round j
    decide (r.weights.length = 256 ∧ r.shown.coeffs.length = 584 ∧
      total r.shown.eval p.roots = mix actual r.weights ∧
      ∀ z ∈ zs, r.shown.eval (p.point z) =
        dot (read z).vals r.lines ((read z).blind j) (p.point z))

/-- The committed polynomials, quantified over in the soundness theorem. -/
structure Code (q : Nat) where
  rows : List (UniPoly (PField q))
  blinds : Fin 2 → UniPoly (PField q)

def Code.cell (c : Code q) (x : PField q) : Cell q :=
  ⟨c.rows.map (fun r => r.eval x), fun j => (c.blinds j).eval x⟩

def Column.tape (p : Column q) (zs : List Sample) (c : Code q) : Tape q where
  roots := p.roots
  places := p.places
  opened := zs.map p.point
  round j := ⟨(p.round j).weights, c.blinds j, c.rows.zip (p.round j).lines, (p.round j).shown⟩

/-- Obligations on the committed rows and the public transform. These do
not test the claimed share, the shown polynomials or the proof's answers. -/
def Column.dealt (p : Column q) (c : Code q) (ideal : Limb q) :=
  decide (c.rows.length = 26 ∧ ∀ j ∈ List.finRange 2,
    let rows := c.rows.zip (p.round j).lines
    rows.length = 26 ∧ (rowsPoly (c.blinds j) rows).coeffs.length ≤ 584 ∧
    total (c.blinds j).eval p.roots = zero ∧
    total (products rows) p.roots = mix ideal (p.round j).weights)

private theorem dot_cell (rs ls : List (UniPoly (PField q))) (b : UniPoly (PField q)) (x : PField q) :
    dot (rs.map fun r => r.eval x) ls (b.eval x) x = rowsAt b (rs.zip ls) x := by
  induction rs generalizing ls with
  | nil => rfl
  | cons a rs ih =>
    cases ls with
    | nil => rfl
    | cons l ls =>
      simp only [dot, rowsAt, List.map_cons, List.zip_cons_cons, List.foldr_cons] at ih ⊢
      rw [ih]

/-- Recover the trace relation from sampled public rows. An inconsistent
opening is handled separately, before using this implication. -/
theorem Column.recover {p : Column q} {zs : List Sample} {read : Sample → Cell q}
    {x y : Limb q} {c : Code q} (ok : p.check zs read x = true) (code : p.dealt c y = true)
    (same : ∀ z ∈ zs, read z = c.cell (p.point z)) :
    (p.tape zs c).check x y = true := by
  obtain ⟨g, checked⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_, _, _, _, _, _, nr, nd, np, ndp, nz, mem⟩ := of_decide_eq_true g
  obtain ⟨_, laws⟩ := of_decide_eq_true code
  unfold Tape.check
  dsimp only [Column.tape]
  apply decide_eq_true
  refine ⟨nr, nd, np, ndp, (show (zs.map p.point).length = 72 by rw [List.length_map, nz]), ?_, ?_⟩
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    exact mem z hz
  intro j hj
  obtain ⟨nw, ns, sum, atPlaces⟩ := of_decide_eq_true (List.all_eq_true.mp checked j hj)
  obtain ⟨nc, degree, blind, line⟩ := laws j hj
  unfold Round.check
  apply decide_eq_true
  refine ⟨nw, nc, ns, degree, blind, line, sum, ?_⟩
  intro a ha
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
  have eq := atPlaces z hz
  rw [same z hz] at eq
  exact eq.trans (dot_cell c.rows (p.round j).lines (c.blinds j) _)

end Prime

/-- Values at the roots of the public lines. Check the inverse transforms
by forward evaluations at all 256 points with degree below 256. -/
def lineValues (u : CrtVecFlow) (dg : List UInt8) (w : CrtPoly) : List CrtPoly :=
  let points := crtNtt256 fun i => if i.val = 1 then (1,1) else (0,0)
  let back := crtNtt256 fun i => w ⟨255 - i.val, by omega⟩
  let g := crtPointwiseMul (fun _ => (inv256Q0, inv256Q1))
    (crtPointwiseMul (crtSub crtZero points) back)
  let pad := (List.finRange 256).foldl (fun (a : CrtPoly) i =>
    fun j => if index dg i = j then (if minus dg i then crtSub crtZero w i else w i) else a j) crtZero
  ((List.finRange flowRank).map fun i => crtPointwiseMul g (crtNtt256 (u i))) ++ [pad]

def linesOk {q : Nat} [PrimeModulus q] (p : Column q) (j : Fin 2) (part : Nat × Nat → Nat)
    (values : List CrtPoly) :=
  let ls := (p.round j).lines
  decide ((∀ l ∈ ls, l.coeffs.length ≤ 256) ∧
    (ls.map fun l => p.roots.map fun x => (l.eval x).val) =
      values.map fun v => (List.finRange 256).map fun i => part (v i))

def Answer.lines (a : Answer) (u : CrtVecFlow) (dg : List UInt8) :=
  (List.finRange 2).all fun j =>
    let vals := lineValues u dg fun i =>
      ((((a.lo.round j).weights[i.val]?).map PField.val).getD 0,
       (((a.hi.round j).weights[i.val]?).map PField.val).getD 0)
    linesOk a.lo j Prod.fst vals && linesOk a.hi j Prod.snd vals

def Answer.auth (a : Answer) (k : Epoch) (seq : Nat) (dg : List UInt8) :=
  let root := k.roots.getD a.id []
  let st := shareStatement a.slotRoot a.value root a.id seq dg
  let ws := (List.finRange 2).flatMap fun j => interleaved
    ((a.lo.round j).weights.map PField.val) ((a.hi.round j).weights.map PField.val)
  let shown := (List.finRange 2).flatMap fun j =>
    (a.lo.round j).shown.coeffs.flatMap (fun x => le8 (BitVec.ofNat 64 x.val)) ++
    (a.hi.round j).shown.coeffs.flatMap (fun x => le8 (BitVec.ofNat 64 x.val))
  decide (a.id < k.roots.length ∧ a.venue = k.venue ∧ a.seq = seq ∧ a.slotRoot.length = 4 ∧
    a.path.length = (k.slots - 1).log2 + (if k.slots ≤ 1 then 0 else 1) ∧
    (∀ w ∈ a.path, w.length = 4) ∧ ascend a.slotRoot (seq - k.first) a.path = root ∧
    ws = sampleWeights a.blocks st ∧ a.samples.map (fun z => z.query.place.val) = samplePlaces shown st) &&
    a.samples.all (Sample.valid a.slotRoot)

def Answer.check (a : Answer) (k : Epoch) (seq : Nat) (u : CrtVecFlow) (dg : List UInt8) :=
  a.auth k seq dg && (a.lines u dg &&
    ((List.finRange 256).all (fun i => decide ((a.value i).1 < q0 ∧ (a.value i).2 < q1)) &&
      (a.lo.check a.samples Sample.lo (low a.value) && a.hi.check a.samples Sample.hi (high a.value))))

structure Book where
  lo : Code q0
  hi : Code q1
  slotRoot : Words
  path : List Words
  salt : Fin 2048 → List UInt8
  way : Fin 2048 → List Words

def Answer.trace (a : Answer) (b : Book) : Reply :=
  ⟨a.value, a.lo.tape a.samples b.lo, a.hi.tape a.samples b.hi⟩

def Book.expected (b : Book) (a : Answer) (z : Sample) : Sample :=
  ⟨⟨z.query.place, b.salt z.query.place, b.way z.query.place⟩,
    b.lo.cell (a.lo.point z), b.hi.cell (a.hi.point z)⟩

def Book.consistent (b : Book) (a : Answer) (k : Epoch) (seq : Nat)
    (key : CrtVecFlow) (pad ideal : CrtPoly) :=
  let t := a.trace b
  let qs := a.samples.map Sample.query
  decide (b.slotRoot.length = 4 ∧ b.path.length = (k.slots - 1).log2 + (if k.slots ≤ 1 then 0 else 1) ∧
    (∀ w ∈ b.path, w.length = 4) ∧ ascend b.slotRoot (seq-k.first) b.path = k.roots.getD a.id [] ∧
    grid t.lo a.lo.generator qs Prod.fst key pad = true ∧
    grid t.hi a.hi.generator qs Prod.snd key pad = true ∧
    a.lo.dealt b.lo (low ideal) = true ∧ a.hi.dealt b.hi (high ideal) = true) &&
    a.samples.all fun z => (b.expected a z).valid b.slotRoot

/-- Two different values at the same requested place, both authenticated
through the same slot index and seat root. -/
def Fork (k : Epoch) (seq : Nat) (a : Answer) (b : Book) : Prop :=
  let root := k.roots.getD a.id []
  ascend a.slotRoot (seq-k.first) a.path = root ∧ ascend b.slotRoot (seq-k.first) b.path = root ∧
  ∃ z ∈ a.samples, let other := b.expected a z
                  z.valid a.slotRoot = true ∧ other.valid b.slotRoot = true ∧
                  (z.lo ≠ other.lo ∨ z.hi ≠ other.hi)

theorem Answer.recover {a : Answer} {k : Epoch} {seq : Nat} {u key : CrtVecFlow}
    {dg : List UInt8} {b : Book} {pad ideal : CrtPoly}
    (h : a.check k seq u dg = true) (hc : b.consistent a k seq key pad ideal = true) :
    (a.trace b).check ideal = true ∨ Fork k seq a b := by
  classical
  obtain ⟨auth, rest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_, rest⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨canon, both⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨code, correct⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨_, _, _, root, _, _, dl, dh⟩ := of_decide_eq_true code
  by_cases same : ∀ z ∈ a.samples, z.lo = (b.expected a z).lo ∧ z.hi = (b.expected a z).hi
  · exact .inl (Bool.and_eq_true_iff.mpr ⟨canon, Bool.and_eq_true_iff.mpr
      ⟨Column.recover lo dl (fun z hz => (same z hz).1), Column.recover hi dh (fun z hz => (same z hz).2)⟩⟩)
  · obtain ⟨head, actual⟩ := Bool.and_eq_true_iff.mp auth
    obtain ⟨_, _, _, _, _, _, pin, _⟩ := of_decide_eq_true head
    obtain ⟨z, bad⟩ := Classical.not_forall.mp same
    have mem : z ∈ a.samples := Classical.byContradiction fun hn => bad fun m => absurd m hn
    refine .inr ⟨pin, root, z, mem, List.all_eq_true.mp actual z mem, List.all_eq_true.mp correct z mem, ?_⟩
    by_cases eq : z.lo = (b.expected a z).lo
    · exact .inr fun e => bad fun _ => ⟨eq, e⟩
    · exact .inl eq

#assert_std_axioms Column.recover Answer.recover

end PanZk.Zkvm.ShieldedFlowPublic
