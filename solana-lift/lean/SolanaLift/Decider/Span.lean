-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Decider.Cranks
import PanZk.Zkvm.SolanaSquaredRecursiveSpan

/-!
# The public opening of a settled span

The root's two children here are the folded ledger statement and the
receiver's frame. Each has a 256-element public table and a 256-element
shape table. The selector coordinates and answers come from the batch
sumcheck. The evaluations at the two final x points are reconstructed
from these tables.

The ledger conclusion takes the registered tree and its book checks as
premises. The receipt alone certifies the four-row relation only with
the additional receiver checks below.
-/

namespace SolanaLift.Decider.Span

open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.Piop.MosaicGbf2Acc
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.Fold.RecursiveSpan

set_option autoImplicit false

/-- The receiver frame supplies the exit count and total. The book
outputs contain the digest of the ordered exits. -/
structure Statement where
  inst : Dg
  pre : Dg
  post : Dg
  acts : Word
  claims : Dg
  inputs : Dg
  exits : Dg
  exitsCount : Nat
  exitsTotal : Word

def Statement.outputs (s : Statement) : List Word :=
  s.acts :: (s.claims.words ++ (s.inputs.words ++ s.exits.words))

def frameWords (f : List UInt8) : List Word :=
  (List.range 32).map fun i => (leWordAt f (8*i)).toBitVec

def Statement.matchesFrame (s : Statement) (f : List UInt8) : Prop :=
  (frameWords f).take 20 = s.inst.words ++ s.pre.words ++ s.post.words ++
      s.inputs.words ++ s.exits.words ∧
  (leWordAt f 160).toNat % 2^32 = s.exitsCount ∧
  (leWordAt f 168).toBitVec = s.exitsTotal

private def readDigest (f : List UInt8) (off : Nat) : Dg :=
  ⟨(leWordAt f off).toBitVec, (leWordAt f (off + 8)).toBitVec,
   (leWordAt f (off + 16)).toBitVec, (leWordAt f (off + 24)).toBitVec⟩

/-- Only the book supplies the action count and claims digest. Check the
entire frame length before reading its five digests and exit fields. -/
def readStatement (acts : Word) (claims : Dg) (f : List UInt8) : Option Statement :=
  if f.length = frameBytes then
    some ⟨readDigest f 0, readDigest f 32, readDigest f 64, acts, claims,
      readDigest f 96, readDigest f 128, (leWordAt f 160).toNat % 2^32,
      (leWordAt f 168).toBitVec⟩
  else none

theorem readStatement_sound {acts : Word} {claims : Dg} {f : List UInt8} {s : Statement}
    (decoded : readStatement acts claims f = some s) :
    f.length = frameBytes ∧ s.acts = acts ∧ s.claims = claims ∧ s.matchesFrame f := by
  unfold readStatement at decoded
  split at decoded
  · rename_i len
    cases decoded
    exact ⟨len, rfl, rfl, rfl, rfl, rfl⟩
  · contradiction

theorem readStatement_exists (acts : Word) (claims : Dg) {f : List UInt8}
    (len : f.length = frameBytes) :
    ∃ s, readStatement acts claims f = some s ∧ s.matchesFrame f := by
  cases decoded : readStatement acts claims f with
  | none => simp [readStatement, len] at decoded
  | some s => exact ⟨s, rfl, (readStatement_sound decoded).2.2.2⟩

#tooth changed_exit_count_rejected :
    ∀ {acts : Word} {claims : Dg} {f : List UInt8} {s : Statement},
      readStatement acts claims f = some s →
      ¬ Statement.matchesFrame { s with exitsCount := s.exitsCount + 1 } f := by
  intro acts claims f s decoded changed
  have h := (readStatement_sound decoded).2.2.2.2.1.symm.trans changed.2.1
  exact Nat.ne_of_lt (Nat.lt_succ_self s.exitsCount) h

/-- Boundary tables use the polynomial basis of the host. The two sums
in the assignment separately use the wire embedding in framePubTable. -/
def padWords (ws : List Word) : List K192 :=
  (List.range 256).map fun i => K192.mk3 (GF2_64.ofNat (ws.getD i 0).toNat) zero zero

structure Boundary where
  values : List Word
  shape : List Word

def Statement.boundary (s : Statement) (registry : Dg) : Boundary :=
  ⟨s.inst.words ++ s.pre.words ++ s.post.words ++ s.outputs, registry.words⟩

def frameBoundary (f : List UInt8) : Boundary :=
  ⟨frameWords f, ((frameWords f).drop 22).take 4⟩

def layout : MosaicSubcubeDesc := packMosaicLayout [(0,8), (1,8)]
def dataSlot : MosaicSubcubeSlot := ⟨0,8,0⟩
def shapeSlot : MosaicSubcubeSlot := ⟨1,8,256⟩

def Boundary.table (b : Boundary) (i : Nat) : List K192 :=
  padWords (if i = 0 then b.values else b.shape)

def Boundary.openAt (b : Boundary) (slot : MosaicSubcubeSlot) (x : List K192) : K192 :=
  mleEvalPoly (assembleMosaicTable K192 layout b.table)
    (x ++ slot.suffixPoint K192 layout.totalVars)

theorem openAt_eq (b : Boundary) (slot : MosaicSubcubeSlot) (m : slot ∈ layout.slots)
    (x : List K192) (hx : x.length = 8) :
    b.openAt slot x = mleEvalPoly (b.table slot.tableId) x := by
  have all : ∀ s ∈ layout.slots, s.logSize = 8 := by
    change ∀ s ∈ [dataSlot, shapeSlot], s.logSize = 8
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  have sizes : ∀ s ∈ layout.slots, (b.table s.tableId).length = 2 ^ s.logSize := by
    intro s h
    rw [all s h]
    simp [Boundary.table, padWords]
  exact (mosaicSubcube_complete layout b.table slot x (by decide +kernel) sizes m
    (hx.trans (all slot m).symm)).2.2

structure Query where
  ex : List K192
  sx : List K192
  re : K192
  ce : K192
  rs : K192
  cs : K192

def Query.packed (q : Query) (l r : Boundary) : ReducedOpening :=
  ⟨l.openAt dataSlot q.ex, r.openAt dataSlot q.ex, q.re, q.ce,
   l.openAt shapeSlot q.sx, r.openAt shapeSlot q.sx, q.rs, q.cs⟩

def Query.localOpening (q : Query) (l r : Boundary) : ReducedOpening :=
  ⟨mleEvalPoly (padWords l.values) q.ex, mleEvalPoly (padWords r.values) q.ex, q.re, q.ce,
   mleEvalPoly (padWords l.shape) q.sx, mleEvalPoly (padWords r.shape) q.sx, q.rs, q.cs⟩

theorem packed_eq_local (q : Query) (l r : Boundary)
    (he : q.ex.length = 8) (hs : q.sx.length = 8) :
    q.packed l r = q.localOpening l r := by
  have hd : dataSlot ∈ layout.slots := by decide +kernel
  have ht : shapeSlot ∈ layout.slots := by decide +kernel
  unfold Query.packed
  rw [openAt_eq l _ hd _ he, openAt_eq r _ hd _ he,
      openAt_eq l _ ht _ hs, openAt_eq r _ ht _ hs]
  rfl

def pending (v : ReducedOpening) : PendingReducedFold K192 :=
  ⟨⟨v.e0, v.e1, v.re, v.ce⟩, ⟨v.s0, v.s1, v.rs, v.cs⟩⟩

/-- The last step links the root record to the reconstructed packed
openings. The decision gives both selector equations. The checked witness
root is that of the assignment computed directly on the local tables. -/
theorem settled_span_receipt
    {H : Comp} {Q : Asked} (nb : ¬ Broken H Q)
    {registered : Dg → Dg → Dg → List Word → Prop}
    (s : Statement) (registry : Dg) (keys : List Dg)
    (leafSound : ∀ k u v w, registered k u v w → IsRun H Q s.inst u v w)
    (joins : List (PairRecord K192)) (root : PairRecord K192)
    (tree : SpanTree H Q s.inst registered keys s.pre s.post s.outputs
      (joins.map PairRecord.pending))
    (src : FoldSource K192) (out : DeferredAccState K192)
    (decision : settle (joins.map PairRecord.pending)
      (runAccOps (emptyDeferredAccState K192)
        (buildBatchFoldOps src (pairClaims (joins ++ [root])))) root.pending = some out)
    {p proof opener frame : List UInt8} (decoded : readStatement s.acts s.claims frame = some s)
    (q : Query) (he : q.ex.length = 8) (hs : q.sx.length = 8)
    (link : root.pending = pending (q.packed (s.boundary registry) (frameBoundary frame)))
    (length : p.length = payloadBytes) (expected : p.take frameBytes = frame)
    (descriptor : canonicalDescriptor p = true)
    (pin : payloadDeciderKeyId p = reducedCircuit.deciderKeyId)
    (algebra : (replay p).algebra frame = true)
    (batches : verifyBatchCommitments p = true)
    (checked : (crankRanges p (replay p) 4 0 (replay p).querySeed).1 = true)
    (hp : proof.length = 32) (ho : opener.length = 32)
    (commitment : (p.drop offWitRoot0).take 32 =
      assignmentRoot ((q.packed (s.boundary registry) (frameBoundary frame)).assignment frame)) :
    let state := buildDecidedStateAccount proof opener p
    IsRun H Q s.inst s.pre s.post s.outputs ∧ IsFlushedAccState out ∧
    out.decided = (pairClaims (joins ++ [root])).map Prod.snd ∧
    out.decided.length = 2 * keys.length ∧
    ValidDecidedStateAccount state proof opener p ∧ s.matchesFrame ((state.drop 136).take frameBytes) ∧
    (state.drop 8).take 32 = reducedCircuit.deciderKeyId ∧
    (p.drop offWitRoot0).take 32 =
      assignmentRoot ((q.localOpening (s.boundary registry) (frameBoundary frame)).assignment frame) ∧
    (KeyCollision reducedCircuit p ∨
      ((p.drop offGbfRoot).take 32 = reducedCircuit.gbfRoot ∧
       ∃ w, (p.drop offWitRoot0).take 32 = assignmentRoot w ∧
         circuitSatisfied reducedCircuit ((state.drop 136).take frameBytes) w)) := by
  intro state
  have matchesPublic := (readStatement_sound decoded).2.2.2
  obtain ⟨run, _, _, _, _, _, checks, _, flushed, _, promoted, count⟩ :=
    span_claims_single_decision nb leafSound joins root tree src out decision
  have h := checks root.pending List.mem_cons_self
  rw [link] at h
  obtain ⟨valid, f, key, ok⟩ := registered_span_satisfying_opening
    (q.packed (s.boundary registry) (frameBoundary frame)) length expected descriptor pin
    algebra batches checked hp ho h.1 h.2 commitment
  rw [packed_eq_local q _ _ he hs] at commitment
  exact ⟨run, flushed, promoted, count, valid, f.symm ▸ matchesPublic, key, commitment, ok⟩

#assert_std_axioms
  readStatement_sound
  readStatement_exists
  changed_exit_count_rejected
  openAt_eq
  packed_eq_local
  settled_span_receipt

end SolanaLift.Decider.Span
