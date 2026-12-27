-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.Proof
import Dsig.LastProof.Ext
import PanZk.Zkvm.TransparentMachineIs
import PanZk.Zkvm.TransparentOpeningTwRegShape
import Dsig.ConcreteSecurity.ShapedRows
import Dsig.ConcreteSecurity.TargetSum
import Dsig.Piop.PiopSoundGkr

/-!
# The binary opening in a one-batch custody room

The emitter appends the opening to the runs, then appends the custody pins.
From `Whole`, use the closing program's exports as the opening's claim, including
its exact point. Read the canopy paths and the grinding word from the same streams.

The bounds here count *interactive* coins with the messages and paths of this replay
fixed. Each counted alternative includes membership of the draw in that set. These
are conditional counts, not a bound on selecting a replay after seeing the coins.
The list, proximity and binding premises and the random-oracle step remain separate.
-/

namespace SolanaLift.SolanaSquared.Whole.CustodyOpening

open PanZk.Zkvm
open PanZk.Zkvm.TransparentRun (Streams extAt)
open PanZk.Zkvm.TransparentVm (Cursor)
open PanZk.Zkvm.TransparentMachine (batchStep batch_exports)
open PanZk.Zkvm.TransparentClosing (Closing)
open PanZk.Zkvm.TransparentClosingSpec (pt ePt gam vals)
open PanZk.Zkvm.TransparentClosingBatch (claims claims_length quadProver msgs closing_accepts_batch_bin192)
open PanZk.Zkvm.TransparentClosingTiling (layout layout_wf)
open PanZk.Zkvm.TransparentVmSumcheck (roundCh)
open PanZk.Zkvm.LastProofVerifier (formOf wTrue opened_ring)
open PanZk.Zkvm.TransparentOpeningTwRegShape (custodyShape twReg_custody custody_conditions)
open PanZk.Zkvm.TransparentOpeningAcceptedQueries (placesOf opened_queries)
open PanZk.Zkvm.TransparentOpeningVerifier (coinsOf coinOf finalOfS finalEvalM proverOf msgOf)
open PanZk.Zkvm.TransparentOpeningClaim (ringClaim laneAt)
open PanZk.Zkvm.TransparentOpeningTreesTrue (rootBytes)
open PanZk.Zkvm.TransparentOpeningPhaseTrue (pathsProofOf qIdxOf drawnPlace)
open Dsig.BinField (bin192)
open Dsig.LastProof.Ext (Ext)
open Dsig.Spine
open Dsig.Spine.BinPcsQueryGeneric (baseFoldOfG)
open Dsig.Piop.Twist (tuples)
open Dsig.ConcreteSecurity (Frac words mem_words)
open Dsig.ConcreteSecurity.BinPcsPlan (Row lastWireRows lastWireRows_opening)

set_option autoImplicit false
noncomputable section

/-- Row for 26 committed variables in the native last-wire table. -/
def row : Row := lastWireRows[7]'(by decide)

/-- Positions read by `LastProofSteps.emit` and `TransparentEmit.buildSteps`. -/
structure Site where
  batch : Closing
  start : Cursor
  off : Nat
  root : Nat
  givenAt : Nat
  cur : Cursor
  epos : Nat

/-- The layout checks needed in addition to `CustodyRoom`. The two programs
share the export position and meet at the same transcript cursor. -/
structure Installed (x : Site) (R : Room Ext) : Prop where
  valid : x.batch.ok = true
  width : x.batch.committedVars = 26
  closing : (batchStep x.batch x.start x.off).prog ∈ R.progs
  cursor : (batchStep x.batch x.start x.off).cur = x.cur
  exports : (batchStep x.batch x.start x.off).epos = x.epos
  program : (LastProofSteps.opening custodyShape x.root 4 x.givenAt x.cur x.epos x.off 26).prog ∈ R.progs
  lanes : ∃ r, R.circuit.lanes = some (x.cur.apos, r)
  sponges : R.hashing.sponges = TransparentOpeningNative.sponges bin192 custodyShape
  aliases : R.hashing.aliases = TransparentOpeningNative.aliases bin192 custodyShape
  draws : (placesOf custodyShape x.root 4 x.givenAt x.cur).drawn + custodyShape.queries <
    17 * (R.hashing.calls.filter (·.2)).length

abbrev Member := BinPcsMember bin192
abbrev Draw := Nat × (bin192.E × bin192.E) × List (bin192.E × bin192.E) × List Nat

def openingSpace : List Draw :=
  let f := bin192.elems
  coinPairs (List.range (2 ^ 44 * 2 ^ row.powBits)) (coinPairs (coinPairs f f)
    (coinPairs (tuples (coinPairs f f) row.shape.wordVars) (words row.shape.numFibers row.shape.queries)))

def bits (m : Member) : List Bool → bin192.E := committedBitTable m.wTable

private theorem pair_mem {A B : Type} {a : A} {b : B} {as : List A} {bs : List B}
    (ha : a ∈ as) (hb : b ∈ bs) : (a, b) ∈ coinPairs as bs :=
  List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

namespace Site

variable (x : Site) (S : Streams)

def places := placesOf custodyShape x.root 4 x.givenAt x.cur

def draw : Draw :=
  ((S 1 x.places.drawn).toNat, (extAt S 1 (17 * x.cur.sblocks), extAt S 1 (17 * x.cur.sblocks + bin192.words)),
    coinsOf S (formOf custodyShape 4) x.cur.sblocks, qIdxOf custodyShape x.places S)

/-- The single evaluation exported by the batch. -/
def reduced : Claim bin192.E := (pt S x.batch x.start.sblocks, ePt S x.batch x.start.apos)

def weight := wTrue (x.reduced S).1 (x.reduced S).2

def paths := baseFoldOfG (.turboShake 32) row.shape custodyShape.canopy
  (rootBytes x.places S 0) (pathsProofOf custodyShape x.places S)

def lanes (_ u : Nat) : bin192.E := laneAt S x.cur.apos u
def ring (_ α : bin192.E) := proverOf custodyShape.folds.sum (msgOf S (formOf custodyShape 4) x.cur.apos)
  (coinOf S (formOf custodyShape 4) x.cur.sblocks) (ringClaim (laneAt S x.cur.apos) α)
def finalPoly (_ _ : bin192.E) (_ : List (bin192.E × bin192.E)) : List bin192.E :=
  finalOfS S (formOf custodyShape 4) x.cur.apos

def accepts (d : Draw) : Bool :=
  (d.1 % 2 ^ row.powBits == 0) &&
    binPcsVerifyAt bin192 row.shape [x.reduced S] none (x.lanes S) (x.ring S) (x.finalPoly S)
      (finalEvalM custodyShape.final) (x.weight S) (x.paths S) d.2.1.1 d.2.1.2 d.2.2.1 d.2.2.2

/-- A list bound to this root and these paths, off Merkle collisions. The
`False` argument requires the full proximity conclusion, with no escape event. -/
structure ListEvidence (members : List Member) : Prop where
  honest : ∀ m ∈ members, m.Honest row.shape [x.reduced S] none (finalEvalM custodyShape.final) (x.weight S)
  proximity : ∀ η α, CWYZ26_AffineBaseFoldSound bin192 row.shape (x.paths S η α)
    (members.map BinPcsMember.trueFinal) False

def OpeningSmall (members : List Member) : Prop :=
  (∀ m ∈ members, ¬ (x.reduced S).Holds (bits m)) ∧
  x.draw S ∈ openingSpace.filter (x.accepts S) ∧
  Frac.ofDiv (openingSpace.filter (x.accepts S)).length openingSpace.length ≤ Frac.twoNeg 120

def exported : List (Claim bin192.E) := claims (F := bin192) S x.batch

def AllTrue (m : Member) : Prop :=
  ∀ c ∈ x.exported S, c.Holds ((layout x.batch).logical (bits m))

def batchDraw : bin192.E × List bin192.E := (gam S x.start.sblocks, (x.reduced S).1)

def batchSpace := coinPairs bin192.elems (tuples bin192.elems x.batch.committedVars)

def rounds (_ : bin192.E) := quadProver (F := bin192)
  (rlc (gam S x.start.sblocks) (vals S x.batch x.start.apos))
  (msgs S x.batch x.start.apos) (roundCh S (x.start.sblocks + 1))

def batchPass (m : Member) (d : bin192.E × List bin192.E) : Bool :=
  ClaimBatch.batchAccepts ((x.exported S).map (layout x.batch).linClaim) (x.rounds S)
    (fun _ _ => (x.reduced S).2) d.1 d.2 && decide (Dsig.Category.mle d.2 (bits m) = (x.reduced S).2)

def BatchSmall (m : Member) : Prop :=
  (∃ c ∈ x.exported S, ¬ c.Holds ((layout x.batch).logical (bits m))) ∧
  x.batchDraw S ∈ x.batchSpace.filter (x.batchPass S m) ∧
  let q := bin192.elems.length
  let n := x.batch.committedVars
  (x.batchSpace.filter (x.batchPass S m)).length * q ≤
    (((x.exported S).length - 1) * q + q * (n * 2)) * q ^ n

end Site

variable {x : Site} {S : Streams} {R : Room Ext} {stmt : List Nat}

theorem draw_mem (x : Site) (S : Streams) : x.draw S ∈ openingSpace := by
  refine pair_mem (List.mem_range.mpr ?_) (pair_mem (pair_mem (bin192.mem_elems _) (bin192.mem_elems _))
    (pair_mem ?_ ?_))
  · exact (S 1 x.places.drawn).isLt
  · apply (Dsig.Piop.Verifier.mem_tuples_iff _ _ _).mpr
    refine ⟨?_, fun c _ => pair_mem (bin192.mem_elems c.1) (bin192.mem_elems c.2)⟩
    rw [coinsOf, List.length_map, List.length_range]
    rfl
  · refine mem_words.mpr ⟨?_, ?_⟩
    · rw [qIdxOf, List.length_map, List.length_range]
      rfl
    · intro v hv
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hv
      exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- This draw includes the actual 64-bit grinding word. The low twenty
bits are checked by the opening program before the 29 query positions. -/
theorem Installed.accepted (site : Installed x R)
    (h : LastProofSteps.Whole R.progs R.circuit R.hashing stmt S) :
    x.draw S ∈ openingSpace.filter (x.accepts S) := by
  obtain ⟨r, hr⟩ := site.lanes
  obtain ⟨folds, ne, d0, pb, len, dig, can, heights⟩ := custody_conditions
  have ho := LastProofSteps.opened_of_whole _ _ _ _ _ custodyShape x.root 4 x.givenAt x.cur x.epos x.off 26 r
    (by decide) (by omega) site.program hr site.sponges site.aliases h
  obtain ⟨hz, hv⟩ := batch_exports _ site.valid x.start x.off S (h.accepts _ site.closing)
  rw [site.width] at hz hv
  refine List.mem_filter.mpr ⟨draw_mem x S, ?_⟩
  simp only [Site.accepts, Bool.and_eq_true, beq_iff_eq]
  constructor
  · have zero : ∀ j, j < row.powBits → (x.draw S).1.testBit j = false := (ho.bits 0 (by decide)).1.1
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow]
    by_cases hj : j < row.powBits
    · simp [zero j hj]
    · simp [hj]
  · simp only [Site.reduced, Site.weight, Site.draw]
    rw [← hz, ← hv]
    exact (opened_ring S custodyShape x.root 4 x.givenAt x.cur x.off 26 ho row.shape rfl rfl rfl
      (x.paths S) (qIdxOf custodyShape x.places S)).trans
        (opened_queries S custodyShape x.root 4 x.givenAt x.cur x.off 26 ho row.shape rfl rfl rfl rfl
          folds ne d0 pb len twReg_custody dig can heights _ _)

/-- Every drawn word through the last query has a concrete duplex call. -/
theorem Installed.source (site : Installed x R)
    (h : LastProofSteps.Whole R.progs R.circuit R.hashing stmt S)
    (i : Nat) (hi : i ≤ x.places.drawn + custodyShape.queries) :
    TransparentMachine.DrawnWord S R.hashing.calls i :=
  TransparentMachine.drawn_word_of_transcript S R.hashing.calls h.transcript i (Nat.lt_of_le_of_lt hi site.draws)

private theorem Site.reduced_length (x : Site) (S : Streams) : (x.reduced S).1.length = x.batch.committedVars := by
  simp only [Site.reduced, pt, List.length_map, List.length_range]

/-- A false exported claim, despite a true reduced evaluation, locates
this batch draw in the set counted by the tiling theorem. -/
theorem Installed.batch_small (site : Installed x R)
    (h : LastProofSteps.Whole R.progs R.circuit R.hashing stmt S) (m : Member)
    (holds : (x.reduced S).Holds (bits m)) (bad : ¬ x.AllTrue S m) : x.BatchSmall S m := by
  have hf : ∃ c ∈ x.exported S, ¬ c.Holds ((layout x.batch).logical (bits m)) := by
    exact Classical.byContradiction fun hn => bad (fun c hc => Classical.byContradiction fun hbad => hn ⟨c, hc, hbad⟩)
  refine ⟨hf, List.mem_filter.mpr ⟨pair_mem (bin192.mem_elems _) ?_, ?_⟩, ?_⟩
  · exact (Dsig.Piop.Verifier.mem_tuples_iff _ _ _).mpr ⟨x.reduced_length S, fun a _ => bin192.mem_elems a⟩
  · rw [Site.batchPass, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨closing_accepts_batch_bin192 x.batch site.valid x.start x.off (h.accepts _ site.closing), holds⟩
  · exact Dsig.Verifier.ClaimBatchSpec.shape_claim_batch_sound (layout x.batch) (layout_wf _ site.valid)
      bin192.elems bin192.nodup_elems (bits m) (x.exported S) (claims_length _) hf (x.rounds S) (fun _ _ => (x.reduced S).2)

/-- Outside the small batch-draw failure set (`¬ x.BatchSmall S m`), a true reduced evaluation
for `m` implies every exported claim of `x` holds on `m` (`x.AllTrue S m`). -/
theorem Installed.allTrue_of_not_batchSmall (site : Installed x R)
    (h : LastProofSteps.Whole R.progs R.circuit R.hashing stmt S) (m : Member)
    (holds : (x.reduced S).Holds (bits m)) (ok : ¬ x.BatchSmall S m) : x.AllTrue S m :=
  Classical.byContradiction fun bad => ok (site.batch_small h m holds bad)

/-- On this replay either a *single* listed table satisfies all the exported
claims, the opening draw is counted, or a batch draw is counted for a list member. -/
theorem Installed.reduce (site : Installed x R)
    (h : LastProofSteps.Whole R.progs R.circuit R.hashing stmt S)
    {ms : List Member} (ev : x.ListEvidence S ms) :
    (∃ m ∈ ms, x.AllTrue S m) ∨ x.OpeningSmall S ms ∨ ∃ m ∈ ms, x.BatchSmall S m := by
  by_cases good : ∃ m ∈ ms, (x.reduced S).Holds (bits m)
  · obtain ⟨m, hm, holds⟩ := good
    by_cases all : x.AllTrue S m
    · exact .inl ⟨m, hm, all⟩
    · exact .inr (.inr ⟨m, hm, site.batch_small h m holds all⟩)
  · refine .inr (.inl ⟨fun m hm ht => good ⟨m, hm, ht⟩, site.accepted h, ?_⟩)
    have hr : row ∈ lastWireRows := List.getElem_mem (by decide : 7 < lastWireRows.length)
    exact lastWireRows_opening row hr bin192 (by decide) (2 ^ 44) (by decide)
      [x.reduced S] none (show 1 ≤ Row.maxClaims from by decide) (by
        intro c hc
        rw [List.mem_singleton] at hc
        subst c
        rw [x.reduced_length, site.width]
        rfl)
      (x.lanes S) (x.ring S) (x.finalPoly S) (finalEvalM custodyShape.final) (x.weight S) (x.paths S)
      False ms ev.honest ev.proximity (fun m hm => .inl ⟨x.reduced S, List.mem_cons_self, fun ht => good ⟨m, hm, ht⟩⟩) id

#assert_std_axioms draw_mem Installed.accepted Installed.source Installed.batch_small Installed.allTrue_of_not_batchSmall Installed.reduce

end
end SolanaLift.SolanaSquared.Whole.CustodyOpening
