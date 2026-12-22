import PanZk.Zkvm.TransparentClosingSpec
import Dsig.Verifier.ClaimBatchSpec
import PanZk.Zkvm.TransparentClosingTiling

/-! # The closing step's acceptance is the claim batch's

`Dsig.Spine.ClaimBatch.claim_batch_sound` counts the challenge pairs `(η, ρ)`
at which `batchAccepts` holds for a prover strategy `P` (round polynomials
as functions of the challenges so far) and reduced values `e`. The
transparent child's closing step (`TransparentClosingSpec.closing_spec`)
checks the degree-two rounds as `Sumcheck.verifyQuad` does, on messages
`(c0, c2)`. This file connects the two.

* `quadProver`: the strategy that sends the rounds `(c0, c2)` of a fixed
  message list, as the polynomial `c0 + (claim_i + c2) X + c2 X^2` of round
  `i` (`claim_i` the claim reduced over the rounds before it).
* `scRun_quad`, `verifyQuad_scRun`: **`Sumcheck.verifyQuad`'s run is
  `Twist.scRun`'s** on that strategy at degree two, in characteristic two:
  where `verifyQuad` returns the point `ρ` and the claim `c`, the sum-check
  run of `scRun` along `ρ` passes every round and ends at `c`.
* `closing_batchAccepts`: when the closing step's checks hold
  (`TransparentClosingSpec.Checks`) with the tiling weight of a layout
  `L : ClaimBatchSpec.Shape`, `batchAccepts` holds at `(γ, ρ)` for the claims
  the runs exported (claim `k` at its exported point with its exported
  value, as linear claims on the committed table through `L.linClaim`), the
  strategy `quadProver` on the absorbed round messages and the reduced value
  `e` absorbed after them. These are the pairs `claim_batch_sound` and
  `ClaimBatchSpec.shape_claim_batch_sound` bound.
* `closing_accepts_iff`: for parameters `Closing.ok` accepts, the closing
  step's program accepts exactly when `Checks` holds with the tiling weight
  of the layout the parameters spell (`TransparentClosingTiling.layout`);
  `closing_accepts_batch`: an accepted closing step gives `batchAccepts` on
  the exported claims, with `TransparentClosingTiling.layout_wf` and
  `claims_length` the other hypotheses of `shape_claim_batch_sound`. -/

namespace PanZk.Zkvm.TransparentClosingBatch

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSumcheck
open PanZk.Zkvm.TransparentClosing PanZk.Zkvm.TransparentClosingSpec
open Dsig.BinField Dsig.Spine Dsig.Piop

set_option autoImplicit false

variable {F : ChallengeField}

variable {S : Streams}

/-! ## Degree-two rounds as a sum-check run -/

/-- The strategy that sends the degree-two rounds `msgs` from `claim`: in
round `i` (after `i` challenges) the polynomial `c0 + (claim_i + c2) X + c2 X^2`
of the round's message `(c0, c2)`, `claim_i` the claim after the rounds
before it along the challenges `ch`. Its values at `0` and `1` sum to
`claim_i` in characteristic two, and its value at `r` is
`HiddenAlgebra.quadNext claim_i c0 c2 r`. -/
def quadProver (claim : F.E) (msgs : List (F.E × F.E)) (ch : Nat → F.E)
    (pref : List F.E) : UniPoly F.E :=
  ⟨[(msgs.getD pref.length (0, 0)).1,
    Sumcheck.quadRounds ch 0 claim (msgs.take pref.length) + (msgs.getD pref.length (0, 0)).2,
    (msgs.getD pref.length (0, 0)).2]⟩

theorem quadRounds_take_succ (ch : Nat → F.E) (claim : F.E) (msgs : List (F.E × F.E))
    (j : Nat) (hj : j < msgs.length) :
    Sumcheck.quadRounds ch 0 claim (msgs.take (j + 1)) =
      Dsig.Crypto.HiddenAlgebra.quadNext (Sumcheck.quadRounds ch 0 claim (msgs.take j))
        (msgs.getD j (0, 0)).1 (msgs.getD j (0, 0)).2 (ch j) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, quadRounds_snoc, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hj), Nat.zero_add]
  simp [List.getD_eq_getElem?_getD, hj]

/-- **`scRun` on `quadProver`.** From a prefix of `j` challenges and the claim
of the first `j` rounds, along challenges that are `ch`'s from position `j`,
the sum-check run passes every remaining round and ends at the claim of all
the rounds. -/
theorem scRun_quad (claim : F.E) (msgs : List (F.E × F.E)) (ch : Nat → F.E) :
    ∀ (rs pref : List F.E) (c : F.E),
      pref.length + rs.length = msgs.length →
      (∀ k, k < rs.length → rs.getD k 0 = ch (pref.length + k)) →
      c = Sumcheck.quadRounds ch 0 claim (msgs.take pref.length) →
      Twist.scRun (quadProver claim msgs ch) (fun _ => 2) pref c rs = some (Sumcheck.quadRounds ch 0 claim msgs)
  | [], pref, c, hl, _, hc => by
    rw [hc, show pref.length = msgs.length by simpa using hl, List.take_length]; rfl
  | r :: rs, pref, c, hl, hr, hc => by
    have hj : pref.length < msgs.length := by simp at hl; omega
    have hr0 : r = ch pref.length := by simpa using hr 0 (by simp)
    have hev : ∀ x : F.E, (quadProver claim msgs ch pref).eval x =
        (msgs.getD pref.length (0, 0)).1 + x * (Sumcheck.quadRounds ch 0 claim (msgs.take pref.length) +
          (msgs.getD pref.length (0, 0)).2 + x * ((msgs.getD pref.length (0, 0)).2 + x * 0)) := fun _ => rfl
    have hsum : CommRingOps.add ((quadProver claim msgs ch pref).eval CommRingOps.zero)
        ((quadProver claim msgs ch pref).eval CommRingOps.one) = c := by
      change (quadProver claim msgs ch pref).eval 0 + (quadProver claim msgs ch pref).eval 1 = c
      rw [hev, hev, hc]
      grind
    simp only [Twist.scRun]
    rw [ite_eq_left ⟨Nat.le_refl _, hsum⟩]
    refine scRun_quad claim msgs ch rs (pref ++ [r]) _ (by simp at hl ⊢; omega) (fun k hk => ?_) ?_
    · have := hr (k + 1) (by simp; omega)
      rw [List.getD_cons_succ] at this
      rw [this, List.length_append, List.length_singleton]
      congr 1; omega
    · rw [List.length_append, List.length_singleton, quadRounds_take_succ ch claim msgs _ hj, hev, ← hc, hr0]
      simp only [Dsig.Crypto.HiddenAlgebra.quadNext]
      grind

/-- **`Sumcheck.verifyQuad` is a sum-check run.** Where `verifyQuad` on the
messages `msgs` returns the point `ρ` and the reduced claim `c`, `scRun` with
the strategy `quadProver` at degree two passes every round along `ρ` and
ends at `c`. -/
theorem verifyQuad_scRun {claim : F.E} {msgs : List (F.E × F.E)} {vars : Nat}
    {ch : Nat → F.E} {ρ : List F.E} {c : F.E}
    (h : Sumcheck.verifyQuad claim msgs vars ch 0 = some (ρ, c)) :
    Twist.scRun (quadProver claim msgs ch) (fun _ => 2) [] claim ρ = some c := by
  unfold Sumcheck.verifyQuad at h
  split at h
  · exact absurd h (by simp)
  · rename_i hl
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hl' : msgs.length = vars := by simpa using hl
    refine scRun_quad claim msgs ch _ [] claim (by simp [hl']) (fun k hk => ?_) (by simp; rfl)
    simp only [List.length_map, List.length_range] at hk
    simp [hk]

/-! ## The closing step -/

/-- The claims the closing step batches: claim `k` at its exported point
with its exported value. -/
def claims (S : Streams) (C : Closing) : List (Claim F.E) :=
  (List.range C.claims.length).map fun k => (claimPt S C k, expVal S C k C.claimVars)

/-- The degree-two round messages the closing step absorbs. -/
def msgs (S : Streams) (C : Closing) (a : Nat) : List (F.E × F.E) :=
  quadMsgs S (a + 1 + F.words * C.claims.length) C.committedVars

/-- **The closing step's acceptance gives `batchAccepts`.** If the closing
step's checks hold from a position with `a` absorbed words and `b` drawn-from
calls, with the tiling weight of the layout `L`, then the claim batch's
verifier accepts at `(γ, ρ)` (`gam S b`, `pt S C b`) the exported claims as
`L`'s linear claims, with the strategy `quadProver` on the absorbed round
messages and the reduced value `ePt S C a`. -/
theorem closing_batchAccepts (C : Closing) (L : Dsig.Verifier.ClaimBatchSpec.Shape) {a b epos : Nat}
    (h : Checks (F := F) S C (fun z ρ => L.weight z ρ) a b epos) :
    ClaimBatch.batchAccepts ((claims (F := F) S C).map L.linClaim)
      (fun _ => quadProver (rlc (gam S b) (vals S C a)) (msgs S C a) (roundCh S (b + 1)))
      (fun _ _ => ePt S C a) (gam S b) (pt S C b) = true := by
  obtain ⟨-, hv, hk, heq, -⟩ := h
  have hvals : ((claims (F := F) S C).map L.linClaim).map (fun c => c.2) = vals S C a := by
    simp only [claims, vals, List.map_map]
    refine List.map_congr_left fun k hkm => ?_
    exact (hv k (List.mem_range.mp hkm)).symm
  have hq := quadRounds_model (F := F) (S := S) (a + 1 + F.words * C.claims.length) (b + 1) (rlc (gam S b) (vals S C a))
    C.committedVars
  have hrun := verifyQuad_scRun hq
  have hw : ClaimBatch.weightAt (gam (F := F) S b) ((claims S C).map L.linClaim) (pt S C b) =
      rlc (gam S b) (tws S C (fun z ρ => L.weight z ρ) b) := by
    rw [← Dsig.Verifier.ClaimBatchSpec.batchWeight_eq_weightAt]
    simp only [Dsig.Verifier.ClaimBatchSpec.Shape.batchWeight, claims, tws, List.map_map]
    congr 1
    refine List.map_congr_left fun k hkm => ?_
    show L.weight (claimPt (F := F) S C k) (pt S C b) = L.weight (coPt S C k (maskOf C k) (bitsOf C k)) (pt S C b)
    rw [coPt_eq (hk k (List.mem_range.mp hkm))]
  unfold ClaimBatch.batchAccepts
  rw [hvals]
  simp only [msgs, pt] at hrun hw ⊢
  rw [hrun]
  apply decide_eq_true
  rw [hw, heq]
  exact LawfulCommRing.mul_comm _ _

/-! ## The closing step's meaning -/

open PanZk.Zkvm.TransparentVmSpec (accepts_iff inv_init)
open PanZk.Zkvm.TransparentClosingTiling (layout closingTiling ok_claims layout_wf)

/-- **What the closing step's acceptance means.** For parameters `Closing.ok`
accepts (the emitter builds no closing step otherwise), the program built for
the closing step from the duplex position `cur` and the exports position
`epos` accepts on streams `S` exactly when `Checks` holds with the tiling
weight `Shape.weight` of the layout the parameters spell. -/
theorem closing_accepts_iff [OneBlock F] (C : Closing) (hok : C.ok = true) (cur : Cursor) (epos : Nat) :
    accepts ((closing (F := F) C).run { cur, epos }).2.prog S ↔
      Checks (F := F) S C (fun z ρ => (layout C).weight z ρ) cur.apos cur.sblocks epos :=
  accepts_iff _ cur epos
    (closing_spec (inv_init cur epos) C (by have := ok_claims hok; omega) (closingTiling S C hok)).1

/-- **An accepted closing step is an accepting claim batch.** The claims the
runs exported, as linear claims on the committed table of the layout
`layout C`, are accepted by `ClaimBatch.batchAccepts` at the transcript's
`(γ, ρ)` with the strategy of its absorbed round messages and its absorbed
reduced value: a pair of the set `ClaimBatchSpec.shape_claim_batch_sound`
bounds, whose remaining hypotheses are `layout_wf` and `claims_length`. -/
theorem closing_accepts_batch [OneBlock F] (C : Closing) (hok : C.ok = true) (cur : Cursor) (epos : Nat)
    (h : accepts ((closing (F := F) C).run { cur, epos }).2.prog S) :
    ClaimBatch.batchAccepts ((claims (F := F) S C).map (layout C).linClaim)
      (fun _ => quadProver (rlc (gam S cur.sblocks) (vals S C cur.apos)) (msgs S C cur.apos)
        (roundCh S (cur.sblocks + 1)))
      (fun _ _ => ePt S C cur.apos) (gam S cur.sblocks) (pt S C cur.sblocks) = true :=
  closing_batchAccepts C (layout C) ((closing_accepts_iff C hok cur epos).mp h)

/-- Every exported claim's point is over the logical table's variables. -/
theorem claims_length (C : Closing) : ∀ c ∈ claims (F := F) S C, c.1.length = (layout C).bitVars := by
  intro c hc
  simp only [claims, List.mem_map, List.mem_range] at hc
  obtain ⟨k, -, rfl⟩ := hc
  simp [claimPt, layout]

/-- The closing step of a proof over `GF(2^192)`, three words a value and four an export: the program
`SolanaSquared.L1.emit bin192` writes for L1 accepts exactly when `Checks` holds over that field. -/
theorem closing_accepts_iff_bin192 (C : Closing) (hok : C.ok = true) (cur : Cursor) (epos : Nat) :
    accepts ((closing (F := bin192) C).run { cur, epos }).2.prog S ↔
      Checks (F := bin192) S C (fun z ρ => (layout C).weight z ρ) cur.apos cur.sblocks epos :=
  closing_accepts_iff C hok cur epos

/-- An accepted closing step over `GF(2^192)` is an accepting claim batch over that field. -/
theorem closing_accepts_batch_bin192 (C : Closing) (hok : C.ok = true) (cur : Cursor) (epos : Nat)
    (h : accepts ((closing (F := bin192) C).run { cur, epos }).2.prog S) :
    ClaimBatch.batchAccepts ((claims (F := bin192) S C).map (layout C).linClaim)
      (fun _ => quadProver (rlc (gam S cur.sblocks) (vals S C cur.apos)) (msgs S C cur.apos)
        (roundCh S (cur.sblocks + 1)))
      (fun _ _ => ePt S C cur.apos) (gam S cur.sblocks) (pt S C cur.sblocks) = true :=
  closing_accepts_batch C hok cur epos h

#assert_std_axioms scRun_quad verifyQuad_scRun closing_batchAccepts closing_accepts_iff closing_accepts_batch
  claims_length closing_accepts_iff_bin192 closing_accepts_batch_bin192

end PanZk.Zkvm.TransparentClosingBatch
