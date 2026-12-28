-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedWeightState
import SolanaLift.Whole.RecordedFactors
import SolanaLift.LastProof.OpeningAccepted

/-!
# Preserved batch parameters (`g`, `ood`, `points`) in `startState`

For every non-final round `i` (`i + 1 < p.rounds.length`), `openingSteps p`
writes `oodAt p L i`, the `wds` points at `roomOf p L i + 8 * q`, and `gAt p L i`,
and no later round or finalization step touches `[roomOf p L i, gAt p L i + 24)`.
Given `LoadedRoots I` and `ok` (which supplies `QueriesNeed`), their values in
`startState p cap I` match `(points p (circuitName p cap) I).batches[i]`.
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist
open SolanaLift.LastProof.OpenSpec (Lay roomOf oodAt gAt accAt roundRooms roundL finL openL placesOf secOf rNext rValue rNonce)
open SolanaLift.LastProof.Opening (Phase)
open SolanaLift.LastProof.Sections (claimSteps openingSteps claimState pubAt publicDigest)
open CommRingOps

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-- All `p.rounds.length - 1` opening batches preserved in `startState p cap I`. -/
structure BatchState (p : Plan) (cap : ByteArray) (I : Bytes) (s : VSt) : Prop where
  len : (points p (circuitName p cap) I).batches.length = p.rounds.length - 1
  batches : ∀ i, ∀ _hi : i + 1 < p.rounds.length,
    let L := layoutOf p
    let bs := (points p (circuitName p cap) I).batches
    ∃ hbi : i < bs.length,
      let bt := bs[i]'hbi
      s.elts (gAt p L i) = some bt.1 ∧
      s.elts (oodAt p L i) = some bt.2.1 ∧
      bt.2.2.1.length = (p.rounds[i]!).t ∧
      bt.2.2.2 = p.bound (i + 1) ∧
      ∀ q, q < (p.rounds[i]!).t →
        ∃ y : Nat, s.wds (roomOf p L i + 8 * q) = some y ∧
          (natToRing y : Ext) = bt.2.2.1.getD q zero

/-! ## Interval preservation (`keepsOutP`) for both `elts` and `wds` -/

private def awaySpan (lo hi d n : Nat) : Bool :=
  decide (hi ≤ d ∨ d + n ≤ lo)

private def keepsOutP (p : Plan) (lo hi : Nat) : Step → Bool
  | .op _ d .. | .round _ _ d .. | .word d .. | .number d .. | .copy d ..
  | .challenge d | .dot d .. | .eqPowers d .. => awaySpan lo hi d 24
  | .canon d count => awaySpan lo hi d (24 * count)
  | .eqTable d _ n | .monomials d _ n => awaySpan lo hi d (24 * 2 ^ n)
  | .shift _ d .. => awaySpan lo hi d 48
  | .queries _ i _ _ _ w sec =>
    let t := (p.rounds[i]!).t
    awaySpan lo hi w.values (24 * t) && awaySpan lo hi w.points (8 * t) &&
    awaySpan lo hi w.drawn (8 * t) && awaySpan lo hi w.nodes (40 * (t + 1)) &&
    (match sec with | none => true | some f => awaySpan lo hi f.nodes (40 * (t + 1)))
  | .part .. => false
  | _ => true

private theorem keepsOutP_step (E : Env) (I : Bytes) {p : Plan} (env : E.p = p) {lo hi : Nat}
    (st : Step) (h : keepsOutP p lo hi st = true) (s : VSt) :
    (∀ z, lo ≤ z → z + 24 ≤ hi → (Step.val E I st s).elts z = s.elts z) ∧
    (∀ z, lo ≤ z → z + 8 ≤ hi → (Step.val E I st s).wds z = s.wds z) := by
  subst env
  cases st with
  | part _ _ => simp [keepsOutP] at h
  | canon d count =>
    simp only [keepsOutP, awaySpan, decide_eq_true_eq] at h
    refine ⟨fun z h1 h2 => ?_, fun _ _ _ => rfl⟩
    simp only [Step.val, Step.val1, VSt.known, VSt.need_elts]
    rw [ite_eq_right (by omega)]
  | queries _ i _ _ _ w sec =>
    simp only [keepsOutP, awaySpan, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hv, hp⟩, hd⟩, hn⟩, hs⟩ := h
    constructor
    · intro z h1 h2
      simp only [Step.val, Step.val1, queriesVal, VSt.putWords, VSt.putMany, VSt.clear, VSt.need_elts, VSt.fact_elts]
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      cases sec with
      | none => simp only; rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      | some f =>
        simp only [decide_eq_true_eq] at hs
        simp only
        rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    · intro z h1 h2
      simp only [Step.val, Step.val1, queriesVal, VSt.putWords, VSt.putMany, VSt.clear, VSt.need_wds, VSt.fact_wds]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      cases sec with
      | none => simp only; rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      | some f =>
        simp only [decide_eq_true_eq] at hs
        simp only
        rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  | eqTable d _ n =>
    simp only [keepsOutP, awaySpan, decide_eq_true_eq] at h
    refine ⟨fun z h1 h2 => ?_, fun z h1 h2 => ?_⟩
    · simp only [Step.val, Step.val1, VSt.putMany, VSt.need_elts]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · simp only [Step.val, Step.val1, VSt.putMany, VSt.need_wds]
      rw [ite_eq_left (by omega)]
  | monomials d _ n =>
    simp only [keepsOutP, awaySpan, decide_eq_true_eq] at h
    refine ⟨fun z h1 h2 => ?_, fun z h1 h2 => ?_⟩
    · simp only [Step.val, Step.val1, VSt.putMany, VSt.need_elts]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · simp only [Step.val, Step.val1, VSt.putMany, VSt.need_wds]
      rw [ite_eq_left (by omega)]
  | shift _ d _ _ _ =>
    simp only [keepsOutP, awaySpan, decide_eq_true_eq] at h
    refine ⟨fun z h1 h2 => ?_, fun z h1 h2 => ?_⟩
    · simp only [Step.val, Step.val1]
      rw [VSt.put_far _ _ (by omega), VSt.put_far _ _ (by omega)]; rfl
    · simp only [Step.val, Step.val1, VSt.put, VSt.need_wds]
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  | _ =>
    simp only [keepsOutP, awaySpan, decide_eq_true_eq] at h
    refine ⟨fun z h1 h2 => ?_, fun z h1 h2 => ?_⟩
    · simp only [Step.val, Step.val1]
      try first | rfl | exact VSt.put_far _ _ (by omega)
    · simp only [Step.val, Step.val1, VSt.put, VSt.need_wds, VSt.fact_wds]
      try first | rfl | exact ite_eq_left (by omega)

private theorem keepsOutP_run (E : Env) (I : Bytes) {p : Plan} (env : E.p = p) {lo hi : Nat}
    (l : List Step) (h : l.all (keepsOutP p lo hi) = true) (s : VSt) :
    (∀ z, lo ≤ z → z + 24 ≤ hi → (runV E I l s).elts z = s.elts z) ∧
    (∀ z, lo ≤ z → z + 8 ≤ hi → (runV E I l s).wds z = s.wds z) := by
  induction l generalizing s with
  | nil => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | cons st l ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have h1 := keepsOutP_step E I env st h.1 s
    have h2 := ih h.2 (Step.val E I st s)
    exact ⟨fun z a b => (h2.1 z a b).trans (h1.1 z a b),
           fun z a b => (h2.2 z a b).trans (h1.2 z a b)⟩

/-! ## Extracting batch `i` from `play` -/

private theorem play_batches_append_only (p : Plan) (I : Bytes) (W : OracleView.Words)
    (ps : List Phase) (d : Block) (s : Opening.VSt Ext) :
    ∃ extra, (play p I W ps d s).batches = s.batches ++ extra := by
  induction ps generalizing d s with
  | nil => exact ⟨[], (List.append_nil _).symm⟩
  | cons ph ps ih =>
    rw [show ph :: ps = [ph] ++ ps from rfl, play_append]
    have h1 : ∃ e1, (play p I W [ph] d s).batches = s.batches ++ e1 := by
      cases ph with
      | gam i =>
        exact ⟨[(coinOf (sha d), s.zeta, s.pts, p.bound (i + 1))], rfl⟩
      | query i =>
        cases hr : p.rounds[i + 1]? <;> by_cases last : i + 1 = p.rounds.length <;>
          exact ⟨[], by simp [play, OracleView.decode, OracleView.read, OracleView.draw, Opening.vstep, hr, last]⟩
      | _ =>
        exact ⟨[], by simp [play, OracleView.decode, OracleView.read, OracleView.foldMsg, Opening.vstep]⟩
    obtain ⟨e1, he1⟩ := h1
    obtain ⟨e2, he2⟩ := ih _ _
    exact ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩

private theorem play_batches_prefix (p : Plan) (I : Bytes) (W : OracleView.Words)
    (ps : List Phase) (d : Block) (s : Opening.VSt Ext) (i : Nat) (hi : i < s.batches.length) :
    ∃ h' : i < (play p I W ps d s).batches.length,
      (play p I W ps d s).batches[i]'h' = s.batches[i]'hi := by
  obtain ⟨extra, he⟩ := play_batches_append_only p I W ps d s
  refine ⟨by rw [he, List.length_append]; omega, ?_⟩
  simp only [he, List.getElem_append_left hi]

private theorem previous_batches_length (p : Plan) (I : Bytes) (W : OracleView.Words)
    (d : Block) (s : Opening.VSt Ext) :
    ∀ i, i < p.rounds.length →
      (play p I W (previous p i) d s).batches.length = s.batches.length + i := by
  intro i hi
  induction i with
  | zero => simp [previous, play]
  | succ i ih =>
    have hprev : previous p (i + 1) = previous p i ++ (List.range (p.rounds[i]!).k).map (Phase.fold i) ++
        [Phase.ood i, Phase.query i, Phase.gam i] := by
      simp only [previous, roundPhases, folds, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc, ite_eq_left hi]
    rw [hprev, play_append, play_append]
    have hfold : (play p I W ((List.range (p.rounds[i]!).k).map (Phase.fold i))
        (after p I W (previous p i) d) (play p I W (previous p i) d s)).batches =
        (play p I W (previous p i) d s).batches := by
      generalize after p I W (previous p i) d = d1
      generalize play p I W (previous p i) d s = u
      induction (p.rounds[i]!).k generalizing d1 u with
      | zero => rfl
      | succ k ihk =>
        rw [List.range_succ, List.map_append, List.map_singleton, play_append]
        exact ihk _ _
    have h3 : ∀ u d1, (play p I W [Phase.ood i, Phase.query i, Phase.gam i] d1 u).batches.length =
        u.batches.length + 1 := by
      intro u d1
      have sr : p.rounds[i + 1]? = some p.rounds[i + 1]! := by
        rw [List.getElem?_eq_getElem hi, getElem!_pos p.rounds (i + 1) hi]
      have ne : i + 1 ≠ p.rounds.length := Nat.ne_of_lt hi
      simp only [play, OracleView.decode, OracleView.read, OracleView.draw, Opening.vstep, sr, ne,
        decide_false, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil,
        List.length_append, List.length_singleton]
    rw [h3, hfold, ih (by omega), Nat.add_assoc]

/-- What round `i` appends to `batches` in `play`. -/
private theorem round_batch_entry (p : Plan) (I : Bytes) (W : OracleView.Words)
    (d : Block) (s : Opening.VSt Ext) (i : Nat) (hi : i + 1 < p.rounds.length) :
    let d_fold := after p I W (previous p i ++ (List.range (p.rounds[i]!).k).map (Phase.fold i)) d
    let d_ood := OracleView.absorb I d_fold (rNext p proofAt i) (32 <<< (p.rounds[i + 1]!).cap)
    let d_val := OracleView.absorb I d_ood (rValue p proofAt i) 24
    let d_nonce := OracleView.absorb I d_val (rNonce p proofAt i) 8
    let d_after := shaN (((p.rounds[i]!).t + 7) / 8) d_nonce
    let places := (List.range (p.rounds[i]!).t).map fun q =>
      placeOf p i (memOfDigest d_nonce) (numOf (rNonce p proofAt i + 8) I q)
    let pts := places.map fun x => ringPow (OracleView.roots (p.rounds[i]!).D) x
    let g := coinOf (sha d_after)
    let ood := coinOf d_ood
    let u := play p I W (previous p (i + 1)) d s
    ∃ hlen : s.batches.length + i < u.batches.length,
      u.batches[s.batches.length + i]'hlen = (g, ood, pts, p.bound (i + 1)) := by
  have hprev : previous p (i + 1) = (previous p i ++ (List.range (p.rounds[i]!).k).map (Phase.fold i)) ++
      [Phase.ood i, Phase.query i, Phase.gam i] := by
    simp only [previous, roundPhases, folds, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc, ite_eq_left hi]
  have hfold_b : (play p I W (previous p i ++ (List.range (p.rounds[i]!).k).map (Phase.fold i)) d s).batches.length =
      s.batches.length + i := by
    rw [play_append]
    have hfb : (play p I W ((List.range (p.rounds[i]!).k).map (Phase.fold i))
        (after p I W (previous p i) d) (play p I W (previous p i) d s)).batches =
        (play p I W (previous p i) d s).batches := by
      generalize after p I W (previous p i) d = d1
      generalize play p I W (previous p i) d s = u
      induction (p.rounds[i]!).k generalizing d1 u with
      | zero => rfl
      | succ k ihk =>
        rw [List.range_succ, List.map_append, List.map_singleton, play_append]
        exact ihk _ _
    rw [hfb, previous_batches_length p I W d s i (by omega)]
  have sr : p.rounds[i + 1]? = some p.rounds[i + 1]! := by
    rw [List.getElem?_eq_getElem hi, getElem!_pos p.rounds (i + 1) hi]
  have ne : i + 1 ≠ p.rounds.length := Nat.ne_of_lt hi
  dsimp only
  rw [hprev, play_append]
  have hstep : (play p I W [Phase.ood i, Phase.query i, Phase.gam i]
      (after p I W (previous p i ++ (List.range (p.rounds[i]!).k).map (Phase.fold i)) d)
      (play p I W (previous p i ++ (List.range (p.rounds[i]!).k).map (Phase.fold i)) d s)).batches =
      (play p I W (previous p i ++ (List.range (p.rounds[i]!).k).map (Phase.fold i)) d s).batches ++
        [(coinOf (sha (shaN (((p.rounds[i]!).t + 7) / 8)
            (OracleView.absorb I (OracleView.absorb I
              (OracleView.absorb I (after p I W (previous p i ++ (List.range (p.rounds[i]!).k).map (Phase.fold i)) d)
                (rNext p proofAt i) (32 <<< (p.rounds[i + 1]!).cap))
              (rValue p proofAt i) 24) (rNonce p proofAt i) 8))),
          coinOf (OracleView.absorb I (after p I W (previous p i ++ (List.range (p.rounds[i]!).k).map (Phase.fold i)) d)
            (rNext p proofAt i) (32 <<< (p.rounds[i + 1]!).cap)),
          ((List.range (p.rounds[i]!).t).map fun q =>
            placeOf p i (memOfDigest (OracleView.absorb I (OracleView.absorb I
              (OracleView.absorb I (after p I W (previous p i ++ (List.range (p.rounds[i]!).k).map (Phase.fold i)) d)
                (rNext p proofAt i) (32 <<< (p.rounds[i + 1]!).cap))
              (rValue p proofAt i) 24) (rNonce p proofAt i) 8))
            (numOf (rNonce p proofAt i + 8) I q)).map fun x => ringPow (OracleView.roots (p.rounds[i]!).D) x,
          p.bound (i + 1))] := by
    simp only [play, OracleView.decode, OracleView.read, OracleView.draw, Opening.vstep, sr, ne,
      decide_false, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil]
  refine ⟨by rw [hstep, List.length_append, hfold_b]; simp, ?_⟩
  simp only [hstep]
  have hle : (play p I W (previous p i ++ (List.range (p.rounds[i]!).k).map (Phase.fold i)) d s).batches.length ≤
      s.batches.length + i := by omega
  rw [List.getElem_append_right hle]
  simp only [hfold_b, Nat.sub_self, List.getElem_cons_zero]

/-! ## Checking preservation across later rounds and `finL` -/

private def afterRound (p : Plan) (i : Nat) : List Step :=
  let L := layoutOf p
  ((List.range (p.rounds.length - (i + 1))).map (i + 1 + ·)).flatMap
    (roundL p proofAt proofAt rootTable.size Front.claim L) ++
  finL p proofAt proofAt rootTable.size Front.claim L

private def postQueryBatch (p : Plan) (i : Nat) : List Step :=
  let L := layoutOf p
  [.next, .challenge (gAt p L i), .copy (accAt p L i) (L.values + 24 * ((p.rounds[i]!).t - 1))] ++
  ((List.range ((p.rounds[i]!).t - 1)).reverse.flatMap fun q =>
    [.op .mul (accAt p L i) (accAt p L i) (gAt p L i), .op .add (accAt p L i) (accAt p L i) (L.values + 24 * q)]) ++
  [.op .mul (accAt p L i) (accAt p L i) (gAt p L i), .op .add (accAt p L i) (accAt p L i) (rValue p proofAt i),
   .op .mul (accAt p L i) (accAt p L i) (gAt p L i), .op .add Front.claim Front.claim (accAt p L i)]

private def postGSteps (p : Plan) (i : Nat) : List Step :=
  let L := layoutOf p
  [.copy (accAt p L i) (L.values + 24 * ((p.rounds[i]!).t - 1))] ++
  ((List.range ((p.rounds[i]!).t - 1)).reverse.flatMap fun q =>
    [.op .mul (accAt p L i) (accAt p L i) (gAt p L i), .op .add (accAt p L i) (accAt p L i) (L.values + 24 * q)]) ++
  [.op .mul (accAt p L i) (accAt p L i) (gAt p L i), .op .add (accAt p L i) (accAt p L i) (rValue p proofAt i),
   .op .mul (accAt p L i) (accAt p L i) (gAt p L i), .op .add Front.claim Front.claim (accAt p L i)]

private def batchSafe (p : Plan) : Bool :=
  (List.range (p.rounds.length - 1)).all fun i =>
    let L := layoutOf p
    let lo := roomOf p L i
    let hi := gAt p L i + 24
    (postGSteps p i ++ afterRound p i).all (keepsOutP p lo hi) &&
    keepsOutP p (oodAt p L i) (oodAt p L i + 24) (queryStep p L i) &&
    decide (roomOf p L i + 8 * (p.rounds[i]!).t ≤ oodAt p L i) &&
    decide (oodAt p L i + 24 = gAt p L i) &&
    decide (gAt p L i + 24 ≤ input)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 1200000 in
private theorem listed_batchSafe {p : Plan} (hp : ClosingFrame.Listed p) : batchSafe p = true := by
  obtain ⟨q, hq, he⟩ := hp
  rw [he]
  generalize p.cols = cols
  simp only [plans, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases cols with _ | ⟨a, b⟩ <;> kernel_rfl

private theorem openL_split_round (p : Plan) (i : Nat) (hi : i + 1 < p.rounds.length) :
    let L := layoutOf p
    openL p proofAt proofAt rootTable.size Front.claim L =
      throughQuery p L Front.claim i ++ [.next, .challenge (gAt p L i)] ++ postGSteps p i ++ afterRound p i := by
  have hrange : List.range p.rounds.length =
      List.range i ++ [i] ++ (List.range (p.rounds.length - (i + 1))).map (i + 1 + ·) := by
    rw [← List.range_succ, ← List.range_add, Nat.add_sub_of_le (by omega)]
  have sr : p.rounds[i + 1]? = some p.rounds[i + 1]! := by
    rw [List.getElem?_eq_getElem hi, getElem!_pos p.rounds (i + 1) hi]
  dsimp only
  unfold openL throughQuery earlier afterRound postGSteps roundL
  rw [hrange]
  simp only [List.flatMap_append, List.flatMap_cons,
    throughFolds, foldCode, beforeDraw, queryStep, capAddr, indexAddr, finalAddr, sr,
    List.cons_append, List.append_assoc, List.nil_append]

section
attribute [local irreducible] runV mainSteps

private theorem opening_ok_of_main {p : Plan} (hp : ClosingFrame.Listed p) (cap : ByteArray) (I : Bytes)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok) :
    (runV (envOf p cap false) I (openingSteps p) (claimState p cap I)).ok := by
  have lay := ClosingFrame.layout p hp
  obtain ⟨tail, he⟩ := Sections.opening_prefix p cap lay.2.2.1
  rw [he] at ok
  have g := runV_append_ok _ _ _ _ _ ok
  rw [Sections.claimState_eq p cap I lay.2.2.1, he, List.append_assoc, List.take_left]
  simp only [runV_eq, runS_append] at g ⊢
  exact g

end

section
attribute [local irreducible] mainSteps

/-- All `p.rounds.length - 1` opening batches are preserved in `startState p cap I`
with their exact `g`, `ood`, and `wds` points matching `(points p name I).batches`. -/
theorem startState_batchState {p : Plan} (hp : ClosingFrame.Listed p) (cap : ByteArray) (I : Bytes)
    (roots : LoadedRoots I)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok) :
    BatchState p cap I (startState p cap I) := by
  let name := circuitName p cap
  let E := envOf p cap false
  let L := layoutOf p
  let W : OracleView.Words := fun _ _ => []
  have lay := ClosingFrame.layout p hp
  obtain ⟨_, hdig, _, _⟩ := Sections.claim_vals p lay cap I
  have hok_open := opening_ok_of_main hp cap I ok
  have hlen : (points p name I).batches.length = p.rounds.length - 1 := (point_sizes_listed hp name I).2.1
  refine ⟨hlen, fun i hi => ?_⟩
  have hsafe := List.all_eq_true.mp (listed_batchSafe hp) i (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsafe
  obtain ⟨⟨⟨⟨hkeep_all, hkeep_q⟩, hpts_le⟩, hood_g⟩, hg_in⟩ := hsafe
  -- Relate (points p name I).batches[i] to round_batch_entry
  have hphases : Opening.phases p = previous p (i + 1) ++
      ((List.range (p.rounds.length - (i + 1))).map (i + 1 + ·)).flatMap (fun j =>
        ((List.range (p.rounds[j]!).k).map (Phase.fold j)) ++
        (if j + 1 < p.rounds.length then [Phase.ood j, Phase.query j, Phase.gam j] else [Phase.query j])) ++
      (List.range p.fin).map Phase.fin := by
    unfold Opening.phases previous roundPhases folds
    have hr : List.range p.rounds.length =
        List.range (i + 1) ++ (List.range (p.rounds.length - (i + 1))).map (i + 1 + ·) := by
      rw [← List.range_add, Nat.add_sub_of_le (by omega)]
    rw [hr, List.flatMap_append]
  obtain ⟨hbi0, hbt0⟩ := round_batch_entry p I W (publicDigest p name I) (start W zero) i hi
  simp only [show (start W zero).batches.length = 0 from rfl, Nat.zero_add] at hbi0 hbt0
  have hpref : ∃ hbi : i < (points p name I).batches.length,
      (points p name I).batches[i]'hbi =
        (play p I W (previous p (i + 1)) (publicDigest p name I) (start W zero)).batches[i]'hbi0 := by
    unfold points
    rw [hphases, List.append_assoc, play_append]
    exact play_batches_prefix p I W _ _ _ i hbi0
  obtain ⟨hbi, hbt_eq⟩ := hpref
  refine ⟨hbi, ?_⟩
  change let bt := (points p name I).batches[i]'hbi; _
  dsimp only
  rw [hbt_eq, hbt0]
  -- Split openingSteps p at round i
  have hsplit' : openL p proofAt proofAt rootTable.size Front.claim L =
      (throughQuery p L Front.claim i ++ [.next, .challenge (gAt p L i)]) ++ (postGSteps p i ++ afterRound p i) := by
    have hs := openL_split_round p i hi
    dsimp only at hs
    simpa [L, List.append_assoc] using hs
  have hstart_eq : startState p cap I =
      runV E I (postGSteps p i ++ afterRound p i)
        (runV E I [.next, .challenge (gAt p L i)]
          (afterRows p L i I (stateAt p L Front.claim i E I (claimState p cap I)))) := by
    change runV E I (openL p proofAt proofAt rootTable.size Front.claim L) (claimState p cap I) = _
    rw [hsplit', runV_eq, runS_append, ← runV_eq]
    congr 1
    rw [runS_append, ← runV_eq]
    congr 1
    unfold throughQuery stateAt afterRows queryStep
    simp only [runV_eq, runS_append, runS_cons, runS_nil, Step.val, Step.val1]
    rfl
  have hkeep := keepsOutP_run E I rfl (postGSteps p i ++ afterRound p i) hkeep_all
  -- Digest and ood in stateAt
  let u0 := runV E I (earlier p L Front.claim i) (claimState p cap I)
  have hu0_dig : u0.dig = after p I W (previous p i) (publicDigest p name I) := by
    have h := previous_digest p L Front.claim i E I (claimState p cap I) W rfl
    rw [hdig] at h
    exact h
  let u1 := runV E I (throughFolds p L Front.claim i) u0
  have hu1_dig : u1.dig = after p I W (previous p i ++ (List.range (p.rounds[i]!).k).map (Phase.fold i))
      (publicDigest p name I) := by
    have hf := (folded p i I W (after p I W (previous p i) (publicDigest p name I))
      (play p I W (previous p i) (publicDigest p name I) (start W zero)) (p.rounds[i]!).k).1
    rw [after_append, hf]
    have hdig_fold : ∀ k (s0 : VSt), (runS (Step.val E I) (foldCode p L Front.claim i k) s0).dig =
        rDig I (proofAt + p.roundAt i) 2 s0.dig k := by
      intro k s0
      induction k with
      | zero => rfl
      | succ k ihk =>
        have hstep : foldCode p L Front.claim i (k + 1) = foldCode p L Front.claim i k ++
            [.take (proofAt + p.roundAt i + 48 * k) 48, .challenge (L.x + 24 * (p.bound i + k)),
              .round fRound2 2 Front.claim (proofAt + p.roundAt i + 48 * k) (L.x + 24 * (p.bound i + k))] := by
          simp [foldCode, List.range_succ, List.flatMap_append]
        rw [hstep, runS_append]
        simp only [runS_cons, runS_nil, Step.val, Step.val1, VSt.put_dig, VSt.need_dig, ihk]
        rfl
    unfold u1 throughFolds
    rw [runV_eq, runS_append, runS_append]
    simp only [runS_cons, runS_nil, Step.val, Step.val1, VSt.putMany_dig, VSt.need_dig]
    rw [hdig_fold, VSt.known_dig, VSt.need_dig, hu0_dig]
  -- Evaluate beforeDraw on u1
  let d_fold := after p I W (previous p i ++ (List.range (p.rounds[i]!).k).map (Phase.fold i)) (publicDigest p name I)
  let d_ood := OracleView.absorb I d_fold (rNext p proofAt i) (32 <<< (p.rounds[i + 1]!).cap)
  let d_val := OracleView.absorb I d_ood (rValue p proofAt i) 24
  let d_nonce := OracleView.absorb I d_val (rNonce p proofAt i) 8
  have sr : p.rounds[i + 1]? = some p.rounds[i + 1]! := by
    rw [List.getElem?_eq_getElem hi, getElem!_pos p.rounds (i + 1) hi]
  let qSt := stateAt p L Front.claim i E I (claimState p cap I)
  have hqSt_eq : qSt = runV E I (beforeDraw p L i) u1 := by
    unfold qSt stateAt u1 u0
    simp only [runV_eq, runS_append]
  have hqSt_ood_dig : qSt.elts (oodAt p L i) = some (coinOf d_ood) ∧ qSt.dig = d_nonce := by
    rw [hqSt_eq]
    unfold beforeDraw
    rw [sr]
    simp only [runV_eq, List.cons_append, List.nil_append, runS_cons, runS_nil, Step.val, Step.val1,
      VSt.fact_elts, VSt.fact_dig, VSt.need_elts, VSt.need_dig, VSt.put_dig, VSt.known_dig]
    have hlt_ood : oodAt p L i < rNext p proofAt i + (32 <<< (p.rounds[i + 1]!).cap) := by
      have hlow : input ≤ proofAt := by decide
      have h1 : oodAt p L i < proofAt := by dsimp only [L]; omega
      have h2 : proofAt ≤ rNext p proofAt i := by unfold rNext; omega
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_add_right _ _))
    refine ⟨?_, ?_⟩
    · rw [VSt.known_out _ _ _ _ _ (.inl hlt_ood), VSt.need_elts, VSt.put_self, hu1_dig]
      rfl
    · simp only [d_nonce, d_val, d_ood, d_fold, OracleView.absorb, rValue, sr, hu1_dig]
  -- Evaluate queriesVal (afterRows) on qSt
  have hqn : QueriesNeed p i (capAddr p L i) (indexAddr p i) (finalAddr p L i) (placesOf p L i)
      (secOf rootTable.size L i) I qSt := by
    obtain ⟨t', ht'⟩ := query_prefix p L Front.claim i (by omega)
    have hok_open' : (runV E I (openL p proofAt proofAt rootTable.size Front.claim L) (claimState p cap I)).ok := hok_open
    rw [ht'] at hok_open'
    have hok_q := runV_append_ok _ _ _ _ _ hok_open'
    unfold throughQuery at hok_q
    rw [runV_eq, runS_append, runS_cons, runS_nil] at hok_q
    exact query_needs hok_q
  let aSt := afterRows p L i I qSt
  have haSt_dig : aSt.dig = shaN (((p.rounds[i]!).t + 7) / 8) d_nonce := by
    unfold aSt afterRows queriesVal
    simp only [VSt.putWords_dig, VSt.putMany_dig, VSt.clear_dig, hqSt_ood_dig.2]
  have haSt_ood : aSt.elts (oodAt p L i) = some (coinOf d_ood) := by
    have hk := (keepsOutP_step E I rfl (queryStep p L i) hkeep_q qSt).1 (oodAt p L i) (Nat.le_refl _) (Nat.le_refl _)
    exact hk.trans hqSt_ood_dig.1
  have haSt_wds : ∀ q, q < (p.rounds[i]!).t →
      ∃ y, aSt.wds (roomOf p L i + 8 * q) = some y ∧
        (natToRing y : Ext) = ringPow (OracleView.roots (p.rounds[i]!).D)
          (placeOf p i (memOfDigest d_nonce) (numOf (rNonce p proofAt i + 8) I q)) := by
    intro q hq
    let V := viewMem I qSt
    let y := rootPowN V (p.rounds[i]!).D (placeOf p i V (numOf (indexAddr p i) V q))
    refine ⟨y, ?_, ?_⟩
    · unfold aSt afterRows queriesVal
      have hpw : ∀ (σ : VSt) (a n k : Nat) (f : Nat → Nat), k < n → (σ.putWords a n f).wds (a + 8 * k) = some (f k) := by
        intro σ a n k f hk
        simp [VSt.putWords, show a ≤ a + 8 * k ∧ a + 8 * k < a + 8 * n ∧ (a + 8 * k - a) % 8 = 0 by omega]
      exact hpw _ (roomOf p L i) (p.rounds[i]!).t q _ hq
    · have hpt := point_eq roots hqn q hq
      rw [hqSt_ood_dig.2] at hpt
      exact hpt
  -- Evaluate [.next, .challenge (gAt p L i)] on aSt
  let gSt := runV E I [.next, .challenge (gAt p L i)] aSt
  have hgSt_g : gSt.elts (gAt p L i) = some (coinOf (sha (shaN (((p.rounds[i]!).t + 7) / 8) d_nonce))) := by
    simp only [gSt, runV_eq, runS_cons, runS_nil, Step.val, Step.val1, VSt.put_self, haSt_dig]
  have hgSt_ood : gSt.elts (oodAt p L i) = some (coinOf d_ood) := by
    simp only [gSt, runV_eq, runS_cons, runS_nil, Step.val, Step.val1]
    rw [VSt.put_far _ _ (by dsimp only [L]; omega)]; exact haSt_ood
  have hgSt_wds : ∀ q, q < (p.rounds[i]!).t → gSt.wds (roomOf p L i + 8 * q) = aSt.wds (roomOf p L i + 8 * q) := by
    intro q hq
    simp only [gSt, runV_eq, runS_cons, runS_nil, Step.val, Step.val1, VSt.put, VSt.need_wds]
    rw [ite_eq_left (by dsimp only [L]; omega)]
  -- Conclude using hstart_eq and hkeep!
  rw [hstart_eq]
  refine ⟨?_, ?_, by simp, rfl, ?_⟩
  · exact ((hkeep gSt).1 (gAt p L i) (by dsimp only [L]; omega) (by dsimp only [L]; omega)).trans hgSt_g
  · exact ((hkeep gSt).1 (oodAt p L i) (by dsimp only [L]; omega) (by dsimp only [L]; omega)).trans hgSt_ood
  · intro q hq
    obtain ⟨y, hy, hring⟩ := haSt_wds q hq
    refine ⟨y, ((hkeep gSt).2 (roomOf p L i + 8 * q) (by dsimp only [L]; omega) (by dsimp only [L]; omega)).trans ((hgSt_wds q hq).trans hy), ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact hq)]
    simp only [Option.getD_some, List.getElem_map, List.getElem_range]
    exact hring

end

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.startState_batchState
