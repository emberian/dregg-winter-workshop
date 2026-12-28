-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.OracleDecode
import SolanaLift.Whole.RecordedWeightMain
import Dsig.Tooth

/-!
# The oracle opening proved from a verifier execution

The challenges, round polynomials, final table, and ordering of the queried
rows are determined by the input (`OracleDecode`). The oracle words are the
authenticated rows `OpeningRun.oracle p I`, and `OpeningRun.collisionAt p cap I`
names the event that two queried paths conflict.

`View.agrees` is a theorem, not an assumption: for any listed plan whose
emitted verifier run succeeds with defined reads and an installed commitment,
either two queried paths collide (`v.collision`) or the decoded transcript
accepts in `Opening.accepts`. `#tooth erased_first_word` witnesses that
replacing `OpeningRun.oracle p I` by arbitrary words defeats acceptance even
when the verifier trace and every later word stay fixed. No probability
estimate for the decoded transcript is asserted here: a collision or a draw
in one of the bounded bad sets is an outcome (`View.Broke`) and never a premise.
-/

namespace SolanaLift.LastProof
namespace OracleView

open SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop
open Dsig.LastProof (opened_iff)
open PanZk.Zkvm.LastProofSteps (pubOf)
open Opening (Msg Coin Phase)

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

attribute [local irreducible] runV mainSteps circuitName

/-- Opening assumptions at this verifier's transcript. The oracle words and
tree-collision event are fixed to the run (`OpeningRun.oracle` and
`OpeningRun.collisionAt`), and `View.agrees` is proved as a theorem. -/
structure View (p : Plan) (cap : ByteArray) (I : Bytes) where
  alphabet : List Ext
  ms : Nat → Nat
  plan : OpeningRun.ClosingFrame.Listed p
  bounds : ∀ D U, p.cols = some (D, U) → D + 64 ≤ 2 ^ p.k ∧ U + 64 ≤ 2 ^ p.k
  aligned : ∀ D U, p.cols = some (D, U) → D % 64 = 0 ∧ U % 64 = 0
  loaded : Installed cap I
  ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok
  sound : Opening.OpeningSound p alphabet roots ms (OpeningRun.collisionAt p cap I)

variable {p : Plan} {cap : ByteArray} {I : Bytes}

/-- The oracle words committed in the verifier input. -/
noncomputable def View.words (_ : View p cap I) : Words :=
  OpeningRun.oracle p I

/-- The located event that two authenticated query paths in this run collide. -/
def View.collision (_ : View p cap I) : Prop :=
  OpeningRun.collisionAt p cap I

/-- When no two authenticated query paths collide, the facts established by
the emitted verifier imply that the decoded oracle transcript accepts. -/
theorem View.agrees (v : View p cap I) (clear : ¬ v.collision)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts) :
    Opening.accepts p roots (v.words 0) (weight p (circuitName p cap) I)
      (value p (circuitName p cap) I) (transcript p (circuitName p cap) I v.words) = true :=
  (OpeningRun.Weight.listed_decoded_of_facts v.plan v.bounds v.aligned v.loaded v.ok hf).resolve_left clear

/-- Fix the bad sets supplied by soundness before choosing a transcript. Soundness
supplies them where the trees have no collision. -/
noncomputable def View.bad (v : View p cap I) (clear : ¬ v.collision) :=
  Classical.choose (v.sound clear (v.words 0) (weight p (circuitName p cap) I) (value p (circuitName p cap) I))

/-- A coin of this transcript was drawn in one of those sets. -/
def View.Hit (v : View p cap I) : Prop :=
  ∃ clear : ¬ v.collision,
    let tr := transcript p (circuitName p cap) I v.words
    ∃ i, ∃ h : i < tr.length, v.bad clear i (tr.take i) (tr[i]'h).1 (tr[i]'h).2 = true

/-- **The opening failed**: the trees had a collision, or a coin was drawn in a bad set.
Both are found in this transcript, and neither is asked of anybody. -/
def View.Broke (v : View p cap I) : Prop := v.collision ∨ v.Hit

theorem View.bounded (v : View p cap I) (clear : ¬ v.collision) (i : Nat) (pre : List Message) (m : Msg Ext)
    (hi : i < (Opening.phases p).length) :
    Opening.PhaseBound p v.alphabet v.ms ((Opening.phases p)[i]!) (v.bad clear i pre m) :=
  (Classical.choose_spec (v.sound clear (v.words 0) (weight p (circuitName p cap) I)
    (value p (circuitName p cap) I))).2 i pre m hi

/-- Soundness returns a close table, or the opening failed: a collision, or precisely a
draw in the selected sets. -/
theorem View.opened (v : View p cap I) (hp : Front.Layout p)
    (hc : ∀ D R, p.cols = some (D, R) → D + 64 ≤ 2 ^ p.k ∧ R + 64 ≤ 2 ^ p.k)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts) :
    (∃ T, Opening.Close p roots (v.ms 0) (v.words 0) T ∧ Front.Opened p (circuitName p cap) I T) ∨ v.Broke := by
  by_cases clear : v.collision
  · exact .inr (.inl clear)
  have accepted := v.agrees clear hf
  have h := (Classical.choose_spec (v.sound clear (v.words 0) (weight p (circuitName p cap) I)
    (value p (circuitName p cap) I))).1 (transcript p (circuitName p cap) I v.words) accepted
  rcases h with ⟨T, close, eq⟩ | bad
  · refine .inl ⟨T, close, ?_⟩
    exact (opened_iff (pub := pubOf (stmtOf I)) (Front.sent p (circuitName p cap) I)
      (Front.fits p hp (circuitName p cap) I hc) T).mpr eq.symm
  · exact .inr (.inr ⟨clear, bad⟩)

/-- When the opening view did not fail (`¬ v.Broke`), soundness directly yields a close table
satisfying `Opening.Close` and `Front.Opened`. -/
theorem View.close_of_not_broke (v : View p cap I) (hp : Front.Layout p)
    (hc : ∀ D R, p.cols = some (D, R) → D + 64 ≤ 2 ^ p.k ∧ R + 64 ≤ 2 ^ p.k)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts)
    (ok : ¬ v.Broke) :
    ∃ T, Opening.Close p roots (v.ms 0) (v.words 0) T ∧ Front.Opened p (circuitName p cap) I T :=
  (v.opened hp hc hf).resolve_right ok

/-- Failure of the claim on collision-free paths locates a bad draw. -/
theorem View.hit_of_false (v : View p cap I) (hp : Front.Layout p)
    (hc : ∀ D R, p.cols = some (D, R) → D + 64 ≤ 2 ^ p.k ∧ R + 64 ≤ 2 ^ p.k)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts)
    (falseClaim : ¬ ∃ T, Opening.Close p roots (v.ms 0) (v.words 0) T ∧ Front.Opened p (circuitName p cap) I T)
    (clear : ¬ v.collision) : v.Hit :=
  ((v.opened hp hc hf).resolve_left falseClaim).resolve_left clear

/-- If every draw avoids the selected sets, failure of the claim locates a collision. -/
theorem View.collision_of_false (v : View p cap I) (hp : Front.Layout p)
    (hc : ∀ D R, p.cols = some (D, R) → D + 64 ≤ 2 ^ p.k ∧ R + 64 ≤ 2 ^ p.k)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts)
    (falseClaim : ¬ ∃ T, Opening.Close p roots (v.ms 0) (v.words 0) T ∧ Front.Opened p (circuitName p cap) I T)
    (avoid : ¬ v.Hit) : v.collision :=
  ((v.opened hp hc hf).resolve_left falseClaim).resolve_right avoid

/-- A view whose trees collide has failed, whatever its coins. -/
theorem View.Broke.of_collision {v : View p cap I} (h : v.collision) : v.Broke := .inl h

/-- A coin in a bad set is found only where the trees do not collide: the two
alternatives of `View.Broke` are apart. -/
theorem View.Hit.clear {v : View p cap I} (h : v.Hit) : ¬ v.collision := h.1

/-! ## Negative control: arbitrary oracle words cannot replace `OpeningRun.oracle` -/

private theorem prefix_ok (p : Plan) (I : Bytes) (W : Words) (ps : List Phase)
    (d : OpeningRun.Block) (s : Opening.VSt Ext) :
    (OpeningRun.play p I W ps d s).ok = true → s.ok = true := by
  induction ps generalizing d s with
  | nil => exact id
  | cons ph ps ih =>
    rw [show ph :: ps = [ph] ++ ps from rfl, OpeningRun.play_append]
    intro h
    have one := ih _ _ h
    cases ph with
    | query i =>
      cases eq : p.rounds[i + 1]? <;> by_cases last : i + 1 = p.rounds.length <;>
        simp only [OpeningRun.play, decode, read, draw, Opening.vstep,
          List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil,
          eq, last, decide_true, decide_false, Bool.and_eq_true, Bool.false_eq_true] at one <;>
        grind
    | _ => exact one

private theorem query_row (p : Plan) (I : Bytes) (W : Words) (d : OpeningRun.Block) (s : Opening.VSt Ext)
    (more : 1 < p.rounds.length) (asked : 0 < p.rounds[0]!.t)
    (ok : (OpeningRun.play p I W [.query 0] d s).ok = true) :
    ∃ x, x < 2 ^ p.rounds[0]!.D ∧ (s.word x).length = 2 ^ p.rounds[0]!.k := by
  have last : (0 : Nat) + 1 ≠ p.rounds.length := by omega
  simp only [OpeningRun.play, decode, read, draw, Opening.vstep,
    List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil,
    List.getElem?_eq_getElem more, last, decide_false, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at ok
  have hit := List.mem_map_of_mem (f := fun q => placeOf p 0
    (memOfDigest (absorb I (absorb I d (OpenSpec.rValue p proofAt 0) 24)
      (OpenSpec.rNonce p proofAt 0) 8))
    (numOf (OpenSpec.rNonce p proofAt 0 + 8) I q)) (List.mem_range.mpr asked)
  exact ⟨_, ok.2.2 _ hit⟩

/-- A successful decoded transcript must supply a full first row before any
later word enters the query state. -/
theorem first_row {p : Plan} (hp : OpeningRun.ClosingFrame.Listed p) (name : List UInt64)
    (I : Bytes) (W : Words) (w : Nat → Ext) (v : Ext)
    (accepted : Opening.accepts p roots (W 0) w v (transcript p name I W) = true) :
    ∃ x, x < 2 ^ p.rounds[0]!.D ∧ (W 0 x).length = 2 ^ p.rounds[0]!.k := by
  have dims : 1 < p.rounds.length ∧ 0 < p.rounds[0]!.t := by
    obtain ⟨q, h, eq⟩ := hp
    rw [eq]
    change 1 < q.rounds.length ∧ 0 < q.rounds[0]!.t
    simp only [plans, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  let d := Sections.publicDigest p name I
  let s := OpeningRun.start W v
  have ok : (OpeningRun.play p I W (Opening.phases p) d s).ok = true := by
    unfold Opening.accepts at accepted
    simp only [Bool.and_eq_true] at accepted
    exact accepted.1.1.1
  obtain ⟨tail, split⟩ := OpeningRun.phases_split p 0 (by omega)
  rw [split, OpeningRun.play_append, show Phase.query 0 :: tail = [Phase.query 0] ++ tail from rfl,
    OpeningRun.play_append] at ok
  have row := query_row _ _ _ _ _ dims.1 dims.2 (prefix_ok _ _ _ _ _ _ ok)
  have word : (OpeningRun.play p I W (OpeningRun.beforeQuery p 0) d s).word = W 0 := by
    rw [OpeningRun.beforeQuery, ite_eq_left dims.1, OpeningRun.play_append]
    change (OpeningRun.play p I W (OpeningRun.folds p 0) d s).word = _
    exact (OpeningRun.folded p 0 I W d s _).2.2.1
  rw [word] at row
  exact row

/-- Deleting every row of word zero rejects even when the input bytes and all
later oracle words stay fixed. Thus `View.agrees` requires the verifier's own
committed oracle words rather than an unconstrained `words` parameter. -/
#tooth erased_first_word : ∀ {p : Plan}, OpeningRun.ClosingFrame.Listed p → ∀ name I (W : Words) w v,
    let erased : Words := fun i => if i = 0 then fun _ => [] else W i
    Opening.accepts p roots (erased 0) w v (transcript p name I erased) = false := by
  intro p hp name I W w v erased
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_, _, size⟩ := first_row hp name I erased w v h
  exact (Nat.ne_of_gt (Nat.two_pow_pos _)) size.symm

end OracleView
end SolanaLift.LastProof

#assert_std_axioms SolanaLift.LastProof.pubOf_batch
  SolanaLift.LastProof.OracleView.View.agrees
  SolanaLift.LastProof.OracleView.View.bounded
  SolanaLift.LastProof.OracleView.View.opened
  SolanaLift.LastProof.OracleView.View.hit_of_false
  SolanaLift.LastProof.OracleView.View.collision_of_false
  SolanaLift.LastProof.OracleView.View.close_of_not_broke
  SolanaLift.LastProof.OracleView.View.Broke.of_collision
  SolanaLift.LastProof.OracleView.View.Hit.clear
  SolanaLift.LastProof.OracleView.first_row
  SolanaLift.LastProof.OracleView.erased_first_word
