-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedTerms

/-!
# The whole opening point at the entrance to the weight code

Read just the digest changes and the writes to the point. A write that
can clobber a coordinate fails the projection. The projected stream of
every supported opening is exactly the one specified by its phases, with
a challenge at each successive coordinate. No oracle symbols or success
flags are needed to recover this point.
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open Dsig.LastProof.Ext Dsig.Piop
open Sections (openingSteps claimState)
open Opening (Phase)
open OpenSpec (rNonce rNext rValue)

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

private inductive Event where
  | take (a n : Nat)
  | hash (n : Nat)
  | draw (d : Nat)
  | reject
  deriving BEq, ReflBEq, LawfulBEq

private def safeQuery (stop : Nat) (w : Places) (second : Option Second) : Prop :=
  stop ≤ w.drawn ∧ stop ≤ w.nodes ∧ stop ≤ w.values ∧ stop ≤ w.points ∧
  stop ≤ (match second with | none => stop | some f => f.nodes)

private instance (stop : Nat) (w : Places) (second : Option Second) : Decidable (safeQuery stop w second) := by
  unfold safeQuery
  infer_instance

private def project (p : Plan) (x stop : Nat) : Step → List Event
  | .take a n => [.take a n]
  | .next => [.hash 1]
  | .challenge d => if stop ≤ d then [] else [.draw d]
  | .grind _ => []
  | .queries _ i _ _ _ w sec =>
    if safeQuery stop w sec then [.hash (((p.rounds[i]!).t + 7) / 8)] else [.reject]
  | .op _ d .. | .copy d .. | .round _ _ d .. | .dot d .. =>
    if d + 24 ≤ x ∨ stop ≤ d then [] else [.reject]
  | .canon d _ | .eqTable d .. | .monomials d .. =>
    if stop ≤ d then [] else [.reject]
  | _ => [.reject]

private def follows (I : Bytes) (x : Nat) : List Event → Block → List Ext → List Ext → Prop
  | [], _, a, b => a = b
  | .take t n :: es, d, a, b => follows I x es (OracleView.absorb I d t n) a b
  | .hash n :: es, d, a, b => follows I x es (shaN n d) a b
  | .draw dst :: es, d, a, b =>
    dst = x + 24 * a.length ∧ follows I x es d (a ++ [coinOf d]) b
  | .reject :: _, _, _, _ => False

private def holds (x n : Nat) (s : VSt) (a : List Ext) : Prop :=
  ∀ j, j < n → ∀ hj : j < a.length, s.elts (x + 24*j) = some a[j]

private theorem below_many (s : VSt) (t n x : Nat) (f : Nat → Ext) (h : x + 24 ≤ t) :
    (s.putMany t n f).elts x = s.elts x := by
  simp only [VSt.putMany]
  rw [ite_eq_right (by omega), ite_eq_left (.inl h)]

private theorem below_clear (s : VSt) (t n x : Nat) (h : x + 24 ≤ t ∨ t + n ≤ x) :
    (s.clear t n).elts x = s.elts x := by
  simp only [VSt.clear, ite_eq_left h]

private theorem below_query (p : Plan) (I : Bytes) (s : VSt) {w : Places} {sec : Option Second}
    {stop : Nat} (safe : safeQuery stop w sec) (i cap at_ final z : Nat) (hz : z + 24 ≤ stop) :
    (queriesVal p i cap at_ final w sec I s).elts z = s.elts z := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := safe
  simp only [queriesVal, VSt.putWords]
  rw [below_clear _ _ _ _ (.inl (Nat.le_trans hz h4)), below_many _ _ _ _ _ (Nat.le_trans hz h3),
    below_clear _ _ _ _ ?_, below_clear _ _ _ _ (.inl (Nat.le_trans hz h2)),
    below_clear _ _ _ _ (.inl (Nat.le_trans hz h1))]
  · rfl
  · cases sec with
    | none => exact .inr (Nat.zero_le _)
    | some f => exact .inl (Nat.le_trans hz h5)

/-- A projected query can be followed only when all the writes of
both query paths lie beyond the protected prefix. -/
private theorem safe_of_followed_query {p : Plan} {I : Bytes} {x stop f i cap at_ final : Nat}
    {w : Places} {sec : Option Second} {es : List Event} {d : Block} {a b : List Ext}
    (ok : follows I x (project p x stop (.queries f i cap at_ final w sec) ++ es) d a b) :
    safeQuery stop w sec := by
  rw [project] at ok
  split at ok
  · assumption
  · exact False.elim ok

private theorem transfer (E : Env) (I : Bytes) (x n : Nat) (steps : List Step) (s : VSt)
    (a b : List Ext) (ha : holds x n s a)
    (ok : follows I x (steps.flatMap (project E.p x (x + 24*n))) s.dig a b) :
    holds x n (runV E I steps s) b := by
  induction steps generalizing s a with
  | nil => cases (show a = b from ok); exact ha
  | cons st steps ih =>
    rw [List.flatMap_cons] at ok
    change holds x n (runV E I steps (Step.val E I st s)) b
    cases st with
    | take t m => exact ih _ a ha ok
    | next => exact ih _ a ha ok
    | grind => exact ih _ a ha ok
    | challenge d =>
      rw [project] at ok
      split at ok
      · refine ih _ a ?_ ok
        intro j hj hj'
        simp only [Step.val, Step.val1]
        rw [VSt.put_far _ _ (.inl (by omega))]
        exact ha j hj hj'
      · obtain ⟨rfl, tail⟩ := ok
        refine ih _ (a ++ [coinOf s.dig]) ?_ tail
        intro j hj hj'
        simp only [Step.val, Step.val1]
        by_cases k : j < a.length
        · rw [List.getElem_append_left k, VSt.put_far _ _ (.inl (by omega))]
          exact ha j hj k
        · have last : j = a.length := by simp only [List.length_append, List.length_singleton] at hj'; omega
          subst j
          rw [List.getElem_append_right (Nat.le_refl _), VSt.put_self]
          simp
    | queries f i cap at_ final w sec =>
      have good := safe_of_followed_query ok
      rw [project, ite_eq_left good] at ok
      refine ih _ a ?_ ok
      intro j hj hj'
      simp only [Step.val, Step.val1]
      rw [below_query _ _ _ good _ _ _ _ _ (by omega)]
      exact ha j hj hj'
    | _ =>
      simp only [project] at ok
      first
      | exact False.elim ok
      | split at ok
        · refine ih _ a ?_ ok
          intro j hj hj'
          simp only [Step.val, Step.val1]
          first
          | (rw [VSt.put_far _ _ (by omega)]; exact ha j hj hj')
          | (rw [below_many _ _ _ _ _ (by omega)]; exact ha j hj hj')
          | (simp only [VSt.known]; rw [ite_eq_right (by omega)]; exact ha j hj hj')
        · exact False.elim ok

private def count : Phase → Nat
  | .fold .. | .fin .. => 1
  | _ => 0

private def phase (p : Plan) (x pos : Nat) : Phase → List Event
  | .fold i j => [.take (proofAt + p.roundAt i + 48*j) 48, .draw (x + 24*pos)]
  | .fin j => (if j = 0 then [.hash 1] else []) ++
      [.take (proofAt + p.roundAt p.rounds.length + 48*j) 48, .draw (x + 24*pos)]
  | .ood i => [.take (rNext p proofAt i) (32 <<< (p.rounds[i+1]!).cap)]
  | .query i =>
    let t : Event := match p.rounds[i+1]? with
      | some _ => .take (rValue p proofAt i) 24
      | none => .take (rNext p proofAt i) (24 <<< p.fin)
    [t, .take (rNonce p proofAt i) 8, .hash (((p.rounds[i]!).t + 7) / 8)]
  | .gam _ => [.hash 1]

private def stream (p : Plan) (x : Nat) : Nat → List Phase → List Event
  | _, [] => []
  | pos, ph :: ps => phase p x pos ph ++ stream p x (pos + count ph) ps

private theorem next_phase (p : Plan) (I : Bytes) (W : OracleView.Words) (x : Nat)
    (d : Block) (s : Opening.VSt Ext) (ph : Phase) (es : List Event) (b : List Ext) :
    let t := play p I W [ph] d s
    t.alpha.length = s.alpha.length + count ph ∧
      (follows I x es (after p I W [ph] d) t.alpha b →
        follows I x (phase p x s.alpha.length ph ++ es) d s.alpha b) := by
  cases ph with
  | fold => exact ⟨by simp [play, OracleView.decode, OracleView.read, OracleView.foldMsg, Opening.vstep, count],
      fun h => ⟨rfl, h⟩⟩
  | ood => exact ⟨rfl, id⟩
  | gam => exact ⟨rfl, id⟩
  | fin j =>
    by_cases h : j = 0 <;>
      simp [phase, count, h, play, after, OracleView.decode, OracleView.read, OracleView.foldMsg,
        Opening.vstep, follows, shaN]
  | query i =>
    cases h : p.rounds[i+1]? <;> by_cases last : i + 1 = p.rounds.length <;>
      simp [phase, count, play, after, OracleView.decode, OracleView.read, OracleView.draw,
        Opening.vstep, follows, h, last]

private theorem generated (p : Plan) (I : Bytes) (W : OracleView.Words) (x : Nat)
    (ps : List Phase) (d : Block) (s : Opening.VSt Ext) :
    follows I x (stream p x s.alpha.length ps) d s.alpha (play p I W ps d s).alpha := by
  induction ps generalizing s d with
  | nil => rfl
  | cons ph ps ih =>
    rw [stream, show ph :: ps = [ph] ++ ps from rfl, play_append]
    obtain ⟨len, step⟩ := next_phase p I W x d s ph (stream p x (s.alpha.length + count ph) ps)
      (play p I W ps (after p I W [ph] d) (play p I W [ph] d s)).alpha
    apply step
    rw [← len]
    exact ih _ _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem projected {p : Plan} (hp : ClosingFrame.Listed p) :
    let x := (layoutOf p).x
    (openingSteps p).flatMap (project p x (x + 24*p.n)) = stream p x 0 (Opening.phases p) := by
  obtain ⟨q, hq, he⟩ := hp
  rw [he]
  dsimp only
  -- Compare the fields as naturals. Structural reduction of the two
  -- different list producers otherwise expands their unevaluated tails.
  apply eq_of_beq
  generalize p.cols = cols
  simp only [plans, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases cols with _ | ⟨a,b⟩ <;> kernel_rfl

attribute [local irreducible] runV mainSteps claimState

/-- All the variables that the weight computation reads, including the
folds preceding a cut, are the challenges decoded from the proof. -/
theorem coordinates_at_listed {p : Plan} (hp : ClosingFrame.Listed p) (cap : ByteArray) (I : Bytes)
    (W : OracleView.Words) (v : Ext) :
    let u := play p I W (Opening.phases p) (Sections.publicDigest p (circuitName p cap) I) (start W v)
    ∀ j, j < p.n → ∀ hj : j < u.alpha.length,
      (startState p cap I).elts ((layoutOf p).x + 24*j) = some u.alpha[j] := by
  let x := (layoutOf p).x
  obtain ⟨_, dig, _, _⟩ := Sections.claim_vals p (ClosingFrame.layout p hp) cap I
  apply transfer (envOf p cap false) I x p.n (openingSteps p) (claimState p cap I) []
    _ (by intro j _ h; cases h)
  change follows _ _ ((openingSteps p).flatMap (project p x (x + 24*p.n))) _ _ _
  rw [projected hp, dig]
  exact generated p I W x _ _ (start W v)

theorem coordinates_at {p : Plan} (hp : MultiPlan p) (cap : ByteArray) (I : Bytes)
    (W : OracleView.Words) (v : Ext) :
    let u := play p I W (Opening.phases p) (Sections.publicDigest p (circuitName p cap) I) (start W v)
    ∀ j, j < p.n → ∀ hj : j < u.alpha.length,
      (startState p cap I).elts ((layoutOf p).x + 24*j) = some u.alpha[j] := by
  obtain ⟨q, hq, he⟩ := hp
  exact coordinates_at_listed ⟨q, List.mem_append_right [plan6, plan7, plan8] hq, he⟩ cap I W v


/-- All calculation after the cells section leaves the four initial
constants and challenges in place. -/
private def above (stop : Nat) : Step → Bool
  | .op _ d .. | .round _ _ d .. | .word d .. | .number d .. | .copy d ..
  | .canon d .. | .challenge d | .eqTable d .. | .monomials d .. | .dot d ..
  | .shift _ d .. | .eqPowers d .. => decide (stop ≤ d)
  | .queries _ _ _ _ _ w sec => decide (safeQuery stop w sec)
  | .part .. => false
  | _ => true

private theorem fixed (E : Env) (I : Bytes) {stop z : Nat} (hz : z + 24 ≤ stop)
    (st : Step) (h : above stop st = true) (s : VSt) : (Step.val1 E I st s).elts z = s.elts z := by
  cases st <;> simp only [above, decide_eq_true_eq, Bool.false_eq_true] at h
  all_goals simp only [Step.val1]
  all_goals
    first
    | rfl
    | exact below_query _ _ _ h _ _ _ _ _ hz
    | (rw [VSt.put_far _ _ (.inl (Nat.le_trans hz h))] <;> rfl)
    | (rw [VSt.put_far _ _ (.inl (by omega)), VSt.put_far _ _ (.inl (Nat.le_trans hz h))] <;> rfl)
    | (rw [below_many _ _ _ _ _ (Nat.le_trans hz h)] <;> rfl)
    | (simp only [VSt.known, VSt.need_elts] <;> rw [ite_eq_right (by omega)])

private def aboveCall (stop : Nat) : Step → Bool
  | .part _ body => body.all (above stop)
  | st => above stop st

private theorem keep {stop z : Nat} {sv : Step → VSt → VSt} {f : Nat → Step → Bool}
    (_hz : z + 24 ≤ stop)
    (one : ∀ st, f stop st = true → ∀ s, (sv st s).elts z = s.elts z)
    (l : List Step) (pass : l.all (f stop) = true) (s : VSt) : (runS sv l s).elts z = s.elts z := by
  induction l generalizing s with
  | nil => rfl
  | cons st l ih =>
    rw [List.all_cons, Bool.and_eq_true] at pass
    rw [runS_cons, ih pass.2, one st pass.1]

private theorem call_fixed (E : Env) (I : Bytes) {stop z : Nat} (hz : z + 24 ≤ stop)
    (st : Step) (h : aboveCall stop st = true) (s : VSt) : (Step.val E I st s).elts z = s.elts z := by
  cases st with
  | part f body => exact keep (f := above) (sv := Step.val1 E I) hz (fixed E I hz) body h s
  | _ =>
    simp only [aboveCall] at h
    exact fixed E I hz _ h s

private def following (p : Plan) :=
  rowsL p (Front.start p) proofAt Front.claim (Front.rowN p) ++
  Front.hashSteps p ++ readsL p proofAt Front.claim (Front.rd p) (Front.readN p) ++
  wiresL p proofAt cellsN Front.claim (rowsR p (Front.rowN p)) (Front.ws p) (Front.wireN p) ++
  Sections.publicSteps p ++ Sections.claimSteps p ++ openingSteps p

set_option maxRecDepth 25000 in
set_option maxHeartbeats 1200000 in
private theorem frame {p : Plan} (hp : ClosingFrame.Listed p) :
    (following p).all (aboveCall (cellsN + 96)) = true := by
  obtain ⟨q, hq, he⟩ := hp
  rw [he]
  generalize p.cols = cols
  simp only [plans, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases cols with _ | ⟨a,b⟩ <;> kernel_rfl

theorem initial_at_listed {p : Plan} (hp : ClosingFrame.Listed p) (cap : ByteArray) (I : Bytes) :
    let t := startState p cap I
    t.elts cellsN = some CommRingOps.one ∧
    t.elts (cellsN + 48) = some (zetaC p (circuitName p cap) I) := by
  let name := circuitName p cap
  let E := envOf p cap false
  have split : ClosingFrame.throughOpening p name = cellsSteps p name ++ following p := by
    simp only [ClosingFrame.throughOpening, Sections.steps, Front.steps, following, List.append_assoc]
  obtain ⟨_, hk, _, hcap, fit, _⟩ := ClosingFrame.layout p hp
  have room : cellsN + 24 * cellsRooms p ≤ input := by
    unfold cellsN cellsRooms Plan.n
    have := RowsSpec.heap_eq
    have := RowsSpec.input_eq
    omega
  have vals := cells_vals (flat_val E I) p name cellsN (initV I)
    (runS (Step.val E I) (cellsSteps p name) (initV I))
    (by simp [name, circuitName]) hcap fit (Nat.le_refl _) room rfl
  have stable (z : Nat) (hz : z + 24 ≤ cellsN + 96) (s : VSt) :=
    keep (sv := Step.val E I) (f := aboveCall) hz (call_fixed E I hz) _ (frame hp) s
  have eq : startState p cap I = runV E I (ClosingFrame.throughOpening p name) (initV I) :=
    (ClosingFrame.prefix_run p hp cap I).symm
  dsimp only
  rw [eq, split, runV_eq, runS_append, stable cellsN (by omega), stable (cellsN + 48) (by omega), vals.one, natToRing_one]
  exact ⟨rfl, vals.zeta⟩

theorem initial_at {p : Plan} (hp : MultiPlan p) (cap : ByteArray) (I : Bytes) :
    let t := startState p cap I
    t.elts cellsN = some CommRingOps.one ∧
    t.elts (cellsN + 48) = some (zetaC p (circuitName p cap) I) := by
  obtain ⟨q, hq, he⟩ := hp
  exact initial_at_listed ⟨q, List.mem_append_right [plan6, plan7, plan8] hq, he⟩ cap I

#assert_std_axioms safe_of_followed_query coordinates_at_listed coordinates_at initial_at_listed initial_at

end SolanaLift.LastProof.OpeningRun.Weight
