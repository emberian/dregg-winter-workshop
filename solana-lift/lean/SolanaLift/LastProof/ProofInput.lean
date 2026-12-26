-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Sections
import SolanaLift.LastProof.OpenSpec

/-!
# The opening in the emitted verifier

Read the combined claim at the boundary of the actual opening. The generation
proof also covers plans with cuts between rounds. Such a cut records a step
offset and a room offset without changing a step or its arguments.
-/

namespace SolanaLift.LastProof.Sections

open SolanaLift.Asm
open Front (start claim rowN hashN readN wireN rd ws)
open Dsig.LastProof.Ext Dsig.Piop RowsSpec
open PanZk.Zkvm.LastProofSteps (pubOf)

set_option autoImplicit false

def claimSteps (p : Plan) : List Step :=
  OpenSpec.combineL claim (pubAt p) (OpenSpec.claimAddrs p (proofAt + capBytes p)
    (cellsAddr p + 144 * p.n) (rowsEnd p) (ws p + 96) (wiresAddr p + 24 * (p.nch + 1) * p.k)
    (pubAt p + 504) (hvAddr p) (colAddr p))

def openingSteps (p : Plan) : List Step :=
  OpenSpec.openL p proofAt proofAt rootTable.size claim (OpenSpec.layOf p (pubAt p + 528))

noncomputable def claimState (p : Plan) (cap : ByteArray) (I : Bytes) : VSt :=
  runV (envOf p cap false) I (claimSteps p) (publicState p cap I)

private theorem claimState_spec (p : Plan) (cap : ByteArray) (I : Bytes) :
    runS (Step.val (envOf p cap false) I) (claimSteps p) (publicState p cap I) = claimState p cap I :=
  (runV_eq _ _ _ _).symm

attribute [local irreducible] publicState claimState

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 5000 in
/-- The claim checked by the opening includes the public evaluation, each
proof message and both copies of the column value where present. -/
theorem claim_vals (p : Plan) (hp : Front.Layout p) (cap : ByteArray) (I : Bytes) :
    let c := Front.coins p (circuitName p cap) I
    (claimState p cap I).ok ∧ (claimState p cap I).dig = publicDigest p (circuitName p cap) I ∧
    (claimState p cap I).pool = proofAt + p.bytes ∧
    (claimState p cap I).elts claim = some (Dsig.LastProof.combine c.gamma
      (Dsig.LastProof.valuesH p.nch (pubOf (stmtOf I)) p.cols c (Front.sent p (circuitName p cap) I))) := by
  have a := public_inputs p hp cap I
  have v := public_vals p hp cap I
  obtain ⟨g, pub⟩ := public_evaluation p hp cap I
  have := heap_eq
  have := input_eq
  have hP : proofAt = input + 472 := rfl
  have hC : claim = heap + 128 + 96 := rfl
  have hN : claim + 24 ≤ pubAt p := by
    unfold pubAt wireN readN hashN rowN cellsRooms cellsN Plan.n
    omega
  have hin : input ≤ proofAt + capBytes p ∧ input ≤ cellsAddr p + 144 * p.n ∧
      input ≤ rowsEnd p ∧ input ≤ ws p + 96 ∧ input ≤ wiresAddr p + 24 * (p.nch + 1) * p.k ∧
      input ≤ hvAddr p ∧ input ≤ colAddr p := by
    unfold cellsAddr rowsEnd ws readsAddr wiresAddr colAddr hvAddr hashAddr
    omega
  obtain ⟨res, _, ok, _, dig, pool⟩ := OpenSpec.claim_vals (flat_val (envOf p cap false) I)
    p (pubOf (stmtOf I)) (Front.coins p (circuitName p cap) I) (Front.sent p (circuitName p cap) I)
    claim (pubAt p) (proofAt + capBytes p) (cellsAddr p + 144 * p.n) (rowsEnd p)
    (ws p + 96) (wiresAddr p + 24 * (p.nch + 1) * p.k) (pubAt p + 504) (hvAddr p) (colAddr p)
    (publicState p cap I) (claimState p cap I) (claimState_spec p cap I)
    (by unfold Room; omega) (.inr hN) (.inr (by omega)) hin g a.ood a.t
    (a.rows 12 (by decide)) (a.rows 13 (by decide)) (a.rows 14 (by decide)) (a.rows 15 (by decide))
    (a.rows 16 (by decide)) (a.rows 17 (by decide)) (a.rows 18 (by decide)) (a.rows 19 (by decide))
    (a.m 0 (by decide)) (a.m 1 (by decide)) (a.m 2 (by decide)) a.e pub a.hv a.col
  exact ⟨ok v.1, dig.trans v.2.dig, pool.trans a.pool, res⟩


/- Drop only the vector of recorded cuts when comparing the two runs. -/
namespace DropCuts

def clearCuts (b : Build) : Build := { b with cuts := #[] }

def Same {α : Type} (g g' : Gen α) : Prop :=
  ∀ b : Build, g'.run (clearCuts b) = ((g.run b).1, clearCuts (g.run b).2)

section
variable {α β : Type}

theorem same_pure {a : α} : Same (pure a) (pure a) := fun _ => rfl

theorem same_bind {x x' : Gen α} {f f' : α → Gen β} (h : Same x x') (k : ∀ a, Same (f a) (f' a)) :
    Same (x >>= f) (x' >>= f') := by
  intro b
  change (f' (x'.run (clearCuts b)).1).run (x'.run (clearCuts b)).2 = _
  rw [h]
  exact k _ _

theorem same_ite {c : Prop} [Decidable c] {x y x' y' : Gen α} (hx : Same x x') (hy : Same y y') :
    Same (if c then x else y) (if c then x' else y') := by
  split <;> assumption

theorem same_list {l : List α} {init : β} {f f' : α → β → Gen (ForInStep β)}
    (hf : ∀ x r, Same (f x r) (f' x r)) : Same (forIn l init f) (forIn l init f') := by
  induction l generalizing init with
  | nil => rw [List.forIn_nil, List.forIn_nil]; exact same_pure
  | cons a l ih =>
    rw [List.forIn_cons, List.forIn_cons]
    refine same_bind (hf _ _) fun s => ?_
    cases s
    · exact same_pure
    · exact ih

theorem same_range {r : Std.Legacy.Range} {init : β} {f f' : Nat → β → Gen (ForInStep β)}
    (hf : ∀ x s, Same (f x s) (f' x s)) : Same (forIn r init f) (forIn r init f') := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  exact same_list hf

theorem same_room {n : Nat} : Same (room n) (room n) := fun _ => rfl


theorem same_cutAt {p : Plan} {c : Cut} :
    Same (cutAt p c) (cutAt { p with cuts := [] } c) := by
  intro b
  unfold cutAt
  rw [show ({ p with cuts := [] } : Plan).cuts.contains c = false from rfl, ite_eq_right Bool.false_ne_true]
  split <;> rfl

theorem same_get_bind {f f' : Build → Gen α} (h : ∀ b, Same (f b) (f' (clearCuts b))) :
    Same ((get : Gen Build) >>= f) (get >>= f') := fun b => h b b

theorem same_put {s : Step} : Same (put s) (put s) := fun _ => rfl

theorem same_mark : Same mark mark := by
  unfold mark
  exact same_get_bind fun _ => same_ite same_put same_pure

theorem same_mulTo {d a b : Nat} : Same (mulTo d a b) (mulTo d a b) := by
  unfold mulTo
  exact same_ite same_put same_put

theorem same_drawTo {d : Nat} : Same (drawTo d) (drawTo d) :=
  same_bind same_put fun _ => same_put

end

open Lean Meta Elab Tactic in
/-- Prove one corresponding pair of generator actions, following `Placed.genMatch`
for patterns on the result of a previous bind. -/
elab "erase_cut_step" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  if t.isForall then evalTactic (← `(tactic| intro _)); return
  unless t.isAppOfArity ``Same 3 do throwError "expected Same"
  let x := (t.getArg! 1).headBeta
  let y := t.appArg!.headBeta
  let .const n _ := x.getAppFn | throwError "no rule for{indentExpr x}"
  if n == ``Bind.bind then
    if (x.getArg! 4).isAppOf ``MonadState.get || (x.getArg! 4).isAppOf ``MonadStateOf.get then
      evalTactic (← `(tactic| apply same_get_bind))
    else evalTactic (← `(tactic| apply same_bind))
  else if [``take, ``canonical, ``addTo, ``copyTo, ``challengeTo].contains n then
    evalTactic (← `(tactic| exact same_put))
  else if n == ``Pure.pure then evalTactic (← `(tactic| exact same_pure))
  else if n == ``ite then evalTactic (← `(tactic| apply same_ite))
  else if n == ``ForIn.forIn then
    if (x.getArg! 1).isConstOf ``Std.Legacy.Range then evalTactic (← `(tactic| apply same_range))
    else evalTactic (← `(tactic| apply same_list))
  else if (← isMatcher n) then
    match ← reduceMatcher? x, ← reduceMatcher? y with
    | .reduced x', .reduced y' =>
      let t' := mkApp3 (mkConst ``Same) (t.getArg! 0) x'.headBeta y'.headBeta
      replaceMainGoal [← g.replaceTargetDefEq t']
    | _, _ =>
      let some info ← getMatcherInfo? n | throwError "no matcher info"
      let d := x.getArg! (info.numParams + 1)
      if info.numDiscrs == 1 && d.isFVar then
        replaceMainGoal ((← g.cases d.fvarId!).map (·.mvarId)).toList
      else
        let (ids, g') ← g.generalize #[{expr := d}]
        replaceMainGoal ((← g'.cases ids[0]!).map (·.mvarId)).toList
  else
    let .str _ s := n | throwError "unexpected {n}"
    let rule := `SolanaLift.LastProof.Sections.DropCuts ++ Name.mkSimple ("same_" ++ s)
    evalTactic (← `(tactic| apply $(mkIdent rule)))


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem same_open (p : Plan) (pr cap₀ capAt claim : Nat) :
    Same (openingG p pr cap₀ capAt claim) (openingG { p with cuts := [] } pr cap₀ capAt claim) := by
  dsimp only [openingG]
  repeat' erase_cut_step

open OpenSpec in
set_option maxHeartbeats 800000 in
theorem openL_eq (p : Plan) (pr cap₀ capAt claim : Nat) (L : Lay) :
    openL { p with cuts := [] } pr cap₀ capAt claim L = openL p pr cap₀ capAt claim L := by
  have st : ∀ i, openSt { p with cuts := [] } pr cap₀ capAt L i = openSt p pr cap₀ capAt L i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => simp only [openSt, ih]; rfl
  have rounds : roundL { p with cuts := [] } pr cap₀ capAt claim L = roundL p pr cap₀ capAt claim L := by
    funext i
    simp only [roundL, st]
    rfl
  simp only [openL, rounds, finL, st]
  rfl

open OpenSpec in
/-- Cuts between rounds leave the opening's actual step sequence unchanged. -/
theorem openingG_steps (p : Plan) (pr cap₀ capAt claim N : Nat) (b : Build) (hb : b.next = N)
    (hm : b.marks = false) (ht : b.next ≤ b.top) :
    ((openingG p pr cap₀ capAt claim).run b).2.steps.toList =
      b.steps.toList ++ openL p pr cap₀ capAt claim (layOf p N) := by
  let q : Plan := { p with cuts := [] }
  have h := (openingG_makes q pr cap₀ capAt claim N (by intro i; rfl) (clearCuts b) hb hm ht).2.steps
  rw [same_open p pr cap₀ capAt claim b] at h
  rw [← openL_eq]
  exact h

end DropCuts

private def throughOpen (p : Plan) (name : List UInt64) (capAt : Nat) : Gen Opened := do
  let (s, claim, _, t1) ← cellsPart p name
  mark
  let (xi, powers, _, b128, b256, r) ← rowsG p s proofAt claim
  mark
  let _ ← hashPart p s.one s.naught claim
  mark
  readsPart p proofAt claim (rd p)
  wiresPart p proofAt s.one claim r (ws p)
  let (gamma, pub) ← pubG xi powers b128 b256
  mark
  combineTo claim gamma (OpenSpec.claimAddrs p s.ood t1 (rowsEnd p) (ws p + 96)
    (wiresAddr p + 24 * (p.nch + 1) * p.k) pub (hvAddr p) (colAddr p))
  openingG p proofAt proofAt capAt claim

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem throughOpen_begins (p : Plan) (name : List UInt64) (capAt : Nat) :
    Begins (throughOpen p name capAt) (mainG p name capAt) := by
  dsimp only [throughOpen, mainG, cellsPart, rowsG, hashPart, readsPart, wiresPart, pubG,
    OpenSpec.claimAddrs, rd, rowsEnd, ws, readsAddr, wiresAddr, colAddr, hvAddr, hashAddr, proofAt]
  apply nested
  intro s
  apply nested
  intro c
  apply nested
  intro _
  apply nested
  rintro ⟨z, t⟩
  apply result
  dsimp only
  repeat' first
    | ((with_reducible apply nested); intro)
    | ((with_reducible apply result); try dsimp only)
    | ((with_reducible apply common); intro)
    | (with_reducible apply optional)
  all_goals
    with_reducible apply initial
    intro _ l
    keeps (stable p l)
    all_goals with_reducible exact part

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
private theorem made_open (p : Plan) (name : List UInt64) (hk : p.nch ≤ 12) :
    wpG (throughOpen p name rootTable.size)
      (fun _ b => b.steps.toList = steps p name ++ claimSteps p ++ openingSteps p)
      { marks := false, partsAt := fParts p } := by
  have hk' : p.k ≤ 19 := by unfold Plan.nch at hk; omega
  have hC : cellsN = 12884902016 := rfl
  have hI : input = 17179869184 := rfl
  have hP : proofAt = input + 472 := rfl
  have hA : rowN p = cellsN + 24 * (2 * (11 + p.k) + 14) := rfl
  have hB : hashN p = rowN p + 24 * (2 * p.k + 89) := rfl
  have hD : readN p = hashN p + 24 * (11 + p.k + 14) := rfl
  have hE : wireN p = readN p + 24 * (p.k + 9) := rfl
  have hF : pubAt p = wireN p + 24 * (p.k + 9) := rfl
  unfold throughOpen
  rw [wpG_bind]
  refine Makes.wpG (cellsPart_makes p name) rfl rfl (Nat.le_refl _) fun b₁ g₁ => ?_
  have n₁ : b₁.next = rowN p := g₁.next
  have m₁ : b₁.marks = false := g₁.marks
  dsimp only
  rw [wpG_bind, wpG_mark, m₁, ite_eq_right Bool.false_ne_true, wpG_bind]
  refine Makes.wpG (rowsG_makes false p (start p) proofAt claim (rowN p)
    (by change cellsN + 72 + 24 ≤ _; omega) (by change hashN p ≤ _; omega)) n₁ m₁ (below_top g₁) fun b₂ g₂ => ?_
  have n₂ : b₂.next = hashN p := by rw [g₂.next, n₁]; rfl
  have m₂ : b₂.marks = false := g₂.marks.trans m₁
  dsimp only
  rw [wpG_bind, wpG_mark, m₂, ite_eq_right Bool.false_ne_true, wpG_bind]
  have hr : b₂.next + 24 * hashRooms p ≤ input := by
    unfold hashRooms bodyRooms Plan.n; omega
  refine hash_wp (p := p) (by change cellsN + 24 ≤ b₂.next; omega) hr m₂ (below_top g₂) fun b₃ g₃ => ?_
  have n₃ : b₃.next = readN p := by rw [g₃.next, n₂]; rfl
  have m₃ : b₃.marks = false := g₃.marks.trans m₂
  have t₃ : b₃.next ≤ b₃.top := by rw [g₃.next, g₃.top]; unfold hashRooms; omega
  rw [wpG_bind, wpG_mark, m₃, ite_eq_right Bool.false_ne_true, wpG_bind]
  refine Makes.wpG (readsPart_makes p proofAt claim (rd p) (readN p) (by unfold claim; omega))
    n₃ m₃ t₃ fun b₄ g₄ => ?_
  have n₄ : b₄.next = wireN p := by rw [g₄.next, n₃]; rfl
  have m₄ : b₄.marks = false := g₄.marks.trans m₃
  rw [wpG_bind]
  refine Makes.wpG (wiresPart_makes p proofAt cellsN claim (rowsR p (rowN p)) (ws p) (wireN p)
    (by unfold claim; omega) (by change pubAt p ≤ _; omega)) n₄ m₄ (below_top g₄) fun b₅ g₅ => ?_
  have n₅ : b₅.next = pubAt p := by rw [g₅.next, n₄]; rfl
  rw [wpG_bind]
  refine Makes.wpG (pubG_makes false _ _ _ _ (pubAt p)) n₅ (g₅.marks.trans m₄) (below_top g₅) fun b₆ g₆ => ?_
  have n₆ : b₆.next = pubAt p + 528 := by rw [g₆.next, n₅]
  have m₆ : b₆.marks = false := g₆.marks.trans (g₅.marks.trans m₄)
  dsimp only
  rw [wpG_bind, wpG_mark, m₆, ite_eq_right Bool.false_ne_true, wpG_bind]
  refine Makes.wpG (OpenSpec.claim_makes false (pubAt p + 528) p claim (pubAt p) _ _ _ _ _ _ _ _
    (by unfold claim; omega)) n₆ m₆ (below_top g₆) fun b₇ g₇ => ?_
  have n₇ : b₇.next = pubAt p + 528 := by rw [g₇.next, n₆]
  simp only [wpG]
  rw [DropCuts.openingG_steps p proofAt proofAt rootTable.size (cellsN + 96) (pubAt p + 528) b₇ n₇
    (g₇.marks.trans m₆) (below_top g₇)]
  rw [g₇.steps, g₆.steps, g₅.steps, g₄.steps, g₃.steps, g₂.steps, g₁.steps,
    g₂.partsAt, g₁.partsAt, g₂.parts, g₁.parts, n₂]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
private theorem generated_open (p : Plan) (cap : ByteArray) :
    ∃ tail, mainSteps p cap false =
      ((throughOpen p (circuitName p cap) rootTable.size).run { marks := false, partsAt := fParts p }).2.steps.toList ++ tail := by
  have h := (throughOpen_begins p (circuitName p cap) rootTable.size).run { marks := false, partsAt := fParts p }
  unfold mainSteps built
  unfold Retained at h
  exact h

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
/-- The very same prefix contains the claim and every step of the opening,
including the queries on both sides of any cuts. -/
theorem opening_prefix (p : Plan) (cap : ByteArray) (hk : p.nch ≤ 12) :
    ∃ tail, mainSteps p cap false =
      steps p (circuitName p cap) ++ claimSteps p ++ openingSteps p ++ tail := by
  have h := generated_open p cap
  have e := made_open p (circuitName p cap) hk
  simp only [wpG] at e
  rw [e] at h
  exact h

/-- The value state supplying the opening is reached by the actual verifier. -/
theorem claimState_eq (p : Plan) (cap : ByteArray) (I : Bytes) (hk : p.nch ≤ 12) :
    claimState p cap I = runV (envOf p cap false) I
      ((mainSteps p cap false).take (steps p (circuitName p cap) ++ claimSteps p).length) (initV I) := by
  obtain ⟨tail, h⟩ := opening_prefix p cap hk
  rw [List.append_assoc] at h
  unfold claimState publicState
  rw [h, List.take_left, List.append_assoc, List.take_left]
  simp only [runV_eq, runS_append]

/-- What the emitted verifier actually opens. In particular the identifier
and the statement are taken from the same run that produced this claim. -/
theorem actual_claim_before_opening (p : Plan) (hp : Front.Layout p) (cap : ByteArray) (I : Bytes) :
    let c := Front.coins p (circuitName p cap) I
    (runV (envOf p cap false) I
      ((mainSteps p cap false).take (steps p (circuitName p cap) ++ claimSteps p).length) (initV I)).elts claim =
      some (Dsig.LastProof.combine c.gamma
        (Dsig.LastProof.valuesH p.nch (pubOf (stmtOf I)) p.cols c (Front.sent p (circuitName p cap) I))) := by
  rw [← claimState_eq p cap I hp.2.2.1]
  exact (claim_vals p hp cap I).2.2.2

/-- A different claimed evaluation cannot be substituted at the opening
boundary of a production run, even when the plan records round cuts. -/
#tooth wrong_opening_claim : ∀ (p : Plan), Front.Layout p → ∀ (cap : ByteArray) (I : Bytes) (alt : Ext),
    let c := Front.coins p (circuitName p cap) I
    alt ≠ Dsig.LastProof.combine c.gamma
      (Dsig.LastProof.valuesH p.nch (pubOf (stmtOf I)) p.cols c (Front.sent p (circuitName p cap) I)) →
    (runV (envOf p cap false) I
      ((mainSteps p cap false).take (steps p (circuitName p cap) ++ claimSteps p).length) (initV I)).elts claim ≠ some alt := by
  intro p hp cap I alt
  dsimp only
  intro hne h
  exact hne (Option.some.inj (h.symm.trans (actual_claim_before_opening p hp cap I)))

#assert_std_axioms SolanaLift.LastProof.Sections.wrong_opening_claim
  SolanaLift.LastProof.Sections.actual_claim_before_opening
  SolanaLift.LastProof.Sections.opening_prefix SolanaLift.LastProof.Sections.claim_vals
  SolanaLift.LastProof.Sections.claimState_eq SolanaLift.LastProof.Sections.DropCuts.openingG_steps

end SolanaLift.LastProof.Sections
