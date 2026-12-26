-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Machine

/-!
# Read the generator's steps in the kernel

Reducing a long sequence of `Array.push` operations in the kernel costs
quadratic space. For the cut checks alone, cons onto a reversed list and
reverse once on exit. `Same` relates this interpretation to the emitter at
every bind, including function bodies. The code, cuts and addresses agree.
-/

namespace SolanaLift.LastProof.CutTrace

set_option autoImplicit false

def rev (b : Build) : Build := { b with steps := b.steps.toList.reverse.toArray }

@[simp] theorem rev_rev (b : Build) : rev (rev b) = b := by simp [rev]

def Same {α : Type} (g g' : Gen α) : Prop :=
  ∀ b : Build, g'.run (rev b) = ((g.run b).1, rev (g.run b).2)

section
variable {α β : Type}

theorem same_pure {a : α} : Same (pure a) (pure a) := fun _ => rfl

theorem same_bind {x x' : Gen α} {f f' : α → Gen β} (h : Same x x') (k : ∀ a, Same (f a) (f' a)) :
    Same (x >>= f) (x' >>= f') := by
  intro b
  change (f' (x'.run (rev b)).1).run (x'.run (rev b)).2 = _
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

theorem same_cutAt {p : Plan} {c : Cut} : Same (cutAt p c) (cutAt p c) := by
  intro b
  unfold cutAt
  split
  · have e : (rev b).steps.size = b.steps.size := by simp [rev]
    change ((), { rev b with cuts := b.cuts.push ((rev b).steps.size, b.next) }) = _
    rw [e]
    rfl
  · rfl

theorem same_withRooms {g g' : Gen α} (h : Same g g') : Same (withRooms g) (withRooms g') := by
  intro b
  change ((g'.run (rev b)).1, { (g'.run (rev b)).2 with next := b.next }) = _
  rw [h]
  rfl

theorem same_withRoomsAt {g g' : Gen α} {a n : Nat} (h : Same g g') :
    Same (withRoomsAt a n g) (withRoomsAt a n g') := by
  intro b
  unfold withRoomsAt
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  have e : { rev b with next := a } = rev { b with next := a } := rfl
  rw [e, h]
  rcases he : g.run { b with next := a } with ⟨x, t⟩
  dsimp only
  simp only [show (rev t).next = t.next by rfl]
  split
  · rfl
  · exact same_withRooms h b

end

namespace Fast

def put (s : Step) : Gen Unit := modify fun b => { b with steps := (s :: b.steps.toList).toArray }

def get : Gen Build := fun b => (rev b, b)

/-- Delay the conditional on operand order until an operand is inspected. -/
def mulTo (d a b : Nat) : Gen Unit :=
  put (.op .mul d (if d = b then b else a) (if d = b then a else b))

def inFunction {α : Type} (g : Gen α) : Gen α := fun b =>
  let (x, t) := g.run { b with steps := #[] }
  let body := t.steps.toList.reverse
  (x, { t with
    steps := (Step.part (t.partsAt + t.parts.size) body :: b.steps.toList).toArray
    parts := t.parts.push (.all (body.map Step.code)) })

end Fast

theorem same_put {s : Step} : Same (put s) (Fast.put s) := by
  intro b
  change ((), { rev b with steps := (s :: (rev b).steps.toList).toArray }) =
    ((), rev { b with steps := b.steps.push s })
  simp [rev]

theorem same_get : Same get Fast.get := by
  intro b
  change (rev (rev b), rev b) = (b, rev b)
  rw [rev_rev]

theorem same_mulTo {d a b : Nat} : Same (mulTo d a b) (Fast.mulTo d a b) := by
  unfold mulTo Fast.mulTo
  split <;> exact same_put

theorem same_inFunction {α : Type} {g g' : Gen α} (h : Same g g') :
    Same (inFunction g) (Fast.inFunction g') := by
  intro b
  change Fast.inFunction g' (rev b) = ((g.run { b with steps := #[] }).1,
    rev (let t := (g.run { b with steps := #[] }).2
         { t with steps := b.steps.push (.part (t.partsAt + t.parts.size) t.steps.toList)
                  parts := t.parts.push (.all (t.steps.toList.map Step.code)) }))
  unfold Fast.inFunction
  have e : { rev b with steps := #[] } = rev { b with steps := #[] } := rfl
  rw [e, h]
  simp [rev]

def Fast.mark : Gen Unit := do if (← Fast.get).marks then Fast.put .mark

theorem same_mark : Same mark Fast.mark := by
  unfold mark Fast.mark
  exact same_bind same_get fun _ => same_ite same_put same_pure

open Lean Meta Elab Tactic in
/-- Prove one corresponding pair of generator actions, following `Placed.genMatch`
for patterns on the result of a previous bind. -/
elab "same_step" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  if t.isForall then evalTactic (← `(tactic| intro _)); return
  unless t.isAppOfArity ``Same 3 do throwError "expected Same"
  let x := (t.getArg! 1).headBeta
  let y := t.appArg!.headBeta
  let .const n _ := x.getAppFn | throwError "no rule for{indentExpr x}"
  if n == ``Bind.bind then evalTactic (← `(tactic| apply same_bind))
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
    let rule := `SolanaLift.LastProof.CutTrace ++ Name.mkSimple ("same_" ++ s)
    evalTactic (← `(tactic| apply $(mkIdent rule)))

open Lean Elab Command in
/-- Repeat a generator with the reversed operations, and prove it equivalent.
Only the theorem, checked by the kernel, is used to reason about the emitter. -/
elab "mirror_gen " f:ident : command => do
  let parent := `SolanaLift.LastProof
  let ns := `SolanaLift.LastProof.CutTrace.Fast
  let old := parent ++ f.getId
  let env ← getEnv
  let some (.defnInfo d) := env.find? old | throwErrorAt f "missing {old}"
  let value := d.value.replace fun e =>
    if e.isAppOf ``MonadState.get || e.isAppOf ``MonadStateOf.get then some (mkConst ``Fast.get)
    else match e with
    | .const n us =>
      let n' := n.replacePrefix parent ns
      if parent.isPrefixOf n && env.contains n' then some (mkConst n' us) else none
    | _ => none
  let newName := ns ++ f.getId
  liftTermElabM do addDecl <| .defnDecl { d with name := newName, value }
  let mut args := #[]
  let mut ty := d.type
  while ty.isForall do
    args := args.push (mkIdent (Name.mkSimple s!"x{args.size}"))
    ty := ty.bindingBody!
  let lhs := mkIdent old
  let rhs := mkIdent newName
  let th := mkIdent (Name.mkSimple ("same_" ++ f.getId.toString))
  elabCommand (← `(theorem $th : ∀ $args:ident*, Same ($lhs $args*) ($rhs $args*) := by
    intro $args:ident*
    unfold $lhs $rhs
    try dsimp only
    repeat' same_step
    all_goals split <;> repeat' same_step
    all_goals same_step))

set_option maxHeartbeats 4000000

mirror_gen addTo
mirror_gen subTo
mirror_gen fMulNew
mirror_gen fAddNew
mirror_gen fSubNew
mirror_gen constant
mirror_gen copyTo
mirror_gen same
mirror_gen take
mirror_gen canonical
mirror_gen challengeTo
mirror_gen drawTo
mirror_gen eqOf
mirror_gen eqPowersExt
mirror_gen startG
mirror_gen combineTo
mirror_gen roundsG
mirror_gen cellsG
mirror_gen openingG
mirror_gen pairsG
mirror_gen closingG
mirror_gen mulAddTo
mirror_gen eqTableNew
mirror_gen comb3New
mirror_gen xorNew
mirror_gen chiNew
mirror_gen hashPubsG
mirror_gen hashFormG
mirror_gen shiftTableG
mirror_gen shiftTo
mirror_gen dotNew
mirror_gen hashWeightsG
mirror_gen mainG

/-- A linear-time expression for the emitter's build, with the original
steps in forward order and identical cut markers. -/
noncomputable def build (p : Plan) (cap : ByteArray) : Build :=
  rev ((Fast.mainG p (circuitName p cap) rootTable.size).run { marks := false, partsAt := fParts p }).2

theorem build_eq (p : Plan) (cap : ByteArray) : (built p cap false).2 = build p cap := by
  have h := same_mainG p (circuitName p cap) rootTable.size { marks := false, partsAt := fParts p }
  unfold built build
  rw [show rev { marks := false, partsAt := fParts p } = { marks := false, partsAt := fParts p } by rfl] at h
  rw [h]
  exact (rev_rev _).symm

#assert_std_axioms SolanaLift.LastProof.CutTrace.build_eq

end SolanaLift.LastProof.CutTrace
