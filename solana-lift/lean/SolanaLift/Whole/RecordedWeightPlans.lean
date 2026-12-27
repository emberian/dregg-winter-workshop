-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedWeightBodyStep
import SolanaLift.Whole.RecordedWeightBatches
import SolanaLift.LastProof.OpeningAccepted
import SolanaLift.LastProof.CutTrace

/-!
# Static plan definitions for matching emitted closing steps

Mirrors `weightBodyG` onto `CutTrace.Fast` (linear-time reversed list steps
instead of quadratic `Array.push` in the kernel) and shares `openedOf`,
`bAtOf`, `bodySteps`, `fastBodySteps`, `closeBodyL`, and `fastPair` with
`RecordedWeightEmit{A,B,C,D}` and `RecordedWeightMain`.
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open SolanaLift.SolanaSquared.Whole (primitiveSteps)
open SolanaLift.LastProof.OpenSpec (threesOf cubeL batchL noBatch roomOf oodAt gAt)
open SolanaLift.LastProof.CutTrace

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

section MirrorWeightBody
open Lean Elab Command in
local elab "mirror_weight_body" : command => do
  let parent := `SolanaLift.LastProof
  let ns := `SolanaLift.LastProof.CutTrace.Fast
  let old := `SolanaLift.LastProof.OpeningRun.Weight.weightBodyG
  let newName := `SolanaLift.LastProof.OpeningRun.Weight.fastWeightBodyG
  let env ← getEnv
  let some (.defnInfo d) := env.find? old | throwError "missing {old}"
  let value := d.value.replace fun e =>
    if e.isAppOf ``MonadState.get || e.isAppOf ``MonadStateOf.get then some (mkConst ``Fast.get)
    else match e with
    | .const n us =>
      let n' := n.replacePrefix parent ns
      if parent.isPrefixOf n && env.contains n' then some (mkConst n' us) else none
    | _ => none
  liftTermElabM do addDecl <| .defnDecl { d with name := newName, value }
  let lhs := mkIdent old
  let rhs := mkIdent newName
  let th := mkIdent (Name.mkSimple "same_weightBodyG")
  elabCommand (← `(theorem $th : ∀ p o, Same ($lhs p o) ($rhs p o) := by
    intro p o
    unfold $lhs $rhs
    try dsimp only
    repeat' same_step
    all_goals split <;> repeat' same_step
    all_goals same_step))

set_option maxHeartbeats 2000000 in
mirror_weight_body
end MirrorWeightBody

/-- Exact `Opened` record produced by `openingG` at the start of `weightBodyG`. -/
def openedOf (p : Plan) : Opened :=
  let L := layoutOf p
  { x := L.x
    sent := Sections.EndCheck.sent p
    batches := (List.range (p.rounds.length - 1)).map fun i =>
      ⟨gAt p L i, oodAt p L i, roomOf p L i, (p.rounds[i]!).t, p.bound (i + 1)⟩
    queries := []
    spare := (L.table, (L.rooms - L.table) / 24) }

def bAtOf (p : Plan) : Nat := Sections.EndCheck.sent p + 24

/-- Flattened steps of `weightBodyG p (openedOf p)`. -/
def bodySteps (p : Plan) : List Step :=
  primitiveSteps ((weightBodyG p (openedOf p)).run { next := bAtOf p, marks := false, partsAt := fParts p }).2.steps.toList

/-- Linear-time kernel mirror of `bodySteps p`. -/
noncomputable def fastBodySteps (p : Plan) : List Step :=
  primitiveSteps (CutTrace.rev ((fastWeightBodyG p (openedOf p)).run { next := bAtOf p, marks := false, partsAt := fParts p }).2).steps.toList

section BodyFastEq
attribute [local irreducible] weightBodyG fastWeightBodyG

theorem bodySteps_eq_fastBodySteps (p : Plan) : bodySteps p = fastBodySteps p := by
  unfold bodySteps fastBodySteps
  let b0 : Build := { next := bAtOf p, marks := false, partsAt := fParts p }
  have h := same_weightBodyG p (openedOf p) b0
  rw [show CutTrace.rev b0 = b0 by rfl] at h
  have h2 := congrArg Prod.snd h
  change primitiveSteps ((weightBodyG p (openedOf p)).run b0).2.steps.toList =
    primitiveSteps (CutTrace.rev ((fastWeightBodyG p (openedOf p)).run b0).2).steps.toList
  rw [h2, CutTrace.rev_rev]

end BodyFastEq

/-- Closing cubes and batches steps (without the final 3 check steps). -/
def closeBodyL (p : Plan) (B : Nat) : List Step :=
  let o := openedOf p
  let N := closeN p B
  let w := B + 48 * p.n + 24 * 13
  (List.range (threesOf p)).flatMap (fun j => cubeL p B N (N + 24 * (8 * threesOf p) + 24 * 4 * j) j) ++
  (List.range o.batches.length).flatMap (fun j => batchL p (cellsN + 24) cellsN B w N (o.batches.getD j noBatch)
    (N + 24 * (8 * threesOf p) + 24 * (4 * threesOf p) + 24 * 6 * j))

/-- Single-pass kernel reduction returning both the emitted closing steps and `ends`. -/
noncomputable def fastPair (p : Plan) (name : List UInt64) : List Step × Nat :=
  let r := (CutTrace.Fast.mainG p name rootTable.size).run { marks := false, partsAt := fParts p }
  let l := (CutTrace.rev r.2).steps.toList
  (primitiveSteps ((l.take (l.length - 3)).drop (ClosingFrame.throughOpening p name).length), r.1.2)

def withCols (q : Plan) (a b : Nat) : Plan := { q with cols := some (a, b) }

theorem program_eq_fastPair (p : Plan) (cap : ByteArray) :
    program p cap = (fastPair p (circuitName p cap)).1 := by
  unfold program ClosingFrame.between Sections.beforeLast mainSteps
  rw [CutTrace.build_eq]
  unfold CutTrace.build fastPair
  dsimp only

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.same_weightBodyG
  SolanaLift.LastProof.OpeningRun.Weight.bodySteps_eq_fastBodySteps
  SolanaLift.LastProof.OpeningRun.Weight.program_eq_fastPair
