-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceLedger
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccount
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceWallet

/-! A ledger projection of the emitted book. The projection does not use
a backend. A verifier using it for ordered execution still has to accept
the statement of the checked accounts, including its actual transaction
and slot. No assumption of collision freedom is needed to read the
claims and queries made by the book. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
  {E : Type} {ev : Dg → Dg → Backend E}

def Projected (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (root : Dg) : MessageStep := fun p claim next =>
  ((∃ (r : JoinedRun H Q mem sponge p claim next) (rows : List AccountRow),
    Selected H Q mem sponge root r.key (r.advice.getD 11 0#64) r.layout.ptr ∧
    SparseLifted mem sponge (r.advice.getD 0 0#64) r.machine.ret ∧
    r.Projection (CurveOk mem) rows) ∨ AssignStep H Q mem sponge (Called mem sponge 34) p claim next) ∨
  FailedStep H Q mem sponge p claim next

/-- From a successful run alone, before accepting any evidence. The list
runs from the actual first pointer to zero, has exactly the published count,
and determines the returned accumulator. Each account walk has the actual
program and wallet contracts, including the amount guard. -/
theorem sbpfEvidenceBook_projects (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    {a b fi ret fo : Word} {pre inst : Dg} (fuel : fi.toNat + 256 < 2^31)
    (der : BookSem sbpfEvidenceBook mem sponge
      ⟨24#64, a, b, fi, ret, fo, 0#64, pre.words ++ inst.words⟩) :
    Deployment H Q mem (initialRoot mem ret) ∧ Manifest mem sponge inst ∧
    0 < (mem (mem ret).2).1.toNat ∧ (mem (mem ret).2).1.toNat < 65 ∧
    ∃ claims, Messages (Projected H Q mem sponge (initialRoot mem ret)) (mem 0#64).2 claims ∧
      claims.length = (mem (mem ret).2).1.toNat ∧ ChainIn H Q pre claims ∧
      chainFrom H pre claims = recAt mem (mem ret).1 := by
  obtain ⟨deployment, manifest, pos, lim, count, messages⟩ :=
    sbpfEvidenceBook_sound hs hp rfl fuel der
  obtain ⟨claims, walk, len, asked, endAt⟩ := messages pos
  rw [count]
  refine ⟨deployment, manifest, pos, lim, claims, walk.strengthen ?_, len, asked, endAt⟩
  rintro p y next (success | failure)
  case inr => exact .inr failure
  rcases success with invocation | assignment
  case inr => exact .inl (.inr assignment)
  obtain ⟨r⟩ := invocation
  obtain ⟨rows, account⟩ := r.project (Curve := CurveOk)
    (account_provides hs hp program_provides curve_provides)
  exact .inl (.inl ⟨r, rows, r.selected manifest deployment, r.sparse manifest.tabs, account⟩)

/-- Close a single public statement with the discharges computed from
its account rows. The verifier obligation is for the exact ordered items. -/
theorem Public.batch {S : Nat → Word} (statement : Public sponge S)
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (refuse : ReadsRefusal H Q sponge ev)
    (assignRead : ReadsAssignment H Q sponge ev)
    (read : AcceptsRows H Q sponge CurveOk ev) :
    let inst := Fold.dgS S (Fold.nameWords + Fold.instAt)
    let root := Fold.dgS S (Fold.nameWords + (Fold.outsAt + 1))
    ∃ ds, Closing.ExecutionBatch H Q (ev inst root) inst
      (Fold.dgS S (Fold.nameWords + Fold.preAt)) (Fold.dgS S (Fold.nameWords + Fold.settledAt))
      (S (Fold.nameWords + Fold.outsAt)) ds :=
  statement.execution hs hp
    (read.reads (fun _ => account_provides hs hp program_provides curve_provides))
    assignRead refuse

theorem joinedAt_of_rows {Says : Dg → (Nat → Word) → Prop} {ns : List Dg}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (refuse : ReadsRefusal H Q sponge ev)
    (assignRead : ReadsAssignment H Q sponge ev)
    (read : AcceptsRows H Q sponge CurveOk ev)
    (slots : ∀ j name S, 5 < j → j < 8 → ns[j]? = some name → Says name S → Public sponge S) :
    Closing.JoinedAt H Q ev Says ns :=
  fun j name S lo hi atSlot said => (slots j name S lo hi atSlot said).batch hs hp refuse assignRead read

theorem joined_of_rows {be : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop} {ns : List Dg}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (refuse : ReadsRefusal H Q sponge (fun i _ => be i))
    (assignRead : ReadsAssignment H Q sponge (fun i _ => be i))
    (read : AcceptsRows H Q sponge CurveOk (fun i _ => be i))
    (slots : ∀ j name S, 5 < j → j < 8 → ns[j]? = some name → Says name S → Public sponge S) :
    Closing.Joined H Q be Says ns :=
  joinedAt_of_rows (ev := fun i _ => be i) hs hp refuse assignRead read slots

#assert_std_axioms sbpfEvidenceBook_projects Public.batch joinedAt_of_rows joined_of_rows

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
