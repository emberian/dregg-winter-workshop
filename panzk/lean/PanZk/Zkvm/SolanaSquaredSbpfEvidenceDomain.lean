-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceSound

/-! A receiver may handle only a subset of the executions the book can
prove. Its extra premises belong to the messages of the particular
public proof it reads. For example, a receiver for an empty call tape
must not require every possible proof to have an empty tape. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold (dgS nameWords preAt instAt settledAt outsAt)

set_option autoImplicit false

abbrev Domain (H : Comp) (Q : Asked) (sponge : SpongeRel) :=
  ∀ (mem : Heap) (_inst _root : Dg) (p : Word) (claim : Dg) (next : Word),
    JoinedRun H Q mem sponge p claim next → List AccountRow → Prop

/-- An occurrence in a given chain. Both the prefix and the suffix are
checked by the same relation. The occurrence specifies the claim, its
pointer and its exact successor. -/
inductive MessageVisit (step : MessageStep) (p : Word) (claim : Dg) (next : Word) :
    Word → List Dg → Prop where
  | here {ys : List Dg} : step p claim next → Messages step next ys →
      MessageVisit step p claim next p (claim :: ys)
  | later {q r : Word} {y : Dg} {ys : List Dg} : step q y r →
      MessageVisit step p claim next r ys → MessageVisit step p claim next q (y :: ys)

theorem Messages.visits {step : MessageStep} {first : Word} {claims : List Dg}
    (walk : Messages step first claims) :
    Messages (fun p y q => MessageVisit step p y q first claims ∧ step p y q) first claims := by
  induction walk with
  | done => exact .done
  | cons check rest ih =>
    refine .cons ⟨.here check rest, check⟩ (ih.strengthen ?_)
    rintro p y q ⟨inside, actual⟩
    exact ⟨.later check inside, actual⟩

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}
  {D : Domain H Q sponge} {E : Type} {ev : Dg → Dg → Backend E}

/-- The same public fields as `Public`, plus inputs for a receiver of
successful invocations. Supply the interpretation only for a visit in
a verified walk with this count, these queries and this final digest.
Use `Public.batch` for a batch containing other message kinds. -/
def PublicIn (domain : Domain H Q sponge) (S : Nat → Word) : Prop :=
  let inst := dgS S (nameWords + instAt)
  let root := dgS S (nameWords + (outsAt + 1))
  ∃ (mem : Heap) (a b ret : Word),
    Called mem sponge 24 a b ((dgS S (nameWords + preAt)).words ++ inst.words) ret ∧
    recAt mem (mem ret).1 = dgS S (nameWords + settledAt) ∧
    (mem (mem ret).2).1 = S (nameWords + outsAt) ∧ initialRoot mem ret = root ∧
    ∀ claims : List Dg, claims.length = (mem (mem ret).2).1.toNat →
      ChainIn H Q (dgS S (nameWords + preAt)) claims →
      chainFrom H (dgS S (nameWords + preAt)) claims = recAt mem (mem ret).1 →
      ∀ p y q, MessageVisit (Projected H Q mem sponge root) p y q (mem 0#64).2 claims →
        (heapWords mem p 9).getD 17 0#64 = 0#64 ∧
        (¬ AssignStep H Q mem sponge (Called mem sponge 34) p y q) ∧
        ∀ (r : JoinedRun H Q mem sponge p y q) rows,
          Selected H Q mem sponge root r.key (r.advice.getD 11 0#64) r.layout.ptr →
          SparseLifted mem sponge (r.advice.getD 0 0#64) r.machine.ret →
          r.Projection (CurveOk mem) rows → domain mem inst root p y q r rows

theorem PublicIn.publicStatement {S : Nat → Word} (h : PublicIn D S) : Public sponge S := by
  obtain ⟨m, a, b, ret, call, post, count, root, _⟩ := h
  exact ⟨m, a, b, ret, call, post, count, root⟩

def AcceptsIn (domain : Domain H Q sponge) (backend : Dg → Dg → Backend E) : Prop :=
  ∀ (m : Heap) (inst root : Dg) (p : Word) (claim : Dg) (next : Word)
    (r : JoinedRun H Q m sponge p claim next) (rows : List AccountRow),
    Deployment H Q m root → Manifest m sponge inst →
    Selected H Q m sponge root r.key (r.advice.getD 11 0#64) r.layout.ptr →
    SparseLifted m sponge (r.advice.getD 0 0#64) r.machine.ret →
    r.Projection (CurveOk m) rows → domain m inst root p claim next r rows →
    ∃ proof, (backend inst root).ordered (stOf r.tx r.slot feeW (.posted :: rows.flatMap AccountRow.items)) proof = true

/-- Apply the receiver at each visited message, preserving the exact
order and multiplicity of the published claims. -/
theorem PublicIn.batch {S : Nat → Word} (statement : PublicIn D S)
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (read : AcceptsIn D ev) :
    let inst := dgS S (nameWords + instAt)
    let root := dgS S (nameWords + (outsAt + 1))
    ∃ ds, Closing.EvidenceBatch H Q (ev inst root) inst
      (dgS S (nameWords + preAt)) (dgS S (nameWords + settledAt))
      (S (nameWords + outsAt)) ds := by
  obtain ⟨m, a, b, ret, ⟨fi, fo, der, fuel⟩, post, count, root, domain⟩ := statement
  obtain ⟨deployed, manifest, pos, lim, claims, walk, len, asks, endAt⟩ :=
    sbpfEvidenceBook_projects hs hp fuel der
  dsimp only
  rw [← root] at domain
  rw [← root, ← post, ← count]
  obtain ⟨ds, size, kinds, ok, hashed, eq⟩ := walk.visits.discharges
    (H := H) (Q := Q) (inst := dgS S (nameWords + instAt))
    (be := ev (dgS S (nameWords + instAt)) (initialRoot m ret)) (by
      rintro p y q ⟨visit, step⟩
      obtain ⟨zero, noAssign, inputs⟩ := domain claims len asks endAt p y q visit
      have success := Or.resolve_right step (by
        rintro ⟨failed⟩
        obtain ⟨_, _, _, _, _, _, positive, _⟩ := failed.effects.refusal.failed
        rw [failed.read, zero] at positive
        exact (Nat.lt_irrefl 0) positive)
      obtain ⟨r, rows, selected, sparse, projected⟩ := Or.resolve_right success noAssign
      obtain ⟨proof, accepted⟩ := read m _ _ p y q r rows deployed manifest selected sparse projected
        (inputs r rows selected sparse projected)
      exact projected.effects.held accepted)
  exact ⟨ds, pos, lim, size.trans len, kinds, ok, hashed, by rw [eq]; exact asks, by rw [eq]; exact endAt⟩

theorem joinedAt_in {Says : Dg → (Nat → Word) → Prop} {ns : List Dg}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (read : AcceptsIn D ev)
    (slots : ∀ j name S, 5 < j → j < 8 → ns[j]? = some name → Says name S → PublicIn D S) :
    Closing.JoinedAt H Q ev Says ns :=
  fun j name S lo hi key said =>
    let ⟨ds, batch⟩ := (slots j name S lo hi key said).batch hs hp read
    ⟨ds, .inl batch⟩

#assert_std_axioms PublicIn.publicStatement PublicIn.batch joinedAt_in

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
