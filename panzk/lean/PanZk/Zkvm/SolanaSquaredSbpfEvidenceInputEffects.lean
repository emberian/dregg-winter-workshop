-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCommon

/-! The ordered evidence item and the checks made by the receiver. Backend
acceptance is a premise of the Boolean check alone. The digest and its query
coverage are consequences of the claim chain. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

structure Effects (H : Comp) (Q : Asked) (tx : Dg) (slot : Word) (claim : Dg)
    (items : List EvItem) : Prop where
  eq : claim = chain H (evBlocks H tx slot feeW items)
  hashed : ∀ (E : Type) inst (e : Evidence E),
    (Discharge.evidence tx slot feeW items e).Hashed H Q inst
  ok : ∀ {E : Type} (be : Backend E) (ev : E), be.ordered (stOf tx slot feeW items) ev = true →
    Discharge.ok (H := H) be (.evidence tx slot feeW items (.ordered ev)) = true

theorem Effects.of_writes {H : Comp} {Q : Asked} {tx claim finish : Dg} {slot : Word}
    {writes : List EvItem}
    (start : ChainIn H Q Dg.zero [tx, Book.posted])
    (body : ChainIn H Q (chain H [tx, Book.posted]) (writes.flatMap (EvItem.blocks H tx)))
    (out : finish = chainFrom H (chain H [tx, Book.posted]) (writes.flatMap (EvItem.blocks H tx)))
    (asked : Q finish (evEnd feeW slot))
    (endEq : claim = H finish (evEnd feeW slot))
    (checked : ∀ x ∈ writes, EvItem.Hashed H Q tx x ∧ x.good = true)
    (distinct : ((writes.filterMap EvItem.write?).map (·.1)).Nodup) :
    Effects H Q tx slot claim (.posted :: writes) := by
  have list : evBlocks H tx slot feeW (.posted :: writes) =
      ([tx, Book.posted] ++ writes.flatMap (EvItem.blocks H tx)) ++ [evEnd feeW slot] := rfl
  have h : chainFrom H Dg.zero ([tx, Book.posted] ++ writes.flatMap (EvItem.blocks H tx)) =
      finish := by rw [chainFrom_append]; exact out.symm
  constructor
  · rw [list, chain, chainFrom_append, h]
    exact endEq
  · intro E inst e
    refine ⟨?_, by intros; contradiction, ?_⟩
    · change ChainIn H Q Dg.zero (evBlocks H tx slot feeW (.posted :: writes))
      rw [list, ChainIn.append, ChainIn.append, h]
      exact ⟨⟨start, body⟩, asked, trivial⟩
    · intro t s fee items ev eq
      cases eq
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact trivial
      exact (checked x hx).1
  · intro E be ev accepted
    simp only [Discharge.ok, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨distinct, ?_⟩, rfl⟩, accepted⟩
    rw [List.all_eq_true]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    exact (checked x hx).2

#assert_std_axioms Effects.of_writes

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
