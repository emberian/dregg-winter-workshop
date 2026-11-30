import PanZk.HolMeta.LinkChain
import PanZk.HolMeta.Clean
import PanZk.HolMeta.TypeDefSat

/-!
Type definitions are inhabited by their recorded witness.

`defineTypeOp` is given an existence theorem `|- p w`, and the recorded
type definition now carries it: `DefOk` requires `p w` to be derivable from
the axioms and definitions that theorem recorded. `tdefInh_of_sat`: when
that theorem holds in a model at every instance, the predicate is
inhabited at every instance, by the value of `w`. `sat_defOk`: every
recorded definition holds in the model of definitions once the axioms its
existence theorems recorded do, by induction on `DefOk`, which follows the
nesting of definitions inside existence theorems.

`checkText_tdModel_axs` is `checkText_tdModel` without its inhabitedness
hypothesis: it assumes only the recorded axioms, including those of the
existence theorems (`defsAxs`).
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory

theorem wt_app_inv {Γ : List HolType} {i : Nat} {f x : Term} {c T : HolType}
    (wt : Wt Γ (.mk i (.app f x c)) T) :
    ∃ (dom : HolType) (iArr : Nat), Nonempty (Wt Γ f (arrowAt iArr dom c)) ∧ Nonempty (Wt Γ x dom) := by
  cases wt with
  | app _ _ _ dom _ iArr _ wf wa => exact ⟨dom, iArr, ⟨wf⟩, ⟨wa⟩⟩

/-- A true application `P W` gives `P` an argument it holds at, for any
typing of `P`. -/
theorem inh_of_holds (M : Model) {P W : Term} {a : HolType}
    (h : Holds M (mkAppT P W (boolAt 0))) (w : Wt [] P (arrowAt 0 a (boolAt 0))) :
    ∃ y, appPred (denote M (Γ := []) () w) y := by
  obtain ⟨wt, hw⟩ := h
  obtain ⟨dom, iArr, ⟨wf⟩, ⟨wa⟩⟩ := wt_app_inv (i := 0) wt
  have e := (wt_typeOf wf).symm.trans (wt_typeOf w)
  obtain ⟨rfl, rfl, -⟩ := arrowAt_inj e
  let wt' : Wt [] (mkAppT P W (boolAt 0)) (boolAt 0) := Wt.app [] P W _ (boolAt 0) _ 0 wf wa
  have hw' : holds M wt' () := by
    unfold holds
    rw [denote_unique M wt' wt ()]
    exact hw
  refine ⟨denote M (Γ := []) () wa, ?_⟩
  unfold appPred
  rw [← denote_unique M wf w ()]
  exact (show holds M wt' () from hw')

theorem Model.setFvar_self (M : Model) : M.setFvar M.fvar = M := rfl

/-- A satisfied existence theorem makes the predicate inhabited at every
type instance. -/
theorem tdefInh_of_sat {M : Model} {n a r : OTName} {vs : List String} {pred wit : Term}
    {waxs : List Ax} {wdefs : List DefTag}
    (h : Sat [([], mkAppT (eraseTm pred) (eraseTm wit) (boolAt 0))] M)
    (hb : IsBool (mkAppT (eraseTm pred) (eraseTm wit) (boolAt 0))) :
    TdefInh M (.tdef n a r vs pred wit waxs wdefs) := by
  intro σ w
  obtain ⟨wb⟩ := hb
  have h₁ : SeqTrue ((M.reindex σ).setFvar (M.reindex σ).fvar) []
      (mkAppT (eraseTm pred) (eraseTm wit) (boolAt 0)) := h.2 σ _ _ List.mem_cons_self
  rw [Model.setFvar_self] at h₁
  have h₂ := (holds_instTy M σ wb).mpr (h₁ fun _ hm => absurd hm List.not_mem_nil)
  have e : tmTySubst σ (mkAppT (eraseTm pred) (eraseTm wit) (boolAt 0)) =
      mkAppT (tmTySubst σ (eraseTm pred)) (tmTySubst σ (eraseTm wit)) (boolAt 0) := by
    simp only [mkAppT, tmTySubst, tySubst_bool]
  rw [e] at h₂
  exact inh_of_holds M h₂ w


mutual
/-- The axioms a definition's existence theorems recorded, at any depth. -/
def defAxs : DefTag → List Ax
  | .cdef _ _ => []
  | .tdef _ _ _ _ _ _ waxs wdefs => waxs ++ defsAxs wdefs
def defsAxs : List DefTag → List Ax
  | [] => []
  | d :: ds => defAxs d ++ defsAxs ds
end

theorem mem_defsAxs {d : DefTag} : {ds : List DefTag} → d ∈ ds → ∀ {a}, a ∈ defAxs d →
    a ∈ defsAxs ds
  | _ :: ds, hd, a, ha => by
    rcases List.mem_cons.mp hd with rfl | hd
    · exact List.mem_append_left _ ha
    · exact List.mem_append_right _ (mem_defsAxs hd ha)

/-- A recorded definition holds in the model of definitions at every
instance and under every valuation once the axioms its existence theorems
recorded do: a type definition's predicate is inhabited by its witness. -/
theorem sat_defOk (B : DBase) (V : NeVar) {s : Store} (hs : StoreOk s) {d : DefTag}
    (hd : DefOk s d) : (∀ a, a ∈ defAxs d → Sat [axSeq a] (tdModel B V)) →
      Sat (defSeqs d) (tdModel B V) := by
  induction hd with
  | cdef n rhs _ h₂ => exact fun _ => sat_cdef B V h₂
  | tdef n a r vs pred wit waxs wdefs h₁ h₂ _ _ _ h₆ ih =>
    intro hax
    have hdefs : Sat (wdefs.flatMap defSeqs) (tdModel B V) :=
      sat_flatMap fun d hd => ih d hd fun x hx =>
        hax x (List.mem_append_right _ (mem_defsAxs hd hx))
    have haxs : Sat (waxs.map axSeq) (tdModel B V) := sat_of_singles fun q hq => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
      exact hax x (List.mem_append_left _ hx)
    have hw := sat_of_deriv h₆ (by rw [thAxs]; exact sat_append haxs hdefs)
    exact sat_tdef B V h₂ (dOk_of_image hs _ _ (Nat.le_refl _) h₁)
      (tdefInh_of_sat hw (deriv_wt h₆).1)

/-- Every theorem an accepted article exports holds in the model of
definitions under every valuation, whenever the axioms it records hold
there at every instance, together with the axioms its type definitions'
existence theorems recorded. No inhabitedness is assumed: each type
definition carries its existence theorem. -/
theorem checkText_tdModel_axs {text : String} {r : Report} (h : checkText text = .ok r)
    {th : Thm} (hth : th ∈ r.exports) (B : DBase) (V : NeVar)
    (hax : Sat ((th.axioms ++ defsAxs th.defs).map axSeq) (tdModel B V))
    (φ : (n : OTName) → (ty : HolType) → semTy (tdModel B V).var (tdModel B V).op ty) :
    SeqTrue ((tdModel B V).setFvar φ) (th.hyps.map eraseTm) (eraseTm th.concl) := by
  obtain ⟨s, hs, hok⟩ := checkText_exports_ok h th hth
  have hdefs : Sat (th.defs.flatMap defSeqs) (tdModel B V) :=
    sat_flatMap fun d hd => sat_defOk B V hs (hok.defs d hd) fun a ha =>
      sat_mem hax (List.mem_map_of_mem (List.mem_append_right _ (mem_defsAxs hd ha)))
  have hax' : Sat (th.axioms.map axSeq) (tdModel B V) := sat_of_singles fun q hq => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    exact sat_mem hax (List.mem_map_of_mem (List.mem_append_left _ hx))
  exact checkText_sat h hth _ (sat_setFvar (sat_append hax' hdefs) φ)

end PanZk.HolMeta
