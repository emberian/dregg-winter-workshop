import PanZk.HolMeta.Deriv

/-!
The models of a set of sequents form a closed class.

`Sat Δ M` says `M` satisfies every sequent of `Δ` at every type instance and
under every valuation of the free variables. For a definition's sequents
that is what it means for the model to interpret the definition by its
definition. The class is closed under reindexing, because a reindexing of a
reindexing is the reindexing by the composed substitution, and under
revaluing the free variables. So `deriv_sound` applies to it with nothing
assumed about a class.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory

/-- Substitution composition: first `σ`, then `τ`. -/
def tyComp (σ τ : String → HolType) : String → HolType :=
  fun n => tySubst τ (σ n)

mutual
theorem tySubst_comp (σ τ : String → HolType) :
    (t : HolType) → tySubst τ (tySubst σ t) = tySubst (tyComp σ τ) t
  | .mk _ (.var _) => by simp [tySubst, tyComp]
  | .mk _ (.op _ _ args) => by
    simp [tySubst, tySubstList_comp σ τ args]

theorem tySubstList_comp (σ τ : String → HolType) :
    (ts : List HolType) → tySubstList τ (tySubstList σ ts) = tySubstList (tyComp σ τ) ts
  | [] => rfl
  | t :: ts => by
    simp [tySubstList, tySubst_comp σ τ t, tySubstList_comp σ τ ts]
end

theorem varInst_comp (V : VarInterp) (O : OpInterp) (σ τ : String → HolType) :
    varInst (varInst V O τ) O σ = varInst V O (tyComp σ τ) := by
  funext n
  exact (semTy_tySubst V O τ (σ n)).symm

theorem leafAll_of_forall {pc : OTName → CProv → HolType → Prop}
    {pf : OTName → HolType → Prop} {pt : HolType → Prop}
    (hc : ∀ n p ty, pc n p ty) (hf : ∀ n ty, pf n ty) (ht : ∀ ty, pt ty) :
    (t : Term) → leafAll pc pf pt t
  | .mk _ (.const n p ty) => hc n p ty
  | .mk _ (.fvar n ty) => hf n ty
  | .mk _ (.bvar _ _) => trivial
  | .mk _ (.app f a _) => ⟨leafAll_of_forall hc hf ht f, leafAll_of_forall hc hf ht a⟩
  | .mk _ (.abs bty body _) => ⟨ht bty, leafAll_of_forall hc hf ht body⟩

/-- Two models with equal carriers and equal constants and variables, across
the carrier equation, make the same closed boolean terms true. -/
theorem holds_congr (M M' : Model)
    (hS : ∀ ty, semTy M.var M.op ty = semTy M'.var M'.op ty)
    (hc : ∀ n p ty, HEq (M.const n p ty) (M'.const n p ty))
    (hf : ∀ n ty, HEq (M.fvar n ty) (M'.fvar n ty)) (t : Term) :
    Holds M t ↔ Holds M' t := by
  have key : ∀ w : Wt [] t (boolAt 0), holds M w () = holds M' w () := by
    intro w
    have h := (denote_heq M M' (fun _ => True) (fun ty _ => hS ty)
      (fun _ _ _ => ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩) w
      (leafAll_of_forall (fun n p ty => ⟨trivial, hc n p ty⟩)
        (fun n ty => ⟨trivial, hf n ty⟩) (fun _ => trivial) t)
      (fun _ hx => by cases hx) () () trivial).2
    exact eq_of_heq h
  constructor
  · intro ⟨w, h⟩
    exact ⟨w, key w ▸ h⟩
  · intro ⟨w, h⟩
    exact ⟨w, (key w).symm ▸ h⟩

theorem seqTrue_congr (M M' : Model)
    (hS : ∀ ty, semTy M.var M.op ty = semTy M'.var M'.op ty)
    (hc : ∀ n p ty, HEq (M.const n p ty) (M'.const n p ty))
    (hf : ∀ n ty, HEq (M.fvar n ty) (M'.fvar n ty)) (hs : List Term) (c : Term) :
    SeqTrue M hs c ↔ SeqTrue M' hs c := by
  unfold SeqTrue
  rw [holds_congr M M' hS hc hf c]
  constructor
  · intro h hh
    exact h fun x hx => (holds_congr M M' hS hc hf x).mpr (hh x hx)
  · intro h hh
    exact h fun x hx => (holds_congr M M' hS hc hf x).mp (hh x hx)

theorem const_heq_of_eq (M : Model) (n : OTName) (p : CProv) {ty ty' : HolType}
    (h : ty = ty') : HEq (M.const n p ty) (M.const n p ty') := by
  subst h
  rfl

/-- Reindexing by `τ` and then by `σ` is reindexing by the composition, on
every sequent and under every valuation. -/
theorem seqTrue_reindex_comp (M : Model) (σ τ : String → HolType)
    (φ : (n : OTName) → (ty : HolType) →
      semTy (varInst (varInst M.var M.op τ) M.op σ) M.op ty)
    (hs : List Term) (c : Term) :
    SeqTrue (((M.reindex τ).reindex σ).setFvar φ) hs c ↔
      SeqTrue ((M.reindex (tyComp σ τ)).setFvar
        (fun n ty => cast (congrFun (congrArg (fun V => semTy V M.op)
          (varInst_comp M.var M.op σ τ)) ty) (φ n ty))) hs c := by
  apply seqTrue_congr
  · intro ty
    exact congrFun (congrArg (fun V => semTy V M.op) (varInst_comp M.var M.op σ τ)) ty
  · intro n p ty
    exact (cast_heq _ _).trans ((cast_heq _ _).trans
      ((const_heq_of_eq M n p (tySubst_comp σ τ ty)).trans (cast_heq _ _).symm))
  · intro n ty
    exact (cast_heq _ _).symm

/-- `M` satisfies every sequent of `Δ`, at every type instance and under
every valuation of the free variables. -/
def Sat (Δ : List (List Term × Term)) (M : Model) : Prop :=
  (∀ φ, ∀ q, q ∈ Δ → SeqTrue (M.setFvar φ) q.1 q.2) ∧
    (∀ σ φ, ∀ q, q ∈ Δ → SeqTrue ((M.reindex σ).setFvar φ) q.1 q.2)

/-- The models of `Δ`, as a closed class. -/
def satClass (Δ : List (List Term × Term)) : MClass where
  mem := Sat Δ
  reindex := by
    intro M τ hM
    refine ⟨fun φ q hq => hM.2 τ φ q hq, ?_⟩
    intro σ φ q hq
    exact (seqTrue_reindex_comp M σ τ φ q.1 q.2).mpr (hM.2 (tyComp σ τ) _ q hq)
  setFvar := by
    intro M ψ hM
    exact ⟨fun φ q hq => hM.1 φ q hq, fun σ φ q hq => hM.2 σ φ q hq⟩

/-- A sequent derivable from `Δ` holds in every model of `Δ`. -/
theorem deriv_sound_sat {Δ : List (List Term × Term)} {hs : List Term} {c : Term}
    (d : Deriv Δ hs c) (M : Model) (hM : Sat Δ M) : SeqTrue M hs c :=
  deriv_sound (satClass Δ) (fun N hN hs' c' hq => hN.1 N.fvar (hs', c') hq) d M hM

end PanZk.HolMeta
