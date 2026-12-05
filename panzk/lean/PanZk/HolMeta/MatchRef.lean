import PanZk.HolMeta.SubstRef

/-!
The checker's type matcher is sound.

If `tyMatch pat tgt σ0` succeeds, the result extends `σ0` and instantiates
the erased pattern to the erased target. With it, a constant that passes
`constTerm`'s check is at an instance of its generic type.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Std

mutual
/-- Every provenance in the pattern is interned. -/
def TyPatOk (s : Store) : HolType → Prop
  | .mk _ (.var _) => True
  | .mk _ (.op _ prov args) => TyProvOk s prov ∧ TyPatListOk s args

def TyPatListOk (s : Store) : List HolType → Prop
  | [] => True
  | t :: ts => TyPatOk s t ∧ TyPatListOk s ts
end

mutual
theorem tyPatOk_of_image {s : Store} (hs : StoreOk s) : ∀ N (t : HolType), sizeOf t ≤ N →
    tyImage s t → TyPatOk s t
  | 0, t, h, _ => by cases t; simp at h
  | N + 1, .mk _ (.var _), _, _ => trivial
  | N + 1, .mk i (.op n p args), h, ht => by
    have hn := hs.tyOk _ ht
    simp only [HolType.kind, TyNodeOk] at hn
    simp only [HolType.mk.sizeOf_spec, TyKind.op.sizeOf_spec] at h
    exact ⟨hn.1, tyPatListOk_of_image hs N args (by omega) hn.2⟩

theorem tyPatListOk_of_image {s : Store} (hs : StoreOk s) : ∀ N (ts : List HolType), sizeOf ts ≤ N →
    (∀ t, t ∈ ts → tyImage s t) → TyPatListOk s ts
  | _, [], _, _ => trivial
  | 0, _ :: _, h, _ => by simp at h
  | N + 1, t :: ts, h, ht => by
    simp only [List.cons.sizeOf_spec] at h
    exact ⟨tyPatOk_of_image hs N t (by omega) (ht t List.mem_cons_self),
      tyPatListOk_of_image hs N ts (by omega) fun x hx => ht x (List.mem_cons_of_mem _ hx)⟩
end

def MapExt (σ₀ σ : HashMap String HolType) : Prop :=
  ∀ v t, σ₀.get? v = some t → σ.get? v = some t

theorem sigE_of_get {σ : HashMap String HolType} {v : String} {t : HolType}
    (h : σ.get? v = some t) : sigE σ v = eraseTy t := by
  simp only [sigE, h]

mutual
theorem tyMatch_sound {s : Store} (hs : StoreOk s) :
    (pat tgt : HolType) → (σ₀ σ : HashMap String HolType) →
    TyPatOk s pat → tyImage s tgt → SigOk s σ₀ → tyMatch pat tgt σ₀ = some σ →
    SigOk s σ ∧ MapExt σ₀ σ ∧ tyVarsAll (fun v => ∃ t, σ.get? v = some t) pat ∧
      tySubst (sigE σ) (eraseTy pat) = eraseTy tgt
  | .mk i (.var n), tgt, σ₀, σ, _, htgt, hsig, h => by
    simp only [tyMatch] at h
    cases hg : σ₀.get? n with
    | some t =>
      rw [hg] at h
      simp only at h
      split at h
      · rename_i hid
        cases h
        have ht : t = tgt := hs.inv.tyUniq _ _ (hsig n t hg) htgt (by simpa using hid)
        subst ht
        exact ⟨hsig, fun _ _ h => h, ⟨t, hg⟩, by simp only [eraseTy, eraseTyKind, tySubst, sigE_of_get hg]⟩
      · cases h
    | none =>
      rw [hg] at h
      simp only [Option.some.injEq] at h
      subst h
      have hget : (σ₀.insert n tgt).get? n = some tgt := by simp
      refine ⟨?_, ?_, ⟨tgt, hget⟩, by simp only [eraseTy, eraseTyKind, tySubst, sigE_of_get hget]⟩
      · intro v t hv
        rw [HashMap.get?_insert] at hv
        split at hv
        · cases hv
          exact htgt
        · exact hsig v t hv
      · intro v t hv
        rw [HashMap.get?_insert]
        split
        · rename_i hb
          have : n = v := eq_of_beq hb
          subst this
          rw [hg] at hv
          cases hv
        · exact hv
  | .mk i (.op name prov args), tgt, σ₀, σ, hpat, htgt, hsig, h => by
    have hn := hs.tyOk _ htgt
    obtain ⟨j, k⟩ := tgt
    cases k with
    | var _ =>
      simp [tyMatch, HolType.kind] at h
    | op name' prov' args' =>
      simp only [tyMatch, HolType.kind] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        simp only [HolType.kind, TyNodeOk] at hn
        obtain ⟨hname, hkey⟩ := hc
        have hprov : prov = prov' := tyProvKey_inj hs hpat.1 hn.1 hkey
        subst hname hprov
        obtain ⟨h₁, h₂, h₃, h₄⟩ := tyMatchList_sound hs args args' σ₀ σ hpat.2 hn.2 hsig h
        refine ⟨h₁, h₂, h₃, ?_⟩
        simp only [eraseTy, eraseTyKind, tySubst, h₄]
      · cases h

theorem tyMatchList_sound {s : Store} (hs : StoreOk s) :
    (pats tgts : List HolType) → (σ₀ σ : HashMap String HolType) →
    TyPatListOk s pats → (∀ t, t ∈ tgts → tyImage s t) → SigOk s σ₀ →
    tyMatchList pats tgts σ₀ = some σ →
    SigOk s σ ∧ MapExt σ₀ σ ∧ tyVarsAllList (fun v => ∃ t, σ.get? v = some t) pats ∧
      tySubstList (sigE σ) (eraseTyList pats) = eraseTyList tgts
  | [], [], σ₀, σ, _, _, hsig, h => by
    simp only [tyMatchList, Option.some.injEq] at h
    subst h
    exact ⟨hsig, fun _ _ h => h, trivial, rfl⟩
  | [], _ :: _, _, _, _, _, _, h => by simp [tyMatchList] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [tyMatchList] at h
  | p :: ps, t :: ts, σ₀, σ, hpat, htgt, hsig, h => by
    simp only [tyMatchList] at h
    cases hm : tyMatch p t σ₀ with
    | none =>
      rw [hm] at h
      cases h
    | some σ₁ =>
      rw [hm] at h
      simp only at h
      obtain ⟨a₁, a₂, a₃, a₄⟩ := tyMatch_sound hs p t σ₀ σ₁ hpat.1 (htgt t List.mem_cons_self)
        hsig hm
      obtain ⟨b₁, b₂, b₃, b₄⟩ := tyMatchList_sound hs ps ts σ₁ σ hpat.2
        (fun x hx => htgt x (List.mem_cons_of_mem _ hx)) a₁ h
      have hagree : tyVarsAll (fun v => sigE σ v = sigE σ₁ v) p :=
        tyVarsAll_mono (fun v ⟨u, hu⟩ => by rw [sigE_of_get (b₂ v u hu), sigE_of_get hu]) p a₃
      refine ⟨b₁, fun v u hv => b₂ v u (a₂ v u hv),
        ⟨tyVarsAll_mono (fun v ⟨u, hu⟩ => ⟨u, b₂ v u hu⟩) p a₃, b₃⟩, ?_⟩
      have hp : tySubst (sigE σ) (eraseTy p) = eraseTy t := by
        rw [tySubst_agree (eraseTy p) (tyVarsAll_erase p hagree), a₄]
      simp only [eraseTyList, tySubstList, hp, b₄]
end

theorem firstArg_image {s : Store} (hs : StoreOk s) {t : HolType} (ht : tyImage s t) :
    tyImage s (firstArg t) := by
  have hn := hs.tyOk _ ht
  unfold firstArg
  split
  · rename_i a rest hk
    rw [hk] at hn
    exact hn.2 a List.mem_cons_self
  · exact ht

theorem tyPatListOk_vars (s : Store) : (vs : List String) → TyPatListOk s (vs.map patVar)
  | [] => trivial
  | _ :: vs => ⟨trivial, tyPatListOk_vars s vs⟩

/-- The table's types have no provenance to intern. -/
theorem primPat_ok (s : Store) {n : OTName} {pat : HolType} (h : primPat n = some pat) :
    TyPatOk s pat := by
  unfold primPat at h
  repeat' split at h
  all_goals
    first
    | (obtain rfl := Option.some.inj h
       simp [TyPatOk, TyPatListOk, TyProvOk, patArrow, patBool, patVar])
    | exact absurd h (by simp)

theorem genPat_ok {s : Store} (hs : StoreOk s) {n : OTName} {prov : CProv} {pat : HolType}
    (hp : CProvOk s prov) (h : genPat n prov = some pat) : TyPatOk s pat := by
  cases prov
  · simp only [genPat] at h
    exact primPat_ok s h
  · rename_i rhs
    simp only [genPat, Option.some.injEq] at h
    subst h
    exact tyPatOk_of_image hs _ _ (Nat.le_refl _) (typeOf_image hs hp.1)
  · rename_i tname tprov
    cases tprov
    · cases h
    · rename_i p vs
      simp only [genPat, Option.some.injEq] at h
      subst h
      have hfa := tyPatOk_of_image hs _ _ (Nat.le_refl _) (firstArg_image hs (typeOf_image hs hp))
      exact ⟨trivial, hfa, ⟨hp, tyPatListOk_vars s vs⟩, trivial⟩
  · rename_i tname tprov
    cases tprov
    · cases h
    · rename_i p vs
      simp only [genPat, Option.some.injEq] at h
      subst h
      have hfa := tyPatOk_of_image hs _ _ (Nat.le_refl _) (firstArg_image hs (typeOf_image hs hp))
      exact ⟨trivial, ⟨hp, tyPatListOk_vars s vs⟩, hfa, trivial⟩

/-- A constant that passes `constTerm`'s check is at an instance of its
generic type. -/
theorem instE_of_constTypeOk {s : Store} (hs : StoreOk s) {n : OTName} {prov : CProv}
    {ty : HolType} (hp : CProvOk s prov) (hty : tyImage s ty) (h : constTypeOk n prov ty = true) :
    InstE n (eraseCProv prov) (eraseTy ty) := by
  have he := genPat_erase n prov
  unfold InstE
  unfold constTypeOk at h
  cases hg : genPat n prov with
  | none =>
    rw [hg] at he
    rw [← he]
    trivial
  | some pat =>
    rw [hg] at he h
    rw [← he]
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp h
    exact ⟨sigE σ, (tyMatch_sound hs pat ty {} σ (genPat_ok hs hp hg) hty
      (fun _ _ h => by simp at h) hσ).2.2.2⟩

end PanZk.HolMeta
