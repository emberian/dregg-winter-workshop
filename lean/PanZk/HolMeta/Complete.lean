import PanZk.HolMeta.TruthLemma

/-!
Completeness.

`completeness`: for a theory that eliminates double negation, a clean
sequent that holds in every general model of the theory is derivable. A
general model here satisfies the theory's clean derivable sequents, so the
axioms need not be clean for this form. `completeness_classes` states it against
`frame_sound`: if the sequent holds in every member of every class of
frames whose members satisfy the axioms, it is derivable.

The countermodel is the term model of a maximal witnessed extension of the
hypotheses and the negated conclusion.

Stated for clean terms: node identifiers zero, and every application and
abstraction at an arrow with identifier zero. The erasure of what the
checker exports is clean. The term model is built from such terms, and the
theorem is not claimed for others.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

theorem msub_nil : (t : Term) → (d : Nat) → msubAt d [] t = t
  | .mk _ (.bvar i _), d => by
    simp only [msubAt]
    split <;> simp
  | .mk _ (.fvar _ _), _ => rfl
  | .mk _ (.const _ _ _), _ => rfl
  | .mk _ (.app f a _), d => by simp only [msubAt, msub_nil f d, msub_nil a d]
  | .mk _ (.abs _ body _), d => by simp only [msubAt, msub_nil body (d + 1)]

/-- A choice of closed terms, as a substitution. -/
noncomputable def thetaMap (θ : (n : OTName) → (ty : HolType) → CT ty) : FvMap :=
  fun n ty => some ⟨(θ n ty).1, Classical.choice (θ n ty).2.2⟩

/-- A clean term's normal form is the term with the free variables
substituted. -/
theorem clean_nf (θ : (n : OTName) → (ty : HolType) → CT ty) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → (w : Wt Γ t ty) → CleanTm t →
    nf θ w = fvSubst (thetaMap θ) t
  | _, _, _, .bvar _ i ty id _, h => by
    simp only [CleanTm] at h
    subst h
    rfl
  | _, _, _, .fvar _ n ty _, _ => by
    simp [nf, fvSubst, thetaMap]
  | _, _, _, .const _ n p ty id, h => by
    simp only [CleanTm] at h
    subst h
    rfl
  | _, _, _, .app _ _ _ dom cod iArr id wf wa, h => by
    obtain ⟨hid, hty, hf, ha⟩ := h
    rw [wt_typeOf wf] at hty
    simp only [arrowAt, HolType.id] at hty
    subst hid hty
    simp only [nf, fvSubst, clean_nf θ wf hf, clean_nf θ wa ha]
    rfl
  | _, _, _, .abs _ _ bty cod iArr id wb, h => by
    obtain ⟨hid, hty, hb⟩ := h
    simp only [arrowAt, HolType.id] at hty
    subst hid hty
    simp only [nf, fvSubst, clean_nf θ wb hb]
    rfl

section TermClass

variable {axs : List (List Term × Term)} {M : Term → Prop} {N : Nat}
  (hcon : Consistent axs M)
  (hmax : ∀ t, Consistent axs (fun y => M y ∨ y = t) → M t)
  (hW : ∀ k : WKey, k.Valid → M (wAx N k))

include hW in
/-- In the term model, the function an abstraction defines is represented by
its normal form with the environment substituted. -/
theorem term_rep (θ : (n : OTName) → (ty : HolType) → CT ty) {Γ : List HolType}
    {body : Term} {bty cod : HolType} (wb : Wt (bty :: Γ) body cod) (ρ : EnvD CT Γ) :
    RepBody M bty cod (fun v =>
      den ((termFrame hcon hmax).setFvar fun n ty => tcl M (θ n ty))
        (gEnvWith (D := TD M) bty v (classEnv M Γ ρ)) wb) := by
  obtain ⟨wb'⟩ := nf_wt θ wb
  have hlc : lcAt (0 + 1 + (envTerms Γ ρ).length) (nf θ wb) = true := by
    have := wt_lc wb'
    rw [envTerms_length]
    simpa [Nat.add_comm] using this
  have hzb : IdZero (msubAt 1 (envTerms Γ ρ) (nf θ wb)) :=
    idZero_msub _ (envTerms_idZero Γ ρ) _ 1 (nf_idZero θ wb)
  have hwb : Nonempty (Wt [bty] (msubAt 1 (envTerms Γ ρ) (nf θ wb)) cod) :=
    msub_wt wb' [bty] Γ ρ rfl
  refine ⟨_, hzb, hwb, ?_⟩
  intro x
  obtain ⟨c, hc, hd⟩ := truth_lemma hcon hmax hW θ wb (gEnvWith (D := CT) bty x ρ)
  have hd' : den ((termFrame hcon hmax).setFvar fun n ty => tcl M (θ n ty))
      (gEnvWith (D := TD M) bty (tcl M x) (classEnv M Γ ρ)) wb = tcl M c := hd
  refine hd'.trans ?_
  congr 1
  apply Subtype.ext
  rw [hc]
  exact msub_cons x.1 _ (envTerms_lc Γ ρ) _ 0 hlc

/-- Every valuation of the term model is by classes of closed terms. -/
theorem exists_theta (φ : (n : OTName) → (ty : HolType) → TD M ty) :
    ∃ θ : (n : OTName) → (ty : HolType) → CT ty, φ = fun n ty => tcl M (θ n ty) :=
  ⟨fun n ty => Classical.choose (Quot.exists_rep (φ n ty)),
    funext fun n => funext fun ty => (Classical.choose_spec (Quot.exists_rep (φ n ty))).symm⟩

include hW in
/-- A clean boolean term is true in the term model exactly when `M`
contains it with the valuation's terms substituted. -/
theorem term_holds (θ : (n : OTName) → (ty : HolType) → CT ty) {t : Term}
    (w : Wt [] t (boolAt 0)) (hcl : CleanTm t) :
    GHolds ((termFrame hcon hmax).setFvar fun n ty => tcl M (θ n ty)) t ↔
      M (fvSubst (thetaMap θ) t) := by
  rw [gHolds_of_wt _ w]
  obtain ⟨c, hc, hd⟩ := truth_lemma hcon hmax hW θ w ()
  have hc' : c.1 = fvSubst (thetaMap θ) t := by
    rw [hc]
    show msubAt 0 [] (nf θ w) = _
    rw [msub_nil, clean_nf θ w hcl]
  have hd' : den ((termFrame hcon hmax).setFvar fun n ty => tcl M (θ n ty))
      (Γ := []) () w = tcl M c := hd
  rw [hd', ← hc']
  exact Iff.rfl

include hW in
/-- The term model is a general model of the theory. -/
theorem term_derivModel : DerivModel axs (termFrame hcon hmax) := by
  refine ⟨?_, ?_⟩
  · intro φ Γ body bty cod wb ρ
    obtain ⟨θ, rfl⟩ := exists_theta φ
    obtain ⟨r, rfl⟩ := exists_repEnv M Γ ρ
    exact term_rep hcon hmax hW θ wb r
  · intro φ hs c d hcl hh
    obtain ⟨θ, rfl⟩ := exists_theta φ
    obtain ⟨⟨wc⟩, hb⟩ := deriv_wt d
    refine (term_holds hcon hmax hW θ wc hcl.1).mpr (m_of_proves hcon hmax
      ⟨_, ?_, Deriv.instTm _ _ (thetaMap θ) d⟩)
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨wy⟩ := hb y hy
    exact (term_holds hcon hmax hW θ wy (hcl.2 y hy)).mp (hh y hy)

end TermClass

theorem fvSubst_id : (t : Term) → CleanTm t →
    fvSubst (thetaMap fun n ty => fvarCT n ty) t = t
  | .mk id (.fvar n ty), h => by
    simp only [CleanTm] at h
    subst h
    simp [fvSubst, thetaMap, fvarCT]
  | .mk _ (.bvar _ _), _ => rfl
  | .mk _ (.const _ _ _), _ => rfl
  | .mk _ (.app f a _), h => by
    simp only [fvSubst, fvSubst_id f h.2.2.1, fvSubst_id a h.2.2.2]
  | .mk _ (.abs _ body _), h => by
    simp only [fvSubst, fvSubst_id body h.2.2]

theorem shortNames_mono {L L' : Nat} {t : Term} (h : ShortNames L t) (hL : L ≤ L') :
    ShortNames L' t :=
  leafAll_mono (fun _ _ _ h => h) (fun _ _ hn => Nat.lt_of_lt_of_le hn hL) (fun _ h => h) t h

theorem le_sum_of_mem : (l : List Nat) → (x : Nat) → x ∈ l → x ≤ l.sum
  | _ :: l, x, h => by
    cases h with
    | head => simp
    | tail _ h =>
      have := le_sum_of_mem l x h
      simp only [List.sum_cons]
      omega

/-- For a theory with double negation elimination, a clean sequent that
holds in every general model of the theory is derivable. -/
theorem completeness {axs : List (List Term × Term)} (hdne : HasDNE axs)
    {hs : List Term} {c : Term} (hc : IsBool c) (hb : ∀ h, h ∈ hs → IsBool h)
    (hcl : CleanSeq hs c) (hvalid : ∀ F, DerivModel axs F → GSeqTrue F hs c) :
    Deriv axs hs c := by
  refine Classical.byContradiction fun hnd => ?_
  obtain ⟨wc⟩ := hc
  -- the hypotheses with the negated conclusion are consistent
  have hcon₀ : Consistent axs (fun x => x ∈ hs ∨ x = neg c) := by
    intro hF
    have hnn : Proves axs (fun x => x ∈ hs) (neg (neg c)) :=
      proves_deduct (proves_exFalso (wtNeg wc) (proves_assume ⟨wtF⟩ (Or.inr rfl))) hF
    obtain ⟨hs', hsub, d⟩ := hdne _ c ⟨wc⟩ hnn
    exact hnd (Deriv.weaken hs' hs c d hsub hb)
  -- their variable names are bounded
  let N := (serTm (neg c)).length + (hs.map fun t => (serTm t).length).sum
  have hN : ∀ h, (h ∈ hs ∨ h = neg c) → ShortNames N h := by
    intro h hh
    refine shortNames_mono (fvName_lt h _ (Nat.le_refl _)) ?_
    cases hh with
    | inl hm =>
      have := le_sum_of_mem _ _ (List.mem_map_of_mem (f := fun t => (serTm t).length) hm)
      show (serTm h).length ≤ (serTm (neg c)).length + _
      omega
    | inr he =>
      subst he
      exact Nat.le_add_right _ _
  obtain ⟨M, hcon, hsub, hmax, hW⟩ := exists_witnessed (N := N) hdne hN hcon₀
  -- the term model satisfies the hypotheses and so the conclusion
  have hmodel := term_derivModel (N := N) hcon hmax hW
  have hid : ((termFrame hcon hmax).setFvar fun n ty => tcl M (fvarCT n ty)) =
      termFrame hcon hmax := rfl
  have hholds : ∀ t (w : Wt [] t (boolAt 0)), CleanTm t →
      (GHolds (termFrame hcon hmax) t ↔ M t) := by
    intro t w ht
    have := term_holds hcon hmax hW (fun n ty => fvarCT n ty) w ht
    rw [hid, fvSubst_id t ht] at this
    exact this
  have hC := hvalid _ hmodel (fun h hm =>
    (hb h hm).elim fun wh => (hholds h wh (hcl.2 h hm)).mpr (hsub h (Or.inl hm)))
  exact maxCon_not_both hcon wc ((hholds c wc hcl.1).mp hC) (hsub _ (Or.inr rfl))

/-- Completeness against `frame_sound`: a clean sequent that holds in every
member of every class of frames whose members satisfy the axioms is
derivable. -/
theorem completeness_classes {axs : List (List Term × Term)} (hdne : HasDNE axs)
    (haxb : ∀ q, q ∈ axs → IsBool q.2 ∧ ∀ h, h ∈ q.1 → IsBool h)
    (haxc : ∀ q, q ∈ axs → CleanSeq q.1 q.2)
    {hs : List Term} {c : Term} (hc : IsBool c) (hb : ∀ h, h ∈ hs → IsBool h)
    (hcl : CleanSeq hs c)
    (hvalid : ∀ C : FClass,
      (∀ F, C.mem F → ∀ hs' c', (hs', c') ∈ axs → GSeqTrue F hs' c') →
      ∀ F, C.mem F → GSeqTrue F hs c) :
    Deriv axs hs c :=
  completeness hdne hc hb hcl fun F hF =>
    hvalid (derivClass axs)
      (fun _ hG _ _ hm =>
        derivClass_ax hG hm (haxb _ hm).1 (haxb _ hm).2 (haxc _ hm)) F hF

/-!
## The theory with double negation is consistent

Completeness is about theories that eliminate double negation. The axiom
holds in every standard model, so the theory with just that axiom is
consistent (`dne_consistent`), and it has a general model
(`exists_derivModel_dne`).
-/

theorem holds_neg (M : Model) {t : Term} (w : Wt [] t bTy) :
    Holds M (neg t) ↔ ¬ Holds M t := by
  have hF : ¬ holds M wtF () := fun h => tmF_false M ⟨wtF, h⟩
  rw [holds_of_wt M w]
  constructor
  · intro h ht
    obtain ⟨wl, wr, he⟩ := (holds_semEq M).mp h
    rw [denote_unique M wl w (), denote_unique M wr wtF ()] at he
    have he' : holds M w () = holds M wtF () := he
    exact hF (he' ▸ ht)
  · intro h
    refine (holds_semEq M).mpr ⟨w, wtF, ?_⟩
    show holds M w () = holds M wtF ()
    exact propext ⟨fun ht => (h ht).elim, fun hf => (hF hf).elim⟩

theorem dne_sound (M : Model) : SeqTrue M dneAxiom.1 dneAxiom.2 := by
  intro hh
  have wp : Wt [] dneVar bTy := Wt.fvar [] _ _ 0
  have h := hh (neg (neg dneVar)) List.mem_cons_self
  rw [holds_neg M (wtNeg wp), holds_neg M wp] at h
  exact Classical.byContradiction h

theorem dne_consistent : Consistent [dneAxiom] (fun _ => False) := by
  intro ⟨hs, hh, d⟩
  have hnil : hs = [] := by
    cases hs with
    | nil => rfl
    | cons x _ => exact (hh x List.mem_cons_self).elim
  subst hnil
  refine tmF_false unitModel (deriv_sound allModels ?_ d unitModel trivial
    (fun _ hx => by cases hx))
  intro M _ hs' c' hm
  simp only [List.mem_singleton] at hm
  cases hm
  exact dne_sound M

theorem dne_hasDNE : HasDNE [dneAxiom] := hasDNE_of_axiom List.mem_cons_self

/-- The theory with the double negation axiom has a general model: the term
model of a maximal witnessed extension of the empty set. -/
theorem exists_derivModel_dne : ∃ F, DerivModel [dneAxiom] F := by
  obtain ⟨M, hcon, _, hmax, hW⟩ := exists_witnessed (N := 0) dne_hasDNE
    (fun _ h => h.elim) dne_consistent
  exact ⟨termFrame hcon hmax, term_derivModel (N := 0) hcon hmax hW⟩

end PanZk.HolMeta
