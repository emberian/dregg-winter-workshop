import PanZk.HolMeta.Frame

/-!
Soundness for general models.

A derivable sequent holds in every frame of a class that is closed under
type instantiation and revaluing and whose members are closed under
comprehension.
This is `deriv_sound` without the assumption that a function type denotes
every function.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

def GHolds (F : Frame) (t : Term) : Prop :=
  ∃ w : Wt [] t (boolAt 0), F.truth (den F (Γ := []) () w)

def GSeqTrue (F : Frame) (hs : List Term) (c : Term) : Prop :=
  (∀ h, h ∈ hs → GHolds F h) → GHolds F c

theorem gHolds_of_wt (F : Frame) {t : Term} (w : Wt [] t (boolAt 0)) :
    GHolds F t ↔ F.truth (den F (Γ := []) () w) := by
  constructor
  · intro ⟨w', h⟩
    rw [← den_unique F w' w ()]
    exact h
  · intro h
    exact ⟨w, h⟩

theorem gHolds_semEq (F : Frame) {l r : Term} {α : HolType} :
    GHolds F (semEqTerm l r α) ↔
      ∃ (wl : Wt [] l α) (wr : Wt [] r α),
        den F (Γ := []) () wl = den F (Γ := []) () wr := by
  constructor
  · intro ⟨w, h⟩
    obtain ⟨_, ⟨wl⟩, ⟨wr⟩⟩ := wt_semEq_inv w
    exact ⟨wl, wr, (den_semEq F wl wr ()).mp ((gHolds_of_wt F (wtSemEq wl wr)).mp ⟨w, h⟩)⟩
  · intro ⟨wl, wr, h⟩
    exact ⟨wtSemEq wl wr, (den_semEq F wl wr ()).mpr h⟩

/-- A class of frames, all closed under comprehension, that is closed under
revaluing the free variables and has, for every member and type
substitution, a member that makes a boolean term true exactly when the
first makes its instance true. The reindexed frame is such a member when it
is in the class. A term model's reindexing is not a term model on the nose,
which is why the condition asks only for the equivalence. -/
structure FClass where
  mem : Frame → Prop
  inst : ∀ F σ, mem F → ∃ G, mem G ∧
    ∀ t, IsBool t → (GHolds F (tmTySubst σ t) ↔ GHolds G t)
  setFvar : ∀ F φ, mem F → mem (F.setFvar φ)
  comp : ∀ F, mem F → F.Comp

theorem gHolds_fvFree (F : Frame) (name : OTName) (ty : HolType) (x : F.D ty) {t : Term}
    (w : Wt [] t (boolAt 0)) (hf : fvFree name ty t) :
    GHolds (F.setFvar (gFvUpdate F.fvar name ty x)) t ↔ GHolds F t := by
  rw [gHolds_of_wt _ w, gHolds_of_wt F w]
  show F.truth (den (F.setFvar (gFvUpdate F.fvar name ty x)) (Γ := []) () w) ↔ _
  rw [den_fvFree F name ty x w hf ()]

theorem gHolds_instTy (F : Frame) (σ : String → HolType) {t : Term}
    (w : Wt [] t (boolAt 0)) : GHolds F (tmTySubst σ t) ↔ GHolds (F.reindex σ) t := by
  rw [gHolds_of_wt F (instWtR σ w), gHolds_of_wt _ w]
  have h := den_inst F σ w ()
  show F.truth (den F (Γ := []) () (instWtR σ w)) ↔
    F.truth (den (F.reindex σ) (Γ := []) () w)
  rw [← h]
  rfl

theorem gHolds_fvSubst (F : Frame) (θ : FvMap) {t : Term} (w : Wt [] t (boolAt 0)) :
    GHolds F (fvSubst θ t) ↔ GHolds (F.setFvar (gFvVal F θ)) t := by
  rw [gHolds_of_wt F (fvSubstWt θ w), gHolds_of_wt _ w]
  show _ ↔ F.truth (den (F.setFvar (gFvVal F θ)) (Γ := []) () w)
  rw [den_fvSubst F θ w ()]

/-- A derivable sequent holds in every member of a closed class of frames
whose members all satisfy the axioms. -/
theorem frame_sound (C : FClass) {axs : List (List Term × Term)}
    (hax : ∀ F, C.mem F → ∀ hs c, (hs, c) ∈ axs → GSeqTrue F hs c)
    {hs : List Term} {c : Term} (d : Deriv axs hs c) :
    ∀ F, C.mem F → GSeqTrue F hs c := by
  induction d with
  | ax hs c hm _ _ =>
    intro F hF
    exact hax F hF hs c hm
  | refl t α w =>
    intro F _ _
    obtain ⟨w⟩ := w
    exact (gHolds_semEq F).mpr ⟨w, w, rfl⟩
  | assume t _ =>
    intro F _ hh
    exact hh t List.mem_cons_self
  | eqMp h₁ h₂ l r _ _ ih₁ ih₂ =>
    intro F hF hh
    obtain ⟨wl, wr, he⟩ := (gHolds_semEq F).mp
      (ih₁ F hF (fun h hm => hh h (List.mem_append_left _ hm)))
    have hl := (gHolds_of_wt F wl).mp
      (ih₂ F hF (fun h hm => hh h (List.mem_append_right _ hm)))
    exact ⟨wr, he ▸ hl⟩
  | absThm hs l r α name ty d' hfree ih =>
    intro F hF hh
    obtain ⟨⟨w⟩, hb⟩ := deriv_wt d'
    obtain ⟨_, ⟨wl⟩, ⟨wr⟩⟩ := wt_semEq_inv w
    refine (gHolds_semEq F).mpr
      ⟨Wt.abs [] _ ty α 0 0 (closeWt name ty wl), Wt.abs [] _ ty α 0 0 (closeWt name ty wr), ?_⟩
    simp only [den]
    refine congrArg _ (funext fun x => ?_)
    have hcl := den_close F name ty x wl ()
    have hcr := den_close F name ty x wr ()
    simp only [gEnvAppend_nil] at hcl hcr
    refine hcl.trans (Eq.trans ?_ hcr.symm)
    have hF' := C.setFvar F (gFvUpdate F.fvar name ty x) hF
    obtain ⟨wl', wr', he⟩ := (gHolds_semEq _).mp (ih _ hF' (fun h hm =>
      (gHolds_fvFree F name ty x (Classical.choice (hb h hm)) (hfree h hm)).mpr (hh h hm)))
    rw [den_unique _ wl wl' (), den_unique _ wr wr' ()]
    exact he
  | appThm h₁ h₂ f g x y a b _ _ ih₁ ih₂ =>
    intro F hF hh
    obtain ⟨wf, wg, hfg⟩ := (gHolds_semEq F).mp
      (ih₁ F hF (fun h hm => hh h (List.mem_append_left _ hm)))
    obtain ⟨wx, wy, hxy⟩ := (gHolds_semEq F).mp
      (ih₂ F hF (fun h hm => hh h (List.mem_append_right _ hm)))
    refine (gHolds_semEq F).mpr
      ⟨Wt.app [] f x a b 0 0 wf wx, Wt.app [] g y a b 0 0 wg wy, ?_⟩
    simp only [den]
    rw [hfg, hxy]
  | deduct h₁ h₂ t u d₁ d₂ ih₁ ih₂ =>
    intro F hF hh
    obtain ⟨⟨wt⟩, _⟩ := deriv_wt d₁
    obtain ⟨⟨wu⟩, _⟩ := deriv_wt d₂
    refine (gHolds_semEq F).mpr ⟨wt, wu, ?_⟩
    apply F.boolExt
    constructor
    · intro ht
      refine (gHolds_of_wt F wu).mp (ih₂ F hF ?_)
      intro h hm
      by_cases he : h = t
      · subst he
        exact ⟨wt, ht⟩
      · exact hh h (List.mem_append_right _
          (List.mem_filter.mpr ⟨hm, by simpa using he⟩))
    · intro hu
      refine (gHolds_of_wt F wt).mp (ih₁ F hF ?_)
      intro h hm
      by_cases he : h = u
      · subst he
        exact ⟨wu, hu⟩
      · exact hh h (List.mem_append_left _
          (List.mem_filter.mpr ⟨hm, by simpa using he⟩))
  | beta bty body cod arg wb wa =>
    intro F hF _
    obtain ⟨wb⟩ := wb
    obtain ⟨wa⟩ := wa
    exact (gHolds_semEq F).mpr ⟨_, _, den_beta F (C.comp F hF) wb wa (wt_lc wa) ()⟩
  | instTy hs c σ d' ih =>
    intro F hF hh
    obtain ⟨hc, hb⟩ := deriv_wt d'
    obtain ⟨G, hG, hiff⟩ := C.inst F σ hF
    exact (hiff c hc).mpr (ih G hG (fun h hm =>
      (hiff h (hb h hm)).mp (hh _ (List.mem_map_of_mem hm))))
  | instTm hs c θ d' ih =>
    intro F hF hh
    obtain ⟨⟨w⟩, hb⟩ := deriv_wt d'
    exact (gHolds_fvSubst F θ w).mpr (ih _ (C.setFvar F _ hF) (fun h hm =>
      (gHolds_fvSubst F θ (Classical.choice (hb h hm))).mp (hh _ (List.mem_map_of_mem hm))))
  | weaken hs hs' c _ hsub _ ih =>
    intro F hF hh
    exact ih F hF (fun h hm => hh h (hsub h hm))

end PanZk.HolMeta
