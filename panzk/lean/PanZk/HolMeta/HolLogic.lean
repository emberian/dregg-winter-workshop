import PanZk.HolMeta.Complete

/-!
HOL's connectives, as terms, and their rules.

The ten rules have no connectives. HOL defines them as λ-terms:
`∀ = λP. P = (λx. T)`, and the others from it. Here they are terms, not
constants, so no definition is needed, and their introduction and
elimination rules are derived from the ten rules at the level of `Proves`.
With them, Diaconescu's argument derives excluded middle, and so double
negation elimination, from Hilbert choice.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

section Rules

variable {axs : List (List Term × Term)} {H : Term → Prop}

theorem proves_of_deriv {hs : List Term} {c : Term} (h : ∀ x, x ∈ hs → H x)
    (d : Deriv axs hs c) : Proves axs H c := ⟨hs, h, d⟩

/-- `betaConv` as a theorem about sets. -/
theorem proves_beta {bty cod : HolType} {body arg : Term} (wb : Wt [bty] body cod)
    (wa : Wt [] arg bty) :
    Proves axs H (semEqTerm (mkAppT (mkAbsT bty body cod) arg cod) (termSubst 0 arg body) cod) :=
  proves_of_deriv (fun _ h => by cases h) (Deriv.beta bty body cod arg ⟨wb⟩ ⟨wa⟩)

/-- From an equation of booleans and its left side, its right side. -/
theorem proves_eqT {t : Term} (h : Proves axs H (semEqTerm t tmT bTy)) : Proves axs H t :=
  proves_eqMp (proves_sym h) proves_T

/-- A boolean is true exactly when it equals `T`. -/
theorem proves_toEqT {t : Term} (h : Proves axs H t) :
    Proves axs H (semEqTerm t tmT bTy) :=
  proves_deduct (h.mono fun _ hx => Or.inl hx) (proves_T.mono fun _ hx => Or.inl hx)

end Rules

/-!
## Universal quantification
-/

def predTy (α : HolType) : HolType := arrowAt 0 α bTy

/-- `λx:α. T`. -/
def constTα (α : HolType) : Term := mkAbsT α tmT bTy

/-- `∀ = λP. P = (λx. T)`. -/
def allT (α : HolType) : Term :=
  mkAbsT (predTy α) (semEqTerm (.mk 0 (.bvar 0 (predTy α))) (constTα α) (predTy α)) bTy

/-- `∀x:α. body`, with `x` the outermost index of `body`. -/
def forallE (α : HolType) (body : Term) : Term :=
  mkAppT (allT α) (mkAbsT α body bTy) bTy

def wtConstTα (Γ : List HolType) (α : HolType) : Wt Γ (constTα α) (predTy α) :=
  Wt.abs Γ _ α bTy 0 0 (wtT (α :: Γ))

def wtAllT (Γ : List HolType) (α : HolType) : Wt Γ (allT α) (arrowAt 0 (predTy α) bTy) :=
  Wt.abs Γ _ (predTy α) bTy 0 0
    (wtSemEq (Wt.bvar (predTy α :: Γ) 0 (predTy α) 0 rfl) (wtConstTα (predTy α :: Γ) α))

def wtForallE {Γ : List HolType} {α : HolType} {body : Term} (wb : Wt (α :: Γ) body bTy) :
    Wt Γ (forallE α body) bTy :=
  Wt.app Γ _ _ (predTy α) bTy 0 0 (wtAllT Γ α) (Wt.abs Γ body α bTy 0 0 wb)

theorem lcAt_tmT (k : Nat) : lcAt k tmT = true := by
  simp [tmT, semEqTerm, idBool', mkAbsT, lcAt]

theorem termSubst_tmT (k : Nat) (a : Term) : termSubst k a tmT = tmT := by
  simp [tmT, semEqTerm, idBool', mkAbsT, termSubst]

theorem termSubst_constTα (k : Nat) (a : Term) (α : HolType) :
    termSubst k a (constTα α) = constTα α := by
  simp [constTα, mkAbsT, termSubst, termSubst_tmT]

section Forall

variable {axs : List (List Term × Term)} {H : Term → Prop}

/-- `∀x. body` is `(λx. body) = (λx. T)`. -/
theorem proves_forall_iff {α : HolType} {body : Term} (wb : Wt [α] body bTy) :
    Proves axs H (semEqTerm (forallE α body)
      (semEqTerm (mkAbsT α body bTy) (constTα α) (predTy α)) bTy) := by
  have h := proves_beta (axs := axs) (H := H)
    (Wt.bvar [predTy α] 0 (predTy α) 0 rfl |> fun w => wtSemEq w (wtConstTα [predTy α] α))
    (Wt.abs [] body α bTy 0 0 wb)
  simpa [forallE, allT, semEqTerm, termSubst, termSubst_constTα, bTy, predTy, mkAppT, mkAbsT]
    using h

/-- ∀-elimination. -/
theorem proves_forall_elim {α : HolType} {body a : Term} (wb : Wt [α] body bTy)
    (wa : Wt [] a α) (h : Proves axs H (forallE α body)) :
    Proves axs H (termSubst 0 a body) := by
  have h₁ : Proves axs H (semEqTerm (mkAbsT α body bTy) (constTα α) (predTy α)) :=
    proves_eqMp (proves_forall_iff wb) h
  have h₂ := proves_app h₁ (proves_refl (axs := axs) (H := H) wa)
  have hb₁ := proves_beta (axs := axs) (H := H) wb wa
  have hb₂ := proves_beta (axs := axs) (H := H) (wtT [α]) wa
  rw [termSubst_tmT] at hb₂
  exact proves_eqT (proves_trans (proves_trans (proves_sym hb₁) h₂) hb₂)

end Forall

section Intro

variable {axs : List (List Term × Term)} {H : Term → Prop}

theorem closeFv_tmT (k : Nat) (c : OTName) (α : HolType) : closeFv k c α tmT = tmT := by
  simp [tmT, semEqTerm, idBool', mkAbsT, closeFv]

theorem idZero_tmT : IdZero tmT := by
  simp [tmT, semEqTerm, idBool', mkAbsT, IdZero]

/-- ∀-introduction, given that closing the fresh variable gives the body back. -/
theorem proves_forall_intro_cl {α : HolType} {body : Term} (wb : Wt [α] body bTy)
    (c : OTName) (hfresh : ∀ h, H h → fvFree c α h)
    (hcl : closeFv 0 c α (termSubst 0 (.mk 0 (.fvar c α)) body) = body)
    (h : Proves axs H (termSubst 0 (.mk 0 (.fvar c α)) body)) :
    Proves axs H (forallE α body) := by
  obtain ⟨hs, hh, d⟩ := proves_toEqT h
  have dabs := Deriv.absThm hs _ _ bTy c α d (fun x hx => hfresh x (hh x hx))
  rw [hcl, closeFv_tmT] at dabs
  exact proves_eqMp (proves_sym (proves_forall_iff wb)) ⟨hs, hh, dabs⟩

/-- ∀-introduction: what holds of a fresh variable holds of every value. -/
theorem proves_forall_intro {α : HolType} {body : Term} (wb : Wt [α] body bTy) (hz : IdZero body)
    (c : OTName) (hfresh : ∀ h, H h → fvFree c α h) (hfb : fvFree c α body)
    (h : Proves axs H (termSubst 0 (.mk 0 (.fvar c α)) body)) :
    Proves axs H (forallE α body) :=
  proves_forall_intro_cl wb c hfresh (close_open c α wb [] rfl hfb hz) h

end Intro

/-!
## Conjunction and implication
-/

/-- The type of a curried binary boolean function. -/
def bin2 : HolType := arrowAt 0 bTy (arrowAt 0 bTy bTy)

/-- `f p q`, with `f` the outermost index. -/
def apply2 (p q : Term) : Term :=
  mkAppT (mkAppT (.mk 0 (.bvar 0 bin2)) p (arrowAt 0 bTy bTy)) q bTy

/-- `p ∧ q` is `(λf. f p q) = (λf. f T T)`. -/
def andT (p q : Term) : Term :=
  semEqTerm (mkAbsT bin2 (apply2 p q) bTy) (mkAbsT bin2 (apply2 tmT tmT) bTy) (arrowAt 0 bin2 bTy)

/-- `p ⇒ q` is `(p ∧ q) = p`. -/
def impT (p q : Term) : Term := semEqTerm (andT p q) p bTy

def wtApply2 {Γ : List HolType} {p q : Term} (wp : Wt (bin2 :: Γ) p bTy)
    (wq : Wt (bin2 :: Γ) q bTy) : Wt (bin2 :: Γ) (apply2 p q) bTy :=
  Wt.app _ _ q bTy bTy 0 0
    (Wt.app _ _ p bTy (arrowAt 0 bTy bTy) 0 0 (Wt.bvar (bin2 :: Γ) 0 bin2 0 rfl) wp) wq

def wtAndT {p q : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy) : Wt [] (andT p q) bTy :=
  wtSemEq (Wt.abs [] _ bin2 bTy 0 0 (wtApply2 (weakenR [bin2] (Γ := []) wp |> fun w => w)
      (weakenR [bin2] (Γ := []) wq)))
    (Wt.abs [] _ bin2 bTy 0 0 (wtApply2 (wtT [bin2]) (wtT [bin2])))

def wtImpT {p q : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy) : Wt [] (impT p q) bTy :=
  wtSemEq (wtAndT wp wq) wp

section AndImp

variable {axs : List (List Term × Term)} {H : Term → Prop}

/-- Congruence through a context with one hole, the outermost index. -/
theorem proves_congr {α β : HolType} {C a b : Term} (wC : Wt [α] C β) (wa : Wt [] a α)
    (wb : Wt [] b α) (h : Proves axs H (semEqTerm a b α)) :
    Proves axs H (semEqTerm (termSubst 0 a C) (termSubst 0 b C) β) := by
  have h₁ := proves_app (proves_refl (axs := axs) (H := H) (Wt.abs [] C α β 0 0 wC)) h
  exact proves_trans (proves_trans (proves_sym (proves_beta wC wa)) h₁) (proves_beta wC wb)

/-- `λx y. x`. -/
def kFst : Term := mkAbsT bTy (mkAbsT bTy (.mk 0 (.bvar 1 bTy)) bTy) (arrowAt 0 bTy bTy)

/-- `λx y. y`. -/
def kSnd : Term := mkAbsT bTy (mkAbsT bTy (.mk 0 (.bvar 0 bTy)) bTy) (arrowAt 0 bTy bTy)

def wtKFst : Wt [] kFst bin2 :=
  Wt.abs [] _ bTy (arrowAt 0 bTy bTy) 0 0
    (Wt.abs [bTy] _ bTy bTy 0 0 (Wt.bvar [bTy, bTy] 1 bTy 0 rfl))

def wtKSnd : Wt [] kSnd bin2 :=
  Wt.abs [] _ bTy (arrowAt 0 bTy bTy) 0 0
    (Wt.abs [bTy] _ bTy bTy 0 0 (Wt.bvar [bTy, bTy] 0 bTy 0 rfl))

/-- `(λf. f p q) K` reduces to `K p q`, and that to `p` or `q`. -/
theorem proves_sel {p q K res : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy) (wK : Wt [] K bin2)
    (hK : Proves axs H (semEqTerm (mkAppT (mkAppT K p (arrowAt 0 bTy bTy)) q bTy) res bTy)) :
    Proves axs H (semEqTerm (mkAppT (mkAbsT bin2 (apply2 p q) bTy) K bTy) res bTy) := by
  have hb := proves_beta (axs := axs) (H := H)
    (wtApply2 (weakenR [bin2] (Γ := []) wp) (weakenR [bin2] (Γ := []) wq)) wK
  have hs : termSubst 0 K (apply2 p q) = mkAppT (mkAppT K p (arrowAt 0 bTy bTy)) q bTy := by
    simp [apply2, mkAppT, termSubst, termSubst_closed _ p 0 (wt_lc wp),
      termSubst_closed _ q 0 (wt_lc wq)]
  rw [hs] at hb
  exact proves_trans hb hK

theorem proves_kFst {p q : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy) :
    Proves axs H (semEqTerm (mkAppT (mkAppT kFst p (arrowAt 0 bTy bTy)) q bTy) p bTy) := by
  have w1 : Wt [bTy] (mkAbsT bTy (.mk 0 (.bvar 1 bTy)) bTy) (arrowAt 0 bTy bTy) :=
    Wt.abs [bTy] _ bTy bTy 0 0 (Wt.bvar [bTy, bTy] 1 bTy 0 rfl)
  have hb₁ := proves_beta (axs := axs) (H := H) w1 wp
  have hs₁ : termSubst 0 p (mkAbsT bTy (.mk 0 (.bvar 1 bTy)) bTy) = mkAbsT bTy p bTy := by
    simp [mkAbsT, termSubst]
  rw [hs₁] at hb₁
  have h₂ := proves_app hb₁ (proves_refl (axs := axs) (H := H) wq)
  have hb₂ := proves_beta (axs := axs) (H := H) (weakenR [bTy] (Γ := []) wp) wq
  rw [termSubst_closed _ p 0 (wt_lc wp)] at hb₂
  exact proves_trans h₂ hb₂

theorem proves_kSnd {p q : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy) :
    Proves axs H (semEqTerm (mkAppT (mkAppT kSnd p (arrowAt 0 bTy bTy)) q bTy) q bTy) := by
  have w1 : Wt [bTy] (mkAbsT bTy (.mk 0 (.bvar 0 bTy)) bTy) (arrowAt 0 bTy bTy) :=
    Wt.abs [bTy] _ bTy bTy 0 0 (Wt.bvar [bTy, bTy] 0 bTy 0 rfl)
  have hb₁ := proves_beta (axs := axs) (H := H) w1 wp
  have hs₁ : termSubst 0 p (mkAbsT bTy (.mk 0 (.bvar 0 bTy)) bTy) =
      mkAbsT bTy (.mk 0 (.bvar 0 bTy)) bTy := by
    simp [mkAbsT, termSubst]
  rw [hs₁] at hb₁
  have h₂ := proves_app hb₁ (proves_refl (axs := axs) (H := H) wq)
  have hb₂ := proves_beta (axs := axs) (H := H) (Wt.bvar [bTy] 0 bTy 0 rfl) wq
  simp only [termSubst, if_true] at hb₂
  exact proves_trans h₂ hb₂

theorem proves_and_intro {p q : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy)
    (hp : Proves axs H p) (hq : Proves axs H q) : Proves axs H (andT p q) := by
  have wC₁ : Wt [bTy] (mkAbsT bin2 (apply2 (.mk 0 (.bvar 1 bTy)) q) bTy) (arrowAt 0 bin2 bTy) :=
    Wt.abs [bTy] _ bin2 bTy 0 0
      (wtApply2 (Wt.bvar [bin2, bTy] 1 bTy 0 rfl) (weakenR [bin2, bTy] (Γ := []) wq))
  have h₁ := proves_congr wC₁ wp (wtT []) (proves_toEqT hp)
  have wC₂ : Wt [bTy] (mkAbsT bin2 (apply2 tmT (.mk 0 (.bvar 1 bTy))) bTy) (arrowAt 0 bin2 bTy) :=
    Wt.abs [bTy] _ bin2 bTy 0 0 (wtApply2 (wtT [bin2, bTy]) (Wt.bvar [bin2, bTy] 1 bTy 0 rfl))
  have h₂ := proves_congr wC₂ wq (wtT []) (proves_toEqT hq)
  have e₁ : termSubst 0 p (mkAbsT bin2 (apply2 (.mk 0 (.bvar 1 bTy)) q) bTy) =
      mkAbsT bin2 (apply2 p q) bTy := by
    simp [mkAbsT, apply2, mkAppT, termSubst, termSubst_closed _ q 1 (lcAt_mono q (Nat.zero_le _) (wt_lc wq))]
  have e₂ : termSubst 0 tmT (mkAbsT bin2 (apply2 (.mk 0 (.bvar 1 bTy)) q) bTy) =
      mkAbsT bin2 (apply2 tmT q) bTy := by
    simp [mkAbsT, apply2, mkAppT, termSubst, termSubst_closed _ q 1 (lcAt_mono q (Nat.zero_le _) (wt_lc wq))]
  have e₃ : termSubst 0 q (mkAbsT bin2 (apply2 tmT (.mk 0 (.bvar 1 bTy))) bTy) =
      mkAbsT bin2 (apply2 tmT q) bTy := by
    simp [mkAbsT, apply2, mkAppT, termSubst, termSubst_tmT]
  have e₄ : termSubst 0 tmT (mkAbsT bin2 (apply2 tmT (.mk 0 (.bvar 1 bTy))) bTy) =
      mkAbsT bin2 (apply2 tmT tmT) bTy := by
    simp [mkAbsT, apply2, mkAppT, termSubst, termSubst_tmT]
  rw [e₁, e₂] at h₁
  rw [e₃, e₄] at h₂
  exact proves_trans h₁ h₂

theorem proves_and_elim₁ {p q : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy)
    (h : Proves axs H (andT p q)) : Proves axs H p := by
  have h₁ := proves_app h (proves_refl (axs := axs) (H := H) wtKFst)
  have l := proves_sel (axs := axs) (H := H) wp wq wtKFst (proves_kFst wp wq)
  have r := proves_sel (axs := axs) (H := H) (wtT []) (wtT []) wtKFst (proves_kFst (wtT []) (wtT []))
  exact proves_eqT (proves_trans (proves_trans (proves_sym l) h₁) r)

theorem proves_and_elim₂ {p q : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy)
    (h : Proves axs H (andT p q)) : Proves axs H q := by
  have h₁ := proves_app h (proves_refl (axs := axs) (H := H) wtKSnd)
  have l := proves_sel (axs := axs) (H := H) wp wq wtKSnd (proves_kSnd wp wq)
  have r := proves_sel (axs := axs) (H := H) (wtT []) (wtT []) wtKSnd (proves_kSnd (wtT []) (wtT []))
  exact proves_eqT (proves_trans (proves_trans (proves_sym l) h₁) r)

/-- ⇒-introduction. -/
theorem proves_imp_intro {p q : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy)
    (h : Proves axs (fun x => H x ∨ x = p) q) : Proves axs H (impT p q) :=
  proves_deduct (proves_and_intro wp wq (proves_assume ⟨wp⟩ (Or.inr rfl)) h)
    (proves_and_elim₁ wp wq (proves_assume ⟨wtAndT wp wq⟩ (Or.inr rfl)))

/-- Modus ponens. -/
theorem proves_imp_elim {p q : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy)
    (h : Proves axs H (impT p q)) (hp : Proves axs H p) : Proves axs H q :=
  proves_and_elim₂ wp wq (proves_eqMp (proves_sym h) hp)

end AndImp

/-!
## Fresh names
-/

/-- A name longer than every name in the listed terms. -/
def freshFor (ts : List Term) : OTName :=
  ⟨List.replicate ((ts.map fun t => (serTm t).length).sum) "z"⟩

theorem freshFor_fresh {ts : List Term} {t : Term} (ht : t ∈ ts) (ty : HolType) :
    fvFree (freshFor ts) ty t := by
  have hle := le_sum_of_mem _ _ (List.mem_map_of_mem (f := fun t => (serTm t).length) ht)
  have hshort := fvName_lt t (serTm t).length (Nat.le_refl _)
  refine leafAll_mono (fun _ _ _ h => h) (fun n _ hn hc => ?_) (fun _ h => h) t hshort
  rw [hc.1] at hn
  simp [freshFor] at hn
  omega

/-!
## Replacing a free variable
-/

/-- `t` with the free variable `n : ty` replaced by `a`. -/
noncomputable def fvRepl (n : OTName) (ty : HolType) (a : Term) : Term → Term
  | .mk id (.fvar n' ty') => if n' = n ∧ ty' = ty then a else .mk id (.fvar n' ty')
  | .mk id (.const n' p ty') => .mk id (.const n' p ty')
  | .mk id (.bvar i ty') => .mk id (.bvar i ty')
  | .mk id (.app f x ty') => .mk id (.app (fvRepl n ty a f) (fvRepl n ty a x) ty')
  | .mk id (.abs bty body ty') => .mk id (.abs bty (fvRepl n ty a body) ty')

/-- The substitution for free variables that replaces only `n : ty`. -/
noncomputable def fvSingle (n : OTName) (ty : HolType) (a : Term) (wa : Wt [] a ty) : FvMap :=
  fun n' ty' => if h : n' = n ∧ ty' = ty then some ⟨a, h.2 ▸ wa⟩ else none

/-- `fvRepl` is `fvSubst` with one entry, whenever the replacement is typed
at the variable's type in the empty context (it may have free variables).
It is kept separately because its lemmas do not need that typing. -/
theorem fvRepl_eq_fvSubst {n : OTName} {ty : HolType} {a : Term} (wa : Wt [] a ty) :
    (t : Term) → fvRepl n ty a t = fvSubst (fvSingle n ty a wa) t
  | .mk _ (.fvar n' ty') => by
    simp only [fvRepl, fvSubst, fvSingle]
    by_cases h : n' = n ∧ ty' = ty
    · rw [if_pos h, dif_pos h]
    · rw [if_neg h, dif_neg h]
  | .mk _ (.const _ _ _) => rfl
  | .mk _ (.bvar _ _) => rfl
  | .mk _ (.app f x _) => by
    simp only [fvRepl, fvSubst, fvRepl_eq_fvSubst wa f, fvRepl_eq_fvSubst wa x]
  | .mk _ (.abs _ b _) => by
    simp only [fvRepl, fvSubst, fvRepl_eq_fvSubst wa b]

theorem fvRepl_free {n : OTName} {ty : HolType} {a : Term} :
    (t : Term) → fvFree n ty t → fvRepl n ty a t = t
  | .mk _ (.fvar _ _), h => by
    simp only [fvFree, leafAll] at h
    simp only [fvRepl, if_neg h]
  | .mk _ (.const _ _ _), _ => rfl
  | .mk _ (.bvar _ _), _ => rfl
  | .mk _ (.app f x _), h => by
    simp only [fvFree, leafAll] at h
    simp only [fvRepl, fvRepl_free f h.1, fvRepl_free x h.2]
  | .mk _ (.abs _ body _), h => by
    simp only [fvFree, leafAll] at h
    simp only [fvRepl, fvRepl_free body h.2]

/-- Closing a variable and substituting a closed term for it replaces it. -/
theorem open_close {n : OTName} {ty : HolType} {a : Term} (ha : lcAt 0 a = true) :
    (t : Term) → (k : Nat) → lcAt k t = true →
      termSubst k a (closeFv k n ty t) = fvRepl n ty a t
  | .mk id (.fvar n' ty'), k, _ => by
    simp only [closeFv, fvRepl]
    split
    · simp [termSubst]
    · simp [termSubst]
  | .mk _ (.const _ _ _), _, _ => rfl
  | .mk _ (.bvar i _), k, h => by
    simp only [lcAt, decide_eq_true_eq] at h
    have h₁ : i ≠ k := by omega
    have h₂ : ¬ k < i := by omega
    simp [closeFv, termSubst, fvRepl, h₁, h₂]
  | .mk _ (.app f x _), k, h => by
    simp only [lcAt, Bool.and_eq_true] at h
    simp only [closeFv, termSubst, fvRepl, open_close ha f k h.1, open_close ha x k h.2]
  | .mk _ (.abs _ body _), k, h => by
    simp only [lcAt] at h
    simp only [closeFv, termSubst, fvRepl, open_close ha body (k + 1) h]

/-!
## Named binders

`∀n. B` and `λn. B` bind the free variable `n` of a closed term `B` by
closing it. Their rules need no condition on identifiers except at the
bound variable's own occurrences.
-/

theorem closeFv_id {name : OTName} {ty : HolType} :
    (t : Term) → (k : Nat) → fvFree name ty t → closeFv k name ty t = t
  | .mk _ (.fvar n tty), k, hf => by
    simp only [fvFree, leafAll] at hf
    simp only [closeFv, if_neg hf]
  | .mk _ (.bvar _ _), _, _ => rfl
  | .mk _ (.const _ _ _), _, _ => rfl
  | .mk _ (.app f a _), k, hf => by
    simp only [fvFree, leafAll] at hf
    simp only [closeFv, closeFv_id f k hf.1, closeFv_id a k hf.2]
  | .mk _ (.abs _ body _), k, hf => by
    simp only [fvFree, leafAll] at hf
    simp only [closeFv, closeFv_id body (k + 1) hf.2]

/-- Replacing one variable and closing another commute, when the
replacement does not mention the closed one. -/
theorem fvRepl_closeFv {x y : OTName} {tx ty : HolType} {a : Term}
    (hxy : ¬ (x = y ∧ tx = ty)) (ha : fvFree y ty a) :
    (t : Term) → (k : Nat) →
      fvRepl x tx a (closeFv k y ty t) = closeFv k y ty (fvRepl x tx a t)
  | .mk id (.fvar n tn), k => by
    by_cases h₁ : n = y ∧ tn = ty
    · have h₂ : ¬ (n = x ∧ tn = tx) := fun h =>
        hxy ⟨h.1.symm.trans h₁.1, h.2.symm.trans h₁.2⟩
      simp only [closeFv, if_pos h₁, fvRepl, if_neg h₂]
    · by_cases h₂ : n = x ∧ tn = tx
      · simp only [closeFv, if_neg h₁, fvRepl, if_pos h₂, closeFv_id a k ha]
      · simp only [closeFv, if_neg h₁, fvRepl, if_neg h₂]
  | .mk _ (.const _ _ _), _ => rfl
  | .mk _ (.bvar _ _), _ => rfl
  | .mk _ (.app f b _), k => by
    simp only [closeFv, fvRepl, fvRepl_closeFv hxy ha f k, fvRepl_closeFv hxy ha b k]
  | .mk _ (.abs _ body _), k => by
    simp only [closeFv, fvRepl, fvRepl_closeFv hxy ha body (k + 1)]

theorem fvFree_closeFv_self {y : OTName} {ty : HolType} :
    (t : Term) → (k : Nat) → fvFree y ty (closeFv k y ty t)
  | .mk _ (.fvar n tn), k => by
    by_cases h : n = y ∧ tn = ty
    · simp only [closeFv, if_pos h, fvFree, leafAll]
    · simp only [closeFv, if_neg h, fvFree, leafAll]
      exact h
  | .mk _ (.const _ _ _), _ => trivial
  | .mk _ (.bvar _ _), _ => trivial
  | .mk _ (.app f b _), k =>
    show fvFree y ty (closeFv k y ty f) ∧ fvFree y ty (closeFv k y ty b) from
      ⟨fvFree_closeFv_self f k, fvFree_closeFv_self b k⟩
  | .mk _ (.abs _ body _), k =>
    show True ∧ fvFree y ty (closeFv (k + 1) y ty body) from
      ⟨trivial, fvFree_closeFv_self body (k + 1)⟩

theorem fvFree_closeFv {z y : OTName} {tz ty : HolType} :
    (t : Term) → (k : Nat) → fvFree z tz t → fvFree z tz (closeFv k y ty t)
  | .mk _ (.fvar n tn), k, h => by
    by_cases h' : n = y ∧ tn = ty
    · simp only [closeFv, if_pos h', fvFree, leafAll]
    · simp only [closeFv, if_neg h']
      exact h
  | .mk _ (.const _ _ _), _, h => h
  | .mk _ (.bvar _ _), _, h => h
  | .mk _ (.app f b _), k, h =>
    show fvFree z tz (closeFv k y ty f) ∧ fvFree z tz (closeFv k y ty b) from
      ⟨fvFree_closeFv f k h.1, fvFree_closeFv b k h.2⟩
  | .mk _ (.abs _ body _), k, h =>
    show True ∧ fvFree z tz (closeFv (k + 1) y ty body) from
      ⟨trivial, fvFree_closeFv body (k + 1) h.2⟩

/-- Renaming the variable before closing it closes the same term, when
the new name is fresh and the old one's occurrences carry identifier
zero, which `fvRepl n ty (n : ty) B = B` says. -/
theorem close_rename {n c : OTName} {ty : HolType} :
    (B : Term) → (k : Nat) → fvFree c ty B → fvRepl n ty (.mk 0 (.fvar n ty)) B = B →
      closeFv k c ty (fvRepl n ty (.mk 0 (.fvar c ty)) B) = closeFv k n ty B
  | .mk id (.fvar n' ty'), k, hc, hz => by
    by_cases h : n' = n ∧ ty' = ty
    · simp only [fvRepl, if_pos h] at hz
      obtain ⟨rfl, rfl, rfl⟩ : 0 = id ∧ n = n' ∧ ty = ty' := by
        simp only [Term.mk.injEq, TKind.fvar.injEq] at hz
        exact hz
      simp [fvRepl, closeFv]
    · simp only [fvFree, leafAll] at hc
      simp only [fvRepl, if_neg h, closeFv, if_neg hc]
  | .mk _ (.const _ _ _), _, _, _ => rfl
  | .mk _ (.bvar _ _), _, _, _ => rfl
  | .mk _ (.app f a _), k, hc, hz => by
    simp only [fvFree, leafAll] at hc
    simp only [fvRepl, Term.mk.injEq, TKind.app.injEq] at hz
    simp only [fvRepl, closeFv, close_rename f k hc.1 hz.2.1, close_rename a k hc.2 hz.2.2.1]
  | .mk _ (.abs _ body _), k, hc, hz => by
    simp only [fvFree, leafAll] at hc
    simp only [fvRepl, Term.mk.injEq, TKind.abs.injEq] at hz
    simp only [fvRepl, closeFv, close_rename body (k + 1) hc.2 hz.2.2.1]

/-- `∀n. B`. -/
noncomputable def forallN (n : OTName) (α : HolType) (B : Term) : Term :=
  forallE α (closeFv 0 n α B)

noncomputable def wtForallN {B : Term} (n : OTName) (α : HolType) (wB : Wt [] B bTy) :
    Wt [] (forallN n α B) bTy :=
  wtForallE (closeWt n α (Γ := []) wB)

/-- `λn. B`. -/
noncomputable def lamN (n : OTName) (α : HolType) (B : Term) (β : HolType) : Term :=
  mkAbsT α (closeFv 0 n α B) β

noncomputable def wtLamN {B : Term} {β : HolType} (n : OTName) (α : HolType) (wB : Wt [] B β) :
    Wt [] (lamN n α B β) (arrowAt 0 α β) :=
  Wt.abs [] _ α β 0 0 (closeWt n α (Γ := []) wB)

theorem fvFree_allT (z : OTName) (tz α : HolType) : fvFree z tz (allT α) := by
  simp [fvFree, leafAll, allT, semEqTerm, constTα, tmT, idBool', mkAbsT]

theorem fvRepl_allT (x : OTName) (tx : HolType) (a : Term) (α : HolType) :
    fvRepl x tx a (allT α) = allT α :=
  fvRepl_free _ (fvFree_allT x tx α)

theorem fvFree_forallN_self (n : OTName) (α : HolType) (B : Term) : fvFree n α (forallN n α B) :=
  show fvFree n α (allT α) ∧ True ∧ fvFree n α (closeFv 0 n α B) from
    ⟨fvFree_allT _ _ _, trivial, fvFree_closeFv_self B 0⟩

theorem fvFree_forallN {z : OTName} {tz : HolType} (n : OTName) (α : HolType) {B : Term}
    (h : fvFree z tz B) : fvFree z tz (forallN n α B) :=
  show fvFree z tz (allT α) ∧ True ∧ fvFree z tz (closeFv 0 n α B) from
    ⟨fvFree_allT _ _ _, trivial, fvFree_closeFv B 0 h⟩

theorem fvFree_lamN_self (n : OTName) (α β : HolType) (B : Term) : fvFree n α (lamN n α B β) :=
  show True ∧ fvFree n α (closeFv 0 n α B) from ⟨trivial, fvFree_closeFv_self B 0⟩

theorem fvFree_lamN {z : OTName} {tz : HolType} (n : OTName) (α β : HolType) {B : Term}
    (h : fvFree z tz B) : fvFree z tz (lamN n α B β) :=
  show True ∧ fvFree z tz (closeFv 0 n α B) from ⟨trivial, fvFree_closeFv B 0 h⟩

theorem fvRepl_forallN {x n : OTName} {tx α : HolType} {a : Term} (hxn : ¬ (x = n ∧ tx = α))
    (ha : fvFree n α a) (B : Term) :
    fvRepl x tx a (forallN n α B) = forallN n α (fvRepl x tx a B) := by
  simp only [forallN, forallE, mkAppT, mkAbsT, fvRepl, fvRepl_allT, fvRepl_closeFv hxn ha]

section Named

variable {axs : List (List Term × Term)} {H : Term → Prop}

theorem proves_forallN_elim {n : OTName} {α : HolType} {B a : Term} (wB : Wt [] B bTy)
    (wa : Wt [] a α) (h : Proves axs H (forallN n α B)) : Proves axs H (fvRepl n α a B) := by
  have h₁ : Proves axs H (termSubst 0 a (closeFv 0 n α B)) :=
    proves_forall_elim (closeWt n α (Γ := []) wB) wa h
  rwa [open_close (wt_lc wa) B 0 (wt_lc wB)] at h₁

theorem proves_forallN_intro {n : OTName} {α : HolType} {B : Term} (wB : Wt [] B bTy)
    (hz : fvRepl n α (.mk 0 (.fvar n α)) B = B) (c : OTName)
    (hfresh : ∀ h, H h → fvFree c α h) (hcB : fvFree c α B)
    (h : Proves axs H (fvRepl n α (.mk 0 (.fvar c α)) B)) : Proves axs H (forallN n α B) := by
  have e₁ : termSubst 0 (.mk 0 (.fvar c α)) (closeFv 0 n α B) =
      fvRepl n α (.mk 0 (.fvar c α)) B := open_close rfl B 0 (wt_lc wB)
  refine proves_forall_intro_cl (closeWt n α (Γ := []) wB) c hfresh ?_ ?_
  · show closeFv 0 c α (termSubst 0 (.mk 0 (.fvar c α)) (closeFv 0 n α B)) = closeFv 0 n α B
    rw [e₁]
    exact close_rename B 0 hcB hz
  · show Proves axs H (termSubst 0 (.mk 0 (.fvar c α)) (closeFv 0 n α B))
    rw [e₁]
    exact h

theorem proves_lamN_beta {n : OTName} {α β : HolType} {B a : Term} (wB : Wt [] B β)
    (wa : Wt [] a α) :
    Proves axs H (semEqTerm (mkAppT (lamN n α B β) a β) (fvRepl n α a B) β) := by
  have h : Proves axs H
      (semEqTerm (mkAppT (lamN n α B β) a β) (termSubst 0 a (closeFv 0 n α B)) β) :=
    proves_beta (closeWt n α (Γ := []) wB) wa
  rwa [open_close (wt_lc wa) B 0 (wt_lc wB)] at h

theorem proves_lamN_congr {n : OTName} {α β : HolType} {B₁ B₂ : Term}
    (hfresh : ∀ h, H h → fvFree n α h) (h : Proves axs H (semEqTerm B₁ B₂ β)) :
    Proves axs H (semEqTerm (lamN n α B₁ β) (lamN n α B₂ β) (arrowAt 0 α β)) := by
  obtain ⟨hs, hh, d⟩ := h
  exact ⟨hs, hh, Deriv.absThm hs _ _ β n α d (fun x hx => hfresh x (hh x hx))⟩

end Named

/-!
## Disjunction
-/

def bVar (n : OTName) : Term := .mk 0 (.fvar n bTy)

/-- `(p ⇒ r) ⇒ ((q ⇒ r) ⇒ r)`. -/
def orBody (p q r : Term) : Term := impT (impT p r) (impT (impT q r) r)

/-- `p ∨ q` is `∀r. (p ⇒ r) ⇒ ((q ⇒ r) ⇒ r)`, for a variable `r` named `n`
that is free in neither disjunct. -/
noncomputable def orTn (p q : Term) (n : OTName) : Term := forallN n bTy (orBody p q (bVar n))

def wtOrBody {p q r : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy) (wr : Wt [] r bTy) :
    Wt [] (orBody p q r) bTy :=
  wtImpT (wtImpT wp wr) (wtImpT (wtImpT wq wr) wr)

noncomputable def wtOrTn {p q : Term} (n : OTName) (wp : Wt [] p bTy) (wq : Wt [] q bTy) :
    Wt [] (orTn p q n) bTy :=
  wtForallN n bTy (wtOrBody wp wq (Wt.fvar [] n bTy 0))

theorem fvRepl_tmT (x : OTName) (tx : HolType) (a : Term) : fvRepl x tx a tmT = tmT :=
  fvRepl_free tmT (by simp [fvFree, tmT, semEqTerm, idBool', mkAbsT, leafAll])

theorem fvRepl_tmF (x : OTName) (tx : HolType) (a : Term) : fvRepl x tx a tmF = tmF :=
  fvRepl_free tmF (by simp [fvFree, tmF, tmT, constT, semEqTerm, idBool', mkAbsT, leafAll])

theorem fvRepl_semEq (x : OTName) (tx : HolType) (a l r : Term) (α : HolType) :
    fvRepl x tx a (semEqTerm l r α) = semEqTerm (fvRepl x tx a l) (fvRepl x tx a r) α := by
  simp [semEqTerm, fvRepl]

theorem fvRepl_impT (x : OTName) (tx : HolType) (a p q : Term) :
    fvRepl x tx a (impT p q) = impT (fvRepl x tx a p) (fvRepl x tx a q) := by
  simp [impT, andT, apply2, mkAbsT, mkAppT, fvRepl_semEq, fvRepl, fvRepl_tmT]

theorem fvRepl_orBody (x : OTName) (tx : HolType) (a p q r : Term) :
    fvRepl x tx a (orBody p q r) =
      orBody (fvRepl x tx a p) (fvRepl x tx a q) (fvRepl x tx a r) := by
  simp [orBody, fvRepl_impT]

theorem fvRepl_var_self (n : OTName) (a : Term) : fvRepl n bTy a (.mk 0 (.fvar n bTy)) = a := by
  simp [fvRepl]

theorem fvRepl_bVar_self (n : OTName) (a : Term) : fvRepl n bTy a (bVar n) = a :=
  fvRepl_var_self n a

theorem fvFree_tmT (z : OTName) (tz : HolType) : fvFree z tz tmT := by
  simp [fvFree, tmT, semEqTerm, idBool', mkAbsT, leafAll]

theorem fvFree_tmF (z : OTName) (tz : HolType) : fvFree z tz tmF := by
  simp [fvFree, tmF, tmT, constT, semEqTerm, idBool', mkAbsT, leafAll]

theorem fvFree_semEq {z : OTName} {tz : HolType} {l r : Term} (α : HolType)
    (hl : fvFree z tz l) (hr : fvFree z tz r) : fvFree z tz (semEqTerm l r α) :=
  show (True ∧ fvFree z tz l) ∧ fvFree z tz r from ⟨⟨trivial, hl⟩, hr⟩

theorem fvFree_andT {z : OTName} {tz : HolType} {p q : Term}
    (hp : fvFree z tz p) (hq : fvFree z tz q) : fvFree z tz (andT p q) :=
  fvFree_semEq _
    (show True ∧ ((True ∧ fvFree z tz p) ∧ fvFree z tz q) from ⟨trivial, ⟨trivial, hp⟩, hq⟩)
    (show True ∧ ((True ∧ fvFree z tz tmT) ∧ fvFree z tz tmT) from
      ⟨trivial, ⟨trivial, fvFree_tmT _ _⟩, fvFree_tmT _ _⟩)

theorem fvFree_impT {z : OTName} {tz : HolType} {p q : Term}
    (hp : fvFree z tz p) (hq : fvFree z tz q) : fvFree z tz (impT p q) :=
  fvFree_semEq _ (fvFree_andT hp hq) hp

theorem fvFree_orBody {z : OTName} {tz : HolType} {p q r : Term}
    (hp : fvFree z tz p) (hq : fvFree z tz q) (hr : fvFree z tz r) :
    fvFree z tz (orBody p q r) :=
  fvFree_impT (fvFree_impT hp hr) (fvFree_impT (fvFree_impT hq hr) hr)

theorem fvFree_orTn {z : OTName} {tz : HolType} {p q : Term} (n : OTName)
    (hp : fvFree z tz p) (hq : fvFree z tz q) : fvFree z tz (orTn p q n) := by
  by_cases h : z = n ∧ tz = bTy
  · obtain ⟨rfl, rfl⟩ := h
    exact fvFree_forallN_self _ _ _
  · exact fvFree_forallN _ _ (fvFree_orBody hp hq (show ¬ (n = z ∧ bTy = tz) from
      fun h' => h ⟨h'.1.symm, h'.2.symm⟩))

theorem orBody_fix {n : OTName} {p q : Term} (hp : fvFree n bTy p) (hq : fvFree n bTy q) :
    fvRepl n bTy (.mk 0 (.fvar n bTy)) (orBody p q (bVar n)) = orBody p q (bVar n) := by
  rw [fvRepl_orBody, fvRepl_free p hp, fvRepl_free q hq, fvRepl_bVar_self]
  rfl

section Or

variable {axs : List (List Term × Term)} {H : Term → Prop}

/-- ∨-elimination. -/
theorem proves_or_elim {p q c : Term} {n : OTName} (wp : Wt [] p bTy) (wq : Wt [] q bTy)
    (wc : Wt [] c bTy) (hpn : fvFree n bTy p) (hqn : fvFree n bTy q)
    (h : Proves axs H (orTn p q n)) (hp : Proves axs (fun x => H x ∨ x = p) c)
    (hq : Proves axs (fun x => H x ∨ x = q) c) : Proves axs H c := by
  have h₁ := proves_forallN_elim (wtOrBody wp wq (Wt.fvar [] n bTy 0)) wc h
  rw [fvRepl_orBody, fvRepl_free p hpn, fvRepl_free q hqn, fvRepl_var_self] at h₁
  have h₂ := proves_imp_elim (wtImpT wp wc) (wtImpT (wtImpT wq wc) wc) h₁
    (proves_imp_intro wp wc hp)
  exact proves_imp_elim (wtImpT wq wc) wc h₂ (proves_imp_intro wq wc hq)

/-- ∨-introduction from either side. -/
theorem proves_or_intro {p q d : Term} {n : OTName} (wp : Wt [] p bTy) (wq : Wt [] q bTy)
    (hpn : fvFree n bTy p) (hqn : fvFree n bTy q) (hd : d = p ∨ d = q)
    (h : Proves axs H d) : Proves axs H (orTn p q n) := by
  obtain ⟨hs, hhs, dd⟩ := h
  let c := freshFor (bVar n :: p :: q :: hs)
  have hcp : fvFree c bTy p := freshFor_fresh (by simp) _
  have hcq : fvFree c bTy q := freshFor_fresh (by simp) _
  have hcn : fvFree c bTy (bVar n) := freshFor_fresh (by simp) _
  have hc : Wt [] (bVar c) bTy := Wt.fvar [] _ _ 0
  have hinner : Proves axs (fun x => x ∈ hs) (orBody p q (bVar c)) := by
    refine proves_imp_intro (wtImpT wp hc) (wtImpT (wtImpT wq hc) hc) ?_
    refine proves_imp_intro (wtImpT wq hc) hc ?_
    rcases hd with rfl | rfl
    · exact proves_imp_elim wp hc (proves_assume ⟨wtImpT wp hc⟩ (Or.inl (Or.inr rfl)))
        ⟨hs, fun x hx => Or.inl (Or.inl hx), dd⟩
    · exact proves_imp_elim wq hc (proves_assume ⟨wtImpT wq hc⟩ (Or.inr rfl))
        ⟨hs, fun x hx => Or.inl (Or.inl hx), dd⟩
  have hall : Proves axs (fun x => x ∈ hs) (orTn p q n) := by
    refine proves_forallN_intro (wtOrBody wp wq (Wt.fvar [] n bTy 0)) (orBody_fix hpn hqn) c
      (fun x hx => freshFor_fresh
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) _)
      (fvFree_orBody hcp hcq hcn) ?_
    rw [fvRepl_orBody, fvRepl_free p hpn, fvRepl_free q hqn, fvRepl_bVar_self]
    exact hinner
  exact hall.mono fun x hx => hhs x hx

end Or

end PanZk.HolMeta
