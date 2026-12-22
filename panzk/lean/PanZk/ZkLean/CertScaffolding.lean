/-
# PanZk.ZkLean.CertScaffolding — completeness of certificates, their cost, and shrinking them

* Every derivable judgement has a certificate: `hasType_complete`, `defEq_complete`,
  `hasType_iff_exists_tyCert`, `defEq_iff_exists_convCert`.
* `tyCertCost` / `convCertCost` count certificate constructors, one per rule application.
* `elimTyScaffolding` / `elimConvScaffolding` drop rule applications that cancel (double symmetry,
  transitivity with reflexivity, congruence of reflexivities, conversion along reflexivity). They
  return a certificate of the same judgement, term and type included, so they may be used
  anywhere, and in particular under a conversion or in a type.
* `elimScaffolding` also contracts `let`s and `β`-redexes of a proof. The proof term changes, its
  type does not: every candidate is checked again and kept only at the type it replaces and at no
  greater cost.
-/
import PanZk.ZkLean.TypeCheckCert
import Dsig.Tactics.StdAxioms

namespace PanZk.ZkLean.ProofCompiler

open PanZk.ZkLean

set_option autoImplicit false

/-! ## Completeness of certificates -/

theorem getAppFnArgs_mkApps_acc : ∀ (args : List Expr) (acc : Expr),
    Expr.getAppFnArgs (Expr.mkApps acc args) =
      ((Expr.getAppFnArgs acc).1, (Expr.getAppFnArgs acc).2 ++ args)
  | [], acc => by simp [Expr.mkApps]
  | a :: as, acc => by
    simp only [Expr.mkApps, getAppFnArgs_mkApps_acc as (.app acc a), Expr.getAppFnArgs,
      List.append_assoc, List.singleton_append]

theorem getAppFnArgs_mkApps_const (s : Nat) (us : List Level) (params : List Expr) :
    Expr.getAppFnArgs (Expr.mkApps (.const s us) params) = (.const s us, params) := by
  rw [getAppFnArgs_mkApps_acc]
  rfl

/-- One case per rule of `DefEq` and `HasType`: the certificate constructor of that rule. -/
local macro "certify_rules" : tactic => `(tactic| (
  · intro Γ e A _ ⟨c, hc⟩; exact ⟨.refl c, by simp [checkConv, hc]⟩
  · intro Γ a b A _ ⟨c, hc⟩; exact ⟨.symm c, by simp [checkConv, hc]⟩
  · intro Γ a b d A _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩; exact ⟨.trans c₁ c₂, by simp [checkConv, h₁, h₂]⟩
  · intro Γ a b A B u _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩; exact ⟨.convType c₁ c₂, by simp [checkConv, h₁, h₂]⟩
  · intro Γ A b a B _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩; exact ⟨.beta c₁ c₂, by simp [checkConv, h₁, h₂]⟩
  · intro Γ c us lps v A hd hl _ ⟨k, hk⟩; exact ⟨.delta k, by simp [checkConv, hk, hd, hl]⟩
  · intro Γ ty v b A _ ⟨k, hk⟩; exact ⟨.zetaLet k, by simp [checkConv, hk]⟩
  · intro Γ x ty v hf
    have hx := LCtx.find?_id hf
    simp only [LDecl.id] at hx
    exact ⟨.zetaFVar x, by simp [checkConv, hf, hx]⟩
  · intro Γ r us lps ri pre k cus cargs extra rule A hr hrule h1 h2 h3 _ ⟨c, hc⟩
    exact ⟨.iota r us pre k cus cargs extra c, by
      simp only [checkConv, hc, Option.bind_eq_bind, Option.bind_some, hr, hrule]
      rw [ite_eq_left ⟨h1, h2, h3, trivial⟩]⟩
  · intro Γ s i k cus cargs info f A hs hf _ ⟨c, hc⟩
    exact ⟨.projStruct s i k cus cargs c, by simp [checkConv, hc, hs, hf]⟩
  · intro Γ n nat z sc A hn _ ⟨c, hc⟩; exact ⟨.natLitSucc n c, by simp [checkConv, hc, hn]⟩
  · intro Γ nat z sc A hn _ ⟨c, hc⟩; exact ⟨.natLitZero c, by simp [checkConv, hc, hn]⟩
  · intro Γ u v A hu hp _ ⟨c, hc⟩; exact ⟨.sortEq v c, by simp [checkConv, hc, hu, hp]⟩
  · intro Γ c us vs A hu hp _ ⟨k, hk⟩
    exact ⟨.constLevels vs k, by
      simp only [checkConv, hk, Option.bind_eq_bind, Option.bind_some]; rw [ite_eq_left ⟨hu, hp⟩]⟩
  · intro Γ f f' a a' A B _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩; exact ⟨.congApp c₁ c₂, by simp [checkConv, h₁, h₂]⟩
  · intro Γ x A A' u b b' B hx _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    exact ⟨.congLam x c₁ c₂, by simp [checkConv, h₁, h₂, hx]⟩
  · intro Γ x A A' u b b' v hx _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    exact ⟨.congForall x c₁ c₂, by simp [checkConv, h₁, h₂, hx]⟩
  · intro Γ s i e e' us params F _ hF ⟨c, hc⟩
    exact ⟨.congProj s i c, by simp [checkConv, hc, getAppFnArgs_mkApps_const, hF]⟩
  · intro Γ f A B _ ⟨c, hc⟩; exact ⟨.etaLam c, by simp [checkConv, hc]⟩
  · intro Γ p q P _ _ _ ⟨cP, hP⟩ ⟨cp, hp⟩ ⟨cq, hq⟩
    exact ⟨.proofIrrel cp cq cP, by simp [checkConv, hP, hp, hq]⟩
  · intro Γ x d hf; exact ⟨.fvar x, by simp [checkTy, hf, LCtx.find?_id hf]⟩
  · intro Γ u hu; exact ⟨.sort u, by simp [checkTy, hu]⟩
  · intro Γ c us ci hc hl hp
    exact ⟨.const c us, by simp only [checkTy, hc]; rw [ite_eq_left ⟨hl, hp⟩]⟩
  · intro Γ f a A B _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩; exact ⟨.app c₁ c₂, by simp [checkTy, h₁, h₂]⟩
  · intro Γ x A u b B hx _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩; exact ⟨.lam x c₁ c₂, by simp [checkTy, h₁, h₂, hx]⟩
  · intro Γ x A u B v hx _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    exact ⟨.forallE x c₁ c₂, by simp [checkTy, h₁, h₂, hx]⟩
  · intro Γ x A u v b B hx _ _ _ ⟨cA, hA⟩ ⟨cv, hv⟩ ⟨cb, hb⟩
    exact ⟨.letE x cA cv cb, by simp [checkTy, hA, hv, hb, hx]⟩
  · intro Γ n nat z sc hn; exact ⟨.lit n, by simp [checkTy, hn]⟩
  · intro Γ s i e us params F _ hF ⟨c, hc⟩
    exact ⟨.proj s i c, by simp [checkTy, hc, getAppFnArgs_mkApps_const, hF]⟩
  · intro Γ e A B u _ _ ⟨c, hc⟩ ⟨cc, hcc⟩; exact ⟨.conv c cc, by simp [checkTy, hc, hcc]⟩
  · intro Γ a b A _ ⟨c, hc⟩; exact ⟨.ofDefEq c, by simp [checkTy, hc]⟩))

/-- Every derivable typing has a certificate. -/
theorem hasType_complete (env : TCtx) {Γ : LCtx} {e A : Expr} (h : HasType env Γ e A) :
    ∃ c : TyCert, checkTy env Γ c = some (e, A) := by
  refine @HasType.rec env
    (fun Γ a b A _ => ∃ c : ConvCert, checkConv env Γ c = some (a, b, A))
    (fun Γ e A _ => ∃ c : TyCert, checkTy env Γ c = some (e, A))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ Γ e A h
  certify_rules

/-- Every derivable equation has a certificate. -/
theorem defEq_complete (env : TCtx) {Γ : LCtx} {a b A : Expr} (h : DefEq env Γ a b A) :
    ∃ c : ConvCert, checkConv env Γ c = some (a, b, A) := by
  refine @DefEq.rec env
    (fun Γ a b A _ => ∃ c : ConvCert, checkConv env Γ c = some (a, b, A))
    (fun Γ e A _ => ∃ c : TyCert, checkTy env Γ c = some (e, A))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ Γ a b A h
  certify_rules

theorem hasType_iff_exists_tyCert (env : TCtx) (Γ : LCtx) (e A : Expr) :
    HasType env Γ e A ↔ ∃ c : TyCert, checkTy env Γ c = some (e, A) :=
  ⟨hasType_complete env, fun ⟨c, hc⟩ => checkTy_sound env Γ c e A hc⟩

theorem defEq_iff_exists_convCert (env : TCtx) (Γ : LCtx) (a b A : Expr) :
    DefEq env Γ a b A ↔ ∃ c : ConvCert, checkConv env Γ c = some (a, b, A) :=
  ⟨defEq_complete env, fun ⟨c, hc⟩ => checkConv_sound env Γ c a b A hc⟩

/-! ## Cost -/

mutual
/-- Number of rule applications in a `ConvCert`, those of its typings included. -/
def convCertCost : ConvCert → Nat
  | .zetaFVar _ => 1
  | .refl c | .delta c | .zetaLet c | .iota _ _ _ _ _ _ _ c | .projStruct _ _ _ _ _ c
  | .natLitSucc _ c | .natLitZero c | .sortEq _ c | .constLevels _ c | .etaLam c => 1 + tyCertCost c
  | .symm c | .congProj _ _ c => 1 + convCertCost c
  | .trans c₁ c₂ | .convType c₁ c₂ | .congApp c₁ c₂ | .congLam _ c₁ c₂ | .congForall _ c₁ c₂ =>
    1 + convCertCost c₁ + convCertCost c₂
  | .beta c₁ c₂ => 1 + tyCertCost c₁ + tyCertCost c₂
  | .proofIrrel cp cq cP => 1 + tyCertCost cp + tyCertCost cq + tyCertCost cP

/-- Number of rule applications in a `TyCert`, those of its conversions included. -/
def tyCertCost : TyCert → Nat
  | .fvar _ | .sort _ | .const _ _ | .lit _ => 1
  | .app c₁ c₂ | .lam _ c₁ c₂ | .forallE _ c₁ c₂ => 1 + tyCertCost c₁ + tyCertCost c₂
  | .letE _ cA cv cb => 1 + tyCertCost cA + tyCertCost cv + tyCertCost cb
  | .proj _ _ c => 1 + tyCertCost c
  | .conv c cc => 1 + tyCertCost c + convCertCost cc
  | .ofDefEq c => 1 + convCertCost c
end

theorem convCertCost_pos (c : ConvCert) : 1 ≤ convCertCost c := by
  cases c <;> simp only [convCertCost] <;> omega

theorem tyCertCost_pos (c : TyCert) : 1 ≤ tyCertCost c := by
  cases c <;> simp only [tyCertCost] <;> omega

/-! ## Rewrites that keep the judgement -/

mutual
/-- Cancel symmetry, transitivity, congruence and change of type against reflexivity. -/
def elimConvScaffolding : ConvCert → ConvCert
  | .refl c => .refl (elimTyScaffolding c)
  | .symm c =>
    match elimConvScaffolding c with
    | .refl e => .refl e
    | .symm c' => c'
    | c' => .symm c'
  | .trans c₁ c₂ =>
    match elimConvScaffolding c₁, elimConvScaffolding c₂ with
    | .refl _, c₂' => c₂'
    | c₁', .refl _ => c₁'
    | c₁', c₂' => .trans c₁' c₂'
  | .convType c cA =>
    match elimConvScaffolding cA with
    | .refl _ => elimConvScaffolding c
    | cA' => .convType (elimConvScaffolding c) cA'
  | .beta cf ca => .beta (elimTyScaffolding cf) (elimTyScaffolding ca)
  | .delta c => .delta (elimTyScaffolding c)
  | .zetaLet c => .zetaLet (elimTyScaffolding c)
  | .zetaFVar x => .zetaFVar x
  | .iota r us pre k cus cargs extra c => .iota r us pre k cus cargs extra (elimTyScaffolding c)
  | .projStruct s i k cus cargs c => .projStruct s i k cus cargs (elimTyScaffolding c)
  | .natLitSucc n c => .natLitSucc n (elimTyScaffolding c)
  | .natLitZero c => .natLitZero (elimTyScaffolding c)
  | .sortEq v c => .sortEq v (elimTyScaffolding c)
  | .constLevels vs c => .constLevels vs (elimTyScaffolding c)
  | .congApp c₁ c₂ =>
    match elimConvScaffolding c₁, elimConvScaffolding c₂ with
    | .refl f, .refl a => .refl (.app f a)
    | c₁', c₂' => .congApp c₁' c₂'
  | .congLam x c₁ c₂ =>
    match elimConvScaffolding c₁, elimConvScaffolding c₂ with
    | .refl A, .refl b => .refl (.lam x A b)
    | c₁', c₂' => .congLam x c₁' c₂'
  | .congForall x c₁ c₂ =>
    match elimConvScaffolding c₁, elimConvScaffolding c₂ with
    | .refl A, .refl b => .refl (.forallE x A b)
    | c₁', c₂' => .congForall x c₁' c₂'
  | .congProj s i c =>
    match elimConvScaffolding c with
    | .refl e => .refl (.proj s i e)
    | c' => .congProj s i c'
  | .etaLam c => .etaLam (elimTyScaffolding c)
  | .proofIrrel cp cq cP =>
    .proofIrrel (elimTyScaffolding cp) (elimTyScaffolding cq) (elimTyScaffolding cP)

/-- Drop conversions along reflexivity and typings read off a reflexivity. -/
def elimTyScaffolding : TyCert → TyCert
  | .fvar x => .fvar x
  | .sort u => .sort u
  | .const c us => .const c us
  | .lit n => .lit n
  | .app cf ca => .app (elimTyScaffolding cf) (elimTyScaffolding ca)
  | .lam x cA cb => .lam x (elimTyScaffolding cA) (elimTyScaffolding cb)
  | .forallE x cA cB => .forallE x (elimTyScaffolding cA) (elimTyScaffolding cB)
  | .letE x cA cv cb => .letE x (elimTyScaffolding cA) (elimTyScaffolding cv) (elimTyScaffolding cb)
  | .proj s i c => .proj s i (elimTyScaffolding c)
  | .conv c cc =>
    match elimConvScaffolding cc with
    | .refl _ => elimTyScaffolding c
    | cc' => .conv (elimTyScaffolding c) cc'
  | .ofDefEq c =>
    match elimConvScaffolding c with
    | .refl e => e
    | c' => .ofDefEq c'
end

mutual
theorem elimConvScaffolding_cost : ∀ c : ConvCert,
    convCertCost (elimConvScaffolding c) ≤ convCertCost c
  | .zetaFVar _ => Nat.le_refl _
  | .refl c | .delta c | .zetaLet c | .iota _ _ _ _ _ _ _ c | .projStruct _ _ _ _ _ c
  | .natLitSucc _ c | .natLitZero c | .sortEq _ c | .constLevels _ c | .etaLam c => by
    have ih := elimTyScaffolding_cost c
    simp only [elimConvScaffolding, convCertCost]; omega
  | .beta c₁ c₂ => by
    have ih₁ := elimTyScaffolding_cost c₁
    have ih₂ := elimTyScaffolding_cost c₂
    simp only [elimConvScaffolding, convCertCost]; omega
  | .proofIrrel c₁ c₂ c₃ => by
    have ih₁ := elimTyScaffolding_cost c₁
    have ih₂ := elimTyScaffolding_cost c₂
    have ih₃ := elimTyScaffolding_cost c₃
    simp only [elimConvScaffolding, convCertCost]; omega
  | .symm c | .congProj _ _ c => by
    have ih := elimConvScaffolding_cost c
    simp only [elimConvScaffolding, convCertCost]
    split <;> rename_i heq <;> (try rw [heq] at ih) <;>
      simp only [convCertCost, tyCertCost] at ih ⊢ <;> omega
  | .trans c₁ c₂ | .congApp c₁ c₂ | .congLam _ c₁ c₂ | .congForall _ c₁ c₂ => by
    have ih₁ := elimConvScaffolding_cost c₁
    have ih₂ := elimConvScaffolding_cost c₂
    simp only [elimConvScaffolding, convCertCost]
    split <;> (try simp only [*, convCertCost, tyCertCost] at ih₁ ih₂ ⊢) <;> omega
  | .convType c₁ c₂ => by
    have ih₁ := elimConvScaffolding_cost c₁
    have ih₂ := elimConvScaffolding_cost c₂
    simp only [elimConvScaffolding, convCertCost]
    split <;> (try simp only [convCertCost]) <;> omega

theorem elimTyScaffolding_cost : ∀ c : TyCert, tyCertCost (elimTyScaffolding c) ≤ tyCertCost c
  | .fvar _ | .sort _ | .const _ _ | .lit _ => Nat.le_refl _
  | .app c₁ c₂ | .lam _ c₁ c₂ | .forallE _ c₁ c₂ => by
    have ih₁ := elimTyScaffolding_cost c₁
    have ih₂ := elimTyScaffolding_cost c₂
    simp only [elimTyScaffolding, tyCertCost]; omega
  | .letE _ c₁ c₂ c₃ => by
    have ih₁ := elimTyScaffolding_cost c₁
    have ih₂ := elimTyScaffolding_cost c₂
    have ih₃ := elimTyScaffolding_cost c₃
    simp only [elimTyScaffolding, tyCertCost]; omega
  | .proj _ _ c => by
    have ih := elimTyScaffolding_cost c
    simp only [elimTyScaffolding, tyCertCost]; omega
  | .conv c cc => by
    have ih₁ := elimTyScaffolding_cost c
    have ih₂ := elimConvScaffolding_cost cc
    simp only [elimTyScaffolding, tyCertCost]
    split <;> (try simp only [tyCertCost]) <;> omega
  | .ofDefEq c => by
    have ih := elimConvScaffolding_cost c
    simp only [elimTyScaffolding, tyCertCost]
    split <;> rename_i heq <;> (try rw [heq] at ih) <;>
      simp only [convCertCost, tyCertCost] at ih ⊢ <;> omega
end

/-- Split a checker equation into its successful branch. -/
local macro "crack" h:ident : tactic => `(tactic| (
  simp only [checkConv, checkTy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Prod.exists] at $h:ident))

theorem checkConv_refl_inv {T : TCtx} {Γ : LCtx} {c : TyCert} {a b A : Expr}
    (h : checkConv T Γ (.refl c) = some (a, b, A)) : checkTy T Γ c = some (a, A) ∧ b = a := by
  crack h
  obtain ⟨e, S, hc, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact ⟨hc, rfl⟩

mutual
/-- `elimConvScaffolding` returns a certificate of the same equation at the same type. -/
theorem elimConvScaffolding_sound (env : TCtx) : ∀ (Γ : LCtx) (c : ConvCert) (r : Expr × Expr × Expr),
    checkConv env Γ c = some r → checkConv env Γ (elimConvScaffolding c) = some r
  | Γ, .zetaFVar _, _, h => h
  | Γ, .refl c, r, h | Γ, .delta c, r, h | Γ, .zetaLet c, r, h | Γ, .iota _ _ _ _ _ _ _ c, r, h
  | Γ, .projStruct _ _ _ _ _ c, r, h | Γ, .natLitSucc _ c, r, h | Γ, .natLitZero c, r, h
  | Γ, .sortEq _ c, r, h | Γ, .constLevels _ c, r, h | Γ, .etaLam c, r, h => by
    cases hc : checkTy env Γ c with
    | none => simp [checkConv, hc] at h
    | some p =>
      have ih := elimTyScaffolding_sound env Γ c p hc
      simp only [checkConv, elimConvScaffolding, hc, ih] at h ⊢
      exact h
  | Γ, .beta c₁ c₂, r, h => by
    cases h₁ : checkTy env Γ c₁ with
    | none => simp [checkConv, h₁] at h
    | some p =>
      cases h₂ : checkTy env Γ c₂ with
      | none => simp [checkConv, h₁, h₂] at h
      | some q =>
        have ih₁ := elimTyScaffolding_sound env Γ c₁ p h₁
        have ih₂ := elimTyScaffolding_sound env Γ c₂ q h₂
        simp only [checkConv, elimConvScaffolding, h₁, h₂, ih₁, ih₂] at h ⊢
        exact h
  | Γ, .proofIrrel c₁ c₂ c₃, r, h => by
    crack h
    obtain ⟨p, P, h₁, q, Q, h₂, s, S, h₃, h⟩ := h
    have ih₁ := elimTyScaffolding_sound env Γ c₁ _ h₁
    have ih₂ := elimTyScaffolding_sound env Γ c₂ _ h₂
    have ih₃ := elimTyScaffolding_sound env Γ c₃ _ h₃
    simp only [elimConvScaffolding, checkConv, ih₁, ih₂, ih₃, Option.bind_eq_bind, Option.bind_some]
    exact h
  | Γ, .symm c, r, h => by
    crack h
    obtain ⟨a, b, A, hc, rfl⟩ := h
    have ih := elimConvScaffolding_sound env Γ c _ hc
    simp only [elimConvScaffolding]
    split
    · rename_i e he; rw [he] at ih
      obtain ⟨_, rfl⟩ := checkConv_refl_inv ih; exact ih
    · rename_i c' he; rw [he] at ih
      crack ih
      obtain ⟨a', b', A', hc', hr⟩ := ih
      simp only [Prod.mk.injEq] at hr; obtain ⟨rfl, rfl, rfl⟩ := hr
      exact hc'
    · simp [checkConv, ih]
  | Γ, .trans c₁ c₂, r, h => by
    crack h
    obtain ⟨a, b, A, h₁, b', d, A', h₂, h⟩ := h
    split at h
    · rename_i hab; obtain ⟨rfl, rfl⟩ := hab
      simp only [Option.some.injEq] at h; subst h
      have ih₁ := elimConvScaffolding_sound env Γ c₁ _ h₁
      have ih₂ := elimConvScaffolding_sound env Γ c₂ _ h₂
      simp only [elimConvScaffolding]
      split
      · rename_i e _ he; rw [he] at ih₁
        obtain ⟨_, rfl⟩ := checkConv_refl_inv ih₁; exact ih₂
      · rename_i _ e he _; rw [he] at ih₂
        obtain ⟨_, rfl⟩ := checkConv_refl_inv ih₂; exact ih₁
      · simp [checkConv, ih₁, ih₂]
    · contradiction
  | Γ, .convType c₁ c₂, r, h => by
    crack h
    obtain ⟨a, b, A, h₁, A', B, S, h₂, h⟩ := h
    have ih₁ := elimConvScaffolding_sound env Γ c₁ _ h₁
    have ih₂ := elimConvScaffolding_sound env Γ c₂ _ h₂
    simp only [elimConvScaffolding]
    split
    · rename_i e he; rw [he] at ih₂
      obtain ⟨_, rfl⟩ := checkConv_refl_inv ih₂
      split at h
      · split at h
        · rename_i hA; subst hA
          simp only [Option.some.injEq] at h; subst h; exact ih₁
        · contradiction
      · contradiction
    · simp only [checkConv, ih₁, ih₂, Option.bind_eq_bind, Option.bind_some]; exact h
  | Γ, .congApp c₁ c₂, r, h => by
    crack h
    obtain ⟨f, f', F, h₁, a, a', X, h₂, h⟩ := h
    have ih₁ := elimConvScaffolding_sound env Γ c₁ _ h₁
    have ih₂ := elimConvScaffolding_sound env Γ c₂ _ h₂
    simp only [elimConvScaffolding]
    split
    · rename_i cf ca he₁ he₂; rw [he₁] at ih₁; rw [he₂] at ih₂
      obtain ⟨hf, rfl⟩ := checkConv_refl_inv ih₁
      obtain ⟨ha, rfl⟩ := checkConv_refl_inv ih₂
      split at h
      · split at h
        · rename_i hX; subst hX
          simp only [Option.some.injEq] at h; subst h
          simp [checkConv, checkTy, hf, ha]
        · contradiction
      · contradiction
    · simp only [checkConv, ih₁, ih₂, Option.bind_eq_bind, Option.bind_some]; exact h
  | Γ, .congLam x c₁ c₂, r, h => by
    crack h
    obtain ⟨A, A', S, h₁, b, b', B, h₂, h⟩ := h
    have ih₁ := elimConvScaffolding_sound env Γ c₁ _ h₁
    have ih₂ := elimConvScaffolding_sound env _ c₂ _ h₂
    simp only [elimConvScaffolding]
    split
    · rename_i cA cb he₁ he₂; rw [he₁] at ih₁; rw [he₂] at ih₂
      obtain ⟨hA, rfl⟩ := checkConv_refl_inv ih₁
      obtain ⟨hb, rfl⟩ := checkConv_refl_inv ih₂
      split at h
      · split at h
        · rename_i hx
          simp only [Option.some.injEq] at h; subst h
          simp [checkConv, checkTy, hA, hb, hx]
        · contradiction
      · contradiction
    · simp only [checkConv, ih₁, ih₂, Option.bind_eq_bind, Option.bind_some]; exact h
  | Γ, .congForall x c₁ c₂, r, h => by
    crack h
    obtain ⟨A, A', S, h₁, b, b', B, h₂, h⟩ := h
    have ih₁ := elimConvScaffolding_sound env Γ c₁ _ h₁
    have ih₂ := elimConvScaffolding_sound env _ c₂ _ h₂
    simp only [elimConvScaffolding]
    split
    · rename_i cA cb he₁ he₂; rw [he₁] at ih₁; rw [he₂] at ih₂
      obtain ⟨hA, rfl⟩ := checkConv_refl_inv ih₁
      obtain ⟨hb, rfl⟩ := checkConv_refl_inv ih₂
      split at h
      · split at h
        · rename_i hx
          simp only [Option.some.injEq] at h; subst h
          simp [checkConv, checkTy, hA, hb, hx]
        · contradiction
      · contradiction
    · simp only [checkConv, ih₁, ih₂, Option.bind_eq_bind, Option.bind_some]; exact h
  | Γ, .congProj s i c, r, h => by
    crack h
    obtain ⟨e, e', S, hc, h⟩ := h
    have ih := elimConvScaffolding_sound env Γ c _ hc
    simp only [elimConvScaffolding]
    split
    · rename_i ce he; rw [he] at ih
      obtain ⟨hce, rfl⟩ := checkConv_refl_inv ih
      split at h
      · rename_i s' us params hs
        split at h
        · rename_i hs'
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨F, hF, rfl⟩ := h
          subst hs'
          simp [checkConv, checkTy, hce, hs, hF]
        · contradiction
      · contradiction
    · simp only [checkConv, ih, Option.bind_eq_bind, Option.bind_some]; exact h

/-- `elimTyScaffolding` returns a certificate of the same term at the same type. -/
theorem elimTyScaffolding_sound (env : TCtx) : ∀ (Γ : LCtx) (c : TyCert) (r : Expr × Expr),
    checkTy env Γ c = some r → checkTy env Γ (elimTyScaffolding c) = some r
  | Γ, .fvar _, _, h | Γ, .sort _, _, h | Γ, .const _ _, _, h | Γ, .lit _, _, h => h
  | Γ, .app c₁ c₂, r, h => by
    crack h
    obtain ⟨p, P, h₁, q, Q, h₂, h⟩ := h
    have ih₁ := elimTyScaffolding_sound env Γ c₁ _ h₁
    have ih₂ := elimTyScaffolding_sound env Γ c₂ _ h₂
    simp only [elimTyScaffolding, checkTy, ih₁, ih₂, Option.bind_eq_bind, Option.bind_some]
    exact h
  | Γ, .lam x c₁ c₂, r, h | Γ, .forallE x c₁ c₂, r, h => by
    crack h
    obtain ⟨p, P, h₁, q, Q, h₂, h⟩ := h
    have ih₁ := elimTyScaffolding_sound env Γ c₁ _ h₁
    have ih₂ := elimTyScaffolding_sound env _ c₂ _ h₂
    simp only [elimTyScaffolding, checkTy, ih₁, ih₂, Option.bind_eq_bind, Option.bind_some]
    exact h
  | Γ, .letE x c₁ c₂ c₃, r, h => by
    crack h
    obtain ⟨p, P, h₁, q, Q, h₂, s, S, h₃, h⟩ := h
    have ih₁ := elimTyScaffolding_sound env Γ c₁ _ h₁
    have ih₂ := elimTyScaffolding_sound env Γ c₂ _ h₂
    have ih₃ := elimTyScaffolding_sound env _ c₃ _ h₃
    simp only [elimTyScaffolding, checkTy, ih₁, ih₂, ih₃, Option.bind_eq_bind, Option.bind_some]
    exact h
  | Γ, .proj s i c, r, h => by
    crack h
    obtain ⟨p, P, h₁, h⟩ := h
    have ih₁ := elimTyScaffolding_sound env Γ c _ h₁
    simp only [elimTyScaffolding, checkTy, ih₁, Option.bind_eq_bind, Option.bind_some]
    exact h
  | Γ, .conv c cc, r, h => by
    crack h
    obtain ⟨e, A, h₁, A', B, S, h₂, h⟩ := h
    have ih₁ := elimTyScaffolding_sound env Γ c _ h₁
    have ih₂ := elimConvScaffolding_sound env Γ cc _ h₂
    simp only [elimTyScaffolding]
    split
    · rename_i t he; rw [he] at ih₂
      obtain ⟨_, rfl⟩ := checkConv_refl_inv ih₂
      split at h
      · split at h
        · rename_i hA; subst hA
          simp only [Option.some.injEq] at h; subst h; exact ih₁
        · contradiction
      · contradiction
    · simp only [checkTy, ih₁, ih₂, Option.bind_eq_bind, Option.bind_some]; exact h
  | Γ, .ofDefEq c, r, h => by
    crack h
    obtain ⟨a, b, A, hc, rfl⟩ := h
    have ih := elimConvScaffolding_sound env Γ c _ hc
    simp only [elimTyScaffolding]
    split
    · rename_i t he; rw [he] at ih
      obtain ⟨ht, rfl⟩ := checkConv_refl_inv ih; exact ht
    · simp [checkTy, ih]
end

/-! ## Substituting a certificate for a local variable -/

/-- Substitute free variable `x` with `v` inside an `Expr`. -/
def substFVarExpr (x : Nat) (v : Expr) : Expr → Expr
  | .bvar i => .bvar i
  | .fvar y => if y == x then v else .fvar y
  | .sort u => .sort u
  | .const c us => .const c us
  | .lit l => .lit l
  | .app f a => .app (substFVarExpr x v f) (substFVarExpr x v a)
  | .lam ty b => .lam (substFVarExpr x v ty) (substFVarExpr x v b)
  | .forallE ty b => .forallE (substFVarExpr x v ty) (substFVarExpr x v b)
  | .letE ty val b => .letE (substFVarExpr x v ty) (substFVarExpr x v val) (substFVarExpr x v b)
  | .proj s i e => .proj s i (substFVarExpr x v e)

mutual
/-- Number of leaves of a `ConvCert` that cite `x`. -/
def convCertFVarUses (x : Nat) : ConvCert → Nat
  | .zetaFVar y => if y == x then 1 else 0
  | .refl c | .delta c | .zetaLet c | .iota _ _ _ _ _ _ _ c | .projStruct _ _ _ _ _ c
  | .natLitSucc _ c | .natLitZero c | .sortEq _ c | .constLevels _ c | .etaLam c =>
    tyCertFVarUses x c
  | .symm c | .congProj _ _ c => convCertFVarUses x c
  | .trans c₁ c₂ | .convType c₁ c₂ | .congApp c₁ c₂ => convCertFVarUses x c₁ + convCertFVarUses x c₂
  | .congLam y c₁ c₂ | .congForall y c₁ c₂ =>
    convCertFVarUses x c₁ + (if y == x then 0 else convCertFVarUses x c₂)
  | .beta c₁ c₂ => tyCertFVarUses x c₁ + tyCertFVarUses x c₂
  | .proofIrrel cp cq cP => tyCertFVarUses x cp + tyCertFVarUses x cq + tyCertFVarUses x cP

/-- Number of leaves of a `TyCert` that cite `x`. -/
def tyCertFVarUses (x : Nat) : TyCert → Nat
  | .fvar y => if y == x then 1 else 0
  | .sort _ | .const _ _ | .lit _ => 0
  | .app c₁ c₂ => tyCertFVarUses x c₁ + tyCertFVarUses x c₂
  | .lam y cA cb | .forallE y cA cb =>
    tyCertFVarUses x cA + (if y == x then 0 else tyCertFVarUses x cb)
  | .letE y cA cv cb =>
    tyCertFVarUses x cA + tyCertFVarUses x cv + (if y == x then 0 else tyCertFVarUses x cb)
  | .proj _ _ c => tyCertFVarUses x c
  | .conv c cc => tyCertFVarUses x c + convCertFVarUses x cc
  | .ofDefEq c => convCertFVarUses x c
end

mutual
/-- Replace citations of `x` by the typing `cv` of `v`; `x ≡ v` becomes `v ≡ v`. -/
def substFVarConv (x : Nat) (v : Expr) (cv : TyCert) : ConvCert → ConvCert
  | .refl c => .refl (substFVarTy x v cv c)
  | .symm c => .symm (substFVarConv x v cv c)
  | .trans c₁ c₂ => .trans (substFVarConv x v cv c₁) (substFVarConv x v cv c₂)
  | .convType c₁ c₂ => .convType (substFVarConv x v cv c₁) (substFVarConv x v cv c₂)
  | .beta c₁ c₂ => .beta (substFVarTy x v cv c₁) (substFVarTy x v cv c₂)
  | .delta c => .delta (substFVarTy x v cv c)
  | .zetaLet c => .zetaLet (substFVarTy x v cv c)
  | .zetaFVar y => if y == x then .refl cv else .zetaFVar y
  | .iota r us pre k cus cargs extra c =>
    .iota r us (pre.map (substFVarExpr x v)) k cus (cargs.map (substFVarExpr x v))
      (extra.map (substFVarExpr x v)) (substFVarTy x v cv c)
  | .projStruct s i k cus cargs c =>
    .projStruct s i k cus (cargs.map (substFVarExpr x v)) (substFVarTy x v cv c)
  | .natLitSucc n c => .natLitSucc n (substFVarTy x v cv c)
  | .natLitZero c => .natLitZero (substFVarTy x v cv c)
  | .sortEq w c => .sortEq w (substFVarTy x v cv c)
  | .constLevels vs c => .constLevels vs (substFVarTy x v cv c)
  | .congApp c₁ c₂ => .congApp (substFVarConv x v cv c₁) (substFVarConv x v cv c₂)
  | .congLam y c₁ c₂ =>
    .congLam y (substFVarConv x v cv c₁) (if y == x then c₂ else substFVarConv x v cv c₂)
  | .congForall y c₁ c₂ =>
    .congForall y (substFVarConv x v cv c₁) (if y == x then c₂ else substFVarConv x v cv c₂)
  | .congProj s i c => .congProj s i (substFVarConv x v cv c)
  | .etaLam c => .etaLam (substFVarTy x v cv c)
  | .proofIrrel cp cq cP =>
    .proofIrrel (substFVarTy x v cv cp) (substFVarTy x v cv cq) (substFVarTy x v cv cP)

/-- Replace citations of `x` by the typing `cv` of `v`. -/
def substFVarTy (x : Nat) (v : Expr) (cv : TyCert) : TyCert → TyCert
  | .fvar y => if y == x then cv else .fvar y
  | .sort u => .sort u
  | .const c us => .const c us
  | .lit n => .lit n
  | .app c₁ c₂ => .app (substFVarTy x v cv c₁) (substFVarTy x v cv c₂)
  | .lam y cA cb => .lam y (substFVarTy x v cv cA) (if y == x then cb else substFVarTy x v cv cb)
  | .forallE y cA cB =>
    .forallE y (substFVarTy x v cv cA) (if y == x then cB else substFVarTy x v cv cB)
  | .letE y cA cw cb =>
    .letE y (substFVarTy x v cv cA) (substFVarTy x v cv cw)
      (if y == x then cb else substFVarTy x v cv cb)
  | .proj s i c => .proj s i (substFVarTy x v cv c)
  | .conv c cc => .conv (substFVarTy x v cv c) (substFVarConv x v cv cc)
  | .ofDefEq c => .ofDefEq (substFVarConv x v cv c)
end

/-! ## Contracting `let`s and `β`-redexes of a proof -/

/-- Take `cand` for `orig` when it checks at the same type and costs no more. -/
def acceptCut (env : TCtx) (Γ : LCtx) (orig cand : TyCert) : TyCert :=
  if tyCertCost cand ≤ tyCertCost orig then
    match checkTy env Γ orig, checkTy env Γ cand with
    | some (_, tyOrig), some (_, tyCand) => if tyCand = tyOrig then cand else orig
    | _, _ => orig
  else orig

theorem acceptCut_preserves (env : TCtx) (Γ : LCtx) (orig cand : TyCert) (e A : Expr)
    (horig : checkTy env Γ orig = some (e, A)) :
    ∃ e', checkTy env Γ (acceptCut env Γ orig cand) = some (e', A) := by
  unfold acceptCut
  split
  · rw [horig]
    cases hcand : checkTy env Γ cand with
    | none => exact ⟨e, horig⟩
    | some p =>
      dsimp only
      split
      · rename_i heq; subst heq; exact ⟨p.1, hcand⟩
      · exact ⟨e, horig⟩
  · exact ⟨e, horig⟩

theorem acceptCut_cost_le (env : TCtx) (Γ : LCtx) (orig cand : TyCert) :
    tyCertCost (acceptCut env Γ orig cand) ≤ tyCertCost orig := by
  unfold acceptCut
  split
  · rename_i hle
    split
    · split
      · exact hle
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem acceptCut_self (env : TCtx) (Γ : LCtx) (c : TyCert) : acceptCut env Γ c c = c := by
  unfold acceptCut
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

theorem acceptCut_taken (env : TCtx) (Γ : LCtx) (orig cand : TyCert) (e e' A : Expr)
    (h : checkTy env Γ orig = some (e, A)) (h' : checkTy env Γ cand = some (e', A))
    (hle : tyCertCost cand ≤ tyCertCost orig) : acceptCut env Γ orig cand = cand := by
  simp [acceptCut, hle, h, h']

/-- Contract the redexes along a proof. The typings of domains and the conversions are left as they
are: they fix the type, which `acceptCut` compares. Where an argument or a `let` value occurs in the
type, the candidate that keeps it is tried first. -/
def elimScaffoldingAux : Nat → TCtx → LCtx → TyCert → TyCert
  | 0, _, _, c => c
  | fuel + 1, env, Γ, c =>
    match c with
    | .conv c₀ cc => acceptCut env Γ c (.conv (elimScaffoldingAux fuel env Γ c₀) cc)
    | .proj s i ce => acceptCut env Γ c (.proj s i (elimScaffoldingAux fuel env Γ ce))
    | .lam x cA cb =>
      match checkTy env Γ cA with
      | some (A, _) => acceptCut env Γ c (.lam x cA (elimScaffoldingAux fuel env (.cdecl x A :: Γ) cb))
      | none => c
    | .letE x cA cv cb =>
      match checkTy env Γ cA, checkTy env Γ cv with
      | some (A, _), some (v, _) =>
        let cb' := elimScaffoldingAux fuel env (.ldecl x A v :: Γ) cb
        let cv' := elimScaffoldingAux fuel env Γ cv
        let rebuilt := acceptCut env Γ (acceptCut env Γ c (.letE x cA cv cb')) (.letE x cA cv' cb')
        let uses := tyCertFVarUses x cb'
        if uses == 0 then acceptCut env Γ rebuilt cb'
        else if uses ≤ 1 || tyCertCost cv ≤ 4 then
          acceptCut env Γ rebuilt (elimScaffoldingAux fuel env Γ (substFVarTy x v cv cb'))
        else rebuilt
      | _, _ => c
    | .app cf ca =>
      let cf' := elimScaffoldingAux fuel env Γ cf
      let ca' := elimScaffoldingAux fuel env Γ ca
      let rebuilt := acceptCut env Γ (acceptCut env Γ c (.app cf' ca)) (.app cf' ca')
      match cf' with
      | .lam x _ cb =>
        match cb with
        | .fvar y => if y == x then acceptCut env Γ rebuilt ca' else acceptCut env Γ rebuilt cb
        | _ =>
          let uses := tyCertFVarUses x cb
          if uses == 0 then acceptCut env Γ rebuilt cb
          else if uses ≤ 1 || tyCertCost ca ≤ 4 then
            match checkTy env Γ ca with
            | some (a, _) =>
              acceptCut env Γ rebuilt (elimScaffoldingAux fuel env Γ (substFVarTy x a ca cb))
            | none => rebuilt
          else rebuilt
      | _ => rebuilt
    | _ => c

/-- Shrink a proof certificate, keeping what it proves. -/
def elimScaffolding (env : TCtx) (Γ : LCtx) (c : TyCert) : TyCert :=
  elimScaffoldingAux (tyCertCost c) env Γ (elimTyScaffolding c)

/-- What every step of `elimScaffoldingAux` keeps: the type, and a cost no greater. -/
private def Shrinks (env : TCtx) (Γ : LCtx) (c c' : TyCert) : Prop :=
  (∀ e A, checkTy env Γ c = some (e, A) → ∃ e', checkTy env Γ c' = some (e', A)) ∧
    tyCertCost c' ≤ tyCertCost c

private theorem Shrinks.refl {env : TCtx} {Γ : LCtx} {c : TyCert} : Shrinks env Γ c c :=
  ⟨fun e _ h => ⟨e, h⟩, Nat.le_refl _⟩

private theorem Shrinks.cut {env : TCtx} {Γ : LCtx} {c c' : TyCert} (h : Shrinks env Γ c c')
    (cand : TyCert) : Shrinks env Γ c (acceptCut env Γ c' cand) :=
  ⟨fun e A hc =>
    let ⟨e', he'⟩ := h.1 e A hc
    acceptCut_preserves env Γ c' cand e' A he',
   Nat.le_trans (acceptCut_cost_le env Γ c' cand) h.2⟩

private theorem elimScaffoldingAux_shrinks (fuel : Nat) (env : TCtx) (Γ : LCtx) (c : TyCert) :
    Shrinks env Γ c (elimScaffoldingAux fuel env Γ c) := by
  cases fuel with
  | zero => exact .refl
  | succ fuel =>
    unfold elimScaffoldingAux
    split
    · exact .cut .refl _
    · exact .cut .refl _
    · split
      · exact .cut .refl _
      · exact .refl
    · split
      · dsimp only
        split
        · exact .cut (.cut (.cut .refl _) _) _
        · split
          · exact .cut (.cut (.cut .refl _) _) _
          · exact .cut (.cut .refl _) _
      · exact .refl
    · dsimp only
      split
      · split
        · split <;> exact .cut (.cut (.cut .refl _) _) _
        · split
          · exact .cut (.cut (.cut .refl _) _) _
          · split
            · split
              · exact .cut (.cut (.cut .refl _) _) _
              · exact .cut (.cut .refl _) _
            · exact .cut (.cut .refl _) _
      · exact .cut (.cut .refl _) _
    · exact .refl

theorem elimScaffoldingAux_preserves_typing (fuel : Nat) (env : TCtx) (Γ : LCtx) (c : TyCert)
    (e A : Expr) (h : checkTy env Γ c = some (e, A)) :
    ∃ e', checkTy env Γ (elimScaffoldingAux fuel env Γ c) = some (e', A) :=
  (elimScaffoldingAux_shrinks fuel env Γ c).1 e A h

theorem elimScaffoldingAux_cost_nonincreasing (fuel : Nat) (env : TCtx) (Γ : LCtx) (c : TyCert) :
    tyCertCost (elimScaffoldingAux fuel env Γ c) ≤ tyCertCost c :=
  (elimScaffoldingAux_shrinks fuel env Γ c).2

theorem elimScaffolding_preserves_typing (env : TCtx) (Γ : LCtx) (c : TyCert) (e A : Expr)
    (h : checkTy env Γ c = some (e, A)) :
    ∃ e', checkTy env Γ (elimScaffolding env Γ c) = some (e', A) ∧ HasType env Γ e' A := by
  obtain ⟨e', he'⟩ := elimScaffoldingAux_preserves_typing (tyCertCost c) env Γ _ e A
    (elimTyScaffolding_sound env Γ c _ h)
  exact ⟨e', he', checkTy_sound env Γ _ e' A he'⟩

theorem elimScaffolding_cost_nonincreasing (env : TCtx) (Γ : LCtx) (c : TyCert) :
    tyCertCost (elimScaffolding env Γ c) ≤ tyCertCost c :=
  Nat.le_trans (elimScaffoldingAux_cost_nonincreasing _ env Γ _) (elimTyScaffolding_cost c)

/-- A conversion along reflexivity is removed. -/
theorem elimScaffolding_reflConv_strict (env : TCtx) (Γ : LCtx) (c cA : TyCert) :
    tyCertCost (elimScaffolding env Γ (.conv c (.refl cA))) < tyCertCost (.conv c (.refl cA)) := by
  have h₁ := elimScaffoldingAux_cost_nonincreasing (tyCertCost (.conv c (.refl cA))) env Γ
    (elimTyScaffolding (.conv c (.refl cA)))
  have h₂ : elimTyScaffolding (.conv c (.refl cA)) = elimTyScaffolding c := by
    simp only [elimTyScaffolding, elimConvScaffolding]
  have h₃ := elimTyScaffolding_cost c
  rw [h₂] at h₁
  unfold elimScaffolding
  rw [h₂]
  simp only [tyCertCost, convCertCost] at h₁ ⊢
  omega

/-- `(fun x : A => x) a` over a closed `A` is contracted. -/
theorem elimScaffolding_idBeta_strict (env : TCtx) (Γ : LCtx)
    (x : Nat) (A a : Expr) (u : Level) (cA ca : TyCert)
    (hfr : Γ.fresh x = true)
    (hcA : checkTy env Γ cA = some (A, .sort u))
    (hca : checkTy env Γ ca = some (a, A))
    (hAnx : A.hasFVarId x = false)
    (hArng : A.bvarRange = 0) :
    let redex := TyCert.app (.lam x cA (.fvar x)) ca
    tyCertCost (elimScaffolding env Γ redex) < tyCertCost redex := by
  intro redex
  have habs : Expr.abstractAt x 0 A = A := Expr.abstractAt_of_not_hasFVarId A x 0 hAnx
  have hinst : Expr.inst1 A a = A := Expr.instAt_of_range_le A 0 a (by omega)
  have hredex : checkTy env Γ redex = some (.app (.lam A (.bvar 0)) a, A) := by
    simp [redex, checkTy, hcA, hca, hfr, LCtx.find?, LDecl.id, LDecl.ty, Expr.abstractAt, habs, hinst]
  let cA₁ := elimTyScaffolding cA
  let ca₁ := elimTyScaffolding ca
  have hcost₁ : tyCertCost ca₁ ≤ tyCertCost ca := elimTyScaffolding_cost ca
  have hA₁ : checkTy env Γ cA₁ = some (A, .sort u) := elimTyScaffolding_sound env Γ cA _ hcA
  have hnorm : checkTy env Γ (.app (.lam x cA₁ (.fvar x)) ca₁) =
      some (.app (.lam A (.bvar 0)) a, A) := elimTyScaffolding_sound env Γ redex _ hredex
  obtain ⟨n, hn⟩ : ∃ n, tyCertCost redex = n + 2 := ⟨tyCertCost redex - 2, by
    have := tyCertCost_pos ca; simp only [redex, tyCertCost]; omega⟩
  have hlam : elimScaffoldingAux (n + 1) env Γ (.lam x cA₁ (.fvar x)) = .lam x cA₁ (.fvar x) := by
    have hv : elimScaffoldingAux n env (.cdecl x A :: Γ) (.fvar x) = .fvar x := by cases n <;> rfl
    simp only [elimScaffoldingAux, hA₁, hv, acceptCut_self]
  obtain ⟨a', ha'⟩ := elimScaffoldingAux_preserves_typing (n + 1) env Γ ca₁ a A
    (elimTyScaffolding_sound env Γ ca _ hca)
  have hle := elimScaffoldingAux_cost_nonincreasing (n + 1) env Γ ca₁
  have hstep : elimScaffolding env Γ redex =
      acceptCut env Γ (acceptCut env Γ (.app (.lam x cA₁ (.fvar x)) ca₁)
        (.app (.lam x cA₁ (.fvar x)) (elimScaffoldingAux (n + 1) env Γ ca₁)))
        (elimScaffoldingAux (n + 1) env Γ ca₁) := by
    unfold elimScaffolding
    rw [hn]
    show elimScaffoldingAux (n + 1 + 1) env Γ (.app (.lam x cA₁ (.fvar x)) ca₁) = _
    rw [elimScaffoldingAux]
    simp only [hlam, acceptCut_self, beq_self_eq_true, ↓reduceIte]
  obtain ⟨e₁, he₁⟩ := acceptCut_preserves env Γ _
    (.app (.lam x cA₁ (.fvar x)) (elimScaffoldingAux (n + 1) env Γ ca₁)) _ A hnorm
  have hreb : tyCertCost (elimScaffoldingAux (n + 1) env Γ ca₁) ≤
      tyCertCost (acceptCut env Γ (.app (.lam x cA₁ (.fvar x)) ca₁)
        (.app (.lam x cA₁ (.fvar x)) (elimScaffoldingAux (n + 1) env Γ ca₁))) := by
    unfold acceptCut
    split
    · split
      · split <;> simp only [tyCertCost] <;> omega
      · simp only [tyCertCost]; omega
    · simp only [tyCertCost]; omega
  rw [hstep, acceptCut_taken env Γ _ _ _ _ _ he₁ ha' hreb]
  simp only [redex, tyCertCost]
  omega

/-- A `let` whose body is a variable declared outside it is removed. -/
theorem elimScaffolding_deadLet_strict (env : TCtx) (Γ : LCtx)
    (x : Nat) (A v B : Expr) (u : Level) (cA cv : TyCert) (y : Nat)
    (hfr : Γ.fresh x = true)
    (hyx : (y == x) = false)
    (hfy : Γ.find? y = some (.cdecl y B))
    (hcA : checkTy env Γ cA = some (A, .sort u))
    (hcv : checkTy env Γ cv = some (v, A))
    (hBnx : B.hasFVarId x = false)
    (hBrng : B.bvarRange = 0) :
    let deadLet := TyCert.letE x cA cv (.fvar y)
    tyCertCost (elimScaffolding env Γ deadLet) < tyCertCost deadLet := by
  intro deadLet
  have hBabs : Expr.abstractAt x 0 B = B := Expr.abstractAt_of_not_hasFVarId B x 0 hBnx
  have hBinst : Expr.inst1 B v = B := Expr.instAt_of_range_le B 0 v (by omega)
  have hfind : LCtx.find? (LDecl.ldecl x A v :: Γ) y = some (.cdecl y B) := by
    have hxy : ((LDecl.ldecl x A v).id == y) = false := by
      simp only [LDecl.id, beq_eq_false_iff_ne, ne_eq] at hyx ⊢
      exact fun h => hyx h.symm
    unfold LCtx.find?
    rw [List.find?_cons_of_neg (by rw [hxy]; decide)]
    exact hfy
  have hbody : checkTy env Γ (.fvar y) = some (.fvar y, B) := by
    simp [checkTy, hfy, LDecl.id, LDecl.ty]
  have horig : checkTy env Γ deadLet = some (.letE A v (Expr.abstractAt x 0 (.fvar y)), B) := by
    dsimp only [deadLet, checkTy]
    rw [hcA, hcv]
    dsimp only [Option.bind_eq_bind, Option.bind_some]
    rw [hfind]
    simp [hfr, LDecl.id, LDecl.ty, hBabs, hBinst]
  let cA₁ := elimTyScaffolding cA
  let cv₁ := elimTyScaffolding cv
  have hA₁ : checkTy env Γ cA₁ = some (A, .sort u) := elimTyScaffolding_sound env Γ cA _ hcA
  have hv₁ : checkTy env Γ cv₁ = some (v, A) := elimTyScaffolding_sound env Γ cv _ hcv
  have hnorm : checkTy env Γ (.letE x cA₁ cv₁ (.fvar y)) =
      some (.letE A v (Expr.abstractAt x 0 (.fvar y)), B) :=
    elimTyScaffolding_sound env Γ deadLet _ horig
  obtain ⟨n, hn⟩ : ∃ n, tyCertCost deadLet = n + 1 := ⟨tyCertCost deadLet - 1, by
    have := tyCertCost_pos cA; simp only [deadLet, tyCertCost]; omega⟩
  have hvar : elimScaffoldingAux n env (.ldecl x A v :: Γ) (.fvar y) = .fvar y := by
    cases n <;> rfl
  have hstep : ∃ r e, checkTy env Γ r = some (e, B) ∧
      elimScaffolding env Γ deadLet = acceptCut env Γ r (.fvar y) := by
    obtain ⟨e₁, he₁⟩ := acceptCut_preserves env Γ _
      (.letE x cA₁ (elimScaffoldingAux n env Γ cv₁) (.fvar y)) _ B hnorm
    refine ⟨_, e₁, he₁, ?_⟩
    unfold elimScaffolding
    rw [hn]
    show elimScaffoldingAux (n + 1) env Γ (.letE x cA₁ cv₁ (.fvar y)) = _
    rw [elimScaffoldingAux]
    simp only [hA₁, hv₁, hvar, acceptCut_self, tyCertFVarUses, hyx, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true]
  obtain ⟨r, e, hr, hstep⟩ := hstep
  rw [hstep, acceptCut_taken env Γ _ _ _ _ _ hr hbody (by
    have := tyCertCost_pos r; simpa only [tyCertCost] using this)]
  have h₁ := tyCertCost_pos cA
  simp only [deadLet, tyCertCost]
  omega

end PanZk.ZkLean.ProofCompiler

#assert_std_axioms
  PanZk.ZkLean.ProofCompiler.hasType_complete
  PanZk.ZkLean.ProofCompiler.defEq_complete
  PanZk.ZkLean.ProofCompiler.hasType_iff_exists_tyCert
  PanZk.ZkLean.ProofCompiler.defEq_iff_exists_convCert
  PanZk.ZkLean.ProofCompiler.elimConvScaffolding_sound
  PanZk.ZkLean.ProofCompiler.elimTyScaffolding_sound
  PanZk.ZkLean.ProofCompiler.elimConvScaffolding_cost
  PanZk.ZkLean.ProofCompiler.elimTyScaffolding_cost
  PanZk.ZkLean.ProofCompiler.elimScaffolding_preserves_typing
  PanZk.ZkLean.ProofCompiler.elimScaffolding_cost_nonincreasing
  PanZk.ZkLean.ProofCompiler.elimScaffolding_reflConv_strict
  PanZk.ZkLean.ProofCompiler.elimScaffolding_idBeta_strict
  PanZk.ZkLean.ProofCompiler.elimScaffolding_deadLet_strict
