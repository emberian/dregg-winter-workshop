-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelSorts

/-!
# PanZk.ZkLean.KernelSortsCert — reading the sorts of a derivation off its certificate

`sortsT S c` checks that the certificate `c` types only sorts that `S` allows; the sorts are written in it.
`checkTy_in`, `checkConv_in`: an accepted certificate that passes is a derivation of `EqIn S`.
-/

namespace PanZk.ZkLean

set_option autoImplicit false

mutual
/-- Every `Sort u : Sort (u + 1)` in the certificate has `S u`. -/
def sortsC (S : Level → Bool) : ConvCert → Bool
  | .refl c | .delta c | .zetaLet c | .iota _ _ _ _ _ _ _ c | .projStruct _ _ _ _ _ c | .natLitSucc _ c | .natLitZero c
  | .sortEq _ c | .constLevels _ c | .etaLam c => sortsT S c
  | .symm c | .congProj _ _ c => sortsC S c
  | .trans c d | .convType c d | .congApp c d | .congLam _ c d | .congForall _ c d => sortsC S c && sortsC S d
  | .beta c d => sortsT S c && sortsT S d
  | .zetaFVar _ => true
  | .proofIrrel c d e => sortsT S c && sortsT S d && sortsT S e

@[inherit_doc sortsC]
def sortsT (S : Level → Bool) : TyCert → Bool
  | .fvar _ | .const _ _ | .lit _ => true
  | .sort u => S u
  | .app c d | .lam _ c d | .forallE _ c d => sortsT S c && sortsT S d
  | .letE _ c d e => sortsT S c && sortsT S d && sortsT S e
  | .proj _ _ c => sortsT S c
  | .conv c d => sortsT S c && sortsC S d
  | .ofDefEq c => sortsC S c
end

local macro "ok" h:ident : tactic => `(tactic| (
  simp only [sortsC, sortsT, Bool.and_eq_true] at $h:ident; simp only [$h:ident]))

variable {S : Level → Bool}

/-- Split a checker equation into its successful branch. -/
local macro "crack" h:ident : tactic => `(tactic| (
  simp only [checkConv, checkTy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Prod.exists] at $h:ident))

mutual
theorem checkConv_in (T : TCtx) : ∀ (Γ : LCtx) (c : ConvCert) (a b A : Expr), sortsC S c = true →
    checkConv T Γ c = some (a, b, A) → EqIn (S · = true) T Γ a b A
  | Γ, .refl c, a, b, A, ks, h => by
    crack h; obtain ⟨e, S, hc, he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
    exact (checkTy_in T Γ c _ _ (by ok ks) hc)
  | Γ, .symm c, a, b, A, ks, h => by
    crack h; obtain ⟨p, q, S, hc, he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
    exact .symm (checkConv_in T Γ c _ _ _ (by ok ks) hc)
  | Γ, .trans c₁ c₂, a, b, A, ks, h => by
    crack h; obtain ⟨p, q, S, hp, p', q', S', hq, h⟩ := h
    split at h
    · rename_i hc; obtain ⟨h1, h2⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h h1 h2; subst h1 h2
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .trans (checkConv_in T Γ c₁ _ _ _ (by ok ks) hp) (checkConv_in T Γ c₂ _ _ _ (by ok ks) hq)
    · contradiction
  | Γ, .convType c cA, a, b, A, ks, h => by
    crack h; obtain ⟨p, q, S, hp, p', q', S', hq, h⟩ := h
    split at h
    · rename_i u
      split at h
      · rename_i h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h h1; subst h1
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .convType (checkConv_in T Γ c _ _ _ (by ok ks) hp) (checkConv_in T Γ cA _ _ _ (by ok ks) hq)
      · contradiction
    · contradiction
  | Γ, .beta cf ca, a, b, A, ks, h => by
    crack h; obtain ⟨f, F, hp, x, X, hq, h⟩ := h
    split at h
    · rename_i A₀ b₀ A₁ B heq
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      split at h
      · rename_i hc; obtain ⟨h1, h2⟩ := hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h h1 h2; subst h1 h2
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .beta (checkTy_in T Γ cf _ _ (by ok ks) hp) (checkTy_in T Γ ca _ _ (by ok ks) hq)
      · contradiction
    · contradiction
  | Γ, .delta c, a, b, A, ks, h => by
    crack h; obtain ⟨e, S, hc, h⟩ := h
    split at h
    · rename_i n us
      split at h
      · rename_i lps v hd
        split at h
        · rename_i hl
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .delta hd hl (checkTy_in T Γ c _ _ (by ok ks) hc)
        · contradiction
      · contradiction
    · contradiction
  | Γ, .zetaLet c, a, b, A, ks, h => by
    crack h; obtain ⟨e, S, hc, h⟩ := h
    split at h
    · rename_i ty v bd
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      exact .zetaLet (checkTy_in T Γ c _ _ (by ok ks) hc)
    · contradiction
  | Γ, .zetaFVar x, a, b, A, ks, h => by
    simp only [checkConv] at h
    split at h
    · rename_i y ty v hd
      split at h
      · rename_i hy
        subst hy
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact .zetaFVar hd
      · contradiction
    · contradiction
  | Γ, .iota r us pre k cus cargs extra c, a, b, A, ks, h => by
    crack h; obtain ⟨e, S, hc, h⟩ := h
    split at h
    · rename_i lps ri hr
      split at h
      · rename_i rule hrule
        split at h
        · rename_i hl
          obtain ⟨h1, h2, h3, h4⟩ := hl
          subst h4
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .iota hr hrule h1 h2 h3 (checkTy_in T Γ c _ _ (by ok ks) hc)
        · contradiction
      · contradiction
    · contradiction
  | Γ, .projStruct s i k cus cargs c, a, b, A, ks, h => by
    crack h; obtain ⟨e, S, hc, h⟩ := h
    split at h
    · rename_i info k' hs
      split at h
      · rename_i hk
        obtain ⟨h1, h2⟩ := hk
        subst h1 h2
        split at h
        · rename_i f hf
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .projStruct hs hf (checkTy_in T Γ c _ _ (by ok ks) hc)
        · contradiction
      · contradiction
    · contradiction
  | Γ, .natLitSucc n c, a, b, A, ks, h => by
    crack h; obtain ⟨e, S, hc, h⟩ := h
    split at h
    · rename_i nat z sc hn
      split at h
      · rename_i h1; subst h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact .natLitSucc hn (checkTy_in T Γ c _ _ (by ok ks) hc)
      · contradiction
    · contradiction
  | Γ, .natLitZero c, a, b, A, ks, h => by
    crack h; obtain ⟨e, S, hc, h⟩ := h
    split at h
    · rename_i nat z sc hn
      split at h
      · rename_i h1; subst h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact .natLitZero hn (checkTy_in T Γ c _ _ (by ok ks) hc)
      · contradiction
    · contradiction
  | Γ, .sortEq v c, a, b, A, ks, h => by
    crack h; obtain ⟨e, S, hc, h⟩ := h
    split at h
    · rename_i u
      split at h
      · rename_i hu
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact .sortEq hu.1 hu.2 (checkTy_in T Γ c _ _ (by ok ks) hc)
      · contradiction
    · contradiction
  | Γ, .constLevels vs c, a, b, A, ks, h => by
    crack h; obtain ⟨e, S, hc, h⟩ := h
    split at h
    · rename_i n us
      split at h
      · rename_i hu
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact .constLevels hu.1 hu.2 (checkTy_in T Γ c _ _ (by ok ks) hc)
      · contradiction
    · contradiction
  | Γ, .congApp c₁ c₂, a, b, A, ks, h => by
    crack h; obtain ⟨p, q, S, hp, p', q', S', hq, h⟩ := h
    split at h
    · rename_i A₀ B
      split at h
      · rename_i h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h h1; subst h1
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .app (checkConv_in T Γ c₁ _ _ _ (by ok ks) hp) (checkConv_in T Γ c₂ _ _ _ (by ok ks) hq)
      · contradiction
    · contradiction
  | Γ, .congLam x c₁ c₂, a, b, A, ks, h => by
    crack h; obtain ⟨p, q, S, hp, p', q', S', hq, h⟩ := h
    split at h
    · rename_i u
      split at h
      · rename_i hx
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact .lam hx (checkConv_in T Γ c₁ _ _ _ (by ok ks) hp) (checkConv_in T _ c₂ _ _ _ (by ok ks) hq)
      · contradiction
    · contradiction
  | Γ, .congForall x c₁ c₂, a, b, A, ks, h => by
    crack h; obtain ⟨p, q, S, hp, p', q', S', hq, h⟩ := h
    split at h
    · rename_i u v'
      split at h
      · rename_i hx
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact .forallE hx (checkConv_in T Γ c₁ _ _ _ (by ok ks) hp) (checkConv_in T _ c₂ _ _ _ (by ok ks) hq)
      · contradiction
    · contradiction
  | Γ, .congProj s i c, a, b, A, ks, h => by
    crack h; obtain ⟨p, q, S, hp, h⟩ := h
    split at h
    · rename_i s' us params hspine
      split at h
      · rename_i hs'; subst hs'
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨F, hF, rfl, rfl, rfl⟩ := h
        have hS := mkApps_of_getAppFnArgs hspine
        subst hS
        exact .proj (checkConv_in T Γ c _ _ _ (by ok ks) hp) hF
      · contradiction
    · contradiction
  | Γ, .etaLam cf, a, b, A, ks, h => by
    crack h; obtain ⟨f, F, hp, h⟩ := h
    split at h
    · rename_i A₀ B
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      exact .etaLam (checkTy_in T Γ cf _ _ (by ok ks) hp)
    · contradiction
  | Γ, .proofIrrel cp cq cP, a, b, A, ks, h => by
    crack h; obtain ⟨p, P, hp, q, Q, hq, r, R, hr, h⟩ := h
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3⟩ := hc
      subst h1 h2 h3
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      exact .proofIrrel (checkTy_in T Γ cP _ _ (by ok ks) hr) (checkTy_in T Γ cp _ _ (by ok ks) hp)
        (checkTy_in T Γ cq _ _ (by ok ks) hq)
    · contradiction

theorem checkTy_in (T : TCtx) : ∀ (Γ : LCtx) (c : TyCert) (e A : Expr), sortsT S c = true →
    checkTy T Γ c = some (e, A) → EqIn (S · = true) T Γ e e A
  | Γ, .fvar x, e, A, ks, h => by
    simp only [checkTy] at h
    split at h
    · rename_i d hd
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact .fvar hd
      · contradiction
    · contradiction
  | Γ, .sort u, e, A, ks, h => by
    simp only [checkTy] at h
    split at h
    · rename_i hu
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact .sort ks hu
    · contradiction
  | Γ, .const c us, e, A, ks, h => by
    simp only [checkTy] at h
    split at h
    · rename_i ci hc
      split at h
      · rename_i hl
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact .const hc hl.1 hl.2
      · contradiction
    · contradiction
  | Γ, .app cf ca, e, A, ks, h => by
    crack h; obtain ⟨f, F, hp, x, X, hr, h⟩ := h
    split at h
    · rename_i A₀ B
      split at h
      · rename_i h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h h1; subst h1
        obtain ⟨rfl, rfl⟩ := h
        exact .app (checkTy_in T Γ cf _ _ (by ok ks) hp) (checkTy_in T Γ ca _ _ (by ok ks) hr)
      · contradiction
    · contradiction
  | Γ, .lam x cA cb, e, A, ks, h => by
    crack h; obtain ⟨A₀, S, hp, b, B, hr, h⟩ := h
    split at h
    · rename_i u
      split at h
      · rename_i hx
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact .lam hx (checkTy_in T Γ cA _ _ (by ok ks) hp) (checkTy_in T _ cb _ _ (by ok ks) hr)
      · contradiction
    · contradiction
  | Γ, .forallE x cA cB, e, A, ks, h => by
    crack h; obtain ⟨A₀, S, hp, B, S', hr, h⟩ := h
    split at h
    · rename_i u v'
      split at h
      · rename_i hx
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact .forallE hx (checkTy_in T Γ cA _ _ (by ok ks) hp) (checkTy_in T _ cB _ _ (by ok ks) hr)
      · contradiction
    · contradiction
  | Γ, .letE x cA cv cb, e, A, ks, h => by
    crack h; obtain ⟨A₀, S, hp, v, V, hw, b, B, hr, h⟩ := h
    split at h
    · rename_i u
      split at h
      · rename_i hc; obtain ⟨hx, h1⟩ := hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h h1; subst h1
        obtain ⟨rfl, rfl⟩ := h
        exact .letE hx (checkTy_in T Γ cA _ _ (by ok ks) hp) (checkTy_in T Γ cv _ _ (by ok ks) hw)
          (checkTy_in T _ cb _ _ (by ok ks) hr)
      · contradiction
    · contradiction
  | Γ, .lit n, e, A, ks, h => by
    simp only [checkTy] at h
    split at h
    · rename_i nat z sc hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact .lit hn
    · contradiction
  | Γ, .proj s i ce, e, A, ks, h => by
    crack h; obtain ⟨p, S, hp, h⟩ := h
    split at h
    · rename_i s' us params hspine
      split at h
      · rename_i hs'; subst hs'
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨F, hF, rfl, rfl⟩ := h
        have hS := mkApps_of_getAppFnArgs hspine
        subst hS
        exact .proj (checkTy_in T Γ ce _ _ (by ok ks) hp) hF
      · contradiction
    · contradiction
  | Γ, .conv c cc, e, A, ks, h => by
    crack h; obtain ⟨p, S, hp, p', q', S', hq, h⟩ := h
    split at h
    · rename_i u
      split at h
      · rename_i h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h h1; subst h1
        obtain ⟨rfl, rfl⟩ := h
        exact .convType (checkTy_in T Γ c _ _ (by ok ks) hp) (checkConv_in T Γ cc _ _ _ (by ok ks) hq)
      · contradiction
    · contradiction
  | Γ, .ofDefEq c, e, A, ks, h => by
    crack h; obtain ⟨p, q, S, hp, he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    exact (checkConv_in T Γ c _ _ _ (by ok ks) hp).right
end

end PanZk.ZkLean
