-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelLow
import PanZk.ZkLean.KernelSortsCert
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.ZkLean.NatOpSound`: soundness of `Nat` literal arithmetic entries

The `.zolean` kernel book (`R_14: check_nat_mul`) emits `Γ ⊢ op (lit x) (lit y) ≡ lit (f x y) : Nat`
from a typing of its left-hand side at `Nat` and the environment's `.nat n z s a m` leaf.
`NatOpOk env op f` is what that row relies on: in any well-formed local context `Γ` (`CtxWell`), an
application of `op` to two numeral literals typed at `Nat` is definitionally equal (`LowEq`) to the
literal of `f x y` at `Nat`.

`checkStandardNatEntry env n z s a m` is a purely decidable `Bool` check on `env` that covers every
environment encountered in practice:
1. **Declared `Nat.add` / `Nat.mul`** (both direct `Nat.rec` definitions and Lean 4's `Nat.brecOn` /
   `Nat.below` / `PProd` / `PUnit` / `OfNat` definitions, right- or left-recursive): an untrusted
   synthesizer produces closed step-equation certificates (`add x 0 ≡ x`, `add x (s y) ≡ s (add x y)`,
   `mul x 0 ≡ 0`, `mul x (s y) ≡ add (mul x y) x` or `add x (mul x y)`), which `checkLowConvClean`
   verifies inside `LowSort` with no free variables in any cited declaration. `checkLowConvClean_weaken`
   weakens those closed equations to any context `Γ`, and induction on numerals yields `NatOpOk`.
2. **Undeclared sentinel operators** (as emitted when `env` declares `Nat`, `Nat.zero`, `Nat.succ`
   without `Nat.add` and/or `Nat.mul`): `freshOp env op` checks that `op` does not appear anywhere
   in `env`, so no well-formed context or derivation over `env` can mention `op`, and `NatOpOk`
   holds vacuously.
-/

namespace PanZk.ZkLean.NatOpSound

open PanZk.ZkLean

set_option autoImplicit false
set_option maxRecDepth 8192

/-! ## 1. Well-formed contexts and `NatOpOk` -/

/-- A local context built from typed binders (`lam` / `forallE` / imported proved hypotheses) and
typed `let`-definitions. -/
inductive CtxWell (T : TCtx) : LCtx → Prop where
  | nil : CtxWell T []
  | cdecl {Γ x A e B} : CtxWell T Γ → LowTyped T Γ e B → (B = A ∨ e = A) → CtxWell T (.cdecl x A :: Γ)
  | ldecl {Γ x A v} : CtxWell T Γ → LowTyped T Γ v A → CtxWell T (.ldecl x A v :: Γ)

/-- Strong, constructive (non-vacuous) literal arithmetic property: `op` computes `f` on every
pair of numeral literals at type `Nat` in every local context `Γ`, with no typing premise. -/
def NatOpComputes (env : Env) (n op : Nat) (f : Nat → Nat → Nat) : Prop :=
  ∀ (Γ : LCtx) (x y : Nat),
    LowEq ⟨env, []⟩ Γ (.app (.app (.const op []) (.lit (.natVal x))) (.lit (.natVal y)))
      (.lit (.natVal (f x y))) (.const n [])

/-- Non-derivability for an undeclared sentinel operator (as emitted for `Nat`-only environments):
no well-formed context `Γ` can type `op (lit x) (lit y)` at any type `A`. -/
def OpUntypable (env : Env) (op : Nat) : Prop :=
  ∀ (Γ : LCtx) (x y : Nat) (A : Expr),
    CtxWell ⟨env, []⟩ Γ →
    ¬ LowTyped ⟨env, []⟩ Γ (.app (.app (.const op []) (.lit (.natVal x))) (.lit (.natVal y))) A

/-- The constant `op` computes `f` on literals at type `Nat`: in any well-formed context `Γ`, an
application of `op` to two numeral literals that has type `Nat` is equal, at `Nat`, to the literal
of `f x y`. -/
def NatOpOk (env : Env) (op : Nat) (f : Nat → Nat → Nat) : Prop :=
  ∀ (Γ : LCtx) (nat z s x y : Nat),
    env.natIds = some (nat, z, s) →
    CtxWell ⟨env, []⟩ Γ →
    LowTyped ⟨env, []⟩ Γ (.app (.app (.const op []) (.lit (.natVal x))) (.lit (.natVal y))) (.const nat []) →
      LowEq ⟨env, []⟩ Γ (.app (.app (.const op []) (.lit (.natVal x))) (.lit (.natVal y))) (.lit (.natVal (f x y))) (.const nat [])

/-! ## 2. Undeclared / fresh operators -/

/-- `op` does not occur as a constant or projection structure in `e`. -/
def exprFreeOf (op : Nat) (e : Expr) : Bool := !e.consts.contains op

/-- `op` is neither the name of `ci` nor mentioned in its type, definition body, or recursor rules. -/
def constInfoFreeOf (op : Nat) (ci : ConstInfo) : Bool :=
  (ci.name != op) && exprFreeOf op ci.type &&
  match ci.kind with
  | .defn v => exprFreeOf op v
  | .recursor ri => ri.rules.all fun r => exprFreeOf op r.rhs
  | _ => true

/-- `op` is completely absent from `env` (not in `natIds` and absent from every declaration). -/
def freshOp (env : Env) (op : Nat) : Bool :=
  (match env.natIds with
   | some (n, z, s) => (op != n) && (op != z) && (op != s)
   | none => true) &&
  env.consts.all (constInfoFreeOf op)

private theorem not_mem_of_exprFreeOf {op : Nat} {e : Expr} (h : exprFreeOf op e = true) : op ∉ e.consts := by
  intro hm
  simp only [exprFreeOf, Bool.not_eq_true'] at h
  have : e.consts.contains op = true := List.contains_iff_mem.mpr hm
  rw [this] at h
  cases h

private theorem consts_liftLoose (c d : Nat) : ∀ e : Expr, (Expr.liftLoose c d e).consts = e.consts
  | .bvar i => by simp only [Expr.liftLoose]; split <;> rfl
  | .fvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a | .lam f a | .forallE f a => by simp only [Expr.liftLoose, Expr.consts, consts_liftLoose _ d f, consts_liftLoose _ d a]
  | .letE t v b => by simp only [Expr.liftLoose, Expr.consts, consts_liftLoose _ d t, consts_liftLoose _ d v, consts_liftLoose _ d b]
  | .proj _ _ e => by simp only [Expr.liftLoose, Expr.consts, consts_liftLoose _ d e]

private theorem not_mem_consts_instAt {op : Nat} {v : Expr} (hv : op ∉ v.consts) :
    ∀ (c : Nat) (e : Expr), op ∉ e.consts → op ∉ (Expr.instAt c v e).consts
  | c, .bvar i, _ => by
      simp only [Expr.instAt]
      split
      · simp [Expr.consts]
      · split
        · rw [consts_liftLoose]; exact hv
        · simp [Expr.consts]
  | _, .fvar _, h | _, .sort _, h | _, .const _ _, h | _, .lit _, h => h
  | c, .app f a, h | c, .lam f a, h | c, .forallE f a, h => by
      simp only [Expr.instAt, Expr.consts, List.mem_append, not_or] at h ⊢
      exact ⟨not_mem_consts_instAt hv _ f h.1, not_mem_consts_instAt hv _ a h.2⟩
  | c, .letE t w b, h => by
      simp only [Expr.instAt, Expr.consts, List.mem_append, not_or] at h ⊢
      exact ⟨⟨not_mem_consts_instAt hv _ t h.1.1, not_mem_consts_instAt hv _ w h.1.2⟩,
        not_mem_consts_instAt hv _ b h.2⟩
  | c, .proj s i e, h => by
      simp only [Expr.instAt, Expr.consts, List.mem_cons, not_or] at h ⊢
      exact ⟨h.1, not_mem_consts_instAt hv _ e h.2⟩

private theorem consts_abstractAt (x : Nat) : ∀ (c : Nat) (e : Expr), (Expr.abstractAt x c e).consts = e.consts
  | _, .bvar _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | c, .fvar y => by simp only [Expr.abstractAt]; split <;> rfl
  | c, .app f a | c, .lam f a | c, .forallE f a => by
      simp only [Expr.abstractAt, Expr.consts, consts_abstractAt x _ f, consts_abstractAt x _ a]
  | c, .letE t v b => by
      simp only [Expr.abstractAt, Expr.consts, consts_abstractAt x _ t, consts_abstractAt x _ v, consts_abstractAt x _ b]
  | c, .proj _ _ e => by simp only [Expr.abstractAt, Expr.consts, consts_abstractAt x _ e]

private theorem consts_instLevels (ps : List Nat) (us : List Level) :
    ∀ e : Expr, (e.instLevels ps us).consts = e.consts
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a | .lam f a | .forallE f a => by
      simp only [Expr.instLevels, Expr.consts, consts_instLevels ps us f, consts_instLevels ps us a]
  | .letE t v b => by
      simp only [Expr.instLevels, Expr.consts, consts_instLevels ps us t, consts_instLevels ps us v, consts_instLevels ps us b]
  | .proj _ _ e => by simp only [Expr.instLevels, Expr.consts, consts_instLevels ps us e]

private theorem not_mem_consts_mkApps {op : Nat} :
    ∀ {f : Expr} {as : List Expr}, op ∉ (Expr.mkApps f as).consts ↔ op ∉ f.consts ∧ ∀ a ∈ as, op ∉ a.consts
  | f, [] => by simp [Expr.mkApps]
  | f, a :: as => by
      rw [Expr.mkApps, not_mem_consts_mkApps]
      simp only [Expr.consts, List.mem_append, not_or, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

private theorem not_mem_consts_instPis {op : Nat} :
    ∀ {ps : List Expr} {t t' : Expr}, instPis ps t = some t' →
      op ∉ t.consts → (∀ p ∈ ps, op ∉ p.consts) → op ∉ t'.consts
  | [], _, _, h, ht, _ => by simp only [instPis, Option.some.injEq] at h; exact h ▸ ht
  | p :: ps, .forallE _ b, _, h, ht, hp => by
      simp only [instPis] at h
      simp only [Expr.consts, List.mem_append, not_or] at ht
      exact not_mem_consts_instPis h (not_mem_consts_instAt (hp p List.mem_cons_self) 0 b ht.2)
        fun q hq => hp q (List.mem_cons_of_mem _ hq)
  | _ :: _, .bvar _, _, h, _, _ | _ :: _, .fvar _, _, h, _, _ | _ :: _, .sort _, _, h, _, _ | _ :: _, .const _ _, _, h, _, _
  | _ :: _, .app _ _, _, h, _, _ | _ :: _, .lam _ _, _, h, _, _ | _ :: _, .letE _ _ _, _, h, _, _ | _ :: _, .lit _, _, h, _, _
  | _ :: _, .proj _ _ _, _, h, _, _ => by simp [instPis] at h

private theorem not_mem_consts_projWalk {op s : Nat} {e : Expr} {p : Bool} {fs : List Bool}
    (hne : op ≠ s) (he : op ∉ e.consts) :
    ∀ {i j : Nat} {t F : Expr}, projWalk s e p fs i j t = some F → op ∉ t.consts → op ∉ F.consts
  | 0, _, t, F, h, ht => by
      cases t <;> simp only [projWalk, reduceCtorEq] at h
      split at h
      · contradiction
      · simp only [Option.some.injEq] at h
        simp only [Expr.consts, List.mem_append, not_or] at ht
        exact h ▸ ht.1
  | i + 1, j, t, F, h, ht => by
      cases t <;> simp only [projWalk, reduceCtorEq] at h
      split at h
      · contradiction
      · simp only [Expr.consts, List.mem_append, not_or] at ht
        have hp : op ∉ (Expr.proj s j e).consts := by simp [Expr.consts, hne, he]
        exact not_mem_consts_projWalk hne he h (not_mem_consts_instAt hp 0 _ ht.2)

private theorem freshOp_find {env : Env} {op c : Nat} {ci : ConstInfo}
    (h : freshOp env op = true) (hf : env.find? c = some ci) :
    c ≠ op ∧ op ∉ ci.type.consts ∧
    (∀ v, ci.kind = .defn v → op ∉ v.consts) ∧
    (∀ ri, ci.kind = .recursor ri → ∀ r ∈ ri.rules, op ∉ r.rhs.consts) := by
  simp only [freshOp, Bool.and_eq_true, List.all_eq_true] at h
  have hmem : ci ∈ env.consts := List.mem_of_find?_eq_some hf
  have hnm : ci.name = c := by simpa using List.find?_some hf
  have hc := h.2 ci hmem
  simp only [constInfoFreeOf, Bool.and_eq_true, bne_iff_ne] at hc
  refine ⟨hnm ▸ hc.1.1, not_mem_of_exprFreeOf hc.1.2, ?_, ?_⟩
  · intro v hv; rw [hv] at hc; exact not_mem_of_exprFreeOf hc.2
  · intro ri hri r hr; rw [hri] at hc
    exact not_mem_of_exprFreeOf (List.all_eq_true.mp hc.2 r hr)

private theorem freshOp_natIds {env : Env} {op n z s : Nat}
    (h : freshOp env op = true) (hn : env.natIds = some (n, z, s)) :
    op ≠ n ∧ op ≠ z ∧ op ≠ s := by
  simp only [freshOp, hn, Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

private theorem not_mem_consts_projType {env : Env} {op s i : Nat} {us : List Level} {ps : List Expr} {e F : Expr}
    (h : freshOp env op = true) (hp : projType env s us ps e i = some F)
    (he : op ∉ e.consts) (hps : ∀ p ∈ ps, op ∉ p.consts) : op ∉ F.consts := by
  unfold projType at hp
  split at hp
  · rename_i info k hsi
    split at hp
    · rename_i ci hk
      split at hp
      · split at hp
        · rename_i t ht
          have hne : op ≠ s := by
            unfold Env.structInfo? Env.indInfo? at hsi
            cases hfs : env.find? s with
            | none => simp [hfs] at hsi
            | some cis => exact Ne.symm (freshOp_find h hfs).1
          have hci := (freshOp_find h hk).2.1
          rw [← consts_instLevels ci.lparams us] at hci
          exact not_mem_consts_projWalk hne he hp (not_mem_consts_instPis ht hci hps)
        · contradiction
      · contradiction
    · contradiction
  · contradiction

private def CtxFreeOf (op : Nat) (Γ : LCtx) : Prop :=
  ∀ d ∈ Γ, match d with
    | .cdecl _ A => op ∉ A.consts
    | .ldecl _ A v => op ∉ A.consts ∧ op ∉ v.consts

private theorem eqIn_freeOf {S : Level → Prop} {env : Env} {lps : List Nat} {op : Nat}
    (hfr : freshOp env op = true) {Γ : LCtx} {a b A : Expr}
    (hΓ : CtxFreeOf op Γ) (h : EqIn S ⟨env, lps⟩ Γ a b A) :
    op ∉ a.consts ∧ op ∉ b.consts ∧ op ∉ A.consts := by
  induction h with
  | symm _ ih => obtain ⟨h1, h2, h3⟩ := ih hΓ; exact ⟨h2, h1, h3⟩
  | trans _ _ i1 i2 => exact ⟨(i1 hΓ).1, (i2 hΓ).2.1, (i1 hΓ).2.2⟩
  | convType _ _ i1 i2 => exact ⟨(i1 hΓ).1, (i1 hΓ).2.1, (i2 hΓ).2.1⟩
  | @fvar Γ x d hf =>
      have hmem := List.mem_of_find?_eq_some hf
      have hd := hΓ _ hmem
      cases d <;> simp only [LDecl.ty, Expr.consts, List.not_mem_nil, not_false_eq_true, true_and] at hd ⊢
      · exact hd
      · exact hd.1
  | sort => simp [Expr.consts]
  | const hc =>
      obtain ⟨hne, hty, _⟩ := freshOp_find hfr hc
      refine ⟨by simp [Expr.consts, Ne.symm hne], by simp [Expr.consts, Ne.symm hne], ?_⟩
      rw [consts_instLevels]; exact hty
  | app _ _ i1 i2 =>
      obtain ⟨f1, f2, f3⟩ := i1 hΓ
      obtain ⟨a1, a2, _⟩ := i2 hΓ
      simp only [Expr.consts, List.mem_append, not_or] at f3 ⊢
      exact ⟨⟨f1, a1⟩, ⟨f2, a2⟩, not_mem_consts_instAt a1 0 _ f3.2⟩
  | @lam Γ x A A' u b b' B _ _ _ i1 i2 =>
      obtain ⟨a1, a2, _⟩ := i1 hΓ
      have hΓ' : CtxFreeOf op (.cdecl x A :: Γ) := fun d hd => by
        rcases List.mem_cons.mp hd with rfl | hd
        · exact a1
        · exact hΓ d hd
      obtain ⟨b1, b2, b3⟩ := i2 hΓ'
      simp only [Expr.consts, List.mem_append, not_or, consts_abstractAt]
      exact ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a1, b3⟩⟩
  | @forallE Γ x A A' u b b' v _ _ _ i1 i2 =>
      obtain ⟨a1, a2, _⟩ := i1 hΓ
      have hΓ' : CtxFreeOf op (.cdecl x A :: Γ) := fun d hd => by
        rcases List.mem_cons.mp hd with rfl | hd
        · exact a1
        · exact hΓ d hd
      obtain ⟨b1, b2, _⟩ := i2 hΓ'
      simp only [Expr.consts, List.mem_append, not_or, consts_abstractAt]
      exact ⟨⟨a1, b1⟩, ⟨a2, b2⟩, by simp⟩
  | @letE Γ x A u v b B _ _ _ _ i1 i2 i3 =>
      obtain ⟨a1, _, _⟩ := i1 hΓ
      obtain ⟨v1, _, _⟩ := i2 hΓ
      have hΓ' : CtxFreeOf op (.ldecl x A v :: Γ) := fun d hd => by
        rcases List.mem_cons.mp hd with rfl | hd
        · exact ⟨a1, v1⟩
        · exact hΓ d hd
      obtain ⟨b1, _, b3⟩ := i3 hΓ'
      refine ⟨?_, ?_, not_mem_consts_instAt v1 0 _ (by rw [consts_abstractAt]; exact b3)⟩
      all_goals simp only [Expr.consts, List.mem_append, not_or, consts_abstractAt]; exact ⟨⟨a1, v1⟩, b1⟩
  | lit hn =>
      obtain ⟨hn', _, _⟩ := freshOp_natIds hfr hn
      simp [Expr.consts, hn']
  | proj _ hp i1 =>
      obtain ⟨e1, e2, e3⟩ := i1 hΓ
      obtain ⟨hs, hps⟩ := not_mem_consts_mkApps.mp e3
      simp only [Expr.consts, List.mem_singleton] at hs
      refine ⟨by simp [Expr.consts, hs, e1], by simp [Expr.consts, hs, e2],
        not_mem_consts_projType hfr hp e1 hps⟩
  | beta _ _ i1 i2 =>
      obtain ⟨f1, _, f3⟩ := i1 hΓ
      obtain ⟨a1, _, _⟩ := i2 hΓ
      simp only [Expr.consts, List.mem_append, not_or] at f1 f3 ⊢
      exact ⟨⟨⟨f1.1, f1.2⟩, a1⟩, not_mem_consts_instAt a1 0 _ f1.2, not_mem_consts_instAt a1 0 _ f3.2⟩
  | @delta Γ c us lps' v A hd _ _ i1 =>
      obtain ⟨a1, _, a3⟩ := i1 hΓ
      unfold Env.defnVal? at hd
      cases hfc : env.find? c with
      | none => simp [hfc] at hd
      | some ci =>
          rw [hfc] at hd
          rcases ci with ⟨nm, lps'', ty, kind⟩
          cases kind with
          | defn w =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hd
              obtain ⟨rfl, rfl⟩ := hd
              have hv := (freshOp_find hfr hfc).2.2.1 _ rfl
              rw [← consts_instLevels] at hv
              exact ⟨a1, hv, a3⟩
          | thm _ | induct _ | ctor _ _ _ _ | recursor _ => simp at hd
  | zetaLet _ i1 =>
      obtain ⟨a1, _, a3⟩ := i1 hΓ
      have ha := a1
      simp only [Expr.consts, List.mem_append, not_or] at ha
      exact ⟨a1, not_mem_consts_instAt ha.1.2 0 _ ha.2, a3⟩
  | zetaFVar hf =>
      have hmem := List.mem_of_find?_eq_some hf
      have hd := hΓ _ hmem
      exact ⟨by simp [Expr.consts], hd.2, hd.1⟩
  | @iota Γ r us lps' ri pre k cus cargs extra rule A hr hrule _ _ _ _ i1 =>
      obtain ⟨a1, _, a3⟩ := i1 hΓ
      unfold Env.recInfo? at hr
      cases hfc : env.find? r with
      | none => simp [hfc] at hr
      | some ci =>
          rw [hfc] at hr
          rcases ci with ⟨nm, lps'', ty, kind⟩
          cases kind with
          | recursor ri' =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hr
              obtain ⟨rfl, rfl⟩ := hr
              have hrhs := (freshOp_find hfr hfc).2.2.2 _ rfl _ (List.mem_of_find?_eq_some hrule)
              rw [← consts_instLevels] at hrhs
              have hargs := (not_mem_consts_mkApps.mp a1).2
              refine ⟨a1, not_mem_consts_mkApps.mpr ⟨hrhs, fun x hx => ?_⟩, a3⟩
              simp only [List.mem_append] at hx
              rcases hx with (hx | hx) | hx
              · exact hargs x (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_take hx)))
              · have hmaj := hargs _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
                exact (not_mem_consts_mkApps.mp hmaj).2 x (List.mem_of_mem_drop hx)
              · exact hargs x (List.mem_append_right _ hx)
          | defn _ | thm _ | induct _ | ctor _ _ _ _ => simp at hr
  | projStruct _ hf _ i1 =>
      obtain ⟨a1, _, a3⟩ := i1 hΓ
      have ha := a1
      simp only [Expr.consts, List.mem_cons, not_or] at ha
      exact ⟨a1, (not_mem_consts_mkApps.mp ha.2).2 _ (List.mem_of_getElem? hf), a3⟩
  | natLitSucc hn _ i1 =>
      obtain ⟨a1, _, a3⟩ := i1 hΓ
      obtain ⟨_, _, hs⟩ := freshOp_natIds hfr hn
      exact ⟨a1, by simp [Expr.consts, hs], a3⟩
  | natLitZero hn _ i1 =>
      obtain ⟨a1, _, a3⟩ := i1 hΓ
      obtain ⟨_, hz, _⟩ := freshOp_natIds hfr hn
      exact ⟨a1, by simp [Expr.consts, hz], a3⟩
  | sortEq _ _ _ i1 | constLevels _ _ _ i1 =>
      obtain ⟨a1, _, a3⟩ := i1 hΓ
      exact ⟨a1, a1, a3⟩
  | etaLam _ i1 =>
      obtain ⟨f1, _, f3⟩ := i1 hΓ
      have hA := f3
      simp only [Expr.consts, List.mem_append, not_or] at hA
      refine ⟨?_, f1, f3⟩
      simp [Expr.consts, hA.1, consts_liftLoose, f1]
  | proofIrrel _ _ _ _ i2 i3 =>
      exact ⟨(i2 hΓ).1, (i3 hΓ).1, (i2 hΓ).2.2⟩

private theorem ctxWell_freeOf {env : Env} {op : Nat} (hfr : freshOp env op = true)
    {Γ : LCtx} (h : CtxWell ⟨env, []⟩ Γ) : CtxFreeOf op Γ := by
  induction h with
  | nil => intro d hd; cases hd
  | cdecl _ ht hEq ih =>
      obtain ⟨he, _, hB⟩ := eqIn_freeOf hfr ih ht
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · rcases hEq with rfl | rfl <;> assumption
      · exact ih d hd
  | ldecl _ hv ih =>
      obtain ⟨he, _, hA⟩ := eqIn_freeOf hfr ih hv
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨hA, he⟩
      · exact ih d hd

/-- An operator completely absent from `env` cannot be typed on numerals in any well-formed context
(covering sentinel `add_id`/`mul_id` in `.nat` entries emitted for `Nat`-only environments). -/
theorem freshOp_untypable {env : Env} {op : Nat} (hfr : freshOp env op = true) :
    OpUntypable env op := by
  intro Γ x y A hctx ht
  exact absurd (by simp [Expr.consts]) (eqIn_freeOf hfr (ctxWell_freeOf hfr hctx) ht).1

/-- Any untypable sentinel operator satisfies `NatOpOk` (since `R_14` requires a typing premise). -/
theorem natOpOk_of_untypable {env : Env} {op : Nat} {f : Nat → Nat → Nat}
    (hu : OpUntypable env op) : NatOpOk env op f :=
  fun Γ _ _ _ x y _ hctx ht => (hu Γ x y _ hctx ht).elim

/-- Any operator satisfying constructive `NatOpComputes` satisfies `NatOpOk`. -/
theorem natOpOk_of_computes {env : Env} {n z s op : Nat} {f : Nat → Nat → Nat}
    (hids : env.natIds = some (n, z, s)) (hc : NatOpComputes env n op f) : NatOpOk env op f := by
  intro Γ n' z' s' x y hids' _ _
  rw [hids] at hids'; cases hids'
  exact hc Γ x y

/-! ## 3. Clean low-sort certificate checking and weakening -/

/-- Boolean predicate for `LowSort`: level evaluates below `3` at `0`. -/
def lowSortB (u : Level) : Bool := decide (u.eval (fun _ => 0) < 3)

/-- Shift every free variable identifier in `e` up by `off`. -/
def shiftExpr (off : Nat) : Expr → Expr
  | .fvar x => .fvar (x + off)
  | .app f a => .app (shiftExpr off f) (shiftExpr off a)
  | .lam A b => .lam (shiftExpr off A) (shiftExpr off b)
  | .forallE A b => .forallE (shiftExpr off A) (shiftExpr off b)
  | .letE A v b => .letE (shiftExpr off A) (shiftExpr off v) (shiftExpr off b)
  | .proj s i e => .proj s i (shiftExpr off e)
  | e => e

def shiftDecl (off : Nat) : LDecl → LDecl
  | .cdecl x A => .cdecl (x + off) (shiftExpr off A)
  | .ldecl x A v => .ldecl (x + off) (shiftExpr off A) (shiftExpr off v)

def shiftCtx (off : Nat) (Γ : LCtx) : LCtx := Γ.map (shiftDecl off)

mutual
def shiftConv (off : Nat) : ConvCert → ConvCert
  | .refl c => .refl (shiftTy off c)
  | .symm c => .symm (shiftConv off c)
  | .trans c₁ c₂ => .trans (shiftConv off c₁) (shiftConv off c₂)
  | .convType c cA => .convType (shiftConv off c) (shiftConv off cA)
  | .beta cf ca => .beta (shiftTy off cf) (shiftTy off ca)
  | .delta c => .delta (shiftTy off c)
  | .zetaLet c => .zetaLet (shiftTy off c)
  | .zetaFVar x => .zetaFVar (x + off)
  | .iota r us pre k cus cargs extra c =>
      .iota r us (pre.map (shiftExpr off)) k cus (cargs.map (shiftExpr off))
        (extra.map (shiftExpr off)) (shiftTy off c)
  | .projStruct s i k cus cargs c =>
      .projStruct s i k cus (cargs.map (shiftExpr off)) (shiftTy off c)
  | .natLitSucc n c => .natLitSucc n (shiftTy off c)
  | .natLitZero c => .natLitZero (shiftTy off c)
  | .sortEq v c => .sortEq v (shiftTy off c)
  | .constLevels vs c => .constLevels vs (shiftTy off c)
  | .congApp c₁ c₂ => .congApp (shiftConv off c₁) (shiftConv off c₂)
  | .congLam x c₁ c₂ => .congLam (x + off) (shiftConv off c₁) (shiftConv off c₂)
  | .congForall x c₁ c₂ => .congForall (x + off) (shiftConv off c₁) (shiftConv off c₂)
  | .congProj s i c => .congProj s i (shiftConv off c)
  | .etaLam cf => .etaLam (shiftTy off cf)
  | .proofIrrel cp cq cP => .proofIrrel (shiftTy off cp) (shiftTy off cq) (shiftTy off cP)

def shiftTy (off : Nat) : TyCert → TyCert
  | .fvar x => .fvar (x + off)
  | .sort u => .sort u
  | .const c us => .const c us
  | .app cf ca => .app (shiftTy off cf) (shiftTy off ca)
  | .lam x cA cb => .lam (x + off) (shiftTy off cA) (shiftTy off cb)
  | .forallE x cA cB => .forallE (x + off) (shiftTy off cA) (shiftTy off cB)
  | .letE x cA cv cb => .letE (x + off) (shiftTy off cA) (shiftTy off cv) (shiftTy off cb)
  | .lit n => .lit n
  | .proj s i ce => .proj s i (shiftTy off ce)
  | .conv c cc => .conv (shiftTy off c) (shiftConv off cc)
  | .ofDefEq c => .ofDefEq (shiftConv off c)
end

private theorem shiftExpr_of_noFVar (off : Nat) : ∀ {e : Expr}, e.hasFVar = false → shiftExpr off e = e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar _, h => by simp [Expr.hasFVar] at h
  | .app f a, h | .lam f a, h | .forallE f a, h => by
      simp only [Expr.hasFVar, Bool.or_eq_false_iff] at h
      simp only [shiftExpr, shiftExpr_of_noFVar off h.1, shiftExpr_of_noFVar off h.2]
  | .letE t v b, h => by
      simp only [Expr.hasFVar, Bool.or_eq_false_iff] at h
      simp only [shiftExpr, shiftExpr_of_noFVar off h.1.1, shiftExpr_of_noFVar off h.1.2, shiftExpr_of_noFVar off h.2]
  | .proj _ _ e, h => by
      simp only [Expr.hasFVar] at h
      simp only [shiftExpr, shiftExpr_of_noFVar off h]

private theorem hasFVar_instLevels (ps : List Nat) (us : List Level) :
    ∀ e : Expr, (e.instLevels ps us).hasFVar = e.hasFVar
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a | .lam f a | .forallE f a => by
      simp only [Expr.instLevels, Expr.hasFVar, hasFVar_instLevels ps us f, hasFVar_instLevels ps us a]
  | .letE t v b => by
      simp only [Expr.instLevels, Expr.hasFVar, hasFVar_instLevels ps us t, hasFVar_instLevels ps us v, hasFVar_instLevels ps us b]
  | .proj _ _ e => by simp only [Expr.instLevels, Expr.hasFVar, hasFVar_instLevels ps us e]

private theorem shiftExpr_bvarRange (off : Nat) : ∀ e : Expr, (shiftExpr off e).bvarRange = e.bvarRange
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a | .lam f a | .forallE f a => by
      simp only [shiftExpr, Expr.bvarRange, shiftExpr_bvarRange off f, shiftExpr_bvarRange off a]
  | .letE t v b => by
      simp only [shiftExpr, Expr.bvarRange, shiftExpr_bvarRange off t, shiftExpr_bvarRange off v, shiftExpr_bvarRange off b]
  | .proj _ _ e => by simp only [shiftExpr, Expr.bvarRange, shiftExpr_bvarRange off e]

private theorem shiftExpr_liftLoose (off : Nat) :
    ∀ (c d : Nat) (e : Expr), shiftExpr off (Expr.liftLoose c d e) = Expr.liftLoose c d (shiftExpr off e)
  | c, d, .bvar i => by simp only [Expr.liftLoose, shiftExpr]; split <;> rfl
  | _, _, .fvar _ | _, _, .sort _ | _, _, .const _ _ | _, _, .lit _ => rfl
  | c, d, .app f a | c, d, .lam f a | c, d, .forallE f a => by
      simp only [Expr.liftLoose, shiftExpr, shiftExpr_liftLoose off _ d f, shiftExpr_liftLoose off _ d a]
  | c, d, .letE t v b => by
      simp only [Expr.liftLoose, shiftExpr, shiftExpr_liftLoose off _ d t, shiftExpr_liftLoose off _ d v, shiftExpr_liftLoose off _ d b]
  | c, d, .proj _ _ e => by simp only [Expr.liftLoose, shiftExpr, shiftExpr_liftLoose off _ d e]

private theorem shiftExpr_instAt (off : Nat) (v : Expr) :
    ∀ (c : Nat) (e : Expr), shiftExpr off (Expr.instAt c v e) = Expr.instAt c (shiftExpr off v) (shiftExpr off e)
  | c, .bvar i => by
      simp only [Expr.instAt, shiftExpr]
      split
      · rfl
      · split
        · exact shiftExpr_liftLoose off 0 c v
        · rfl
  | _, .fvar _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | c, .app f a | c, .lam f a | c, .forallE f a => by
      simp only [Expr.instAt, shiftExpr, shiftExpr_instAt off v _ f, shiftExpr_instAt off v _ a]
  | c, .letE t w b => by
      simp only [Expr.instAt, shiftExpr, shiftExpr_instAt off v _ t, shiftExpr_instAt off v _ w, shiftExpr_instAt off v _ b]
  | c, .proj _ _ e => by simp only [Expr.instAt, shiftExpr, shiftExpr_instAt off v _ e]

private theorem shiftExpr_abstractAt (off x : Nat) :
    ∀ (c : Nat) (e : Expr), shiftExpr off (Expr.abstractAt x c e) = Expr.abstractAt (x + off) c (shiftExpr off e)
  | _, .bvar _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | c, .fvar y => by
      simp only [Expr.abstractAt, shiftExpr]
      by_cases hy : y = x
      · subst hy; simp [shiftExpr]
      · simp [hy, shiftExpr]
  | c, .app f a | c, .lam f a | c, .forallE f a => by
      simp only [Expr.abstractAt, shiftExpr, shiftExpr_abstractAt off x _ f, shiftExpr_abstractAt off x _ a]
  | c, .letE t v b => by
      simp only [Expr.abstractAt, shiftExpr, shiftExpr_abstractAt off x _ t, shiftExpr_abstractAt off x _ v, shiftExpr_abstractAt off x _ b]
  | c, .proj _ _ e => by simp only [Expr.abstractAt, shiftExpr, shiftExpr_abstractAt off x _ e]

private theorem shiftExpr_mkApps (off : Nat) (f : Expr) (as : List Expr) :
    shiftExpr off (Expr.mkApps f as) = Expr.mkApps (shiftExpr off f) (as.map (shiftExpr off)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

private theorem shiftExpr_getAppFnArgs (off : Nat) :
    ∀ e : Expr, Expr.getAppFnArgs (shiftExpr off e) =
      (shiftExpr off (Expr.getAppFnArgs e).1, (Expr.getAppFnArgs e).2.map (shiftExpr off))
  | .app f a => by
      simp only [shiftExpr, Expr.getAppFnArgs, shiftExpr_getAppFnArgs off f, List.map_append, List.map_cons, List.map_nil]
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem shiftExpr_instPis (off : Nat) :
    ∀ {ps : List Expr} {t t' : Expr}, instPis ps t = some t' →
      instPis (ps.map (shiftExpr off)) (shiftExpr off t) = some (shiftExpr off t')
  | [], _, _, h => by cases h; rfl
  | p :: ps, .forallE _ b, _, h => by
      simp only [instPis] at h
      simp only [List.map_cons, shiftExpr, instPis, Expr.inst1, ← shiftExpr_instAt]
      exact shiftExpr_instPis off h
  | _ :: _, .bvar _, _, h | _ :: _, .fvar _, _, h | _ :: _, .sort _, _, h | _ :: _, .const _ _, _, h
  | _ :: _, .app _ _, _, h | _ :: _, .lam _ _, _, h | _ :: _, .letE _ _ _, _, h | _ :: _, .lit _, _, h
  | _ :: _, .proj _ _ _, _, h => by simp [instPis] at h

private theorem shiftExpr_projWalk (off s : Nat) (e : Expr) (p : Bool) (fs : List Bool) :
    ∀ {i j : Nat} {t F : Expr}, projWalk s e p fs i j t = some F →
      projWalk s (shiftExpr off e) p fs i j (shiftExpr off t) = some (shiftExpr off F)
  | 0, _, t, F, h => by
      cases t <;> simp only [projWalk, reduceCtorEq] at h
      split at h
      · contradiction
      · rename_i hok; cases h; simp [shiftExpr, projWalk, hok]
  | i + 1, j, t, F, h => by
      cases t <;> simp only [projWalk, reduceCtorEq] at h
      split at h
      · contradiction
      · rename_i hok
        simp only [shiftExpr, projWalk, shiftExpr_bvarRange, hok, Expr.inst1]
        rw [show Expr.proj s j (shiftExpr off e) = shiftExpr off (Expr.proj s j e) from rfl, ← shiftExpr_instAt]
        exact shiftExpr_projWalk off s e p fs h

/-- Check whether structure `s`'s unique constructor has no free variables in its type. -/
def structCtorNoFVar (env : Env) (s : Nat) : Bool :=
  match env.structInfo? s with
  | some (_, k) => (env.find? k).any (!·.type.hasFVar)
  | none => false

private theorem shiftExpr_projType {env : Env} {off s i : Nat} {us : List Level} {ps : List Expr} {e F : Expr}
    (hclosed : structCtorNoFVar env s = true)
    (h : projType env s us ps e i = some F) :
    projType env s us (ps.map (shiftExpr off)) (shiftExpr off e) i = some (shiftExpr off F) := by
  unfold structCtorNoFVar at hclosed
  unfold projType at h ⊢
  split at h <;> try contradiction
  rename_i info k hsi
  simp only [hsi] at hclosed ⊢
  split at h <;> try contradiction
  rename_i ci hk
  simp only [hk, Option.any_some, Bool.not_eq_true'] at hclosed ⊢
  split at h <;> try contradiction
  rename_i hlen
  split at h <;> try contradiction
  rename_i t ht
  have hci : (ci.type.instLevels ci.lparams us).hasFVar = false := by
    rw [hasFVar_instLevels]; exact hclosed
  have ht' := shiftExpr_instPis off ht
  rw [shiftExpr_of_noFVar off hci] at ht'
  simp only [List.length_map, hlen, ht']
  exact shiftExpr_projWalk off s e _ _ h

private theorem shiftDecl_id (off : Nat) (d : LDecl) : (shiftDecl off d).id = d.id + off := by
  cases d <;> rfl

private theorem shiftDecl_ty (off : Nat) (d : LDecl) : (shiftDecl off d).ty = shiftExpr off d.ty := by
  cases d <;> rfl

private theorem find?_shiftCtx_append {off : Nat} {Γ₁ Γ₂ : LCtx} (hΓ₂ : ∀ d ∈ Γ₂, d.id < off) (x : Nat) :
    (shiftCtx off Γ₁ ++ Γ₂).find? (x + off) = (Γ₁.find? x).map (shiftDecl off) := by
  induction Γ₁ with
  | nil =>
      simp only [shiftCtx, List.map_nil, List.nil_append, LCtx.find?, List.find?_nil, Option.map_none]
      induction Γ₂ with
      | nil => rfl
      | cons d Γ₂ ih =>
          have hlt := hΓ₂ d List.mem_cons_self
          rw [List.find?_cons_of_neg (by simp; omega)]
          exact ih fun e he => hΓ₂ e (List.mem_cons_of_mem _ he)
  | cons d Γ₁ ih =>
      simp only [shiftCtx, List.map_cons, List.cons_append, LCtx.find?]
      by_cases hdx : d.id = x
      · have h1 : ((shiftDecl off d).id == x + off) = true := by
          rw [shiftDecl_id, hdx]; exact beq_self_eq_true _
        have h2 : (d.id == x) = true := by rw [hdx]; exact beq_self_eq_true _
        simp only [List.find?_cons, h1, h2, Option.map_some]
      · have h1 : ((shiftDecl off d).id == x + off) = false := by
          rw [shiftDecl_id, beq_eq_false_iff_ne]; omega
        have h2 : (d.id == x) = false := by rw [beq_eq_false_iff_ne]; exact hdx
        simp only [List.find?_cons, h1, h2]
        exact ih

private theorem fresh_shiftCtx_append {off : Nat} {Γ₁ Γ₂ : LCtx} (hΓ₂ : ∀ d ∈ Γ₂, d.id < off) (x : Nat) :
    (shiftCtx off Γ₁ ++ Γ₂).fresh (x + off) = Γ₁.fresh x := by
  simp only [LCtx.fresh, shiftCtx, List.all_append, List.all_map]
  have h2 : Γ₂.all (fun d => d.id != x + off) = true :=
    List.all_eq_true.mpr fun d hd => by
      have := hΓ₂ d hd
      simp only [bne_iff_ne, ne_eq]; omega
  rw [h2, Bool.and_true]
  congr 1
  funext d
  simp only [Function.comp_apply, shiftDecl_id, bne]
  by_cases h : d.id = x
  · subst h; simp
  · have h1 : (d.id + off == x + off) = false := beq_eq_false_iff_ne.mpr (by omega)
    have h2' : (d.id == x) = false := beq_eq_false_iff_ne.mpr h
    rw [h1, h2']

/-! ### Clean low-sort certificate checker -/

mutual
/-- Check a conversion certificate over `⟨env, []⟩` requiring every `Sort u` to satisfy `LowSort u`
and every cited constant, definition body, recursor rule, or structure constructor to have
`hasFVar = false` (so the checked judgment weakens cleanly to any local context). -/
def checkLowConvClean (env : Env) : LCtx → ConvCert → Option (Expr × Expr × Expr)
  | Γ, .refl c => do let (e, A) ← checkLowTyClean env Γ c; pure (e, e, A)
  | Γ, .symm c => do let (a, b, A) ← checkLowConvClean env Γ c; pure (b, a, A)
  | Γ, .trans c₁ c₂ => do
      let (a, b, A) ← checkLowConvClean env Γ c₁
      let (b', c, A') ← checkLowConvClean env Γ c₂
      if b = b' ∧ A = A' then some (a, c, A) else none
  | Γ, .convType c cA => do
      let (a, b, A) ← checkLowConvClean env Γ c
      let (A', B, S) ← checkLowConvClean env Γ cA
      match S with
      | .sort _ => if A = A' then some (a, b, B) else none
      | _ => none
  | Γ, .beta cf ca => do
      let (f, F) ← checkLowTyClean env Γ cf
      let (a, X) ← checkLowTyClean env Γ ca
      match f, F with
      | .lam A b, .forallE A' B =>
          if A = A' ∧ X = A then some (.app (.lam A b) a, Expr.inst1 b a, Expr.inst1 B a) else none
      | _, _ => none
  | Γ, .delta c => do
      let (e, A) ← checkLowTyClean env Γ c
      match e with
      | .const n us =>
          match env.defnVal? n with
          | some (lps, v) =>
              if us.length = lps.length ∧ v.hasFVar = false then some (e, v.instLevels lps us, A) else none
          | none => none
      | _ => none
  | Γ, .zetaLet c => do
      let (e, A) ← checkLowTyClean env Γ c
      match e with
      | .letE _ v b => some (e, Expr.inst1 b v, A)
      | _ => none
  | Γ, .zetaFVar x =>
      match Γ.find? x with
      | some (.ldecl y ty v) => if y = x then some (.fvar x, v, ty) else none
      | _ => none
  | Γ, .iota r us pre k cus cargs extra c => do
      let (e, A) ← checkLowTyClean env Γ c
      match env.recInfo? r with
      | some (lps, ri) =>
          match ri.rules.find? (fun rr => rr.ctor == k) with
          | some rule =>
              if us.length = lps.length ∧ pre.length = ri.nparams + ri.nmotives + ri.nminors + ri.nindices ∧
                 cargs.length = ri.nparams + rule.nfields ∧ rule.rhs.hasFVar = false ∧
                 e = Expr.mkApps (.const r us) (pre ++ [Expr.mkApps (.const k cus) cargs] ++ extra) then
                some (e, Expr.mkApps (rule.rhs.instLevels lps us)
                  (pre.take (ri.nparams + ri.nmotives + ri.nminors) ++ cargs.drop ri.nparams ++ extra), A)
              else none
          | none => none
      | none => none
  | Γ, .projStruct s i k cus cargs c => do
      let (e, A) ← checkLowTyClean env Γ c
      match env.structInfo? s with
      | some (info, k') =>
          if k = k' ∧ e = .proj s i (Expr.mkApps (.const k cus) cargs) then
            match cargs[info.nparams + i]? with
            | some f => some (e, f, A)
            | none => none
          else none
      | none => none
  | Γ, .natLitSucc n c => do
      let (e, A) ← checkLowTyClean env Γ c
      match env.natIds with
      | some (_, _, sc) => if e = .lit (.natVal (n + 1)) then some (e, .app (.const sc []) (.lit (.natVal n)), A) else none
      | none => none
  | Γ, .natLitZero c => do
      let (e, A) ← checkLowTyClean env Γ c
      match env.natIds with
      | some (_, z, _) => if e = .lit (.natVal 0) then some (e, .const z [], A) else none
      | none => none
  | Γ, .sortEq v c => do
      let (e, A) ← checkLowTyClean env Γ c
      match e with
      | .sort u => if Level.equiv u v = true ∧ v.paramsIn [] = true then some (e, .sort v, A) else none
      | _ => none
  | Γ, .constLevels vs c => do
      let (e, A) ← checkLowTyClean env Γ c
      match e with
      | .const n us =>
          if Level.equivList us vs = true ∧ vs.all (Level.paramsIn []) = true then
            some (e, .const n vs, A)
          else none
      | _ => none
  | Γ, .congApp c₁ c₂ => do
      let (f, f', F) ← checkLowConvClean env Γ c₁
      let (a, a', X) ← checkLowConvClean env Γ c₂
      match F with
      | .forallE A B => if X = A then some (.app f a, .app f' a', Expr.inst1 B a) else none
      | _ => none
  | Γ, .congLam x c₁ c₂ => do
      let (A, A', S) ← checkLowConvClean env Γ c₁
      let (b, b', B) ← checkLowConvClean env (.cdecl x A :: Γ) c₂
      match S with
      | .sort _ =>
          if Γ.fresh x = true then
            some (.lam A (Expr.abstractAt x 0 b), .lam A' (Expr.abstractAt x 0 b'),
              .forallE A (Expr.abstractAt x 0 B))
          else none
      | _ => none
  | Γ, .congForall x c₁ c₂ => do
      let (A, A', S₁) ← checkLowConvClean env Γ c₁
      let (b, b', S₂) ← checkLowConvClean env (.cdecl x A :: Γ) c₂
      match S₁, S₂ with
      | .sort u, .sort v =>
          if Γ.fresh x = true then
            some (.forallE A (Expr.abstractAt x 0 b), .forallE A' (Expr.abstractAt x 0 b'), .sort (.imax u v))
          else none
      | _, _ => none
  | Γ, .congProj s i c => do
      let (e, e', S) ← checkLowConvClean env Γ c
      match Expr.getAppFnArgs S with
      | (.const s' us, params) =>
          if s' = s ∧ structCtorNoFVar env s = true then
            (projType env s us params e i).map fun F => (.proj s i e, .proj s i e', F)
          else none
      | _ => none
  | Γ, .etaLam cf => do
      let (f, F) ← checkLowTyClean env Γ cf
      match F with
      | .forallE A B => some (.lam A (.app (Expr.liftLoose 0 1 f) (.bvar 0)), f, .forallE A B)
      | _ => none
  | Γ, .proofIrrel cp cq cP => do
      let (p, P₁) ← checkLowTyClean env Γ cp
      let (q, P₂) ← checkLowTyClean env Γ cq
      let (P, S) ← checkLowTyClean env Γ cP
      if P₁ = P ∧ P₂ = P ∧ S = .sort .zero then some (p, q, P) else none

def checkLowTyClean (env : Env) : LCtx → TyCert → Option (Expr × Expr)
  | Γ, .fvar x =>
      match Γ.find? x with
      | some d => if d.id = x then some (.fvar x, d.ty) else none
      | none => none
  | _, .sort u =>
      if lowSortB u = true ∧ u.paramsIn [] = true then some (.sort u, .sort (.succ u)) else none
  | _, .const c us =>
      match env.find? c with
      | some ci =>
          if us.length = ci.lparams.length ∧ us.all (Level.paramsIn []) = true ∧ ci.type.hasFVar = false then
            some (.const c us, ci.type.instLevels ci.lparams us)
          else none
      | none => none
  | Γ, .app cf ca => do
      let (f, F) ← checkLowTyClean env Γ cf
      let (a, X) ← checkLowTyClean env Γ ca
      match F with
      | .forallE A B => if X = A then some (.app f a, Expr.inst1 B a) else none
      | _ => none
  | Γ, .lam x cA cb => do
      let (A, S) ← checkLowTyClean env Γ cA
      let (b, B) ← checkLowTyClean env (.cdecl x A :: Γ) cb
      match S with
      | .sort _ => if Γ.fresh x = true then some (.lam A (Expr.abstractAt x 0 b), .forallE A (Expr.abstractAt x 0 B)) else none
      | _ => none
  | Γ, .forallE x cA cB => do
      let (A, S₁) ← checkLowTyClean env Γ cA
      let (B, S₂) ← checkLowTyClean env (.cdecl x A :: Γ) cB
      match S₁, S₂ with
      | .sort u, .sort v =>
          if Γ.fresh x = true then some (.forallE A (Expr.abstractAt x 0 B), .sort (.imax u v)) else none
      | _, _ => none
  | Γ, .letE x cA cv cb => do
      let (A, S) ← checkLowTyClean env Γ cA
      let (v, V) ← checkLowTyClean env Γ cv
      let (b, B) ← checkLowTyClean env (.ldecl x A v :: Γ) cb
      match S with
      | .sort _ =>
          if Γ.fresh x = true ∧ V = A then
            some (.letE A v (Expr.abstractAt x 0 b), Expr.inst1 (Expr.abstractAt x 0 B) v)
          else none
      | _ => none
  | _, .lit n =>
      match env.natIds with
      | some (nat, _, _) => some (.lit (.natVal n), .const nat [])
      | none => none
  | Γ, .proj s i ce => do
      let (e, S) ← checkLowTyClean env Γ ce
      match Expr.getAppFnArgs S with
      | (.const s' us, params) =>
          if s' = s ∧ structCtorNoFVar env s = true then
            (projType env s us params e i).map fun F => (.proj s i e, F)
          else none
      | _ => none
  | Γ, .conv c cc => do
      let (e, A) ← checkLowTyClean env Γ c
      let (A', B, S) ← checkLowConvClean env Γ cc
      match S with
      | .sort _ => if A = A' then some (e, B) else none
      | _ => none
  | Γ, .ofDefEq c => do
      let (_, b, A) ← checkLowConvClean env Γ c
      pure (b, A)
end

local macro "crackClean" h:ident : tactic => `(tactic| (
  simp only [checkLowConvClean, checkLowTyClean, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, Prod.exists] at $h:ident))

mutual
theorem checkLowConvClean_sound (env : Env) : ∀ (Γ : LCtx) (c : ConvCert) (a b A : Expr),
    checkLowConvClean env Γ c = some (a, b, A) → LowEq ⟨env, []⟩ Γ a b A
  | Γ, .refl c, a, b, A, h => by
      crackClean h; obtain ⟨e, S, hc, rfl, rfl, rfl⟩ := h
      exact checkLowTyClean_sound env Γ c _ _ hc
  | Γ, .symm c, a, b, A, h => by
      crackClean h; obtain ⟨p, q, S, hc, rfl, rfl, rfl⟩ := h
      exact .symm (checkLowConvClean_sound env Γ c _ _ _ hc)
  | Γ, .trans c₁ c₂, a, b, A, h => by
      crackClean h; obtain ⟨p, q, S, hp, p', q', S', hq, h⟩ := h
      split at h
      · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact .trans (checkLowConvClean_sound env Γ c₁ _ _ _ hp) (checkLowConvClean_sound env Γ c₂ _ _ _ hq)
      · contradiction
  | Γ, .convType c cA, a, b, A, h => by
      crackClean h; obtain ⟨p, q, S, hp, p', q', S', hq, h⟩ := h
      split at h
      · split at h
        · rename_i h1; subst h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .convType (checkLowConvClean_sound env Γ c _ _ _ hp) (checkLowConvClean_sound env Γ cA _ _ _ hq)
        · contradiction
      · contradiction
  | Γ, .beta cf ca, a, b, A, h => by
      crackClean h; obtain ⟨f, F, hp, x, X, hq, h⟩ := h
      split at h
      · split at h
        · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .beta (checkLowTyClean_sound env Γ cf _ _ hp) (checkLowTyClean_sound env Γ ca _ _ hq)
        · contradiction
      · contradiction
  | Γ, .delta c, a, b, A, h => by
      crackClean h; obtain ⟨e, S, hc, h⟩ := h
      split at h
      · split at h
        · rename_i lps v hd
          split at h
          · rename_i hl
            simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
            exact .delta hd hl.1 (checkLowTyClean_sound env Γ c _ _ hc)
          · contradiction
        · contradiction
      · contradiction
  | Γ, .zetaLet c, a, b, A, h => by
      crackClean h; obtain ⟨e, S, hc, h⟩ := h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact .zetaLet (checkLowTyClean_sound env Γ c _ _ hc)
      · contradiction
  | Γ, .zetaFVar x, a, b, A, h => by
      simp only [checkLowConvClean] at h
      split at h
      · rename_i y ty v hd
        split at h
        · rename_i hy; subst hy
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .zetaFVar hd
        · contradiction
      · contradiction
  | Γ, .iota r us pre k cus cargs extra c, a, b, A, h => by
      crackClean h; obtain ⟨e, S, hc, h⟩ := h
      split at h
      · rename_i lps ri hr
        split at h
        · rename_i rule hrule
          split at h
          · rename_i hl; obtain ⟨h1, h2, h3, _, h5⟩ := hl; subst h5
            simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
            exact .iota hr hrule h1 h2 h3 (checkLowTyClean_sound env Γ c _ _ hc)
          · contradiction
        · contradiction
      · contradiction
  | Γ, .projStruct s i k cus cargs c, a, b, A, h => by
      crackClean h; obtain ⟨e, S, hc, h⟩ := h
      split at h
      · rename_i info k' hs
        split at h
        · rename_i hk; obtain ⟨rfl, rfl⟩ := hk
          split at h
          · rename_i f hf
            simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
            exact .projStruct hs hf (checkLowTyClean_sound env Γ c _ _ hc)
          · contradiction
        · contradiction
      · contradiction
  | Γ, .natLitSucc n c, a, b, A, h => by
      crackClean h; obtain ⟨e, S, hc, h⟩ := h
      split at h
      · rename_i nat z sc hn
        split at h
        · rename_i h1; subst h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .natLitSucc hn (checkLowTyClean_sound env Γ c _ _ hc)
        · contradiction
      · contradiction
  | Γ, .natLitZero c, a, b, A, h => by
      crackClean h; obtain ⟨e, S, hc, h⟩ := h
      split at h
      · rename_i nat z sc hn
        split at h
        · rename_i h1; subst h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .natLitZero hn (checkLowTyClean_sound env Γ c _ _ hc)
        · contradiction
      · contradiction
  | Γ, .sortEq v c, a, b, A, h => by
      crackClean h; obtain ⟨e, S, hc, h⟩ := h
      split at h
      · split at h
        · rename_i hu
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .sortEq hu.1 hu.2 (checkLowTyClean_sound env Γ c _ _ hc)
        · contradiction
      · contradiction
  | Γ, .constLevels vs c, a, b, A, h => by
      crackClean h; obtain ⟨e, S, hc, h⟩ := h
      split at h
      · split at h
        · rename_i hu
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .constLevels hu.1 hu.2 (checkLowTyClean_sound env Γ c _ _ hc)
        · contradiction
      · contradiction
  | Γ, .congApp c₁ c₂, a, b, A, h => by
      crackClean h; obtain ⟨p, q, S, hp, p', q', S', hq, h⟩ := h
      split at h
      · split at h
        · rename_i h1; subst h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .congApp (checkLowConvClean_sound env Γ c₁ _ _ _ hp) (checkLowConvClean_sound env Γ c₂ _ _ _ hq)
        · contradiction
      · contradiction
  | Γ, .congLam x c₁ c₂, a, b, A, h => by
      crackClean h; obtain ⟨p, q, S, hp, p', q', S', hq, h⟩ := h
      split at h
      · split at h
        · rename_i hx
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .congLam hx (checkLowConvClean_sound env Γ c₁ _ _ _ hp) (checkLowConvClean_sound env _ c₂ _ _ _ hq)
        · contradiction
      · contradiction
  | Γ, .congForall x c₁ c₂, a, b, A, h => by
      crackClean h; obtain ⟨p, q, S, hp, p', q', S', hq, h⟩ := h
      split at h
      · split at h
        · rename_i hx
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .congForall hx (checkLowConvClean_sound env Γ c₁ _ _ _ hp) (checkLowConvClean_sound env _ c₂ _ _ _ hq)
        · contradiction
      · contradiction
  | Γ, .congProj s i c, a, b, A, h => by
      crackClean h; obtain ⟨p, q, S, hp, h⟩ := h
      split at h
      · rename_i s' us params hspine
        split at h
        · rename_i hs'; obtain ⟨rfl, _⟩ := hs'
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨F, hF, rfl, rfl, rfl⟩ := h
          have hS := mkApps_of_getAppFnArgs hspine
          subst hS
          exact EqIn.proj (checkLowConvClean_sound env Γ c _ _ _ hp) hF
        · contradiction
      · contradiction
  | Γ, .etaLam cf, a, b, A, h => by
      crackClean h; obtain ⟨f, F, hp, h⟩ := h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact .etaLam (checkLowTyClean_sound env Γ cf _ _ hp)
      · contradiction
  | Γ, .proofIrrel cp cq cP, a, b, A, h => by
      crackClean h; obtain ⟨p, P, hp, q, Q, hq, r, R, hr, h⟩ := h
      split at h
      · rename_i hc; obtain ⟨rfl, rfl, rfl⟩ := hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact .proofIrrel (checkLowTyClean_sound env Γ cP _ _ hr) (checkLowTyClean_sound env Γ cp _ _ hp)
          (checkLowTyClean_sound env Γ cq _ _ hq)
      · contradiction

theorem checkLowTyClean_sound (env : Env) : ∀ (Γ : LCtx) (c : TyCert) (e A : Expr),
    checkLowTyClean env Γ c = some (e, A) → LowTyped ⟨env, []⟩ Γ e A
  | Γ, .fvar x, e, A, h => by
      simp only [checkLowTyClean] at h
      split at h
      · rename_i d hd
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact .fvar hd
        · contradiction
      · contradiction
  | _, .sort u, e, A, h => by
      simp only [checkLowTyClean] at h
      split at h
      · rename_i hu
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact .sort (by simpa [lowSortB, LowSort] using hu.1) hu.2
      · contradiction
  | _, .const c us, e, A, h => by
      simp only [checkLowTyClean] at h
      split at h
      · rename_i ci hc
        split at h
        · rename_i hl
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact .const hc hl.1 hl.2.1
        · contradiction
      · contradiction
  | Γ, .app cf ca, e, A, h => by
      crackClean h; obtain ⟨f, F, hp, x, X, hr, h⟩ := h
      split at h
      · split at h
        · rename_i h1; subst h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact .app (checkLowTyClean_sound env Γ cf _ _ hp) (checkLowTyClean_sound env Γ ca _ _ hr)
        · contradiction
      · contradiction
  | Γ, .lam x cA cb, e, A, h => by
      crackClean h; obtain ⟨A₀, S, hp, b, B, hr, h⟩ := h
      split at h
      · split at h
        · rename_i hx
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact .lam hx (checkLowTyClean_sound env Γ cA _ _ hp) (checkLowTyClean_sound env _ cb _ _ hr)
        · contradiction
      · contradiction
  | Γ, .forallE x cA cB, e, A, h => by
      crackClean h; obtain ⟨A₀, S, hp, B, S', hr, h⟩ := h
      split at h
      · split at h
        · rename_i hx
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact .forallE hx (checkLowTyClean_sound env Γ cA _ _ hp) (checkLowTyClean_sound env _ cB _ _ hr)
        · contradiction
      · contradiction
  | Γ, .letE x cA cv cb, e, A, h => by
      crackClean h; obtain ⟨A₀, S, hp, v, V, hw, b, B, hr, h⟩ := h
      split at h
      · split at h
        · rename_i hc; obtain ⟨hx, rfl⟩ := hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact .letE hx (checkLowTyClean_sound env Γ cA _ _ hp) (checkLowTyClean_sound env Γ cv _ _ hw)
            (checkLowTyClean_sound env _ cb _ _ hr)
        · contradiction
      · contradiction
  | _, .lit n, e, A, h => by
      simp only [checkLowTyClean] at h
      split at h
      · rename_i nat z sc hn
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact .lit hn
      · contradiction
  | Γ, .proj s i ce, e, A, h => by
      crackClean h; obtain ⟨p, S, hp, h⟩ := h
      split at h
      · rename_i s' us params hspine
        split at h
        · rename_i hs'; obtain ⟨rfl, _⟩ := hs'
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨F, hF, rfl, rfl⟩ := h
          have hS := mkApps_of_getAppFnArgs hspine
          subst hS
          exact EqIn.proj (checkLowTyClean_sound env Γ ce _ _ hp) hF
        · contradiction
      · contradiction
  | Γ, .conv c cc, e, A, h => by
      crackClean h; obtain ⟨p, S, hp, p', q', S', hq, h⟩ := h
      split at h
      · split at h
        · rename_i h1; subst h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact .conv (checkLowTyClean_sound env Γ c _ _ hp) (checkLowConvClean_sound env Γ cc _ _ _ hq)
        · contradiction
      · contradiction
  | Γ, .ofDefEq c, e, A, h => by
      crackClean h; obtain ⟨p, q, S, hp, rfl, rfl⟩ := h
      exact .ofDefEq (checkLowConvClean_sound env Γ c _ _ _ hp)
end

mutual
private theorem checkLowConvClean_shift (env : Env) (off : Nat) (Γ₂ : LCtx) (hΓ₂ : ∀ d ∈ Γ₂, d.id < off) :
    ∀ (Γ₁ : LCtx) (c : ConvCert) (a b A : Expr), checkLowConvClean env Γ₁ c = some (a, b, A) →
      checkLowConvClean env (shiftCtx off Γ₁ ++ Γ₂) (shiftConv off c) =
        some (shiftExpr off a, shiftExpr off b, shiftExpr off A)
  | Γ₁, .refl c, a, b, A, h => by
      crackClean h; obtain ⟨e, S, hc, rfl, rfl, rfl⟩ := h
      simp [shiftConv, checkLowConvClean, checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ c _ _ hc]
  | Γ₁, .symm c, a, b, A, h => by
      crackClean h; obtain ⟨p, q, S, hc, rfl, rfl, rfl⟩ := h
      simp [shiftConv, checkLowConvClean, checkLowConvClean_shift env off Γ₂ hΓ₂ Γ₁ c _ _ _ hc]
  | Γ₁, .trans c₁ c₂, a, b, A, h => by
      crackClean h; obtain ⟨p, q, S, hp, p', q', S', hq, h⟩ := h
      split at h
      · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        simp [shiftConv, checkLowConvClean,
          checkLowConvClean_shift env off Γ₂ hΓ₂ Γ₁ c₁ _ _ _ hp,
          checkLowConvClean_shift env off Γ₂ hΓ₂ Γ₁ c₂ _ _ _ hq]
      · contradiction
  | Γ₁, .convType c cA, a, b, A, h => by
      crackClean h; obtain ⟨p, q, S, hp, p', q', S', hq, h⟩ := h
      split at h
      · rename_i u
        split at h
        · rename_i h1; subst h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          simp [shiftConv, checkLowConvClean, shiftExpr,
            checkLowConvClean_shift env off Γ₂ hΓ₂ Γ₁ c _ _ _ hp,
            checkLowConvClean_shift env off Γ₂ hΓ₂ Γ₁ cA _ _ _ hq]
        · contradiction
      · contradiction
  | Γ₁, .beta cf ca, a, b, A, h => by
      crackClean h; obtain ⟨f, F, hp, x, X, hq, h⟩ := h
      split at h
      · split at h
        · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          simp [shiftConv, checkLowConvClean, shiftExpr, Expr.inst1, shiftExpr_instAt,
            checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ cf _ _ hp,
            checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ ca _ _ hq]
        · contradiction
      · contradiction
  | Γ₁, .delta c, a, b, A, h => by
      crackClean h; obtain ⟨e, S, hc, h⟩ := h
      split at h
      · rename_i n us
        split at h
        · rename_i lps v hd
          split at h
          · rename_i hl
            simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
            have hvf : (v.instLevels lps us).hasFVar = false := by rw [hasFVar_instLevels]; exact hl.2
            simp [shiftConv, checkLowConvClean, shiftExpr, hd, hl.1, hl.2, shiftExpr_of_noFVar off hvf,
              checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ c _ _ hc]
          · contradiction
        · contradiction
      · contradiction
  | Γ₁, .zetaLet c, a, b, A, h => by
      crackClean h; obtain ⟨e, S, hc, h⟩ := h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        simp [shiftConv, checkLowConvClean, shiftExpr, Expr.inst1, shiftExpr_instAt,
          checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ c _ _ hc]
      · contradiction
  | Γ₁, .zetaFVar x, a, b, A, h => by
      simp only [checkLowConvClean] at h
      split at h
      · rename_i y ty v hd
        split at h
        · rename_i hy; subst hy
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          simp [shiftConv, checkLowConvClean, find?_shiftCtx_append hΓ₂, hd, shiftDecl, shiftExpr]
        · contradiction
      · contradiction
  | Γ₁, .iota r us pre k cus cargs extra c, a, b, A, h => by
      crackClean h; obtain ⟨e, S, hc, h⟩ := h
      split at h
      · rename_i lps ri hr
        split at h
        · rename_i rule hrule
          split at h
          · rename_i hl; obtain ⟨h1, h2, h3, h4, h5⟩ := hl; subst h5
            simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
            have hrhsf : (rule.rhs.instLevels lps us).hasFVar = false := by rw [hasFVar_instLevels]; exact h4
            have hct := checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ c _ _ hc
            simp only [shiftConv, checkLowConvClean, hct, Option.bind_eq_bind, Option.bind_some, hr, hrule,
              List.length_map, h1, h2, h3, h4, shiftExpr_mkApps, shiftExpr, List.map_append,
              List.map_cons, List.map_nil, List.map_take, List.map_drop,
              shiftExpr_of_noFVar off hrhsf, and_self, ↓reduceIte]
          · contradiction
        · contradiction
      · contradiction
  | Γ₁, .projStruct s i k cus cargs c, a, b, A, h => by
      crackClean h; obtain ⟨e, S, hc, h⟩ := h
      split at h
      · rename_i info k' hs
        split at h
        · rename_i hk; obtain ⟨rfl, rfl⟩ := hk
          split at h
          · rename_i f hf
            simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
            have hct := checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ c _ _ hc
            simp only [shiftConv, checkLowConvClean, hct, Option.bind_eq_bind, Option.bind_some, hs,
              shiftExpr, shiftExpr_mkApps, List.getElem?_map, hf, Option.map_some, and_self, ↓reduceIte]
          · contradiction
        · contradiction
      · contradiction
  | Γ₁, .natLitSucc n c, a, b, A, h => by
      crackClean h; obtain ⟨e, S, hc, h⟩ := h
      split at h
      · rename_i nat z sc hn
        split at h
        · rename_i h1; subst h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          simp [shiftConv, checkLowConvClean, shiftExpr, hn,
            checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ c _ _ hc]
        · contradiction
      · contradiction
  | Γ₁, .natLitZero c, a, b, A, h => by
      crackClean h; obtain ⟨e, S, hc, h⟩ := h
      split at h
      · rename_i nat z sc hn
        split at h
        · rename_i h1; subst h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          simp [shiftConv, checkLowConvClean, shiftExpr, hn,
            checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ c _ _ hc]
        · contradiction
      · contradiction
  | Γ₁, .sortEq v c, a, b, A, h => by
      crackClean h; obtain ⟨e, S, hc, h⟩ := h
      split at h
      · split at h
        · rename_i hu
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          simp [shiftConv, checkLowConvClean, shiftExpr, hu.1, hu.2,
            checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ c _ _ hc]
        · contradiction
      · contradiction
  | Γ₁, .constLevels vs c, a, b, A, h => by
      crackClean h; obtain ⟨e, S, hc, h⟩ := h
      split at h
      · split at h
        · rename_i hu
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          simp [shiftConv, checkLowConvClean, shiftExpr, hu.1, hu.2,
            checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ c _ _ hc]
        · contradiction
      · contradiction
  | Γ₁, .congApp c₁ c₂, a, b, A, h => by
      crackClean h; obtain ⟨p, q, S, hp, p', q', S', hq, h⟩ := h
      split at h
      · split at h
        · rename_i h1; subst h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          simp [shiftConv, checkLowConvClean, shiftExpr, Expr.inst1, shiftExpr_instAt,
            checkLowConvClean_shift env off Γ₂ hΓ₂ Γ₁ c₁ _ _ _ hp,
            checkLowConvClean_shift env off Γ₂ hΓ₂ Γ₁ c₂ _ _ _ hq]
        · contradiction
      · contradiction
  | Γ₁, .congLam x c₁ c₂, a, b, A, h => by
      crackClean h; obtain ⟨p, q, S, hp, p', q', S', hq, h⟩ := h
      split at h
      · split at h
        · rename_i hx
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          have h1 := checkLowConvClean_shift env off Γ₂ hΓ₂ Γ₁ c₁ _ _ _ hp
          have h2 := checkLowConvClean_shift env off Γ₂ hΓ₂ (.cdecl x p :: Γ₁) c₂ _ _ _ hq
          simp only [shiftCtx, List.map_cons, List.cons_append, shiftDecl] at h2
          simp only [shiftConv, checkLowConvClean, Option.bind_eq_bind, h1, Option.bind_some, shiftExpr]
          change Option.bind (checkLowConvClean env (.cdecl (x + off) (shiftExpr off p) :: (List.map (shiftDecl off) Γ₁ ++ Γ₂)) (shiftConv off c₂)) _ = _
          rw [h2]
          simp only [Option.bind_some, fresh_shiftCtx_append hΓ₂, hx, ↓reduceIte, shiftExpr_abstractAt]
        · contradiction
      · contradiction
  | Γ₁, .congForall x c₁ c₂, a, b, A, h => by
      crackClean h; obtain ⟨p, q, S, hp, p', q', S', hq, h⟩ := h
      split at h
      · split at h
        · rename_i hx
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          have h1 := checkLowConvClean_shift env off Γ₂ hΓ₂ Γ₁ c₁ _ _ _ hp
          have h2 := checkLowConvClean_shift env off Γ₂ hΓ₂ (.cdecl x p :: Γ₁) c₂ _ _ _ hq
          simp only [shiftCtx, List.map_cons, List.cons_append, shiftDecl] at h2
          simp only [shiftConv, checkLowConvClean, Option.bind_eq_bind, h1, Option.bind_some, shiftExpr]
          change Option.bind (checkLowConvClean env (.cdecl (x + off) (shiftExpr off p) :: (List.map (shiftDecl off) Γ₁ ++ Γ₂)) (shiftConv off c₂)) _ = _
          rw [h2]
          simp only [Option.bind_some, shiftExpr, fresh_shiftCtx_append hΓ₂, hx, ↓reduceIte, shiftExpr_abstractAt]
        · contradiction
      · contradiction
  | Γ₁, .congProj s i c, a, b, A, h => by
      crackClean h; obtain ⟨p, q, S, hp, h⟩ := h
      split at h
      · rename_i s' us params hspine
        split at h
        · rename_i hs'; obtain ⟨rfl, hcl⟩ := hs'
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨F, hF, rfl, rfl, rfl⟩ := h
          have h1 := checkLowConvClean_shift env off Γ₂ hΓ₂ Γ₁ c _ _ _ hp
          have hsp : Expr.getAppFnArgs (shiftExpr off S) = (.const s' us, params.map (shiftExpr off)) := by
            rw [shiftExpr_getAppFnArgs, hspine]; rfl
          simp only [shiftConv, checkLowConvClean, Option.bind_eq_bind, h1, Option.bind_some, hsp, hcl, and_self,
            ↓reduceIte, shiftExpr_projType hcl hF, Option.map_some, shiftExpr]
        · contradiction
      · contradiction
  | Γ₁, .etaLam cf, a, b, A, h => by
      crackClean h; obtain ⟨f, F, hp, h⟩ := h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        simp [shiftConv, checkLowConvClean, shiftExpr, shiftExpr_liftLoose,
          checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ cf _ _ hp]
      · contradiction
  | Γ₁, .proofIrrel cp cq cP, a, b, A, h => by
      crackClean h; obtain ⟨p, P, hp, q, Q, hq, r, R, hr, h⟩ := h
      split at h
      · rename_i hc; obtain ⟨rfl, rfl, rfl⟩ := hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        simp [shiftConv, checkLowConvClean, shiftExpr,
          checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ cp _ _ hp,
          checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ cq _ _ hq,
          checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ cP _ _ hr]
      · contradiction

private theorem checkLowTyClean_shift (env : Env) (off : Nat) (Γ₂ : LCtx) (hΓ₂ : ∀ d ∈ Γ₂, d.id < off) :
    ∀ (Γ₁ : LCtx) (c : TyCert) (e A : Expr), checkLowTyClean env Γ₁ c = some (e, A) →
      checkLowTyClean env (shiftCtx off Γ₁ ++ Γ₂) (shiftTy off c) =
        some (shiftExpr off e, shiftExpr off A)
  | Γ₁, .fvar x, e, A, h => by
      simp only [checkLowTyClean] at h
      split at h
      · rename_i d hd
        split at h
        · rename_i hid
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          simp [shiftTy, checkLowTyClean, find?_shiftCtx_append hΓ₂, hd, shiftDecl_id, shiftDecl_ty, hid, shiftExpr]
        · contradiction
      · contradiction
  | _, .sort u, e, A, h => by
      simp only [checkLowTyClean] at h
      split at h
      · rename_i hu
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        simp [shiftTy, checkLowTyClean, shiftExpr, hu.1, hu.2]
      · contradiction
  | _, .const c us, e, A, h => by
      simp only [checkLowTyClean] at h
      split at h
      · rename_i ci hc
        split at h
        · rename_i hl
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          have htf : (ci.type.instLevels ci.lparams us).hasFVar = false := by rw [hasFVar_instLevels]; exact hl.2.2
          simp [shiftTy, checkLowTyClean, shiftExpr, hc, hl.1, hl.2.1, hl.2.2, shiftExpr_of_noFVar off htf]
        · contradiction
      · contradiction
  | Γ₁, .app cf ca, e, A, h => by
      crackClean h; obtain ⟨f, F, hp, x, X, hr, h⟩ := h
      split at h
      · split at h
        · rename_i h1; subst h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          simp [shiftTy, checkLowTyClean, shiftExpr, Expr.inst1, shiftExpr_instAt,
            checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ cf _ _ hp,
            checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ ca _ _ hr]
        · contradiction
      · contradiction
  | Γ₁, .lam x cA cb, e, A, h => by
      crackClean h; obtain ⟨A₀, S, hp, b, B, hr, h⟩ := h
      split at h
      · split at h
        · rename_i hx
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          have h1 := checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ cA _ _ hp
          have h2 := checkLowTyClean_shift env off Γ₂ hΓ₂ (.cdecl x A₀ :: Γ₁) cb _ _ hr
          simp only [shiftCtx, List.map_cons, List.cons_append, shiftDecl] at h2
          simp only [shiftTy, checkLowTyClean, Option.bind_eq_bind, h1, Option.bind_some, shiftExpr]
          change Option.bind (checkLowTyClean env (.cdecl (x + off) (shiftExpr off A₀) :: (List.map (shiftDecl off) Γ₁ ++ Γ₂)) (shiftTy off cb)) _ = _
          rw [h2]
          simp only [Option.bind_some, fresh_shiftCtx_append hΓ₂, hx, ↓reduceIte, shiftExpr_abstractAt]
        · contradiction
      · contradiction
  | Γ₁, .forallE x cA cB, e, A, h => by
      crackClean h; obtain ⟨A₀, S, hp, B, S', hr, h⟩ := h
      split at h
      · split at h
        · rename_i hx
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          have h1 := checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ cA _ _ hp
          have h2 := checkLowTyClean_shift env off Γ₂ hΓ₂ (.cdecl x A₀ :: Γ₁) cB _ _ hr
          simp only [shiftCtx, List.map_cons, List.cons_append, shiftDecl] at h2
          simp only [shiftTy, checkLowTyClean, Option.bind_eq_bind, h1, Option.bind_some, shiftExpr]
          change Option.bind (checkLowTyClean env (.cdecl (x + off) (shiftExpr off A₀) :: (List.map (shiftDecl off) Γ₁ ++ Γ₂)) (shiftTy off cB)) _ = _
          rw [h2]
          simp only [Option.bind_some, shiftExpr, fresh_shiftCtx_append hΓ₂, hx, ↓reduceIte, shiftExpr_abstractAt]
        · contradiction
      · contradiction
  | Γ₁, .letE x cA cv cb, e, A, h => by
      crackClean h; obtain ⟨A₀, S, hp, v, V, hw, b, B, hr, h⟩ := h
      split at h
      · split at h
        · rename_i hc; obtain ⟨hx, hVA⟩ := hc; subst hVA
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          have h1 := checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ cA _ _ hp
          have h2 := checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ cv _ _ hw
          have h3 := checkLowTyClean_shift env off Γ₂ hΓ₂ (.ldecl x V v :: Γ₁) cb _ _ hr
          simp only [shiftCtx, List.map_cons, List.cons_append, shiftDecl] at h3
          simp only [shiftTy, checkLowTyClean, Option.bind_eq_bind, h1, h2, Option.bind_some, shiftExpr]
          change Option.bind (checkLowTyClean env (.ldecl (x + off) (shiftExpr off V) (shiftExpr off v) :: (List.map (shiftDecl off) Γ₁ ++ Γ₂)) (shiftTy off cb)) _ = _
          rw [h3]
          simp only [Option.bind_some, fresh_shiftCtx_append hΓ₂, hx, and_self, ↓reduceIte, Expr.inst1, shiftExpr_instAt, shiftExpr_abstractAt]
        · contradiction
      · contradiction
  | _, .lit n, e, A, h => by
      simp only [checkLowTyClean] at h
      split at h
      · rename_i nat z sc hn
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        simp [shiftTy, checkLowTyClean, shiftExpr, hn]
      · contradiction
  | Γ₁, .proj s i ce, e, A, h => by
      crackClean h; obtain ⟨p, S, hp, h⟩ := h
      split at h
      · rename_i s' us params hspine
        split at h
        · rename_i hs'; obtain ⟨rfl, hcl⟩ := hs'
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨F, hF, rfl, rfl⟩ := h
          have h1 := checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ ce _ _ hp
          have hsp : Expr.getAppFnArgs (shiftExpr off S) = (.const s' us, params.map (shiftExpr off)) := by
            rw [shiftExpr_getAppFnArgs, hspine]; rfl
          simp only [shiftTy, checkLowTyClean, Option.bind_eq_bind, h1, Option.bind_some, hsp, hcl, and_self,
            ↓reduceIte, shiftExpr_projType hcl hF, Option.map_some, shiftExpr]
        · contradiction
      · contradiction
  | Γ₁, .conv c cc, e, A, h => by
      crackClean h; obtain ⟨p, S, hp, p', q', S', hq, h⟩ := h
      split at h
      · split at h
        · rename_i h1; subst h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          simp [shiftTy, checkLowTyClean, shiftExpr,
            checkLowTyClean_shift env off Γ₂ hΓ₂ Γ₁ c _ _ hp,
            checkLowConvClean_shift env off Γ₂ hΓ₂ Γ₁ cc _ _ _ hq]
        · contradiction
      · contradiction
  | Γ₁, .ofDefEq c, e, A, h => by
      crackClean h; obtain ⟨p, q, S, hp, rfl, rfl⟩ := h
      simp [shiftTy, checkLowTyClean, checkLowConvClean_shift env off Γ₂ hΓ₂ Γ₁ c _ _ _ hp]
end

private theorem freshBound_lt (Γ : LCtx) : ∃ off, ∀ d ∈ Γ, d.id < off := by
  induction Γ with
  | nil => exact ⟨0, by simp⟩
  | cons d Γ ih =>
      obtain ⟨off, h⟩ := ih
      refine ⟨max (d.id + 1) off, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · omega
      · have := h e he; omega

/-- A closed clean low-sort conversion certificate in `[]` gives `LowEq` in **every** local context `Γ`. -/
theorem checkLowConvClean_weaken {env : Env} {c : ConvCert} {a b A : Expr}
    (h : checkLowConvClean env [] c = some (a, b, A))
    (ha : a.hasFVar = false) (hb : b.hasFVar = false) (hA : A.hasFVar = false) (Γ : LCtx) :
    LowEq ⟨env, []⟩ Γ a b A := by
  obtain ⟨off, hoff⟩ := freshBound_lt Γ
  have hs := checkLowConvClean_shift env off Γ hoff [] c a b A h
  simp only [shiftCtx, List.map_nil, List.nil_append,
    shiftExpr_of_noFVar off ha, shiftExpr_of_noFVar off hb, shiftExpr_of_noFVar off hA] at hs
  exact checkLowConvClean_sound env Γ (shiftConv off c) a b A hs

/-! ## 4. Induction on literals from closed step equations -/

private theorem lam_eq_apply {T : TCtx} {Γ : LCtx} {A body₁ body₂ B e : Expr}
    (h : LowEq T Γ (.lam A body₁) (.lam A body₂) (.forallE A B)) (he : LowTyped T Γ e A) :
    LowEq T Γ (Expr.inst1 body₁ e) (Expr.inst1 body₂ e) (Expr.inst1 B e) :=
  .trans (.symm (.beta h.left he)) (.trans (.congApp h (.refl he)) (.beta h.right he))

private theorem instLevels_nil_expr : ∀ e : Expr, e.instLevels [] [] = e
  | .bvar _ | .fvar _ | .lit _ => rfl
  | .sort u => by
      suffices ∀ l : Level, l.instParams [] [] = l by simp [Expr.instLevels, this]
      intro l; induction l <;> simp_all [Level.instParams, Level.instParams.lookup]
  | .const c us => by
      suffices ∀ l : Level, l.instParams [] [] = l by
        simp only [Expr.instLevels]; congr 1; induction us <;> simp_all
      intro l; induction l <;> simp_all [Level.instParams, Level.instParams.lookup]
  | .app f a | .lam f a | .forallE f a => by
      simp only [Expr.instLevels, instLevels_nil_expr f, instLevels_nil_expr a]
  | .letE t v b => by
      simp only [Expr.instLevels, instLevels_nil_expr t, instLevels_nil_expr v, instLevels_nil_expr b]
  | .proj _ _ e => by simp only [Expr.instLevels, instLevels_nil_expr e]

private theorem mono_const_typed {env : Env} {Γ : LCtx} {c : Nat} {ty : Expr} {k : ConstKind}
    (hf : env.find? c = some ⟨c, [], ty, k⟩) : LowTyped ⟨env, []⟩ Γ (.const c []) ty := by
  have h := LowTyped.const (T := ⟨env, []⟩) (Γ := Γ) (us := []) hf rfl rfl
  rwa [instLevels_nil_expr] at h

/-- Closed right-recursive step equations for `add`. -/
abbrev natTyE (n : Nat) : Expr := .const n []
abbrev arrow1E (n : Nat) : Expr := .forallE (natTyE n) (natTyE n)
abbrev arrow2E (n : Nat) : Expr := .forallE (natTyE n) (arrow1E n)

abbrev addZeroRightLhs (n z a : Nat) : Expr :=
  .lam (natTyE n) (.app (.app (.const a []) (.bvar 0)) (.const z []))
abbrev addZeroRightRhs (n : Nat) : Expr := .lam (natTyE n) (.bvar 0)
abbrev addSuccRightLhs (n s a : Nat) : Expr :=
  .lam (natTyE n) (.lam (natTyE n) (.app (.app (.const a []) (.bvar 1)) (.app (.const s []) (.bvar 0))))
abbrev addSuccRightRhs (n s a : Nat) : Expr :=
  .lam (natTyE n) (.lam (natTyE n) (.app (.const s []) (.app (.app (.const a []) (.bvar 1)) (.bvar 0))))

abbrev addZeroLeftLhs (n z a : Nat) : Expr :=
  .lam (natTyE n) (.app (.app (.const a []) (.const z [])) (.bvar 0))
abbrev addZeroLeftRhs (n : Nat) : Expr := .lam (natTyE n) (.bvar 0)
abbrev addSuccLeftLhs (n s a : Nat) : Expr :=
  .lam (natTyE n) (.lam (natTyE n) (.app (.app (.const a []) (.app (.const s []) (.bvar 1))) (.bvar 0)))
abbrev addSuccLeftRhs (n s a : Nat) : Expr :=
  .lam (natTyE n) (.lam (natTyE n) (.app (.const s []) (.app (.app (.const a []) (.bvar 1)) (.bvar 0))))

abbrev mulZeroRightLhs (n z m : Nat) : Expr :=
  .lam (natTyE n) (.app (.app (.const m []) (.bvar 0)) (.const z []))
abbrev mulZeroRightRhs (n z : Nat) : Expr := .lam (natTyE n) (.const z [])
abbrev mulSuccRightLhs (n s m : Nat) : Expr :=
  .lam (natTyE n) (.lam (natTyE n) (.app (.app (.const m []) (.bvar 1)) (.app (.const s []) (.bvar 0))))
abbrev mulSuccRightRhs (n a m : Nat) (comm : Bool) : Expr :=
  let step := if comm then .app (.app (.const a []) (.bvar 1)) (.app (.app (.const m []) (.bvar 1)) (.bvar 0))
              else .app (.app (.const a []) (.app (.app (.const m []) (.bvar 1)) (.bvar 0))) (.bvar 1)
  .lam (natTyE n) (.lam (natTyE n) step)

abbrev mulZeroLeftLhs (n z m : Nat) : Expr :=
  .lam (natTyE n) (.app (.app (.const m []) (.const z [])) (.bvar 0))
abbrev mulZeroLeftRhs (n z : Nat) : Expr := .lam (natTyE n) (.const z [])
abbrev mulSuccLeftLhs (n s m : Nat) : Expr :=
  .lam (natTyE n) (.lam (natTyE n) (.app (.app (.const m []) (.app (.const s []) (.bvar 1))) (.bvar 0)))
abbrev mulSuccLeftRhs (n a m : Nat) (comm : Bool) : Expr :=
  let step := if comm then .app (.app (.const a []) (.bvar 0)) (.app (.app (.const m []) (.bvar 1)) (.bvar 0))
              else .app (.app (.const a []) (.app (.app (.const m []) (.bvar 1)) (.bvar 0))) (.bvar 0)
  .lam (natTyE n) (.lam (natTyE n) step)

/-- Right-recursive step equations imply `a (lit x) (lit y) ≡ lit (x + y) : Nat` in every context `Γ`. -/
theorem natAdd_eval_of_right_steps {env : Env} {n z s a : Nat}
    (hids : env.natIds = some (n, z, s))
    (hs : ∀ Γ, LowTyped ⟨env, []⟩ Γ (.const s []) (arrow1E n))
    (ha : ∀ Γ, LowTyped ⟨env, []⟩ Γ (.const a []) (arrow2E n))
    (h0 : ∀ Γ, LowEq ⟨env, []⟩ Γ (addZeroRightLhs n z a) (addZeroRightRhs n) (arrow1E n))
    (hS : ∀ Γ, LowEq ⟨env, []⟩ Γ (addSuccRightLhs n s a) (addSuccRightRhs n s a) (arrow2E n))
    (Γ : LCtx) (x y : Nat) :
    LowEq ⟨env, []⟩ Γ (.app (.app (.const a []) (.lit (.natVal x))) (.lit (.natVal y)))
      (.lit (.natVal (x + y))) (natTyE n) := by
  have hx : LowTyped ⟨env, []⟩ Γ (.lit (.natVal x)) (natTyE n) := .lit hids
  have hax : LowTyped ⟨env, []⟩ Γ (.app (.const a []) (.lit (.natVal x))) (arrow1E n) := .app (ha Γ) hx
  induction y with
  | zero =>
      have hl0 : LowEq ⟨env, []⟩ Γ (.lit (.natVal 0)) (.const z []) (natTyE n) := .natLitZero hids (.lit hids)
      have e1 := LowEq.congApp (.refl hax) hl0
      have e2 := lam_eq_apply (h0 Γ) hx
      exact .trans e1 e2
  | succ y ih =>
      have hy : LowTyped ⟨env, []⟩ Γ (.lit (.natVal y)) (natTyE n) := .lit hids
      have hsy : LowEq ⟨env, []⟩ Γ (.lit (.natVal (y + 1))) (.app (.const s []) (.lit (.natVal y))) (natTyE n) :=
        .natLitSucc hids (.lit hids)
      have e1 := LowEq.congApp (.refl hax) hsy
      have e2 := lam_eq_apply (lam_eq_apply (hS Γ) hx) hy
      have e3 := LowEq.congApp (.refl (hs Γ)) ih
      have e4 : LowEq ⟨env, []⟩ Γ (.app (.const s []) (.lit (.natVal (x + y)))) (.lit (.natVal (x + y + 1))) (natTyE n) :=
        .symm (.natLitSucc hids (.lit hids))
      exact .trans e1 (.trans e2 (.trans e3 e4))

/-- Left-recursive step equations imply `a (lit x) (lit y) ≡ lit (x + y) : Nat` in every context `Γ`. -/
theorem natAdd_eval_of_left_steps {env : Env} {n z s a : Nat}
    (hids : env.natIds = some (n, z, s))
    (hs : ∀ Γ, LowTyped ⟨env, []⟩ Γ (.const s []) (arrow1E n))
    (ha : ∀ Γ, LowTyped ⟨env, []⟩ Γ (.const a []) (arrow2E n))
    (h0 : ∀ Γ, LowEq ⟨env, []⟩ Γ (addZeroLeftLhs n z a) (addZeroLeftRhs n) (arrow1E n))
    (hS : ∀ Γ, LowEq ⟨env, []⟩ Γ (addSuccLeftLhs n s a) (addSuccLeftRhs n s a) (arrow2E n))
    (Γ : LCtx) (x y : Nat) :
    LowEq ⟨env, []⟩ Γ (.app (.app (.const a []) (.lit (.natVal x))) (.lit (.natVal y)))
      (.lit (.natVal (x + y))) (natTyE n) := by
  have hy : LowTyped ⟨env, []⟩ Γ (.lit (.natVal y)) (natTyE n) := .lit hids
  induction x with
  | zero =>
      have hl0 : LowEq ⟨env, []⟩ Γ (.lit (.natVal 0)) (.const z []) (natTyE n) := .natLitZero hids (.lit hids)
      have e1 := LowEq.congApp (LowEq.congApp (.refl (ha Γ)) hl0) (.refl hy)
      have e2 := lam_eq_apply (h0 Γ) hy
      rw [Nat.zero_add]
      exact .trans e1 e2
  | succ x ih =>
      have hx : LowTyped ⟨env, []⟩ Γ (.lit (.natVal x)) (natTyE n) := .lit hids
      have hsx : LowEq ⟨env, []⟩ Γ (.lit (.natVal (x + 1))) (.app (.const s []) (.lit (.natVal x))) (natTyE n) :=
        .natLitSucc hids (.lit hids)
      have e1 := LowEq.congApp (LowEq.congApp (.refl (ha Γ)) hsx) (.refl hy)
      have e2 := lam_eq_apply (lam_eq_apply (hS Γ) hx) hy
      have e3 := LowEq.congApp (.refl (hs Γ)) ih
      have e4 : LowEq ⟨env, []⟩ Γ (.app (.const s []) (.lit (.natVal (x + y)))) (.lit (.natVal (x + y + 1))) (natTyE n) :=
        .symm (.natLitSucc hids (.lit hids))
      rw [Nat.succ_add]
      exact .trans e1 (.trans e2 (.trans e3 e4))

/-- Right-recursive multiplication step equations + addition soundness imply `m (lit x) (lit y) ≡ lit (x * y) : Nat`. -/
theorem natMul_eval_of_right_steps {env : Env} {n z s a m : Nat} {comm : Bool}
    (hids : env.natIds = some (n, z, s))
    (ha : ∀ Γ, LowTyped ⟨env, []⟩ Γ (.const a []) (arrow2E n))
    (hm : ∀ Γ, LowTyped ⟨env, []⟩ Γ (.const m []) (arrow2E n))
    (hAdd : ∀ Γ x y, LowEq ⟨env, []⟩ Γ (.app (.app (.const a []) (.lit (.natVal x))) (.lit (.natVal y)))
      (.lit (.natVal (x + y))) (natTyE n))
    (h0 : ∀ Γ, LowEq ⟨env, []⟩ Γ (mulZeroRightLhs n z m) (mulZeroRightRhs n z) (arrow1E n))
    (hS : ∀ Γ, LowEq ⟨env, []⟩ Γ (mulSuccRightLhs n s m) (mulSuccRightRhs n a m comm) (arrow2E n))
    (Γ : LCtx) (x y : Nat) :
    LowEq ⟨env, []⟩ Γ (.app (.app (.const m []) (.lit (.natVal x))) (.lit (.natVal y)))
      (.lit (.natVal (x * y))) (natTyE n) := by
  have hx : LowTyped ⟨env, []⟩ Γ (.lit (.natVal x)) (natTyE n) := .lit hids
  have hmx : LowTyped ⟨env, []⟩ Γ (.app (.const m []) (.lit (.natVal x))) (arrow1E n) := .app (hm Γ) hx
  induction y with
  | zero =>
      have hl0 : LowEq ⟨env, []⟩ Γ (.lit (.natVal 0)) (.const z []) (natTyE n) := .natLitZero hids (.lit hids)
      have e1 := LowEq.congApp (.refl hmx) hl0
      have e2 := lam_eq_apply (h0 Γ) hx
      rw [Nat.mul_zero]
      exact .trans e1 (.trans e2 (.symm hl0))
  | succ y ih =>
      have hy : LowTyped ⟨env, []⟩ Γ (.lit (.natVal y)) (natTyE n) := .lit hids
      have hsy : LowEq ⟨env, []⟩ Γ (.lit (.natVal (y + 1))) (.app (.const s []) (.lit (.natVal y))) (natTyE n) :=
        .natLitSucc hids (.lit hids)
      have e1 := LowEq.congApp (.refl hmx) hsy
      have e2 := lam_eq_apply (lam_eq_apply (hS Γ) hx) hy
      cases comm
      · have e3 := LowEq.congApp (LowEq.congApp (.refl (ha Γ)) ih) (.refl hx)
        have e4 := hAdd Γ (x * y) x
        rw [Nat.mul_succ]
        exact .trans e1 (.trans e2 (.trans e3 e4))
      · have e3 := LowEq.congApp (.refl (.app (ha Γ) hx)) ih
        have e4 := hAdd Γ x (x * y)
        rw [show x * (y + 1) = x + x * y by rw [Nat.mul_succ, Nat.add_comm]]
        exact .trans e1 (.trans e2 (.trans e3 e4))

/-- Left-recursive multiplication step equations + addition soundness imply `m (lit x) (lit y) ≡ lit (x * y) : Nat`. -/
theorem natMul_eval_of_left_steps {env : Env} {n z s a m : Nat} {comm : Bool}
    (hids : env.natIds = some (n, z, s))
    (ha : ∀ Γ, LowTyped ⟨env, []⟩ Γ (.const a []) (arrow2E n))
    (hm : ∀ Γ, LowTyped ⟨env, []⟩ Γ (.const m []) (arrow2E n))
    (hAdd : ∀ Γ x y, LowEq ⟨env, []⟩ Γ (.app (.app (.const a []) (.lit (.natVal x))) (.lit (.natVal y)))
      (.lit (.natVal (x + y))) (natTyE n))
    (h0 : ∀ Γ, LowEq ⟨env, []⟩ Γ (mulZeroLeftLhs n z m) (mulZeroLeftRhs n z) (arrow1E n))
    (hS : ∀ Γ, LowEq ⟨env, []⟩ Γ (mulSuccLeftLhs n s m) (mulSuccLeftRhs n a m comm) (arrow2E n))
    (Γ : LCtx) (x y : Nat) :
    LowEq ⟨env, []⟩ Γ (.app (.app (.const m []) (.lit (.natVal x))) (.lit (.natVal y)))
      (.lit (.natVal (x * y))) (natTyE n) := by
  have hy : LowTyped ⟨env, []⟩ Γ (.lit (.natVal y)) (natTyE n) := .lit hids
  induction x with
  | zero =>
      have hl0 : LowEq ⟨env, []⟩ Γ (.lit (.natVal 0)) (.const z []) (natTyE n) := .natLitZero hids (.lit hids)
      have e1 := LowEq.congApp (LowEq.congApp (.refl (hm Γ)) hl0) (.refl hy)
      have e2 := lam_eq_apply (h0 Γ) hy
      rw [Nat.zero_mul]
      exact .trans e1 (.trans e2 (.symm hl0))
  | succ x ih =>
      have hx : LowTyped ⟨env, []⟩ Γ (.lit (.natVal x)) (natTyE n) := .lit hids
      have hsx : LowEq ⟨env, []⟩ Γ (.lit (.natVal (x + 1))) (.app (.const s []) (.lit (.natVal x))) (natTyE n) :=
        .natLitSucc hids (.lit hids)
      have e1 := LowEq.congApp (LowEq.congApp (.refl (hm Γ)) hsx) (.refl hy)
      have e2 := lam_eq_apply (lam_eq_apply (hS Γ) hx) hy
      cases comm
      · have e3 := LowEq.congApp (LowEq.congApp (.refl (ha Γ)) ih) (.refl hy)
        have e4 := hAdd Γ (x * y) y
        rw [Nat.succ_mul]
        exact .trans e1 (.trans e2 (.trans e3 e4))
      · have e3 := LowEq.congApp (.refl (.app (ha Γ) hy)) ih
        have e4 := hAdd Γ y (x * y)
        rw [show (x + 1) * y = y + x * y by rw [Nat.succ_mul, Nat.add_comm]]
        exact .trans e1 (.trans e2 (.trans e3 e4))

/-! ## 5. Untrusted step-certificate synthesizer (verified by `checkLowConvClean`) -/

namespace Synth

/-- Untrusted conversion skeleton covering `β`, `δ`, `ζ`, `ι`, `projStruct`, `natLitZero`,
`natLitSucc`, `sortEq`, `constLevels`, and congruences (including `congProj`). -/
inductive Skel where
  | refl (e : Expr)
  | symm (s : Skel)
  | trans (s₁ s₂ : Skel)
  | beta (ty body arg : Expr)
  | delta (c : Nat) (us : List Level)
  | zetaLet (ty val body : Expr)
  | zetaFVar (x : Nat)
  | iota (r : Nat) (us : List Level) (pre : List Expr) (ctor : Nat) (cus : List Level)
      (cargs extra : List Expr)
  | projStruct (s i k : Nat) (cus : List Level) (cargs : List Expr)
  | natLitZero
  | natLitSucc (n : Nat)
  | sortEq (u v : Level)
  | constLevels (c : Nat) (us vs : List Level)
  | congApp (s₁ s₂ : Skel)
  | congLam (x : Nat) (s₁ s₂ : Skel)
  | congForall (x : Nat) (s₁ s₂ : Skel)
  | congProj (s i : Nat) (sk : Skel)

def freshId (Γ : LCtx) : Nat := Γ.foldl (fun m d => Max.max m (d.id + 1)) 0

def iotaReduct (env : Env) (r : Nat) (us : List Level) (pre : List Expr) (k : Nat)
    (cargs extra : List Expr) : Option Expr := do
  let (lps, ri) ← env.recInfo? r
  let rule ← ri.rules.find? (fun rr => rr.ctor == k)
  if us.length = lps.length ∧ cargs.length = ri.nparams + rule.nfields then
    some (Expr.mkApps (rule.rhs.instLevels lps us)
      (pre.take (ri.nparams + ri.nmotives + ri.nminors) ++ cargs.drop ri.nparams ++ extra))
  else none

def congSpine (f : Expr) : List Skel → Skel :=
  List.foldl (fun acc c => .congApp acc c) (.refl f)

def congArgs (sk : Skel) : List Expr → Skel :=
  List.foldl (fun acc a => .congApp acc (.refl a)) sk

/-! ### Weak-head reduction for step-equation synthesis -/

mutual
def whnfCore (env : Env) : Nat → LCtx → Expr → Skel × Expr
  | 0, _, e => (.refl e, e)
  | n + 1, Γ, e =>
      let (hd, args) := Expr.getAppFnArgs e
      match hd with
      | .lam ty body =>
          match args with
          | a :: rest =>
              let s1 := congArgs (.beta ty body a) rest
              let e1 := Expr.mkApps (Expr.inst1 body a) rest
              let (s2, e2) := whnfCore env n Γ e1
              (.trans s1 s2, e2)
          | [] => (.refl e, e)
      | .letE ty v b =>
          let s1 := congArgs (.zetaLet ty v b) args
          let e1 := Expr.mkApps (Expr.inst1 b v) args
          let (s2, e2) := whnfCore env n Γ e1
          (.trans s1 s2, e2)
      | .proj s i x =>
          let (sx, x') := whnfFull env n Γ x
          let (sp, p') : Skel × Expr :=
            match env.structInfo? s, Expr.getAppFnArgs x' with
            | some (info, k), (.const k' cus, cargs) =>
                if k == k' then
                  match cargs[info.nparams + i]? with
                  | some f => (.trans (.congProj s i sx) (.projStruct s i k cus cargs), f)
                  | none => (.congProj s i sx, .proj s i x')
                else (.congProj s i sx, .proj s i x')
            | _, _ => (.congProj s i sx, .proj s i x')
          if p' == .proj s i x then (.refl e, e)
          else
            let s1 := congArgs sp args
            let e1 := Expr.mkApps p' args
            let (s2, e2) := whnfCore env n Γ e1
            (.trans s1 s2, e2)
      | .lit (.natVal k) =>
          match env.natIds, k with
          | some (_, z, _), 0 =>
              let s1 := congArgs .natLitZero args
              let e1 := Expr.mkApps (.const z []) args
              (.trans s1 (whnfCore env n Γ e1).1, (whnfCore env n Γ e1).2)
          | some (_, _, sc), k' + 1 =>
              let s1 := congArgs (.natLitSucc k') args
              let e1 := Expr.mkApps (.app (.const sc []) (.lit (.natVal k'))) args
              (.trans s1 (whnfCore env n Γ e1).1, (whnfCore env n Γ e1).2)
          | none, _ => (.refl e, e)
      | .const r us =>
          match env.recInfo? r with
          | some (_, ri) =>
              let nb := ri.nparams + ri.nmotives + ri.nminors + ri.nindices
              match args[nb]? with
              | some maj =>
                  let (sm, maj') := whnfFull env n Γ maj
                  match Expr.getAppFnArgs maj' with
                  | (.const k cus, cargs) =>
                      let pre := args.take nb
                      let extra := args.drop (nb + 1)
                      match iotaReduct env r us pre k cargs extra with
                      | some rhs =>
                          let sMaj := congArgs (.congApp (.refl (Expr.mkApps (.const r us) pre)) sm) extra
                          let sIota := Skel.iota r us pre k cus cargs extra
                          let (s2, e2) := whnfCore env n Γ rhs
                          (.trans (.trans sMaj sIota) s2, e2)
                      | none => (.refl e, e)
                  | _ => (.refl e, e)
              | none => (.refl e, e)
          | none => (.refl e, e)
      | _ => (.refl e, e)

def whnfFull (env : Env) : Nat → LCtx → Expr → Skel × Expr
  | 0, _, e => (.refl e, e)
  | n + 1, Γ, e =>
      let (s1, e1) := whnfCore env n Γ e
      let (hd, args) := Expr.getAppFnArgs e1
      match hd with
      | .const c us =>
          match env.defnVal? c with
          | some (lps, v) =>
              if us.length = lps.length then
                let s2 := congArgs (.delta c us) args
                let e2 := Expr.mkApps (v.instLevels lps us) args
                let (s3, e3) := whnfFull env n Γ e2
                (.trans s1 (.trans s2 s3), e3)
              else (s1, e1)
          | none => (s1, e1)
      | .fvar x =>
          match Γ.find? x with
          | some (.ldecl _ _ v) =>
              let s2 := congArgs (.zetaFVar x) args
              let e2 := Expr.mkApps v args
              let (s3, e3) := whnfFull env n Γ e2
              (.trans s1 (.trans s2 s3), e3)
          | _ => (s1, e1)
      | _ => (s1, e1)
end

def unfoldStep (env : Env) (Γ : LCtx) (e : Expr) : Option (Skel × Expr) :=
  let (hd, args) := Expr.getAppFnArgs e
  match hd with
  | .const c us =>
      match env.defnVal? c with
      | some (lps, v) =>
          if us.length = lps.length then
            some (congArgs (.delta c us) args, Expr.mkApps (v.instLevels lps us) args)
          else none
      | none => none
  | .fvar x =>
      match Γ.find? x with
      | some (.ldecl _ _ v) => some (congArgs (.zetaFVar x) args, Expr.mkApps v args)
      | _ => none
  | _ => none

def unfoldRank (env : Env) (Γ : LCtx) (e : Expr) : Option Nat :=
  match (Expr.getAppFnArgs e).1 with
  | .const c _ => (env.defnVal? c).map fun _ => c
  | .fvar x => match Γ.find? x with | some (.ldecl _ _ _) => some (2 ^ 32 + x) | _ => none
  | _ => none

def defeq (env : Env) : Nat → LCtx → Expr → Expr → Option Skel
  | 0, _, a, b => if a = b then some (.refl a) else none
  | n + 1, Γ, a, b =>
      if a = b then some (.refl a) else
      let (ca, a') := whnfCore env n Γ a
      let (cb, b') := whnfCore env n Γ b
      let close (c : Skel) : Skel := .trans ca (.trans c (.symm cb))
      if a' = b' then some (close (.refl a')) else
      let (fa, as) := Expr.getAppFnArgs a'
      let (fb, bs) := Expr.getAppFnArgs b'
      let cong : Option Skel :=
        if fa = fb ∧ as.length = bs.length ∧ 0 < as.length then
          (List.zip as bs).mapM (fun p => defeq env n Γ p.1 p.2) |>.map (congSpine fa)
        else none
      match cong with
      | some c => some (close c)
      | none =>
          match a', b' with
          | .proj s i x, .proj s' i' y =>
              if s = s' ∧ i = i' then (defeq env n Γ x y).map fun sk => close (.congProj s i sk)
              else none
          | .sort u, .sort v =>
              if Level.equiv u v then some (close (.sortEq u v)) else none
          | .const c us, .const d vs =>
              if c = d ∧ Level.equivList us vs then some (close (.constLevels c us vs))
              else
                match unfoldStep env Γ a', unfoldStep env Γ b' with
                | some (c₁, a''), some (c₂, b'') =>
                    if unfoldRank env Γ a' == unfoldRank env Γ b' then
                      (defeq env n Γ a'' b'').map fun c => close (.trans c₁ (.trans c (.symm c₂)))
                    else if (unfoldRank env Γ b').getD 0 < (unfoldRank env Γ a').getD 0 then
                      (defeq env n Γ a'' b').map fun c => close (.trans c₁ c)
                    else
                      (defeq env n Γ a' b'').map fun c => close (.trans c (.symm c₂))
                | some (c₁, a''), none => (defeq env n Γ a'' b').map fun c => close (.trans c₁ c)
                | none, some (c₂, b'') => (defeq env n Γ a' b'').map fun c => close (.trans c (.symm c₂))
                | none, none => none
          | .forallE A B, .forallE A' B' => do
              let x := freshId Γ
              let c₁ ← defeq env n Γ A A'
              let c₂ ← defeq env n (.cdecl x A :: Γ) (Expr.inst1 B (.fvar x)) (Expr.inst1 B' (.fvar x))
              pure (close (.congForall x c₁ c₂))
          | .lam A B, .lam A' B' => do
              let x := freshId Γ
              let c₁ ← defeq env n Γ A A'
              let c₂ ← defeq env n (.cdecl x A :: Γ) (Expr.inst1 B (.fvar x)) (Expr.inst1 B' (.fvar x))
              pure (close (.congLam x c₁ c₂))
          | _, _ =>
              match unfoldRank env Γ a', unfoldRank env Γ b' with
              | some ra, some rb =>
                  if ra = rb then do
                    let (c₁, a'') ← unfoldStep env Γ a'
                    let (c₂, b'') ← unfoldStep env Γ b'
                    let c ← defeq env n Γ a'' b''
                    pure (close (.trans c₁ (.trans c (.symm c₂))))
                  else if rb < ra then do
                    let (c₁, a'') ← unfoldStep env Γ a'
                    let c ← defeq env n Γ a'' b'
                    pure (close (.trans c₁ c))
                  else do
                    let (c₂, b'') ← unfoldStep env Γ b'
                    let c ← defeq env n Γ a' b''
                    pure (close (.trans c (.symm c₂)))
              | some _, none => do
                  let (c₁, a'') ← unfoldStep env Γ a'
                  let c ← defeq env n Γ a'' b'
                  pure (close (.trans c₁ c))
              | none, some _ => do
                  let (c₂, b'') ← unfoldStep env Γ b'
                  let c ← defeq env n Γ a' b''
                  pure (close (.trans c (.symm c₂)))
              | none, none =>
                  if as.length = bs.length ∧ 0 < as.length then do
                    let cf ← defeq env n Γ fa fb
                    let cs ← (List.zip as bs).mapM fun p => defeq env n Γ p.1 p.2
                    pure (close (cs.foldl (fun acc c => .congApp acc c) cf))
                  else none

structure TyR where
  c : TyCert
  e : Expr
  A : Expr

structure EqR where
  c : ConvCert
  a : Expr
  b : Expr
  A : Expr

abbrev ElabM := StateT (List (LCtx × TyR)) Option

def lookup (Γ : LCtx) (e : Expr) : ElabM (Option TyR) := do
  return ((← get).find? fun p => decide (p.1 = Γ ∧ p.2.e = e)).map (·.2)

def record (Γ : LCtx) (c : TyCert) (e A : Expr) : ElabM TyR := do
  let r : TyR := ⟨c, e, A⟩
  modify fun s => (Γ, r) :: s
  return r

def note (Γ : LCtx) (q : EqR) : ElabM Unit := do
  if (← lookup Γ q.b).isNone then
    let _ ← record Γ (.ofDefEq q.c) q.b q.A

mutual
def inferT (env : Env) (sFuel : Nat) : Nat → LCtx → Expr → ElabM TyR
  | 0, _, _ => failure
  | n + 1, Γ, e => do
      if let some r ← lookup Γ e then return r
      match e with
      | .fvar x =>
          match Γ.find? x with
          | some d => record Γ (.fvar x) e d.ty
          | none => failure
      | .sort u => record Γ (.sort u) e (.sort (.succ u))
      | .const c us =>
          match env.find? c with
          | some ci => record Γ (.const c us) e (ci.type.instLevels ci.lparams us)
          | none => failure
      | .lit (.natVal k) =>
          match env.natIds with
          | some (nat, _, _) => record Γ (.lit k) e (.const nat [])
          | none => failure
      | .bvar _ => failure
      | .app f a => do
          let jf ← toPi env sFuel n Γ (← inferT env sFuel n Γ f)
          match jf.A with
          | .forallE A B =>
              let ja ← castTo env sFuel n Γ (← inferT env sFuel n Γ a) A
              record Γ (.app jf.c ja.c) e (Expr.inst1 B a)
          | _ => failure
      | .lam A b => inferLam env sFuel n Γ A b
      | .forallE A B => do
          let x := freshId Γ
          let jA ← toSort env sFuel n Γ (← inferT env sFuel n Γ A)
          let Γ' := .cdecl x A :: Γ
          let jB ← toSort env sFuel n Γ' (← inferT env sFuel n Γ' (Expr.inst1 B (.fvar x)))
          match jA.A, jB.A with
          | .sort u, .sort v => record Γ (.forallE x jA.c jB.c) e (.sort (.imax u v))
          | _, _ => failure
      | .letE A v b => do
          let x := freshId Γ
          let jA ← toSort env sFuel n Γ (← inferT env sFuel n Γ A)
          let jv ← castTo env sFuel n Γ (← inferT env sFuel n Γ v) A
          let jb ← inferT env sFuel n (.ldecl x A v :: Γ) (Expr.inst1 b (.fvar x))
          record Γ (.letE x jA.c jv.c jb.c) e (Expr.inst1 (Expr.abstractAt x 0 jb.A) v)
      | .proj s i x => do
          let j ← inferT env sFuel n Γ x
          let (sk, W) := whnfFull env sFuel Γ j.A
          let j ← castBy env sFuel n Γ j sk W
          match Expr.getAppFnArgs j.A with
          | (.const _ us, params) =>
              match projType env s us params x i with
              | some F => record Γ (.proj s i j.c) e F
              | none => failure
          | _ => failure

def inferLam (env : Env) (sFuel : Nat) : Nat → LCtx → Expr → Expr → ElabM TyR
  | 0, _, _, _ => failure
  | n + 1, Γ, A, b => do
      let x := freshId Γ
      let jA ← toSort env sFuel n Γ (← inferT env sFuel n Γ A)
      let jb ← inferT env sFuel n (.cdecl x A :: Γ) (Expr.inst1 b (.fvar x))
      record Γ (.lam x jA.c jb.c) (.lam A b) (.forallE A (Expr.abstractAt x 0 jb.A))

def castBy (env : Env) (sFuel : Nat) : Nat → LCtx → TyR → Skel → Expr → ElabM TyR
  | 0, _, _, _, _ => failure
  | n + 1, Γ, j, sk, B => do
      if j.A = B then return j
      let q ← toSortEq env sFuel n Γ (← elabT env sFuel n Γ sk)
      return ⟨.conv j.c q.c, j.e, q.b⟩

def castTo (env : Env) (sFuel : Nat) : Nat → LCtx → TyR → Expr → ElabM TyR
  | 0, _, _, _ => failure
  | n + 1, Γ, j, B => do
      if j.A = B then return j
      let some sk := defeq env sFuel Γ j.A B | failure
      castBy env sFuel n Γ j sk B

def toPi (env : Env) (sFuel : Nat) : Nat → LCtx → TyR → ElabM TyR
  | 0, _, _ => failure
  | n + 1, Γ, j =>
      match j.A with
      | .forallE _ _ => return j
      | _ => do
          let (sk, W) := whnfFull env sFuel Γ j.A
          castBy env sFuel n Γ j sk W

def toSort (env : Env) (sFuel : Nat) : Nat → LCtx → TyR → ElabM TyR
  | 0, _, _ => failure
  | n + 1, Γ, j =>
      match j.A with
      | .sort _ => return j
      | _ => do
          let (sk, W) := whnfFull env sFuel Γ j.A
          castBy env sFuel n Γ j sk W

def recastBy (env : Env) (sFuel : Nat) : Nat → LCtx → EqR → Skel → Expr → ElabM EqR
  | 0, _, _, _, _ => failure
  | n + 1, Γ, q, sk, B => do
      if q.A = B then return q
      let r ← toSortEq env sFuel n Γ (← elabT env sFuel n Γ sk)
      return ⟨.convType q.c r.c, q.a, q.b, r.b⟩

def recastTo (env : Env) (sFuel : Nat) : Nat → LCtx → EqR → Expr → ElabM EqR
  | 0, _, _, _ => failure
  | n + 1, Γ, q, B => do
      if q.A = B then return q
      let some sk := defeq env sFuel Γ q.A B | failure
      recastBy env sFuel n Γ q sk B

def toSortEq (env : Env) (sFuel : Nat) : Nat → LCtx → EqR → ElabM EqR
  | 0, _, _ => failure
  | n + 1, Γ, q =>
      match q.A with
      | .sort _ => return q
      | _ => do
          let (sk, W) := whnfFull env sFuel Γ q.A
          recastBy env sFuel n Γ q sk W

def elabT (env : Env) (sFuel : Nat) : Nat → LCtx → Skel → ElabM EqR
  | 0, _, _ => failure
  | n + 1, Γ, sk => do
      let q ← elabStep env sFuel n Γ sk
      note Γ q
      return q

def elabStep (env : Env) (sFuel : Nat) : Nat → LCtx → Skel → ElabM EqR
  | 0, _, _ => failure
  | n + 1, Γ, sk =>
      match sk with
      | .refl e => do
          let j ← inferT env sFuel n Γ e
          return ⟨.refl j.c, e, e, j.A⟩
      | .symm s => do
          let q ← elabT env sFuel n Γ s
          return ⟨.symm q.c, q.b, q.a, q.A⟩
      | .trans (.refl _) s => elabT env sFuel n Γ s
      | .trans s (.refl _) => elabT env sFuel n Γ s
      | .trans s₁ s₂ => do
          let q₁ ← elabT env sFuel n Γ s₁
          let q₂ ← recastTo env sFuel n Γ (← elabT env sFuel n Γ s₂) q₁.A
          return ⟨.trans q₁.c q₂.c, q₁.a, q₂.b, q₁.A⟩
      | .beta A b a => do
          let jf ← inferT env sFuel n Γ (.lam A b)
          let jf ← match jf.A with
            | .forallE A' _ => if A' = A then pure jf else inferLam env sFuel n Γ A b
            | _ => inferLam env sFuel n Γ A b
          match jf.A with
          | .forallE _ B =>
              let ja ← castTo env sFuel n Γ (← inferT env sFuel n Γ a) A
              return ⟨.beta jf.c ja.c, .app (.lam A b) a, Expr.inst1 b a, Expr.inst1 B a⟩
          | _ => failure
      | .delta c us => do
          let j ← inferT env sFuel n Γ (.const c us)
          match env.defnVal? c with
          | some (lps, v) => return ⟨.delta j.c, j.e, v.instLevels lps us, j.A⟩
          | none => failure
      | .zetaLet ty v b => do
          let j ← inferT env sFuel n Γ (.letE ty v b)
          return ⟨.zetaLet j.c, j.e, Expr.inst1 b v, j.A⟩
      | .zetaFVar x =>
          match Γ.find? x with
          | some (.ldecl _ ty v) => return ⟨.zetaFVar x, .fvar x, v, ty⟩
          | _ => failure
      | .iota r us pre k cus cargs extra => do
          let e := Expr.mkApps (.const r us) (pre ++ [Expr.mkApps (.const k cus) cargs] ++ extra)
          let j ← inferT env sFuel n Γ e
          match iotaReduct env r us pre k cargs extra with
          | some rhs => return ⟨.iota r us pre k cus cargs extra j.c, e, rhs, j.A⟩
          | none => failure
      | .projStruct s i k cus cargs => do
          let e := Expr.proj s i (Expr.mkApps (.const k cus) cargs)
          let j ← inferT env sFuel n Γ e
          match env.structInfo? s with
          | some (info, _) =>
              match cargs[info.nparams + i]? with
              | some f => return ⟨.projStruct s i k cus cargs j.c, e, f, j.A⟩
              | none => failure
          | none => failure
      | .natLitZero => do
          let j ← inferT env sFuel n Γ (.lit (.natVal 0))
          match env.natIds with
          | some (_, z, _) => return ⟨.natLitZero j.c, .lit (.natVal 0), .const z [], j.A⟩
          | none => failure
      | .natLitSucc k => do
          let j ← inferT env sFuel n Γ (.lit (.natVal (k + 1)))
          match env.natIds with
          | some (_, _, sc) =>
              return ⟨.natLitSucc k j.c, .lit (.natVal (k + 1)), .app (.const sc []) (.lit (.natVal k)), j.A⟩
          | none => failure
      | .sortEq u v => do
          let j ← inferT env sFuel n Γ (.sort u)
          return ⟨.sortEq v j.c, .sort u, .sort v, j.A⟩
      | .constLevels c us vs => do
          let j ← inferT env sFuel n Γ (.const c us)
          return ⟨.constLevels vs j.c, .const c us, .const c vs, j.A⟩
      | .congApp s₁ s₂ => do
          let q₁ ← elabT env sFuel n Γ s₁
          let q₁ ← match q₁.A with
            | .forallE _ _ => pure q₁
            | _ => do
                let (sk, W) := whnfFull env sFuel Γ q₁.A
                recastBy env sFuel n Γ q₁ sk W
          match q₁.A with
          | .forallE A B =>
              let q₂ ← recastTo env sFuel n Γ (← elabT env sFuel n Γ s₂) A
              return ⟨.congApp q₁.c q₂.c, .app q₁.a q₂.a, .app q₁.b q₂.b, Expr.inst1 B q₂.a⟩
          | _ => failure
      | .congLam x s₁ s₂ => do
          let q₁ ← toSortEq env sFuel n Γ (← elabT env sFuel n Γ s₁)
          let q₂ ← elabT env sFuel n (.cdecl x q₁.a :: Γ) s₂
          return ⟨.congLam x q₁.c q₂.c, .lam q₁.a (Expr.abstractAt x 0 q₂.a),
            .lam q₁.b (Expr.abstractAt x 0 q₂.b), .forallE q₁.a (Expr.abstractAt x 0 q₂.A)⟩
      | .congForall x s₁ s₂ => do
          let q₁ ← toSortEq env sFuel n Γ (← elabT env sFuel n Γ s₁)
          let Γ' := .cdecl x q₁.a :: Γ
          let q₂ ← toSortEq env sFuel n Γ' (← elabT env sFuel n Γ' s₂)
          match q₁.A, q₂.A with
          | .sort u, .sort v =>
              return ⟨.congForall x q₁.c q₂.c, .forallE q₁.a (Expr.abstractAt x 0 q₂.a),
                .forallE q₁.b (Expr.abstractAt x 0 q₂.b), .sort (.imax u v)⟩
          | _, _ => failure
      | .congProj s i sk => do
          let q ← elabT env sFuel n Γ sk
          let (wsk, W) := whnfFull env sFuel Γ q.A
          let q ← recastBy env sFuel n Γ q wsk W
          match Expr.getAppFnArgs q.A with
          | (.const _ us, params) =>
              match projType env s us params q.a i with
              | some F => return ⟨.congProj s i q.c, .proj s i q.a, .proj s i q.b, F⟩
              | none => failure
          | _ => failure
end

/-- Untrusted search for a closed conversion certificate `[] ⊢ lhs ≡ rhs : ty`. -/
def synthEq (env : Env) (lhs rhs ty : Expr) (fuel : Nat := 40) : Option ConvCert := do
  let sk ← defeq env fuel [] lhs rhs
  let q ← (elabT env fuel (8 * fuel) [] sk).run' []
  let q ← (recastTo env fuel (8 * fuel) [] q ty).run' []
  pure q.c

end Synth

/-! ## 6. Decidable `checkStandardNatEntry` and its soundness -/

/-- Verify that `[] ⊢ lhs ≡ rhs : ty` has a clean low-sort certificate over `env`. -/
def verifyStepEq (env : Env) (lhs rhs ty : Expr) : Bool :=
  match Synth.synthEq env lhs rhs ty with
  | some c => decide (checkLowConvClean env [] c = some (lhs, rhs, ty))
  | none => false

private theorem verifyStepEq_sound {env : Env} {lhs rhs ty : Expr}
    (h : verifyStepEq env lhs rhs ty = true)
    (hl : lhs.hasFVar = false) (hr : rhs.hasFVar = false) (ht : ty.hasFVar = false) (Γ : LCtx) :
    LowEq ⟨env, []⟩ Γ lhs rhs ty := by
  unfold verifyStepEq at h
  cases hs : Synth.synthEq env lhs rhs ty with
  | none => simp [hs] at h
  | some c =>
      simp only [hs, decide_eq_true_eq] at h
      exact checkLowConvClean_weaken h hl hr ht Γ

/-- Check that `c` is declared monomorphically in `env` with exact type `ty`. -/
def hasMonoType (env : Env) (c : Nat) (ty : Expr) : Bool :=
  match env.find? c with
  | some ci => ci.name == c && ci.lparams.isEmpty && ci.type == ty
  | none => false

private theorem hasMonoType_sound {env : Env} {c : Nat} {ty : Expr}
    (h : hasMonoType env c ty = true) (Γ : LCtx) : LowTyped ⟨env, []⟩ Γ (.const c []) ty := by
  unfold hasMonoType at h
  cases hf : env.find? c with
  | none => simp [hf] at h
  | some ci =>
      rcases ci with ⟨nm, lps, t, k⟩
      simp only [hf, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact mono_const_typed hf

/-- Check that `a` computes `Nat` addition over `env` (right- or left-recursively). -/
def checkNatAddComputes (env : Env) (n z s a : Nat) : Bool :=
  hasMonoType env s (arrow1E n) &&
  hasMonoType env a (arrow2E n) &&
  ((verifyStepEq env (addZeroRightLhs n z a) (addZeroRightRhs n) (arrow1E n) &&
    verifyStepEq env (addSuccRightLhs n s a) (addSuccRightRhs n s a) (arrow2E n)) ||
   (verifyStepEq env (addZeroLeftLhs n z a) (addZeroLeftRhs n) (arrow1E n) &&
    verifyStepEq env (addSuccLeftLhs n s a) (addSuccLeftRhs n s a) (arrow2E n)))

theorem checkNatAddComputes_sound {env : Env} {n z s a : Nat}
    (hids : env.natIds = some (n, z, s)) (h : checkNatAddComputes env n z s a = true) :
    NatOpComputes env n a (· + ·) := by
  intro Γ x y
  simp only [checkNatAddComputes, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨hs, ha⟩, hsteps⟩ := h
  rcases hsteps with ⟨h0, hS⟩ | ⟨h0, hS⟩
  · exact natAdd_eval_of_right_steps hids (hasMonoType_sound hs) (hasMonoType_sound ha)
      (verifyStepEq_sound h0 rfl rfl rfl) (verifyStepEq_sound hS rfl rfl rfl) Γ x y
  · exact natAdd_eval_of_left_steps hids (hasMonoType_sound hs) (hasMonoType_sound ha)
      (verifyStepEq_sound h0 rfl rfl rfl) (verifyStepEq_sound hS rfl rfl rfl) Γ x y

/-- Check that `m` computes `Nat` multiplication over `env` (given `a` computing addition). -/
def checkNatMulComputes (env : Env) (n z s a m : Nat) : Bool :=
  checkNatAddComputes env n z s a &&
  hasMonoType env m (arrow2E n) &&
  ((verifyStepEq env (mulZeroRightLhs n z m) (mulZeroRightRhs n z) (arrow1E n) &&
    (verifyStepEq env (mulSuccRightLhs n s m) (mulSuccRightRhs n a m false) (arrow2E n) ||
     verifyStepEq env (mulSuccRightLhs n s m) (mulSuccRightRhs n a m true) (arrow2E n))) ||
   (verifyStepEq env (mulZeroLeftLhs n z m) (mulZeroLeftRhs n z) (arrow1E n) &&
    (verifyStepEq env (mulSuccLeftLhs n s m) (mulSuccLeftRhs n a m false) (arrow2E n) ||
     verifyStepEq env (mulSuccLeftLhs n s m) (mulSuccLeftRhs n a m true) (arrow2E n))))

theorem checkNatMulComputes_sound {env : Env} {n z s a m : Nat}
    (hids : env.natIds = some (n, z, s)) (h : checkNatMulComputes env n z s a m = true) :
    NatOpComputes env n m (· * ·) := by
  intro Γ x y
  simp only [checkNatMulComputes, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨hadd, hm⟩, hsteps⟩ := h
  have ha : hasMonoType env a (arrow2E n) = true := by
    simp only [checkNatAddComputes, Bool.and_eq_true] at hadd
    exact hadd.1.2
  have hAddEval := checkNatAddComputes_sound hids hadd
  rcases hsteps with ⟨h0, hS | hS⟩ | ⟨h0, hS | hS⟩
  · exact natMul_eval_of_right_steps (comm := false) hids (hasMonoType_sound ha) (hasMonoType_sound hm)
      hAddEval (verifyStepEq_sound h0 rfl rfl rfl) (verifyStepEq_sound hS rfl rfl rfl) Γ x y
  · exact natMul_eval_of_right_steps (comm := true) hids (hasMonoType_sound ha) (hasMonoType_sound hm)
      hAddEval (verifyStepEq_sound h0 rfl rfl rfl) (verifyStepEq_sound hS rfl rfl rfl) Γ x y
  · exact natMul_eval_of_left_steps (comm := false) hids (hasMonoType_sound ha) (hasMonoType_sound hm)
      hAddEval (verifyStepEq_sound h0 rfl rfl rfl) (verifyStepEq_sound hS rfl rfl rfl) Γ x y
  · exact natMul_eval_of_left_steps (comm := true) hids (hasMonoType_sound ha) (hasMonoType_sound hm)
      hAddEval (verifyStepEq_sound h0 rfl rfl rfl) (verifyStepEq_sound hS rfl rfl rfl) Γ x y

/-- **Decidable check for a `.nat n z s a m` environment entry.**
Verifies the 64-bit bounds, `env.natIds = some (n, z, s)`, and that each of `a` (addition) and `m`
(multiplication) is either completely absent from `env` (an unused sentinel, as in `Nat`-only
environments) or satisfies clean low-sort step equations for `Nat.add` / `Nat.mul`. -/
def checkStandardNatEntry (env : Env) (n z s a m : Nat) : Bool :=
  decide (n < 2 ^ 64 ∧ z < 2 ^ 64 ∧ s < 2 ^ 64 ∧ a < 2 ^ 64 ∧ m < 2 ^ 64) &&
  (env.natIds == some (n, z, s)) &&
  (freshOp env a || checkNatAddComputes env n z s a) &&
  (freshOp env m || checkNatMulComputes env n z s a m)

/-- **Soundness of `checkStandardNatEntry`.** Whenever `checkStandardNatEntry env n z s a m = true`,
both `NatOpOk env a (· + ·)` and `NatOpOk env m (· * ·)` hold over `env`. -/
theorem natOpOk_of_standardNatEntry {env : Env} {n z s a m : Nat}
    (h : checkStandardNatEntry env n z s a m = true) :
    n < 2 ^ 64 ∧ z < 2 ^ 64 ∧ s < 2 ^ 64 ∧ a < 2 ^ 64 ∧ m < 2 ^ 64 ∧
    env.natIds = some (n, z, s) ∧ NatOpOk env a (· + ·) ∧ NatOpOk env m (· * ·) := by
  simp only [checkStandardNatEntry, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hn, hz, hs, ha, hm⟩, hids⟩, hAdd⟩, hMul⟩ := h
  refine ⟨hn, hz, hs, ha, hm, hids, ?_, ?_⟩
  · rcases hAdd with hfr | hcomp
    · exact natOpOk_of_untypable (freshOp_untypable hfr)
    · exact natOpOk_of_computes hids (checkNatAddComputes_sound hids hcomp)
  · rcases hMul with hfr | hcomp
    · exact natOpOk_of_untypable (freshOp_untypable hfr)
    · exact natOpOk_of_computes hids (checkNatMulComputes_sound hids hcomp)

/-! ## 7. Controls and teeth (`decide +kernel`) -/

namespace Examples

private abbrev k (c : Nat) : Expr := .const c []
private abbrev natId : Nat := 1
private abbrev zeroId : Nat := 2
private abbrev succId : Nat := 3
private abbrev recId : Nat := 4
private abbrev addId : Nat := 5
private abbrev mulId : Nat := 6
private abbrev badAddId : Nat := 7
private abbrev sentinelAdd : Nat := 0xFFFF_FFF1
private abbrev sentinelMul : Nat := 0xFFFF_FFF2

private def natRecDecl : ConstInfo :=
  let natE := k natId
  let recTy := Expr.forallE (.forallE natE (.sort (.param 1)))
    (.forallE (.app (.bvar 0) (k zeroId))
      (.forallE (.forallE natE (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (k succId) (.bvar 1)))))
        (.forallE natE (.app (.bvar 3) (.bvar 0)))))
  let ruleZero : RecRule :=
    ⟨zeroId, 0, .lam (.forallE natE (.sort (.param 1)))
      (.lam (.app (.bvar 0) (k zeroId))
        (.lam (.forallE natE (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (k succId) (.bvar 1)))))
          (.bvar 1)))⟩
  let ruleSucc : RecRule :=
    ⟨succId, 1, .lam (.forallE natE (.sort (.param 1)))
      (.lam (.app (.bvar 0) (k zeroId))
        (.lam (.forallE natE (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (k succId) (.bvar 1)))))
          (.lam natE (.app (.app (.bvar 1) (.bvar 0))
            (.app (.app (.app (.app (.const recId [.param 1]) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))))))⟩
  ⟨recId, [1], recTy, .recursor ⟨natId, 0, 1, 2, 0, [ruleZero, ruleSucc], true⟩⟩

private def addRecBody : Expr :=
  let natE := k natId
  .lam natE (.lam natE
    (.app (.app (.app (.app (.const recId [.succ .zero]) (.lam natE natE)) (.bvar 1))
      (.lam natE (.lam natE (.app (k succId) (.bvar 0))))) (.bvar 0)))

private def mulRecBody : Expr :=
  let natE := k natId
  .lam natE (.lam natE
    (.app (.app (.app (.app (.const recId [.succ .zero]) (.lam natE natE)) (k zeroId))
      (.lam natE (.lam natE (.app (.app (k addId) (.bvar 0)) (.bvar 3))))) (.bvar 0)))

private def badAddBody : Expr :=
  let natE := k natId
  .lam natE (.lam natE (.app (k succId) (.bvar 1)))

/-- Canonical `Nat` with `Nat.rec`-defined `Nat.add` and `Nat.mul`. -/
def standardNatRecEnv : Env :=
  { consts := [
      ⟨badAddId, [], arrow2E natId, .defn badAddBody⟩,
      ⟨mulId, [], arrow2E natId, .defn mulRecBody⟩,
      ⟨addId, [], arrow2E natId, .defn addRecBody⟩,
      natRecDecl,
      ⟨succId, [], arrow1E natId, .ctor natId 1 0 1⟩,
      ⟨zeroId, [], k natId, .ctor natId 0 0 0⟩,
      ⟨natId, [], .sort (.succ .zero), .induct ⟨0, 0, [zeroId, succId], [natId], true, .succ .zero, []⟩⟩
    ]
    natIds := some (natId, zeroId, succId) }

/-- `Nat`-only environment (no `Nat.add` / `Nat.mul`), with sentinel IDs as emitted by `zolean_export.rs`. -/
def natOnlyEnv : Env :=
  { consts := [
      ⟨succId, [], arrow1E natId, .ctor natId 1 0 1⟩,
      ⟨zeroId, [], k natId, .ctor natId 0 0 0⟩,
      ⟨natId, [], .sort (.succ .zero), .induct ⟨0, 0, [zeroId, succId], [natId], true, .succ .zero, []⟩⟩
    ]
    natIds := some (natId, zeroId, succId) }

/-- Positive and negative kernel-checked controls for `checkStandardNatEntry`:
1. Canonical `Nat.rec` `add` and `mul` pass;
2. `Nat`-only environment with undeclared sentinel IDs passes;
3. `Nat` + `add` with undeclared sentinel `mul` passes;
4. Swapped `(mul, add)`, aliased `(add, add)`, and bogus `badAdd` are all refused. -/
theorem standardNatEntry_controls :
    checkStandardNatEntry standardNatRecEnv natId zeroId succId addId mulId = true ∧
    checkStandardNatEntry natOnlyEnv natId zeroId succId sentinelAdd sentinelMul = true ∧
    checkStandardNatEntry standardNatRecEnv natId zeroId succId addId sentinelMul = true ∧
    checkStandardNatEntry standardNatRecEnv natId zeroId succId mulId addId = false ∧
    checkStandardNatEntry standardNatRecEnv natId zeroId succId addId addId = false ∧
    checkStandardNatEntry standardNatRecEnv natId zeroId succId badAddId mulId = false := by
  decide +kernel

/-- Non-trivial `CtxWell` instance over a non-empty context (`[x : Nat, y : Nat := 0]`). -/
theorem ctxWell_example :
    CtxWell ⟨standardNatRecEnv, []⟩ [.ldecl 1 (k natId) (.lit (.natVal 0)), .cdecl 0 (k natId)] := by
  have hNat : LowTyped ⟨standardNatRecEnv, []⟩ [] (k natId) (.sort (.succ .zero)) :=
    .const (ci := ⟨natId, [], .sort (.succ .zero), .induct ⟨0, 0, [zeroId, succId], [natId], true, .succ .zero, []⟩⟩)
      rfl rfl rfl
  have h1 : CtxWell ⟨standardNatRecEnv, []⟩ [.cdecl 0 (k natId)] := .cdecl .nil hNat (.inr rfl)
  exact .ldecl h1 (.lit rfl)

end Examples

end PanZk.ZkLean.NatOpSound

#assert_std_axioms
  PanZk.ZkLean.NatOpSound.freshOp_untypable
  PanZk.ZkLean.NatOpSound.natOpOk_of_untypable
  PanZk.ZkLean.NatOpSound.natOpOk_of_computes
  PanZk.ZkLean.NatOpSound.checkLowConvClean_sound
  PanZk.ZkLean.NatOpSound.checkLowConvClean_weaken
  PanZk.ZkLean.NatOpSound.natAdd_eval_of_right_steps
  PanZk.ZkLean.NatOpSound.natAdd_eval_of_left_steps
  PanZk.ZkLean.NatOpSound.natMul_eval_of_right_steps
  PanZk.ZkLean.NatOpSound.natMul_eval_of_left_steps
  PanZk.ZkLean.NatOpSound.checkNatAddComputes_sound
  PanZk.ZkLean.NatOpSound.checkNatMulComputes_sound
  PanZk.ZkLean.NatOpSound.natOpOk_of_standardNatEntry
  PanZk.ZkLean.NatOpSound.Examples.standardNatEntry_controls
  PanZk.ZkLean.NatOpSound.Examples.ctxWell_example
