-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.ConvCert

/-!
# PanZk.ZkLean.KernelModel — what a kernel term denotes, given sets to denote it in

`SetModel N` is a collection of sets with dependent products, natural numbers, a two-element universe
`U 0` of propositions and universes `U 1 … U N`, each an element of the next. This file interprets the
raw expressions of `PanZk.ZkLean.Syntax` in any such model. `PanZk.ZkLean.KernelSets` builds one.

**Why the interpretation is a relation.** The premise of `DefEq.iota` types a whole recursor spine at some
type. A set-theoretic product of propositions is a truth value and forgets its domain, so from the value
of `rec M z` at a type one cannot always read off that `M` and `z` lie in the declared domains. So a term
denotes at a type: `Den e σ v T` says that `e` denotes `v` at the type `T`.

* At the true proposition `tr` every term denotes the one proof `pt` (`den_esc`). A spine that has passed
  through a proposition is at `tr`, and there is nothing left to show of it.
* At any other type a denotation is built from denotations of the parts, so the parts of a spine can be
  read back in the domains the recursor declares.

The value of a term at a type is unique (`den_unique`) and so is the set a type denotes (`ty_unique`), up
to the freedom that the first rule leaves (`Compat`).
-/

namespace PanZk.ZkLean.KernelModel

open PanZk.ZkLean

set_option autoImplicit false

universe w

/-! ## Sets -/

/-- Sets with dependent products, numbers and `N` universes above the propositions. `El x T`: `x ∈ T`. -/
structure SetModel (N : Nat) where
  V : Type w
  El : V → V → Prop
  pt : V
  tr : V
  fa : V
  nat : V
  U : Nat → V
  num : Nat → V
  lam : V → (V → V) → V
  app : V → V → V
  pi : V → (V → V) → V
  el_tr : ∀ x, El x tr ↔ x = pt
  el_fa : ∀ x, ¬ El x fa
  tr_U : El tr (U 0)
  fa_U : El fa (U 0)
  /-- A proposition with an element is the true one. -/
  prop_tr : ∀ A x, El A (U 0) → El x A → A = tr
  /-- One without is the false one. -/
  prop_fa : ∀ A, El A (U 0) → (∀ x, ¬ El x A) → A = fa
  U_ne_tr : ∀ n, U n ≠ tr
  pi_ne_U : ∀ f A B n, El f (pi A B) → pi A B ≠ U n
  U_mem : ∀ n, n < N → El (U n) (U (n + 1))
  pi_U : ∀ A B s t, El A (U s) → (∀ x, El x A → El (B x) (U t)) →
    El (pi A B) (U (if t = 0 then 0 else max s t))
  beta : ∀ A F a, El a A → app (lam A F) a = F a
  lam_mem : ∀ A F B, (∀ x, El x A → El (F x) (B x)) → El (lam A F) (pi A B)
  app_mem : ∀ f A B a, El f (pi A B) → El a A → El (app f a) (B a)
  eta : ∀ f A B, El f (pi A B) → lam A (app f) = f
  lam_congr : ∀ A F G, (∀ x, El x A → F x = G x) → lam A F = lam A G
  pi_congr : ∀ A F G, (∀ x, El x A → F x = G x) → pi A F = pi A G
  pi_tr : ∀ A B, pi A B = tr ↔ ∀ x, El x A → B x = tr
  /-- A product that is not the true proposition and has an element determines its domain and fibres. -/
  pi_inj : ∀ f A B A' B', El f (pi A B) → pi A B ≠ tr → pi A B = pi A' B' →
    A = A' ∧ ∀ x, El x A → B x = B' x
  nat_U : El nat (U 1)
  nat_ne_tr : nat ≠ tr
  pi_ne_nat : ∀ f A B, El f (pi A B) → pi A B ≠ nat
  el_nat : ∀ x, El x nat ↔ ∃ n, x = num n
  num_inj : ∀ m n, num m = num n → m = n

variable {N : Nat} (M : SetModel.{w} N)

/-- A value and the type it is taken at. -/
abbrev Pt := M.V × M.V

/-- What the names of an environment stand for: the value and the type of each constant at each list of level values; and of each structure
with projections the set `dom s` of its elements, the field `fld s i` of an element and the type `fty s i` of that field. A field whose type
depends on parameters or on other fields has no such type; one that is a proof needs none (`den_esc`). -/
structure Vals where
  const : Nat → List Nat → Pt M
  dom : Nat → M.V := fun _ => M.fa
  fld : Nat → Nat → M.V → M.V := fun _ _ x => x
  fty : Nat → Nat → M.V := fun _ _ => M.fa

instance : CoeFun (Vals M) fun _ => Nat → List Nat → Pt M := ⟨Vals.const⟩

/-! ## Denotation -/

section Den
variable (C : Vals M) (ℓ : Nat → Nat) (ρ : Nat → Pt M)

/-- A denotation at a type: the one proof at the true proposition, or what `S` says. -/
inductive Esc (S : M.V → M.V → Prop) (v T : M.V) : Prop where
  | esc : T = M.tr → v = M.pt → Esc S v T
  | of : S v T → Esc S v T

/-- `(sem e).1 σ v T`: `e` denotes `v` at the type `T`, its loose bound variables read in `σ`.
`(sem e).2 σ P`: as a type, `e` denotes the set `P`. `C` gives each constant at each list of level values its
value and type, `ℓ` the level parameters, `ρ` the free variables. -/
def sem : Expr → (List (Pt M) → M.V → M.V → Prop) × (List (Pt M) → M.V → Prop)
  | .bvar i =>
    let d := fun σ => Esc M fun v T => σ[i]? = some (v, T) ∧ M.El v T
    (d, fun σ P => ∃ n, d σ P (M.U n))
  | .fvar x =>
    let d := fun _ => Esc M fun v T => ρ x = (v, T) ∧ M.El v T
    (d, fun σ P => ∃ n, d σ P (M.U n))
  | .sort u =>
    let d := fun _ => Esc M fun v T => v = M.U (u.eval ℓ) ∧ T = M.U (u.eval ℓ + 1)
    (d, fun σ P => ∃ n, d σ P (M.U n))
  | .const c us =>
    let d := fun _ => Esc M fun v T => C c (us.map (Level.eval ℓ)) = (v, T) ∧ M.El v T
    (d, fun σ P => ∃ n, d σ P (M.U n))
  | .app f a =>
    let d := fun σ => Esc M fun v T => ∃ A B fv av, (sem f).1 σ fv (M.pi A B) ∧ M.El fv (M.pi A B) ∧
      (sem a).1 σ av A ∧ M.El av A ∧ v = M.app fv av ∧ T = B av
    (d, fun σ P => ∃ n, d σ P (M.U n))
  | .lam A b =>
    let d := fun σ => Esc M fun v T => ∃ Av F B, (sem A).2 σ Av ∧
      (∀ x, M.El x Av → (sem b).1 ((x, Av) :: σ) (F x) (B x) ∧ M.El (F x) (B x)) ∧
      v = M.lam Av F ∧ T = M.pi Av B
    (d, fun σ P => ∃ n, d σ P (M.U n))
  | .forallE A B =>
    (fun σ => Esc M fun v T => ∃ Av Bv s t, (sem A).1 σ Av (M.U s) ∧
        (∀ x, M.El x Av → (sem B).1 ((x, Av) :: σ) (Bv x) (M.U t)) ∧
        v = M.pi Av Bv ∧ T = M.U (if t = 0 then 0 else max s t),
      fun σ P => ∃ Av Bv, (sem A).2 σ Av ∧ (∀ x, M.El x Av → (sem B).2 ((x, Av) :: σ) (Bv x)) ∧
        P = M.pi Av Bv)
  | .letE A a b =>
    let d := fun σ => Esc M fun v T => ∃ Av av, (sem A).2 σ Av ∧ (sem a).1 σ av Av ∧ M.El av Av ∧
      (sem b).1 ((av, Av) :: σ) v T
    (d, fun σ P => ∃ n, d σ P (M.U n))
  | .lit (.natVal n) =>
    let d := fun _ => Esc M fun v T => v = M.num n ∧ T = M.nat
    (d, fun σ P => ∃ n, d σ P (M.U n))
  | .proj s i e =>
    let d := fun σ => Esc M fun v T => ∃ x, (sem e).1 σ x (C.dom s) ∧ M.El x (C.dom s) ∧ v = C.fld s i x ∧ T = C.fty s i ∧ M.El v T
    (d, fun σ P => ∃ n, d σ P (M.U n))

abbrev Den (e : Expr) (σ : List (Pt M)) (v T : M.V) : Prop := (sem M C ℓ ρ e).1 σ v T
abbrev Ty (e : Expr) (σ : List (Pt M)) (P : M.V) : Prop := (sem M C ℓ ρ e).2 σ P

end Den

section Lemmas
variable {M} {C : Vals M} {ℓ : Nat → Nat} {ρ : Nat → Pt M}

/-- At the true proposition every term denotes its proof. -/
theorem den_esc (e : Expr) (σ : List (Pt M)) : Den M C ℓ ρ e σ M.pt M.tr := by
  cases e with
  | lit l => cases l; exact .esc rfl rfl
  | _ => exact .esc rfl rfl

/-- A term that denotes a set in a universe denotes that set as a type. -/
theorem den_ty {e : Expr} {σ : List (Pt M)} {P : M.V} {n : Nat} (h : Den M C ℓ ρ e σ P (M.U n)) :
    Ty M C ℓ ρ e σ P := by
  induction e generalizing σ P n with
  | forallE A B ihA ihB =>
    rcases h with ⟨h, _⟩ | ⟨Av, Bv, s, t, hA, hB, rfl, _⟩
    · exact absurd h (M.U_ne_tr n)
    · exact ⟨Av, Bv, ihA hA, fun x hx => ihB (hB x hx), rfl⟩
  | lit l => cases l; exact ⟨n, h⟩
  | _ => exact ⟨n, h⟩

/-- What a term denotes lies in the type, unless the term is a type and the type a universe. -/
theorem den_el {e : Expr} : ∀ {σ : List (Pt M)} {v T : M.V}, Den M C ℓ ρ e σ v T →
    M.El v T ∨ ∃ n, T = M.U n := by
  have esc : ∀ {S : M.V → M.V → Prop} {v T}, (S v T → M.El v T ∨ ∃ n, T = M.U n) → Esc M S v T →
      M.El v T ∨ ∃ n, T = M.U n := by
    rintro S v T h (⟨rfl, rfl⟩ | h')
    · exact Or.inl ((M.el_tr _).2 rfl)
    · exact h h'
  induction e with
  | bvar i => exact esc fun h => Or.inl h.2
  | fvar x => exact esc fun h => Or.inl h.2
  | sort u => exact esc fun h => Or.inr ⟨_, h.2⟩
  | const c us => exact esc fun h => Or.inl h.2
  | app f a _ _ =>
    intro σ v T h
    refine esc ?_ h
    clear h
    rintro ⟨A, B, fv, av, _, hf, _, ha, rfl, rfl⟩
    exact Or.inl (M.app_mem _ _ _ _ hf ha)
  | lam A b _ _ =>
    intro σ v T h
    refine esc ?_ h
    clear h
    rintro ⟨Av, F, B, _, hb, rfl, rfl⟩
    exact Or.inl (M.lam_mem _ _ _ fun x hx => (hb x hx).2)
  | forallE A B _ _ =>
    intro σ v T h
    refine esc ?_ h
    clear h
    rintro ⟨_, _, _, _, _, _, _, rfl⟩
    exact Or.inr ⟨_, rfl⟩
  | letE A a b _ _ ihb =>
    intro σ v T h
    refine esc ?_ h
    clear h
    rintro ⟨_, _, _, _, _, hb⟩
    exact ihb hb
  | lit l =>
    cases l
    intro σ v T h
    refine esc ?_ h
    clear h
    rintro ⟨rfl, rfl⟩
    exact Or.inl ((M.el_nat _).2 ⟨_, rfl⟩)
  | proj s i e _ => exact esc fun ⟨_, _, _, _, _, h⟩ => Or.inl h

theorem den_pt {e : Expr} {σ : List (Pt M)} {v T : M.V} (h : Den M C ℓ ρ e σ v T) (hT : T = M.tr) : v = M.pt := by
  rcases den_el h with h | ⟨n, h⟩
  · exact (M.el_tr v).1 (hT ▸ h)
  · exact absurd (h.symm.trans hT) (M.U_ne_tr n)

/-! ## Uniqueness -/

/-- How two denotations `v : T` and `v' : T'` of one term may differ: only where a type is the true proposition or a
universe, or a product whose fibres differ so. -/
inductive Compat : M.V → M.V → M.V → M.V → Prop where
  | same (v T : M.V) : Compat v T v T
  | left {v T v' T' : M.V} : T = M.tr → v = M.pt → (T' = M.tr → v' = M.pt) → Compat v T v' T'
  | right {v T v' T' : M.V} : T' = M.tr → v' = M.pt → (T = M.tr → v = M.pt) → Compat v T v' T'
  | univ {v T T' : M.V} (n m : Nat) : T = M.U n → T' = M.U m → Compat v T v T'
  | pi {f T f' T' : M.V} (A : M.V) (B B' : M.V → M.V) : T = M.pi A B → T' = M.pi A B' → M.El f T → M.El f' T' →
      (∀ x, M.El x A → Compat (M.app f x) (B x) (M.app f' x) (B' x)) → Compat f T f' T'

theorem Compat.eq {v T v' T' : M.V} (h : Compat v T v' T') (e : T = T') : v = v' := by
  induction h with
  | same => rfl
  | left h1 h2 h3 => exact h2.trans (h3 (e.symm.trans h1)).symm
  | right h1 h2 h3 => exact (h3 (e.trans h1)).trans h2.symm
  | univ => rfl
  | @pi f T f' T' A B B' h1 h2 h3 h4 _ ih =>
    by_cases ht : T = M.tr
    · rw [(M.el_tr f).1 (ht ▸ h3), (M.el_tr f').1 ((e.symm.trans ht) ▸ h4)]
    · subst h1 h2
      obtain ⟨_, hB⟩ := M.pi_inj f A B A B' h3 ht e
      rw [← M.eta f A B h3, ← M.eta f' A B' h4]
      exact M.lam_congr _ _ _ fun x hx => ih x hx (hB x hx)

theorem Compat.eq_univ {v v' : M.V} {n m : Nat} (h : Compat v (M.U n) v' (M.U m)) : v = v' := by
  generalize hT : M.U n = T at h
  generalize hT' : M.U m = T' at h
  cases h with
  | same => rfl
  | left h1 => exact absurd (hT.trans h1) (M.U_ne_tr n)
  | right h1 => exact absurd (hT'.trans h1) (M.U_ne_tr m)
  | univ => rfl
  | pi A B B' h1 _ h3 =>
    subst h1
    exact absurd hT.symm (M.pi_ne_U _ _ _ n h3)

theorem Compat.app {f f' a a' A A' : M.V} {B B' : M.V → M.V} (h : Compat f (M.pi A B) f' (M.pi A' B'))
    (hf : M.El f (M.pi A B)) (hf' : M.El f' (M.pi A' B')) (ha : M.El a A) (ha' : M.El a' A') (c : Compat a A a' A') :
    Compat (M.app f a) (B a) (M.app f' a') (B' a') := by
  have m := M.app_mem _ _ _ _ hf ha
  have m' := M.app_mem _ _ _ _ hf' ha'
  have L : M.pi A B = M.tr → Compat (M.app f a) (B a) (M.app f' a') (B' a') := fun ht => by
    have hb := (M.pi_tr A B).1 ht a ha
    exact .left hb ((M.el_tr _).1 (hb ▸ m)) fun e => (M.el_tr _).1 (e ▸ m')
  have R : M.pi A' B' = M.tr → Compat (M.app f a) (B a) (M.app f' a') (B' a') := fun ht => by
    have hb := (M.pi_tr A' B').1 ht a' ha'
    exact .right hb ((M.el_tr _).1 (hb ▸ m')) fun e => (M.el_tr _).1 (e ▸ m)
  by_cases ht : M.pi A B = M.tr
  · exact L ht
  by_cases ht' : M.pi A' B' = M.tr
  · exact R ht'
  generalize hT : M.pi A B = T at h
  generalize hT' : M.pi A' B' = T' at h
  cases h with
  | same =>
    obtain ⟨rfl, hB⟩ := M.pi_inj _ _ _ _ _ hf ht (hT.trans hT'.symm)
    obtain rfl := c.eq rfl
    rw [hB a ha]
    exact .same _ _
  | left h1 => exact absurd (hT.trans h1) ht
  | right h1 => exact absurd (hT'.trans h1) ht'
  | univ n m h1 => exact absurd (hT.trans h1) (M.pi_ne_U _ _ _ _ hf)
  | pi A₀ B₀ B₀' h1 h2 _ _ h5 =>
    obtain ⟨rfl, hB⟩ := M.pi_inj _ _ _ _ _ hf ht (hT.trans h1)
    obtain ⟨rfl, hB'⟩ := M.pi_inj _ _ _ _ _ hf' ht' (hT'.trans h2)
    obtain rfl := c.eq rfl
    rw [hB a ha, hB' a ha]
    exact h5 a ha

/-- Two denotations of one term are compatible, and a type denotes one set. -/
theorem compat (e : Expr) : (∀ {σ : List (Pt M)} {v T v' T' : M.V}, Den M C ℓ ρ e σ v T → Den M C ℓ ρ e σ v' T' →
      Compat v T v' T') ∧ ∀ {σ : List (Pt M)} {P P' : M.V}, Ty M C ℓ ρ e σ P → Ty M C ℓ ρ e σ P' → P = P' := by
  have gen : ∀ {e : Expr}, (∀ {σ : List (Pt M)} {v T v' T' : M.V}, Den M C ℓ ρ e σ v T → Den M C ℓ ρ e σ v' T' →
      Compat v T v' T') → ∀ {σ : List (Pt M)} {P P' : M.V}, (∃ n, Den M C ℓ ρ e σ P (M.U n)) →
      (∃ n, Den M C ℓ ρ e σ P' (M.U n)) → P = P' := by
    rintro e h σ P P' ⟨n, a⟩ ⟨m, b⟩
    exact (h a b).eq_univ
  have esc : ∀ {S : M.V → M.V → Prop} {v T v' T' : M.V}, (T = M.tr → v = M.pt) → (T' = M.tr → v' = M.pt) →
      Esc M S v T → Esc M S v' T' → (S v T → S v' T' → Compat v T v' T') → Compat v T v' T' := by
    rintro S v T v' T' p p' (⟨a, b⟩ | a) (⟨a', b'⟩ | a') h
    · exact .left a b p'
    · exact .left a b p'
    · exact .right a' b' p
    · exact h a a'
  induction e with
  | bvar i =>
    have k : ∀ {σ : List (Pt M)} {v T v' T' : M.V}, Den M C ℓ ρ (.bvar i) σ v T → Den M C ℓ ρ (.bvar i) σ v' T' →
        Compat v T v' T' := fun h h' => esc (den_pt h) (den_pt h') h h' fun a b => by
      have := a.1.symm.trans b.1
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact .same _ _
    exact ⟨k, fun {σ _ _} h h' => gen (σ := σ) k h h'⟩
  | fvar x =>
    have k : ∀ {σ : List (Pt M)} {v T v' T' : M.V}, Den M C ℓ ρ (.fvar x) σ v T → Den M C ℓ ρ (.fvar x) σ v' T' →
        Compat v T v' T' := fun h h' => esc (den_pt h) (den_pt h') h h' fun a b => by
      have := a.1.symm.trans b.1
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact .same _ _
    exact ⟨k, fun {σ _ _} h h' => gen (σ := σ) k h h'⟩
  | sort u =>
    have k : ∀ {σ : List (Pt M)} {v T v' T' : M.V}, Den M C ℓ ρ (.sort u) σ v T → Den M C ℓ ρ (.sort u) σ v' T' →
        Compat v T v' T' := fun h h' => esc (den_pt h) (den_pt h') h h' fun a b => by
      obtain ⟨rfl, rfl⟩ := a
      obtain ⟨rfl, rfl⟩ := b
      exact .same _ _
    exact ⟨k, fun {σ _ _} h h' => gen (σ := σ) k h h'⟩
  | const c us =>
    have k : ∀ {σ : List (Pt M)} {v T v' T' : M.V}, Den M C ℓ ρ (.const c us) σ v T →
        Den M C ℓ ρ (.const c us) σ v' T' →
        Compat v T v' T' := fun h h' => esc (den_pt h) (den_pt h') h h' fun a b => by
      have := a.1.symm.trans b.1
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact .same _ _
    exact ⟨k, fun {σ _ _} h h' => gen (σ := σ) k h h'⟩
  | app f a ihf iha =>
    have k : ∀ {σ : List (Pt M)} {v T v' T' : M.V}, Den M C ℓ ρ (.app f a) σ v T → Den M C ℓ ρ (.app f a) σ v' T' →
        Compat v T v' T' := fun h h' => esc (den_pt h) (den_pt h') h h' fun a b => by
      obtain ⟨A, B, fv, av, h1, h2, h3, h4, rfl, rfl⟩ := a
      obtain ⟨A', B', fv', av', h1', h2', h3', h4', rfl, rfl⟩ := b
      exact (ihf.1 h1 h1').app h2 h2' h4 h4' (iha.1 h3 h3')
    exact ⟨k, fun {σ _ _} h h' => gen (σ := σ) k h h'⟩
  | lam A b ihA ihb =>
    have k : ∀ {σ : List (Pt M)} {v T v' T' : M.V}, Den M C ℓ ρ (.lam A b) σ v T → Den M C ℓ ρ (.lam A b) σ v' T' →
        Compat v T v' T' := fun h h' => esc (den_pt h) (den_pt h') h h' fun a b => by
      obtain ⟨Av, F, B, h1, h2, rfl, rfl⟩ := a
      obtain ⟨Av', F', B', h1', h2', rfl, rfl⟩ := b
      obtain rfl := ihA.2 h1 h1'
      refine .pi Av B B' rfl rfl (M.lam_mem _ _ _ fun x hx => (h2 x hx).2)
        (M.lam_mem _ _ _ fun x hx => (h2' x hx).2) fun x hx => ?_
      rw [M.beta _ _ _ hx, M.beta _ _ _ hx]
      exact ihb.1 (h2 x hx).1 (h2' x hx).1
    exact ⟨k, fun {σ _ _} h h' => gen (σ := σ) k h h'⟩
  | forallE A B ihA ihB =>
    refine ⟨fun h h' => esc (den_pt h) (den_pt h') h h' fun a b => ?_, ?_⟩
    · obtain ⟨Av, Bv, s, t, h1, h2, rfl, rfl⟩ := a
      obtain ⟨Av', Bv', s', t', h1', h2', rfl, rfl⟩ := b
      obtain rfl := (ihA.1 h1 h1').eq_univ
      rw [M.pi_congr Av Bv Bv' fun x hx => (ihB.1 (h2 x hx) (h2' x hx)).eq_univ]
      exact .univ _ _ rfl rfl
    · rintro σ P P' ⟨Av, Bv, h1, h2, rfl⟩ ⟨Av', Bv', h1', h2', rfl⟩
      obtain rfl := ihA.2 h1 h1'
      exact M.pi_congr _ _ _ fun x hx => ihB.2 (h2 x hx) (h2' x hx)
  | letE A a b ihA iha ihb =>
    have k : ∀ {σ : List (Pt M)} {v T v' T' : M.V}, Den M C ℓ ρ (.letE A a b) σ v T →
        Den M C ℓ ρ (.letE A a b) σ v' T' →
        Compat v T v' T' := fun h h' => esc (den_pt h) (den_pt h') h h' fun x y => by
      obtain ⟨Av, av, h1, h2, h3, h4⟩ := x
      obtain ⟨Av', av', h1', h2', h3', h4'⟩ := y
      obtain rfl := ihA.2 h1 h1'
      obtain rfl := (iha.1 h2 h2').eq rfl
      exact ihb.1 h4 h4'
    exact ⟨k, fun {σ _ _} h h' => gen (σ := σ) k h h'⟩
  | lit l =>
    cases l with
    | natVal n =>
    have k : ∀ {σ : List (Pt M)} {v T v' T' : M.V}, Den M C ℓ ρ (.lit (.natVal n)) σ v T →
        Den M C ℓ ρ (.lit (.natVal n)) σ v' T' →
        Compat v T v' T' := fun h h' => esc (den_pt h) (den_pt h') h h' fun a b => by
      obtain ⟨rfl, rfl⟩ := a
      obtain ⟨rfl, rfl⟩ := b
      exact .same _ _
    exact ⟨k, fun {σ _ _} h h' => gen (σ := σ) k h h'⟩
  | proj s i e ih =>
    have k : ∀ {σ : List (Pt M)} {v T v' T' : M.V}, Den M C ℓ ρ (.proj s i e) σ v T →
        Den M C ℓ ρ (.proj s i e) σ v' T' →
        Compat v T v' T' := fun h h' => esc (den_pt h) (den_pt h') h h' fun a b => by
      obtain ⟨x, h1, _, rfl, rfl, _⟩ := a
      obtain ⟨x', h1', _, rfl, rfl, _⟩ := b
      obtain rfl := (ih.1 h1 h1').eq rfl
      exact .same _ _
    exact ⟨k, fun {σ _ _} h h' => gen (σ := σ) k h h'⟩

/-- **The value of a term at a type is unique.** -/
theorem den_unique {e : Expr} {σ : List (Pt M)} {v v' T : M.V} (h : Den M C ℓ ρ e σ v T)
    (h' : Den M C ℓ ρ e σ v' T) : v = v' := ((compat e).1 h h').eq rfl

/-- **The set that a type denotes is unique.** -/
theorem ty_unique {e : Expr} {σ : List (Pt M)} {P P' : M.V} (h : Ty M C ℓ ρ e σ P) (h' : Ty M C ℓ ρ e σ P') :
    P = P' := (compat e).2 h h'

end Lemmas

/-! ## Scopes -/

/-- Free variables of `e` are in `I` and its loose bound variables below `k`. -/
def Sc (I : Nat → Prop) : Nat → Expr → Prop
  | k, .bvar i => i < k
  | _, .fvar x => I x
  | _, .sort _ | _, .const _ _ | _, .lit _ => True
  | k, .app f a => Sc I k f ∧ Sc I k a
  | k, .lam A b | k, .forallE A b => Sc I k A ∧ Sc I (k + 1) b
  | k, .letE A a b => Sc I k A ∧ Sc I k a ∧ Sc I (k + 1) b
  | k, .proj _ _ e => Sc I k e

theorem Sc.mono {I J : Nat → Prop} (h : ∀ x, I x → J x) : ∀ {e : Expr} {k m : Nat}, k ≤ m → Sc I k e → Sc J m e
  | .bvar _, _, _, hk, he => Nat.lt_of_lt_of_le he hk
  | .fvar _, _, _, _, he => h _ he
  | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => trivial
  | .app _ _, _, _, hk, he => ⟨he.1.mono h hk, he.2.mono h hk⟩
  | .lam _ _, _, _, hk, he | .forallE _ _, _, _, hk, he => ⟨he.1.mono h hk, he.2.mono h (Nat.succ_le_succ hk)⟩
  | .letE _ _ _, _, _, hk, he => ⟨he.1.mono h hk, he.2.1.mono h hk, he.2.2.mono h (Nat.succ_le_succ hk)⟩
  | .proj _ _ e, _, _, hk, he => Sc.mono (e := e) h hk he

theorem Sc.lift_eq {I : Nat → Prop} : ∀ {e : Expr} {k : Nat} (d : Nat), Sc I k e → Expr.liftLoose k d e = e
  | .bvar i, k, d, h => by
    have h : i < k := h
    simp [Expr.liftLoose, h]
  | .fvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, k, d, h => by simp [Expr.liftLoose, h.1.lift_eq d, h.2.lift_eq d]
  | .lam A b, k, d, h | .forallE A b, k, d, h => by simp [Expr.liftLoose, h.1.lift_eq d, h.2.lift_eq d]
  | .letE A a b, k, d, h => by simp [Expr.liftLoose, h.1.lift_eq d, h.2.1.lift_eq d, h.2.2.lift_eq d]
  | .proj s i e, k, d, h => by simp [Expr.liftLoose, Sc.lift_eq (e := e) d h]

theorem Sc.inst {I : Nat → Prop} {v : Expr} (hv : Sc I 0 v) : ∀ {e : Expr} {k : Nat}, Sc I (k + 1) e →
    Sc I k (Expr.instAt k v e)
  | .bvar i, k, h => by
    have h : i < k + 1 := h
    simp only [Expr.instAt]
    split
    · assumption
    · split
      · rw [hv.lift_eq]; exact hv.mono (fun _ h => h) (Nat.zero_le k)
      · omega
  | .fvar _, _, h => h
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => trivial
  | .app _ _, _, h => ⟨Sc.inst hv h.1, Sc.inst hv h.2⟩
  | .lam _ _, _, h | .forallE _ _, _, h => ⟨Sc.inst hv h.1, Sc.inst hv h.2⟩
  | .letE _ _ _, _, h => ⟨Sc.inst hv h.1, Sc.inst hv h.2.1, Sc.inst hv h.2.2⟩
  | .proj _ _ e, _, h => Sc.inst (e := e) hv h

theorem Sc.abs {I : Nat → Prop} {x : Nat} : ∀ {e : Expr} {k : Nat}, Sc (fun y => y = x ∨ I y) k e →
    Sc I (k + 1) (Expr.abstractAt x k e)
  | .bvar i, k, h => Nat.lt_succ_of_lt h
  | .fvar y, k, h => by
    simp only [Expr.abstractAt]
    split
    · exact Nat.lt_succ_self k
    · rename_i hy; exact h.resolve_left hy
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => trivial
  | .app _ _, _, h => ⟨h.1.abs, h.2.abs⟩
  | .lam _ _, _, h | .forallE _ _, _, h => ⟨h.1.abs, h.2.abs⟩
  | .letE _ _ _, _, h => ⟨h.1.abs, h.2.1.abs, h.2.2.abs⟩
  | .proj _ _ e, _, h => Sc.abs (e := e) h

theorem sc_instLevels {I : Nat → Prop} (ps : List Nat) (us : List Level) : ∀ {e : Expr} {k : Nat},
    Sc I k (e.instLevels ps us) ↔ Sc I k e
  | .bvar _, _ | .fvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => Iff.rfl
  | .app _ _, _ | .lam _ _, _ | .forallE _ _, _ => and_congr (sc_instLevels ps us) (sc_instLevels ps us)
  | .letE _ _ _, _ => and_congr (sc_instLevels ps us) (and_congr (sc_instLevels ps us) (sc_instLevels ps us))
  | .proj _ _ e, _ => sc_instLevels (e := e) ps us

theorem sc_mkApps {I : Nat → Prop} {k : Nat} : ∀ {as : List Expr} {f : Expr},
    Sc I k (Expr.mkApps f as) ↔ Sc I k f ∧ ∀ a ∈ as, Sc I k a
  | [], f => by simp [Expr.mkApps]
  | a :: as, f => by
    show Sc I k (Expr.mkApps (.app f a) as) ↔ _
    rw [sc_mkApps]; simp [Sc, and_assoc]

/-! ## Denotation and substitution -/

section Subst
variable {M} {C : Vals M} {ℓ : Nat → Nat} {ρ : Nat → Pt M}

/-- A denotation goes through a map of the environments of its variables, given one of its parts. -/
theorem Esc.imp {S S' : M.V → M.V → Prop} {v T : M.V} (h : S v T → S' v T) : Esc M S v T → Esc M S' v T
  | .esc a b => .esc a b
  | .of a => .of (h a)

/-- A relation between the denotations of `e` and of `e'` that follows from one between those at a type. -/
abbrev Tr (C : Vals M) (ℓ : Nat → Nat) (ρ ρ' : Nat → Pt M) (σ σ' : List (Pt M)) (e e' : Expr) : Prop :=
  (∀ v T, Den M C ℓ ρ e σ v T → Den M C ℓ ρ' e' σ' v T) ∧ ∀ P, Ty M C ℓ ρ e σ P → Ty M C ℓ ρ' e' σ' P

variable {ρ' : Nat → Pt M} {σ σ' : List (Pt M)}

theorem Tr.app {f f' a a' : Expr} (hf : Tr C ℓ ρ ρ' σ σ' f f') (ha : Tr C ℓ ρ ρ' σ σ' a a') :
    Tr C ℓ ρ ρ' σ σ' (.app f a) (.app f' a') := by
  have k : ∀ v T, Den M C ℓ ρ (.app f a) σ v T → Den M C ℓ ρ' (.app f' a') σ' v T := fun v T => Esc.imp fun h => by
    obtain ⟨A, B, fv, av, h1, h2, h3, h4, h5⟩ := h
    exact ⟨A, B, fv, av, hf.1 _ _ h1, h2, ha.1 _ _ h3, h4, h5⟩
  exact ⟨k, fun P ⟨n, h⟩ => ⟨n, k _ _ h⟩⟩

theorem Tr.lam {A A' b b' : Expr} (hA : Tr C ℓ ρ ρ' σ σ' A A') (hb : ∀ p, Tr C ℓ ρ ρ' (p :: σ) (p :: σ') b b') :
    Tr C ℓ ρ ρ' σ σ' (.lam A b) (.lam A' b') := by
  have k : ∀ v T, Den M C ℓ ρ (.lam A b) σ v T → Den M C ℓ ρ' (.lam A' b') σ' v T := fun v T => Esc.imp fun h => by
    obtain ⟨Av, F, B, h1, h2, h3⟩ := h
    exact ⟨Av, F, B, hA.2 _ h1, fun x hx => ⟨(hb _).1 _ _ (h2 x hx).1, (h2 x hx).2⟩, h3⟩
  exact ⟨k, fun P ⟨n, h⟩ => ⟨n, k _ _ h⟩⟩

theorem Tr.forallE {A A' b b' : Expr} (hA : Tr C ℓ ρ ρ' σ σ' A A') (hb : ∀ p, Tr C ℓ ρ ρ' (p :: σ) (p :: σ') b b') :
    Tr C ℓ ρ ρ' σ σ' (.forallE A b) (.forallE A' b') := by
  refine ⟨fun v T => Esc.imp fun h => ?_, fun P h => ?_⟩
  · obtain ⟨Av, Bv, s, t, h1, h2, h3⟩ := h
    exact ⟨Av, Bv, s, t, hA.1 _ _ h1, fun x hx => (hb _).1 _ _ (h2 x hx), h3⟩
  · obtain ⟨Av, Bv, h1, h2, h3⟩ := h
    exact ⟨Av, Bv, hA.2 _ h1, fun x hx => (hb _).2 _ (h2 x hx), h3⟩

theorem Tr.letE {A A' a a' b b' : Expr} (hA : Tr C ℓ ρ ρ' σ σ' A A') (ha : Tr C ℓ ρ ρ' σ σ' a a')
    (hb : ∀ p, Tr C ℓ ρ ρ' (p :: σ) (p :: σ') b b') : Tr C ℓ ρ ρ' σ σ' (.letE A a b) (.letE A' a' b') := by
  have k : ∀ v T, Den M C ℓ ρ (.letE A a b) σ v T → Den M C ℓ ρ' (.letE A' a' b') σ' v T := fun v T =>
    Esc.imp fun h => by
      obtain ⟨Av, av, h1, h2, h3, h4⟩ := h
      exact ⟨Av, av, hA.2 _ h1, ha.1 _ _ h2, h3, (hb _).1 _ _ h4⟩
  exact ⟨k, fun P ⟨n, h⟩ => ⟨n, k _ _ h⟩⟩

theorem Tr.proj {e e' : Expr} (s i : Nat) (he : Tr C ℓ ρ ρ' σ σ' e e') : Tr C ℓ ρ ρ' σ σ' (.proj s i e) (.proj s i e') := by
  have k : ∀ v T, Den M C ℓ ρ (.proj s i e) σ v T → Den M C ℓ ρ' (.proj s i e') σ' v T := fun v T => Esc.imp fun h => by
    obtain ⟨x, h1, h2⟩ := h
    exact ⟨x, he.1 _ _ h1, h2⟩
  exact ⟨k, fun P ⟨n, h⟩ => ⟨n, k _ _ h⟩⟩

/-- A leaf whose denotation does not read the variables. -/
theorem Tr.of_den {e e' : Expr} (hn : ∀ A B, e ≠ .forallE A B)
    (k : ∀ v T, Den M C ℓ ρ e σ v T → Den M C ℓ ρ' e' σ' v T) : Tr C ℓ ρ ρ' σ σ' e e' := by
  refine ⟨k, fun P h => ?_⟩
  have : ∃ n, Den M C ℓ ρ e σ P (M.U n) := by
    cases e with
    | forallE A B => exact absurd rfl (hn A B)
    | lit l => cases l; exact h
    | _ => exact h
  obtain ⟨n, h⟩ := this
  exact den_ty (k _ _ h)

/-- Agreeing free variables. -/
theorem tr_congr {I : Nat → Prop} (h : ∀ x, I x → ρ x = ρ' x) : ∀ {e : Expr} {k : Nat} (σ : List (Pt M)), Sc I k e →
    Tr C ℓ ρ ρ' σ σ e e
  | .fvar x, _, σ, hx => .of_den (by simp) fun v T => Esc.imp fun a => by rwa [← h x hx]
  | .bvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit (.natVal _), _, _, _ => ⟨fun _ _ h => h, fun _ h => h⟩
  | .proj s i e, _, σ, h' => .proj s i (tr_congr (e := e) h σ h')
  | .app _ _, _, σ, s => .app (tr_congr h σ s.1) (tr_congr h σ s.2)
  | .lam _ _, _, σ, s => .lam (tr_congr h σ s.1) fun p => tr_congr h (p :: σ) s.2
  | .forallE _ _, _, σ, s => .forallE (tr_congr h σ s.1) fun p => tr_congr h (p :: σ) s.2
  | .letE _ _ _, _, σ, s => .letE (tr_congr h σ s.1) (tr_congr h σ s.2.1) fun p => tr_congr h (p :: σ) s.2.2

/-- Weakening. -/
theorem tr_lift (τ σ₂ : List (Pt M)) : ∀ (e : Expr) (σ₁ : List (Pt M)),
    Tr C ℓ ρ ρ (σ₁ ++ σ₂) (σ₁ ++ (τ ++ σ₂)) e (Expr.liftLoose σ₁.length τ.length e)
  | .proj s i e, σ₁ => .proj s i (tr_lift τ σ₂ e σ₁)
  | .bvar i, σ₁ => by
    refine .of_den (by simp) fun v T => ?_
    simp only [Expr.liftLoose]
    split
    · rename_i hi
      refine Esc.imp fun a => ?_
      rw [List.getElem?_append_left hi] at a
      rwa [List.getElem?_append_left hi]
    · rename_i hi
      refine Esc.imp fun a => ?_
      rw [List.getElem?_append_right (by omega)] at a
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      rwa [show i + τ.length - σ₁.length - τ.length = i - σ₁.length by omega]
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .lit (.natVal _), _ =>
    ⟨fun _ _ h => h, fun _ h => h⟩
  | .app f a, σ₁ => .app (tr_lift τ σ₂ f σ₁) (tr_lift τ σ₂ a σ₁)
  | .lam A b, σ₁ => .lam (tr_lift τ σ₂ A σ₁) fun p => tr_lift τ σ₂ b (p :: σ₁)
  | .forallE A b, σ₁ => .forallE (tr_lift τ σ₂ A σ₁) fun p => tr_lift τ σ₂ b (p :: σ₁)
  | .letE A a b, σ₁ => .letE (tr_lift τ σ₂ A σ₁) (tr_lift τ σ₂ a σ₁) fun p => tr_lift τ σ₂ b (p :: σ₁)

/-- Substitution: a variable that stands for what `a` denotes can be replaced by `a`. -/
theorem tr_inst {a : Expr} {av A : M.V} (σ₂ : List (Pt M)) (ha : Den M C ℓ ρ a σ₂ av A) :
    ∀ (e : Expr) (σ₁ : List (Pt M)),
      Tr C ℓ ρ ρ (σ₁ ++ (av, A) :: σ₂) (σ₁ ++ σ₂) e (Expr.instAt σ₁.length a e)
  | .proj s i e, σ₁ => .proj s i (tr_inst σ₂ ha e σ₁)
  | .bvar i, σ₁ => by
    have k : ∀ v T, Den M C ℓ ρ (.bvar i) (σ₁ ++ (av, A) :: σ₂) v T →
        Den M C ℓ ρ (Expr.instAt σ₁.length a (.bvar i)) (σ₁ ++ σ₂) v T := fun v T h => by
      rcases h with ⟨rfl, rfl⟩ | h
      · exact den_esc _ _
      simp only [Expr.instAt]
      split
      · rename_i hi
        refine .of ?_
        rw [List.getElem?_append_left hi] at h
        rwa [List.getElem?_append_left hi]
      · rename_i hi
        split
        · rename_i hc
          subst hc
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, _⟩ := h
          exact (tr_lift σ₁ σ₂ a []).1 _ _ ha
        · rename_i hc
          refine .of ?_
          rw [List.getElem?_append_right (by omega)] at h
          rw [List.getElem?_append_right (by omega)]
          rw [show i - σ₁.length = (i - 1 - σ₁.length) + 1 by omega, List.getElem?_cons_succ] at h
          exact h
    exact ⟨k, fun P ⟨n, h⟩ => den_ty (k _ _ h)⟩
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .lit (.natVal _), _ =>
    ⟨fun _ _ h => h, fun _ h => h⟩
  | .app f b, σ₁ => .app (tr_inst σ₂ ha f σ₁) (tr_inst σ₂ ha b σ₁)
  | .lam B b, σ₁ => .lam (tr_inst σ₂ ha B σ₁) fun p => tr_inst σ₂ ha b (p :: σ₁)
  | .forallE B b, σ₁ => .forallE (tr_inst σ₂ ha B σ₁) fun p => tr_inst σ₂ ha b (p :: σ₁)
  | .letE B c b, σ₁ => .letE (tr_inst σ₂ ha B σ₁) (tr_inst σ₂ ha c σ₁) fun p => tr_inst σ₂ ha b (p :: σ₁)

/-- `ρ` with `x` read as `p`. -/
def upd (ρ : Nat → Pt M) (x : Nat) (p : Pt M) : Nat → Pt M := fun y => if y = x then p else ρ y

/-- Abstraction: a free variable can be bound. -/
theorem tr_abs {I : Nat → Prop} (x : Nat) (p : Pt M) : ∀ (e : Expr) (σ : List (Pt M)), Sc I σ.length e →
    Tr C ℓ (upd ρ x p) ρ σ (σ ++ [p]) e (Expr.abstractAt x σ.length e)
  | .proj s i e, σ, h => .proj s i (tr_abs (I := I) x p e σ h)
  | .bvar i, σ, h => .of_den (by simp) fun v T => Esc.imp fun a => by
    have h : i < σ.length := h
    rwa [List.getElem?_append_left h]
  | .fvar y, σ, _ => by
    refine .of_den (by simp) fun v T => ?_
    simp only [Expr.abstractAt]
    split
    · rename_i hy
      refine Esc.imp fun a => ?_
      simp only [upd, hy, ite_true] at a
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, a.1]
      exact ⟨rfl, a.2⟩
    · rename_i hy
      refine Esc.imp fun a => ?_
      simpa only [upd, hy, ite_false] using a
  | .sort _, _, _ | .const _ _, _, _ | .lit (.natVal _), _, _ =>
    ⟨fun _ _ h => h, fun _ h => h⟩
  | .app f a, σ, h => .app (tr_abs x p f σ h.1) (tr_abs x p a σ h.2)
  | .lam A b, σ, h => .lam (tr_abs x p A σ h.1) fun q => tr_abs x p b (q :: σ) h.2
  | .forallE A b, σ, h => .forallE (tr_abs x p A σ h.1) fun q => tr_abs x p b (q :: σ) h.2
  | .letE A a b, σ, h => .letE (tr_abs x p A σ h.1) (tr_abs x p a σ h.2.1) fun q => tr_abs x p b (q :: σ) h.2.2

/-! ## Level parameters -/

/-- The parameters `ps` read as `ns`, the others as `ℓ` reads them. -/
def ext : List Nat → List Nat → (Nat → Nat) → Nat → Nat
  | p :: ps, n :: ns, ℓ, q => if p = q then n else ext ps ns ℓ q
  | _, _, ℓ, q => ℓ q

theorem eval_lookup (ℓ : Nat → Nat) (q : Nat) : ∀ (ps : List Nat) (us : List Level),
    Level.eval ℓ ((Level.instParams.lookup ps us q).getD (.param q)) = ext ps (us.map (Level.eval ℓ)) ℓ q
  | [], _ => by simp [Level.instParams.lookup, ext, Level.eval]
  | p :: ps, [] => by simp [Level.instParams.lookup, ext, Level.eval]
  | p :: ps, u :: us => by
    simp only [Level.instParams.lookup, ext, List.map_cons]
    split
    · rfl
    · exact eval_lookup ℓ q ps us

theorem eval_instParams (ℓ : Nat → Nat) (ps : List Nat) (us : List Level) : ∀ u : Level,
    (u.instParams ps us).eval ℓ = u.eval (ext ps (us.map (Level.eval ℓ)) ℓ)
  | .zero => rfl
  | .succ u => by simp [Level.instParams, Level.eval, eval_instParams ℓ ps us u]
  | .max a b | .imax a b => by
    simp [Level.instParams, Level.eval, eval_instParams ℓ ps us a, eval_instParams ℓ ps us b]
  | .param n => eval_lookup ℓ n ps us

/-- Substituting levels in a term is reading its parameters at their values. -/
theorem sem_instLevels (ps : List Nat) (us : List Level) : ∀ e : Expr,
    sem M C ℓ ρ (e.instLevels ps us) = sem M C (ext ps (us.map (Level.eval ℓ)) ℓ) ρ e
  | .bvar _ | .fvar _ | .lit (.natVal _) => rfl
  | .proj s i e => by simp only [Expr.instLevels, sem, sem_instLevels ps us e]
  | .sort u => by simp only [Expr.instLevels, sem, eval_instParams]
  | .const c vs => by
    have : (vs.map (Level.instParams ps us)).map (Level.eval ℓ) =
        vs.map (Level.eval (ext ps (us.map (Level.eval ℓ)) ℓ)) := by
      rw [List.map_map]; exact List.map_congr_left fun u _ => eval_instParams ℓ ps us u
    simp only [Expr.instLevels, sem, this]
  | .app f a => by simp only [Expr.instLevels, sem, sem_instLevels ps us f, sem_instLevels ps us a]
  | .lam A b | .forallE A b => by simp only [Expr.instLevels, sem, sem_instLevels ps us A, sem_instLevels ps us b]
  | .letE A a b => by
    simp only [Expr.instLevels, sem, sem_instLevels ps us A, sem_instLevels ps us a, sem_instLevels ps us b]

/-- A denotation of a spine only needs one of its head. -/
theorem tr_mkApps {f f' : Expr} (h : ∀ v T, Den M C ℓ ρ f σ v T → Den M C ℓ ρ f' σ v T) : ∀ (as : List Expr) (v T : M.V),
    Den M C ℓ ρ (Expr.mkApps f as) σ v T → Den M C ℓ ρ (Expr.mkApps f' as) σ v T
  | [], v, T => h v T
  | a :: as, v, T => tr_mkApps (f := .app f a) (f' := .app f' a) (fun v T => Esc.imp fun x => by
      obtain ⟨A, B, fv, av, h1, h2⟩ := x
      exact ⟨A, B, fv, av, h _ _ h1, h2⟩) as v T

end Subst

end PanZk.ZkLean.KernelModel
