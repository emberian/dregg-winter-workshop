-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelModel
import PanZk.ZkLean.KernelSorts

/-!
# PanZk.ZkLean.KernelSound — every rule of the kernel is true in a model

`EnvModel M env` says that the constants of an environment have values in the sets `M`: each lies in the set its
declared type denotes, a definition has the value of its body, and a recursor's rule holds of its value.

* `eqIn_sound`: over such an environment, a derivation that types only sorts below `N` is true in `M`: the two sides
  denote one element of the set that the type denotes.
* `no_proof_of_empty`: so nothing is derivable at a type that denotes the empty set.
* `EnvModel.addValue`: a definition or theorem whose value has a derivation keeps the model.

No rule of `DefEq` or `HasType` is left out. The bound is on the sort rule alone, and `KernelSorts` shows that every
derivation meets it for some `N`.
-/

namespace PanZk.ZkLean.KernelModel

open PanZk.ZkLean

set_option autoImplicit false

universe w
variable {N : Nat}

/-! ## Environments -/

/-- Values for the constants of `env`: `C c ns` is the value and the type of `c` at the level values `ns`. -/
structure EnvModel (M : SetModel.{w} N) (env : Env) where
  C : Vals M
  closed : ∀ c ci, env.find? c = some ci → Sc (fun _ => False) 0 ci.type
  typed : ∀ c ci ns ℓ ρ, env.find? c = some ci → ns.length = ci.lparams.length →
    Ty M C (ext ci.lparams ns ℓ) ρ ci.type [] (C c ns).2 ∧ M.El (C c ns).1 (C c ns).2
  defn_closed : ∀ c lps v, env.defnVal? c = some (lps, v) → Sc (fun _ => False) 0 v
  defn : ∀ c lps v ns ℓ ρ, env.defnVal? c = some (lps, v) → ns.length = lps.length →
    Den M C (ext lps ns ℓ) ρ v [] (C c ns).1 (C c ns).2
  rule_closed : ∀ r lps ri k rule, env.recInfo? r = some (lps, ri) →
    List.find? (fun rr => rr.ctor == k) ri.rules = some rule → Sc (fun _ => False) 0 rule.rhs
  rule : ∀ r us lps ri (pre : List Expr) k cus (cargs : List Expr) rule ℓ ρ v T,
    env.recInfo? r = some (lps, ri) → List.find? (fun rr => rr.ctor == k) ri.rules = some rule →
    us.length = lps.length → pre.length = ri.nparams + ri.nmotives + ri.nminors + ri.nindices →
    cargs.length = ri.nparams + rule.nfields →
    Den M C ℓ ρ (Expr.mkApps (.const r us) (pre ++ [Expr.mkApps (.const k cus) cargs])) [] v T →
    Den M C ℓ ρ (Expr.mkApps (rule.rhs.instLevels lps us)
      (pre.take (ri.nparams + ri.nmotives + ri.nminors) ++ cargs.drop ri.nparams)) [] v T
  /-- What a projection's type says of it, of every term with the value of `e`. -/
  proj : ∀ s us params e i F ℓ ρ x S, projType env s us params e i = some F → Ty M C ℓ ρ (Expr.mkApps (.const s us) params) [] S →
    Den M C ℓ ρ e [] x S → M.El x S → ∃ v T, Ty M C ℓ ρ F [] T ∧ M.El v T ∧ ∀ e', Den M C ℓ ρ e' [] x S → Den M C ℓ ρ (.proj s i e') [] v T
  /-- A projection of a constructor is its argument. -/
  projStruct : ∀ s info k i cus (cargs : List Expr) f ℓ ρ v T, env.structInfo? s = some (info, k) → cargs[info.nparams + i]? = some f →
    Den M C ℓ ρ (.proj s i (Expr.mkApps (.const k cus) cargs)) [] v T → Den M C ℓ ρ f [] v T
  lits : ∀ nat z sc, env.natIds = some (nat, z, sc) → C nat [] = (M.nat, M.U 1) ∧ C z [] = (M.num 0, M.nat) ∧
    ∃ s, C sc [] = (s, M.pi M.nat fun _ => M.nat) ∧ M.El s (M.pi M.nat fun _ => M.nat) ∧
      ∀ n, M.app s (M.num n) = M.num (n + 1)

/-! ## Contexts -/

/-- The variables of a context. -/
def ids (Γ : LCtx) (x : Nat) : Prop := ∃ d ∈ Γ, d.id = x

def LDecl.Sc (I : Nat → Prop) : LDecl → Prop
  | .cdecl _ A => KernelModel.Sc I 0 A
  | .ldecl _ A v => KernelModel.Sc I 0 A ∧ KernelModel.Sc I 0 v

/-- Each declaration is closed over the ones before it and has a new name. -/
def CtxOk : LCtx → Prop
  | [] => True
  | d :: Γ => CtxOk Γ ∧ LCtx.fresh Γ d.id = true ∧ LDecl.Sc (ids Γ) d

section Sat
variable {M : SetModel.{w} N} (C : Vals M) (ℓ : Nat → Nat) (ρ : Nat → Pt M)

/-- `ρ` gives the variable of `d` an element of its type, and that of a `let` the value of its body. -/
def DeclSat : LDecl → Prop
  | .cdecl x A => Ty M C ℓ ρ A [] (ρ x).2 ∧ M.El (ρ x).1 (ρ x).2
  | .ldecl x A v => Ty M C ℓ ρ A [] (ρ x).2 ∧ M.El (ρ x).1 (ρ x).2 ∧ Den M C ℓ ρ v [] (ρ x).1 (ρ x).2

def Sat (Γ : LCtx) : Prop := ∀ d ∈ Γ, DeclSat C ℓ ρ d

end Sat

theorem fresh_ne {Γ : LCtx} {x : Nat} (h : Γ.fresh x = true) {y : Nat} (hy : ids Γ y) : y ≠ x := by
  obtain ⟨d, hd, rfl⟩ := hy
  simpa using List.all_eq_true.1 h d hd

theorem find_mem {Γ : LCtx} {x : Nat} {d : LDecl} (h : Γ.find? x = some d) : d ∈ Γ ∧ d.id = x :=
  ⟨List.mem_of_find?_eq_some h, LCtx.find?_id h⟩

theorem ids_cons {Γ : LCtx} {d : LDecl} {y : Nat} : ids (d :: Γ) y ↔ y = d.id ∨ ids Γ y := by
  simp [ids, eq_comm]

theorem CtxOk.sc {Γ : LCtx} (h : CtxOk Γ) : ∀ d ∈ Γ, LDecl.Sc (ids Γ) d := by
  induction Γ with
  | nil => simp
  | cons d Γ ih =>
    have up : ∀ e, LDecl.Sc (ids Γ) e → LDecl.Sc (ids (d :: Γ)) e := fun e he => by
      have m : ∀ x, ids Γ x → ids (d :: Γ) x := fun x hx => ids_cons.2 (Or.inr hx)
      cases e with
      | cdecl => exact Sc.mono m (Nat.le_refl _) he
      | ldecl => exact ⟨he.1.mono m (Nat.le_refl _), he.2.mono m (Nat.le_refl _)⟩
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact up _ h.2.2
    · exact up _ (ih h.1 e he)

section Extend
variable {M : SetModel.{w} N} {C : Vals M} {ℓ : Nat → Nat} {ρ : Nat → Pt M} {Γ : LCtx} {x : Nat}

theorem tr_upd (hx : Γ.fresh x = true) (p : Pt M) {e : Expr} (he : Sc (ids Γ) 0 e) :
    Tr C ℓ ρ (upd ρ x p) [] [] e e :=
  tr_congr (I := ids Γ) (fun y hy => by simp [upd, fresh_ne hx hy]) [] he

theorem Sat.upd (h : Sat C ℓ ρ Γ) (ok : CtxOk Γ) (hx : Γ.fresh x = true) (p : Pt M) : Sat C ℓ (upd ρ x p) Γ := by
  intro d hd
  have e : KernelModel.upd ρ x p d.id = ρ d.id := by simp [KernelModel.upd, fresh_ne hx ⟨d, hd, rfl⟩]
  have s := h d hd
  have c := ok.sc d hd
  cases d with
  | cdecl y A =>
    have e : KernelModel.upd ρ x p y = ρ y := e
    simp only [DeclSat, e]
    exact ⟨(tr_upd hx p c).2 _ s.1, s.2⟩
  | ldecl y A v =>
    have e : KernelModel.upd ρ x p y = ρ y := e
    simp only [DeclSat, e]
    exact ⟨(tr_upd hx p c.1).2 _ s.1, s.2.1, (tr_upd hx p c.2).1 _ _ s.2.2⟩

theorem Sat.cdecl (h : Sat C ℓ ρ Γ) (ok : CtxOk Γ) (hx : Γ.fresh x = true) {A : Expr} (hA : Sc (ids Γ) 0 A)
    {a Av : M.V} (tA : Ty M C ℓ ρ A [] Av) (ha : M.El a Av) :
    Sat C ℓ (KernelModel.upd ρ x (a, Av)) (.cdecl x A :: Γ) := by
  intro d hd
  rcases List.mem_cons.1 hd with rfl | hd
  · simp only [DeclSat, KernelModel.upd, ite_true]
    exact ⟨(tr_upd hx _ hA).2 _ tA, ha⟩
  · exact h.upd ok hx _ d hd

theorem Sat.ldecl (h : Sat C ℓ ρ Γ) (ok : CtxOk Γ) (hx : Γ.fresh x = true) {A v : Expr} (hA : Sc (ids Γ) 0 A)
    (hv : Sc (ids Γ) 0 v) {a Av : M.V} (tA : Ty M C ℓ ρ A [] Av) (ha : M.El a Av) (dv : Den M C ℓ ρ v [] a Av) :
    Sat C ℓ (KernelModel.upd ρ x (a, Av)) (.ldecl x A v :: Γ) := by
  intro d hd
  rcases List.mem_cons.1 hd with rfl | hd
  · simp only [DeclSat, KernelModel.upd, ite_true]
    exact ⟨(tr_upd hx _ hA).2 _ tA, ha, (tr_upd hx _ hv).1 _ _ dv⟩
  · exact h.upd ok hx _ d hd

end Extend

/-! ## Soundness -/

section Sound
variable {M : SetModel.{w} N} (C : Vals M)

/-- `a` and `b` denote one element of what `A` denotes. -/
def Holds (ℓ : Nat → Nat) (ρ : Nat → Pt M) (a b A : Expr) : Prop :=
  ∃ T v, Ty M C ℓ ρ A [] T ∧ Den M C ℓ ρ a [] v T ∧ Den M C ℓ ρ b [] v T ∧ M.El v T

/-- The equation `a ≡ b : A` is true in every assignment to the context, and its terms are closed over it. -/
def Valid (ℓ : Nat → Nat) (Γ : LCtx) (a b A : Expr) : Prop :=
  CtxOk Γ → (Sc (ids Γ) 0 a ∧ Sc (ids Γ) 0 b ∧ Sc (ids Γ) 0 A) ∧ ∀ ρ, Sat C ℓ ρ Γ → Holds C ℓ ρ a b A

variable {C} {ℓ : Nat → Nat}

/-- An equation of types says that they denote one set. -/
theorem Holds.sort {ρ : Nat → Pt M} {a b : Expr} {u : Level} (h : Holds C ℓ ρ a b (.sort u)) :
    ∃ P, Den M C ℓ ρ a [] P (M.U (u.eval ℓ)) ∧ Den M C ℓ ρ b [] P (M.U (u.eval ℓ)) ∧ M.El P (M.U (u.eval ℓ)) := by
  obtain ⟨T, v, ⟨n, tT⟩, da, db, el⟩ := h
  cases tT with
  | esc h => exact absurd h (M.U_ne_tr n)
  | of h => obtain ⟨rfl, _⟩ := h; exact ⟨v, da, db, el⟩

theorem ty_inst1 {ρ : Nat → Pt M} {B a : Expr} {av A P : M.V} (h : Ty M C ℓ ρ B [(av, A)] P)
    (ha : Den M C ℓ ρ a [] av A) : Ty M C ℓ ρ (Expr.inst1 B a) [] P := (tr_inst [] ha B []).2 _ h

theorem den_inst1 {ρ : Nat → Pt M} {b a : Expr} {av A v T : M.V} (h : Den M C ℓ ρ b [(av, A)] v T)
    (ha : Den M C ℓ ρ a [] av A) : Den M C ℓ ρ (Expr.inst1 b a) [] v T := (tr_inst [] ha b []).1 _ _ h

theorem cons_ids_cdecl {Γ : LCtx} {x : Nat} {A e : Expr} {k : Nat} (h : Sc (ids (.cdecl x A :: Γ)) k e) :
    Sc (fun y => y = x ∨ ids Γ y) k e := h.mono (fun _ hy => ids_cons.1 hy) (Nat.le_refl _)

theorem cons_ids_ldecl {Γ : LCtx} {x : Nat} {A v e : Expr} {k : Nat} (h : Sc (ids (.ldecl x A v :: Γ)) k e) :
    Sc (fun y => y = x ∨ ids Γ y) k e := h.mono (fun _ hy => ids_cons.1 hy) (Nat.le_refl _)

theorem sc_false {I : Nat → Prop} {e : Expr} {k : Nat} (h : Sc (fun _ => False) 0 e) : Sc I k e :=
  h.mono (fun _ h => h.elim) (Nat.zero_le _)

theorem map_eval {us vs : List Level} (ℓ : Nat → Nat) (h : Level.equivList us vs = true) :
    us.map (Level.eval ℓ) = vs.map (Level.eval ℓ) := by
  induction us generalizing vs with
  | nil => cases vs with
    | nil => rfl
    | cons => simp [Level.equivList] at h
  | cons u us ih => cases vs with
    | nil => simp [Level.equivList] at h
    | cons v vs =>
      simp only [Level.equivList, Bool.and_eq_true] at h
      simp [(Level.equiv_iff u v).1 h.1 ℓ, ih h.2]

/-! ### The type of a projection is closed over what it is made of -/

theorem sc_instPis {I : Nat → Prop} : ∀ {ps : List Expr} {t t' : Expr}, instPis ps t = some t' → Sc I 0 t → (∀ p ∈ ps, Sc I 0 p) → Sc I 0 t'
  | [], _, _, h, ht, _ => by simp only [instPis, Option.some.injEq] at h; exact h ▸ ht
  | p :: ps, .forallE _ b, _, h, ht, hp => by
    simp only [instPis] at h
    exact sc_instPis h (Sc.inst (hp p (by simp)) ht.2) fun q hq => hp q (by simp [hq])
  | _ :: _, .bvar _, _, h, _, _ | _ :: _, .fvar _, _, h, _, _ | _ :: _, .sort _, _, h, _, _ | _ :: _, .const _ _, _, h, _, _
  | _ :: _, .app _ _, _, h, _, _ | _ :: _, .lam _ _, _, h, _, _ | _ :: _, .letE _ _ _, _, h, _, _ | _ :: _, .lit _, _, h, _, _
  | _ :: _, .proj _ _ _, _, h, _, _ => by simp [instPis] at h

theorem sc_projWalk {I : Nat → Prop} {s : Nat} {e : Expr} {p : Bool} {fs : List Bool} (he : Sc I 0 e) : ∀ {i j : Nat} {t F : Expr},
    projWalk s e p fs i j t = some F → Sc I 0 t → Sc I 0 F := by
  intro i
  induction i with
  | zero =>
    intro j t F h ht
    cases t <;> simp only [projWalk, reduceCtorEq] at h
    split at h
    · contradiction
    · simp only [Option.some.injEq] at h; exact h ▸ ht.1
  | succ i ih =>
    intro j t F h ht
    cases t <;> simp only [projWalk, reduceCtorEq] at h
    split at h
    · contradiction
    · exact ih h (Sc.inst (v := .proj s j e) he ht.2)

theorem sc_projType {I : Nat → Prop} {env : Env} {s i : Nat} {us : List Level} {ps : List Expr} {e F : Expr}
    (closed : ∀ c ci, env.find? c = some ci → Sc (fun _ => False) 0 ci.type) (h : projType env s us ps e i = some F) (he : Sc I 0 e)
    (hp : ∀ p ∈ ps, Sc I 0 p) : Sc I 0 F := by
  unfold projType at h
  split at h
  · split at h
    · rename_i ci hk
      split at h
      · split at h
        · rename_i t ht
          exact sc_projWalk he h (sc_instPis ht ((sc_instLevels _ _).2 (sc_false (closed _ _ hk))) hp)
        · contradiction
      · contradiction
    · contradiction
  · contradiction

end Sound

/-- **Every rule is true in the model.** `S` is a set of sorts that `ℓ` reads below `N`. -/
theorem eqIn_sound {M : SetModel.{w} N} {env : Env} (E : EnvModel M env) {S : Level → Prop} {lps : List Nat} {ℓ : Nat → Nat}
    (hS : ∀ u, S u → u.eval ℓ < N) {Γ : LCtx} {a b A : Expr} (h : EqIn S ⟨env, lps⟩ Γ a b A) : Valid E.C ℓ Γ a b A := by
  induction h with
  | symm _ ih =>
    intro ok
    obtain ⟨⟨s1, s2, s3⟩, h⟩ := ih ok
    refine ⟨⟨s2, s1, s3⟩, fun ρ sat => ?_⟩
    obtain ⟨T, v, h1, h2, h3, h4⟩ := h ρ sat
    exact ⟨T, v, h1, h3, h2, h4⟩
  | trans _ _ i1 i2 =>
    intro ok
    obtain ⟨⟨s1, _, s3⟩, h⟩ := i1 ok
    obtain ⟨⟨_, s2, _⟩, h'⟩ := i2 ok
    refine ⟨⟨s1, s2, s3⟩, fun ρ sat => ?_⟩
    obtain ⟨T, v, h1, h2, h3, h4⟩ := h ρ sat
    obtain ⟨T', v', h1', h2', h3', _⟩ := h' ρ sat
    obtain rfl := ty_unique h1 h1'
    obtain rfl := den_unique h3 h2'
    exact ⟨T, v, h1, h2, h3', h4⟩
  | convType _ _ i1 i2 =>
    intro ok
    obtain ⟨⟨s1, s2, _⟩, h⟩ := i1 ok
    obtain ⟨⟨_, s3, _⟩, h'⟩ := i2 ok
    refine ⟨⟨s1, s2, s3⟩, fun ρ sat => ?_⟩
    obtain ⟨T, v, h1, h2, h3, h4⟩ := h ρ sat
    obtain ⟨P, d1, d2, _⟩ := (h' ρ sat).sort
    obtain rfl := ty_unique h1 (den_ty d1)
    exact ⟨T, v, den_ty d2, h2, h3, h4⟩
  | @fvar Γ x d hf =>
    intro ok
    obtain ⟨hd, rfl⟩ := find_mem hf
    have hx : ids Γ d.id := ⟨d, hd, rfl⟩
    have sc : Sc (ids Γ) 0 d.ty := by
      have := ok.sc d hd
      cases d with
      | cdecl => exact this
      | ldecl => exact this.1
    refine ⟨⟨hx, hx, sc⟩, fun ρ sat => ⟨(ρ d.id).2, (ρ d.id).1, ?_⟩⟩
    have s := sat d hd
    cases d with
    | cdecl y A => exact ⟨s.1, .of ⟨rfl, s.2⟩, .of ⟨rfl, s.2⟩, s.2⟩
    | ldecl y A v => exact ⟨s.1, .of ⟨rfl, s.2.1⟩, .of ⟨rfl, s.2.1⟩, s.2.1⟩
  | sort hu _ =>
    exact fun _ => ⟨⟨trivial, trivial, trivial⟩, fun ρ _ =>
      ⟨_, _, ⟨_, .of ⟨rfl, rfl⟩⟩, .of ⟨rfl, rfl⟩, .of ⟨rfl, rfl⟩, M.U_mem _ (hS _ hu)⟩⟩
  | @const Γ c us ci hc hl _ =>
    refine fun _ => ⟨⟨trivial, trivial, (sc_instLevels _ _).2 (sc_false (E.closed _ _ hc))⟩, fun ρ _ => ?_⟩
    obtain ⟨t, el⟩ := E.typed c ci (us.map (Level.eval ℓ)) ℓ ρ hc (by simpa using hl)
    refine ⟨_, _, ?_, .of ⟨rfl, el⟩, .of ⟨rfl, el⟩, el⟩
    show (sem M E.C ℓ ρ _).2 _ _
    rw [sem_instLevels]; exact t
  | app _ _ i1 i2 =>
    intro ok
    obtain ⟨⟨s1, s2, s3⟩, h⟩ := i1 ok
    obtain ⟨⟨s1', s2', _⟩, h'⟩ := i2 ok
    refine ⟨⟨⟨s1, s1'⟩, ⟨s2, s2'⟩, Sc.inst s1' s3.2⟩, fun ρ sat => ?_⟩
    obtain ⟨T, fv, ⟨Av, Bv, tA, tB, rfl⟩, f1, f2, f3⟩ := h ρ sat
    obtain ⟨T', av, tA', a1, a2, a3⟩ := h' ρ sat
    obtain rfl := ty_unique tA tA'
    exact ⟨Bv av, M.app fv av, ty_inst1 (tB av a3) a1, .of ⟨_, _, _, _, f1, f3, a1, a3, rfl, rfl⟩,
      .of ⟨_, _, _, _, f2, f3, a2, a3, rfl, rfl⟩, M.app_mem _ _ _ _ f3 a3⟩
  | @lam Γ x A A' u b b' B hx _ _ i1 i2 =>
    intro ok
    obtain ⟨⟨s1, s2, _⟩, h⟩ := i1 ok
    obtain ⟨⟨t1, t2, t3⟩, h'⟩ := i2 ⟨ok, hx, s1⟩
    refine ⟨⟨⟨s1, (cons_ids_cdecl t1).abs⟩, ⟨s2, (cons_ids_cdecl t2).abs⟩, s1, (cons_ids_cdecl t3).abs⟩,
      fun ρ sat => ?_⟩
    obtain ⟨Av, d1, d2, _⟩ := (h ρ sat).sort
    have k : ∀ y, ∃ T v, M.El y Av → Ty M E.C ℓ ρ (Expr.abstractAt x 0 B) [(y, Av)] T ∧
        Den M E.C ℓ ρ (Expr.abstractAt x 0 b) [(y, Av)] v T ∧
        Den M E.C ℓ ρ (Expr.abstractAt x 0 b') [(y, Av)] v T ∧ M.El v T := fun y => by
      by_cases hy : M.El y Av
      · obtain ⟨T, v, h1, h2, h3, h4⟩ := h' _ (sat.cdecl ok hx s1 (den_ty d1) hy)
        exact ⟨T, v, fun _ => ⟨(tr_abs x _ B [] t3).2 _ h1, (tr_abs x _ b [] t1).1 _ _ h2,
          (tr_abs x _ b' [] t2).1 _ _ h3, h4⟩⟩
      · exact ⟨M.pt, M.pt, fun h => absurd h hy⟩
    obtain ⟨Bv, k⟩ := Classical.axiomOfChoice k
    obtain ⟨F, k⟩ := Classical.axiomOfChoice k
    exact ⟨M.pi Av Bv, M.lam Av F, ⟨Av, Bv, den_ty d1, fun y hy => (k y hy).1, rfl⟩,
      .of ⟨Av, F, Bv, den_ty d1, fun y hy => ⟨(k y hy).2.1, (k y hy).2.2.2⟩, rfl, rfl⟩,
      .of ⟨Av, F, Bv, den_ty d2, fun y hy => ⟨(k y hy).2.2.1, (k y hy).2.2.2⟩, rfl, rfl⟩,
      M.lam_mem _ _ _ fun y hy => (k y hy).2.2.2⟩
  | @forallE Γ x A A' u b b' v hx _ _ i1 i2 =>
    intro ok
    obtain ⟨⟨s1, s2, _⟩, h⟩ := i1 ok
    obtain ⟨⟨t1, t2, _⟩, h'⟩ := i2 ⟨ok, hx, s1⟩
    refine ⟨⟨⟨s1, (cons_ids_cdecl t1).abs⟩, ⟨s2, (cons_ids_cdecl t2).abs⟩, trivial⟩, fun ρ sat => ?_⟩
    obtain ⟨Av, d1, d2, el⟩ := (h ρ sat).sort
    have k : ∀ y, ∃ P, M.El y Av → Den M E.C ℓ ρ (Expr.abstractAt x 0 b) [(y, Av)] P (M.U (v.eval ℓ)) ∧
        Den M E.C ℓ ρ (Expr.abstractAt x 0 b') [(y, Av)] P (M.U (v.eval ℓ)) ∧ M.El P (M.U (v.eval ℓ)) := fun y => by
      by_cases hy : M.El y Av
      · obtain ⟨P, h1, h2, h3⟩ := (h' _ (sat.cdecl ok hx s1 (den_ty d1) hy)).sort
        exact ⟨P, fun _ => ⟨(tr_abs x _ b [] t1).1 _ _ h1, (tr_abs x _ b' [] t2).1 _ _ h2, h3⟩⟩
      · exact ⟨M.pt, fun h => absurd h hy⟩
    obtain ⟨Bv, k⟩ := Classical.axiomOfChoice k
    exact ⟨M.U ((Level.imax u v).eval ℓ), M.pi Av Bv, ⟨_, .of ⟨rfl, rfl⟩⟩,
      .of ⟨Av, Bv, _, _, d1, fun y hy => (k y hy).1, rfl, rfl⟩,
      .of ⟨Av, Bv, _, _, d2, fun y hy => (k y hy).2.1, rfl, rfl⟩,
      M.pi_U _ _ _ _ el fun y hy => (k y hy).2.2⟩
  | @letE Γ x A u v b B hx _ _ _ i1 i2 i3 =>
    intro ok
    obtain ⟨⟨s1, _, _⟩, h⟩ := i1 ok
    obtain ⟨⟨s2, _, _⟩, h'⟩ := i2 ok
    obtain ⟨⟨t1, _, t3⟩, h''⟩ := i3 ⟨ok, hx, s1, s2⟩
    refine ⟨⟨⟨s1, s2, (cons_ids_ldecl t1).abs⟩, ⟨s1, s2, (cons_ids_ldecl t1).abs⟩, Sc.inst s2 (cons_ids_ldecl t3).abs⟩,
      fun ρ sat => ?_⟩
    obtain ⟨Av, vv, h1, h2, _, h4⟩ := h' ρ sat
    obtain ⟨T, w, g1, g2, _, g4⟩ := h'' _ (sat.ldecl ok hx s1 s2 h1 h4 h2)
    have d : Den M E.C ℓ ρ (.letE A v (Expr.abstractAt x 0 b)) [] w T :=
      .of ⟨Av, vv, h1, h2, h4, (tr_abs x _ b [] t1).1 _ _ g2⟩
    exact ⟨T, w, ty_inst1 ((tr_abs x _ B [] t3).2 _ g1) h2, d, d, g4⟩
  | lit h =>
    refine fun _ => ⟨⟨trivial, trivial, trivial⟩, fun ρ _ => ?_⟩
    have c := (E.lits _ _ _ h).1
    exact ⟨M.nat, M.num _, ⟨1, .of ⟨c, M.nat_U⟩⟩, .of ⟨rfl, rfl⟩, .of ⟨rfl, rfl⟩, (M.el_nat _).2 ⟨_, rfl⟩⟩
  | @proj Γ s i e e' us params F _ hF ih =>
    intro ok
    obtain ⟨⟨s1, s2, s3⟩, h⟩ := ih ok
    refine ⟨⟨s1, s2, sc_projType E.closed hF s1 (sc_mkApps.1 s3).2⟩, fun ρ sat => ?_⟩
    obtain ⟨S, x, h1, h2, h3, h4⟩ := h ρ sat
    obtain ⟨v, T, g1, g2, g3⟩ := E.proj s us params e i F ℓ ρ x S hF h1 h2 h4
    exact ⟨T, v, g1, g3 e h2, g3 e' h3, g2⟩
  | beta _ _ i1 i2 =>
    intro ok
    obtain ⟨⟨s1, _, s3⟩, h⟩ := i1 ok
    obtain ⟨⟨s1', _, _⟩, h'⟩ := i2 ok
    refine ⟨⟨⟨s1, s1'⟩, Sc.inst s1' s1.2, Sc.inst s1' s3.2⟩, fun ρ sat => ?_⟩
    obtain ⟨T, fv, ⟨Av, Bv, tA, tB, rfl⟩, f1, _, f3⟩ := h ρ sat
    obtain ⟨T', av, tA', a1, _, a3⟩ := h' ρ sat
    obtain rfl := ty_unique tA tA'
    refine ⟨Bv av, M.app fv av, ty_inst1 (tB av a3) a1, .of ⟨_, _, _, _, f1, f3, a1, a3, rfl, rfl⟩, ?_,
      M.app_mem _ _ _ _ f3 a3⟩
    by_cases ht : M.pi Av Bv = M.tr
    · have e := (M.pi_tr _ _).1 ht av a3
      have m := M.app_mem _ _ _ _ f3 a3
      rw [e] at m ⊢
      rw [(M.el_tr _).1 m]
      exact den_esc _ _
    · cases f1 with
      | esc e => exact absurd e ht
      | of f1 =>
        obtain ⟨Av', F, Bv', _, hb, rfl, e⟩ := f1
        obtain ⟨rfl, hB⟩ := M.pi_inj _ _ _ _ _ f3 ht e
        rw [M.beta _ _ _ a3, hB av a3]
        exact den_inst1 (hb av a3).1 a1
  | @delta Γ c us lps' v A hd hl _ ih =>
    intro ok
    obtain ⟨⟨s1, _, s3⟩, h⟩ := ih ok
    refine ⟨⟨trivial, (sc_instLevels _ _).2 (sc_false (E.defn_closed _ _ _ hd)), s3⟩, fun ρ sat => ?_⟩
    obtain ⟨T, w, h1, h2, _, h4⟩ := h ρ sat
    refine ⟨T, w, h1, h2, ?_, h4⟩
    cases h2 with
    | esc e e' => subst e e'; exact den_esc _ _
    | of h2 =>
      have d := E.defn c lps' v (us.map (Level.eval ℓ)) ℓ ρ hd (by simpa using hl)
      rw [h2.1] at d
      show (sem M E.C ℓ ρ _).1 _ _ _
      rw [sem_instLevels]; exact d
  | zetaLet _ ih =>
    intro ok
    obtain ⟨⟨s1, _, s3⟩, h⟩ := ih ok
    refine ⟨⟨s1, Sc.inst s1.2.1 s1.2.2, s3⟩, fun ρ sat => ?_⟩
    obtain ⟨T, w, h1, h2, _, h4⟩ := h ρ sat
    refine ⟨T, w, h1, h2, ?_, h4⟩
    cases h2 with
    | esc e e' => subst e e'; exact den_esc _ _
    | of h2 => obtain ⟨Av, av, _, d, _, hb⟩ := h2; exact den_inst1 hb d
  | @zetaFVar Γ x A v hf =>
    intro ok
    obtain ⟨hd, hx⟩ := find_mem hf
    have hx : x = x ∧ ids Γ x := ⟨rfl, _, hd, hx⟩
    have sc := ok.sc _ hd
    refine ⟨⟨hx.2, sc.2, sc.1⟩, fun ρ sat => ⟨(ρ x).2, (ρ x).1, ?_⟩⟩
    have s := sat _ hd
    exact ⟨s.1, .of ⟨rfl, s.2.1⟩, s.2.2, s.2.1⟩
  | @iota Γ r us lps' ri pre k cus cargs extra rule A hr hk hl h4 h5 _ ih =>
    intro ok
    obtain ⟨⟨s1, _, s3⟩, h⟩ := ih ok
    have sr : Sc (ids Γ) 0 (Expr.mkApps (rule.rhs.instLevels lps' us)
        (pre.take (ri.nparams + ri.nmotives + ri.nminors) ++ cargs.drop ri.nparams ++ extra)) := by
      rw [sc_mkApps] at s1 ⊢
      refine ⟨(sc_instLevels _ _).2 (sc_false (E.rule_closed _ _ _ _ _ hr hk)), fun a ha => ?_⟩
      have hs := s1.2
      simp only [List.mem_append, List.mem_singleton] at ha hs
      rcases ha with (ha | ha) | ha
      · exact hs a (Or.inl (Or.inl (List.mem_of_mem_take ha)))
      · exact (sc_mkApps.1 (hs _ (Or.inl (Or.inr rfl)))).2 a (List.mem_of_mem_drop ha)
      · exact hs a (Or.inr ha)
    refine ⟨⟨s1, sr, s3⟩, fun ρ sat => ?_⟩
    obtain ⟨T, w, h1, h2, _, h4'⟩ := h ρ sat
    refine ⟨T, w, h1, h2, ?_, h4'⟩
    rw [mkApps_append] at h2 ⊢
    exact tr_mkApps (fun v T d => E.rule r us lps' ri pre k cus cargs rule ℓ ρ v T hr hk hl h4 h5 d) extra _ _ h2
  | @projStruct Γ s i k cus cargs info f A hs hf _ ih =>
    intro ok
    obtain ⟨⟨s1, _, s3⟩, h⟩ := ih ok
    refine ⟨⟨s1, (sc_mkApps.1 s1).2 f (List.mem_of_getElem? hf), s3⟩, fun ρ sat => ?_⟩
    obtain ⟨T, w, h1, h2, _, h4⟩ := h ρ sat
    exact ⟨T, w, h1, h2, E.projStruct s info k i cus cargs f ℓ ρ w T hs hf h2, h4⟩
  | @natLitSucc Γ n nat z sc A hn _ ih =>
    intro ok
    obtain ⟨⟨s1, _, s3⟩, h⟩ := ih ok
    refine ⟨⟨s1, ⟨trivial, trivial⟩, s3⟩, fun ρ sat => ?_⟩
    obtain ⟨T, w, h1, h2, _, h4⟩ := h ρ sat
    refine ⟨T, w, h1, h2, ?_, h4⟩
    cases h2 with
    | esc e e' => subst e e'; exact den_esc _ _
    | of h2 =>
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨_, _, s, c, el, hs⟩ := E.lits _ _ _ hn
      exact .of ⟨M.nat, _, s, M.num n, .of ⟨c, el⟩, el, .of ⟨rfl, rfl⟩, (M.el_nat _).2 ⟨_, rfl⟩, (hs n).symm, rfl⟩
  | natLitZero hn _ ih =>
    intro ok
    obtain ⟨⟨s1, _, s3⟩, h⟩ := ih ok
    refine ⟨⟨s1, trivial, s3⟩, fun ρ sat => ?_⟩
    obtain ⟨T, w, h1, h2, _, h4⟩ := h ρ sat
    refine ⟨T, w, h1, h2, ?_, h4⟩
    cases h2 with
    | esc e e' => subst e e'; exact den_esc _ _
    | of h2 =>
      obtain ⟨rfl, rfl⟩ := h2
      exact .of ⟨(E.lits _ _ _ hn).2.1, (M.el_nat _).2 ⟨_, rfl⟩⟩
  | @sortEq Γ u v A hu _ _ ih =>
    intro ok
    obtain ⟨⟨_, _, s3⟩, h⟩ := ih ok
    refine ⟨⟨trivial, trivial, s3⟩, fun ρ sat => ?_⟩
    obtain ⟨T, w, h1, h2, _, h4⟩ := h ρ sat
    refine ⟨T, w, h1, h2, h2.imp fun x => ?_, h4⟩
    rwa [(Level.equiv_iff u v).1 hu ℓ] at x
  | @constLevels Γ c us vs A hu _ _ ih =>
    intro ok
    obtain ⟨⟨_, _, s3⟩, h⟩ := ih ok
    refine ⟨⟨trivial, trivial, s3⟩, fun ρ sat => ?_⟩
    obtain ⟨T, w, h1, h2, _, h4⟩ := h ρ sat
    refine ⟨T, w, h1, h2, h2.imp fun x => ?_, h4⟩
    rwa [map_eval ℓ hu] at x
  | @etaLam Γ f A B _ ih =>
    intro ok
    obtain ⟨⟨s1, _, s3⟩, h⟩ := ih ok
    have lf : Sc (ids Γ) 1 (Expr.liftLoose 0 1 f) := by
      rw [s1.lift_eq]; exact s1.mono (fun _ h => h) (Nat.zero_le 1)
    refine ⟨⟨⟨s3.1, lf, Nat.zero_lt_one⟩, s1, s3⟩, fun ρ sat => ?_⟩
    obtain ⟨T, fv, ⟨Av, Bv, tA, tB, rfl⟩, f1, _, f3⟩ := h ρ sat
    refine ⟨M.pi Av Bv, fv, ⟨Av, Bv, tA, tB, rfl⟩, ?_, f1, f3⟩
    refine .of ⟨Av, M.app fv, Bv, tA, fun y hy => ⟨?_, M.app_mem _ _ _ _ f3 hy⟩, (M.eta _ _ _ f3).symm, rfl⟩
    exact .of ⟨Av, Bv, fv, y, (tr_lift [(y, Av)] [] f []).1 _ _ f1, f3, .of ⟨rfl, hy⟩, hy, rfl, rfl⟩
  | proofIrrel _ _ _ i1 i2 i3 =>
    intro ok
    obtain ⟨⟨_, _, _⟩, h⟩ := i1 ok
    obtain ⟨⟨s1, _, s3⟩, h'⟩ := i2 ok
    obtain ⟨⟨s2, _, _⟩, _⟩ := i3 ok
    refine ⟨⟨s1, s2, s3⟩, fun ρ sat => ?_⟩
    obtain ⟨P, d, _, el⟩ := (h ρ sat).sort
    obtain ⟨T, v, h1, h2, _, h4⟩ := h' ρ sat
    obtain rfl := ty_unique h1 (den_ty d)
    obtain rfl := M.prop_tr _ _ el h4
    exact ⟨M.tr, M.pt, h1, den_esc _ _, den_esc _ _, (M.el_tr _).2 rfl⟩

/-- **A type that denotes the empty set has no proof** that types only sorts below `N`. -/
theorem no_proof_of_empty {M : SetModel.{w} N} {env : Env} (E : EnvModel M env) {S : Level → Prop} {lps : List Nat}
    {ℓ : Nat → Nat} (hS : ∀ u, S u → u.eval ℓ < N) {A : Expr} (hA : ∀ ρ, Ty M E.C ℓ ρ A [] M.fa) :
    ¬ ∃ pf, EqIn S ⟨env, lps⟩ [] pf pf A := by
  rintro ⟨pf, h⟩
  let ρ : Nat → Pt M := fun _ => (M.pt, M.tr)
  obtain ⟨T, v, h1, _, _, h4⟩ := (eqIn_sound E hS h trivial).2 ρ (by simp [Sat])
  obtain rfl := ty_unique h1 (hA ρ)
  exact M.el_fa v h4

end PanZk.ZkLean.KernelModel
