/-
# PanZk.ZkLean.ConvCert — certificate-guided conversion and type inference

The checker performs no search. The untrusted prover supplies a certificate tree: a `ConvCert`
derives one equation `a ≡ b`, a `TyCert` derives one judgement `e : A`. The checker
(`checkConv`, `checkTy`) recomputes the equation or judgement from the certificate bottom-up,
checking each step's side conditions, by structural recursion on the certificate. There is no
fuel and no reduction strategy: every `β`, `δ`, `ζ`, `ι` step the derivation uses is named in the
certificate.

Binders are opened with explicit local declarations: `cdecl x A` for a `λ`/`Π` variable and
`ldecl x A v` for a `let` variable, so `x` unfolds to `v` (`zetaFVar`) under the `let` that
introduced it.

The specification is the declarative judgement pair `DefEq` / `HasType` (one constructor per
rule); `checkConv_sound` and `checkTy_sound` prove that whatever the checker accepts is derivable.
The conversion rule `HasType.conv` is untyped (as in Lean's kernel, the target type is not
re-checked); `etaLam` and `proofIrrel` carry typing premises. Iota uses the recursor rules stored
in the environment, which only `synthBlock` produces.
-/
import PanZk.ZkLean.InductiveSynth

namespace PanZk.ZkLean

set_option autoImplicit false

/-! ## Local contexts -/

inductive LDecl where
  | cdecl (x : Nat) (ty : Expr)
  | ldecl (x : Nat) (ty val : Expr)
  deriving DecidableEq, Repr, Inhabited

def LDecl.id : LDecl → Nat
  | .cdecl x _ | .ldecl x _ _ => x

def LDecl.ty : LDecl → Expr
  | .cdecl _ t | .ldecl _ t _ => t

/-- Newest declaration first. -/
abbrev LCtx := List LDecl

def LCtx.find? (Γ : LCtx) (x : Nat) : Option LDecl := List.find? (fun d => d.id == x) Γ

def LCtx.fresh (Γ : LCtx) (x : Nat) : Bool := List.all Γ (fun d => d.id != x)

/-- The static part of a typing problem: environment and universe parameters in scope. -/
structure TCtx where
  env : Env
  lps : List Nat
  deriving DecidableEq, Repr, Inhabited

/-! ## Projections -/

/-- Instantiate the leading `Π`s of `t` with `args`. -/
def instPis : List Expr → Expr → Option Expr
  | [], t => some t
  | a :: as, .forallE _ b => instPis as (Expr.inst1 b a)
  | _ :: _, _ => none

/-- Walk the constructor's field telescope to field `i`, instantiating each earlier field `j`
with `proj s j e`. In a structure that may be a proposition, a data field may neither be
projected nor have later fields depend on it. -/
def projWalk (s : Nat) (e : Expr) (maybeProp : Bool) (fieldProp : List Bool) :
    Nat → Nat → Expr → Option Expr
  | 0, j, .forallE dom _ =>
    if maybeProp && fieldProp[j]? != some true then none else some dom
  | i + 1, j, .forallE _ body =>
    if maybeProp && decide (0 < body.bvarRange) && fieldProp[j]? != some true then none
    else projWalk s e maybeProp fieldProp i (j + 1) (Expr.inst1 body (.proj s j e))
  | _, _, _ => none

/-- The type of `proj s i e` when `e : s us params`. -/
def projType (env : Env) (s : Nat) (us : List Level) (params : List Expr) (e : Expr) (i : Nat) :
    Option Expr :=
  match env.structInfo? s with
  | some (info, k) =>
    match env.find? k with
    | some ci =>
      if us.length = ci.lparams.length ∧ params.length = info.nparams then
        match instPis params (ci.type.instLevels ci.lparams us) with
        | some t => projWalk s e (!Level.isNeverZero info.resultLevel) info.fieldProp i 0 t
        | none => none
      else none
    | none => none
  | none => none

/-! ## Certificates -/

mutual
/-- A derivation of `a ≡ b`. -/
inductive ConvCert where
  | refl (e : Expr)
  | symm (c : ConvCert)
  | trans (c₁ c₂ : ConvCert)
  | beta (ty body arg : Expr)
  | delta (c : Nat) (us : List Level)
  | zetaLet (ty val body : Expr)
  | zetaFVar (x : Nat)
  /-- `rec us pre (ctor cus cargs) extra`, with `pre` = params, motives, minors, indices and
  `cargs` = the constructor's params and fields. -/
  | iota (r : Nat) (us : List Level) (pre : List Expr) (ctor : Nat) (cus : List Level)
      (cargs : List Expr) (extra : List Expr)
  | projStruct (s i : Nat) (ctor : Nat) (cus : List Level) (cargs : List Expr)
  | natLitSucc (n : Nat)
  | natLitZero
  | sortEq (u v : Level)
  | constLevels (c : Nat) (us vs : List Level)
  | congApp (c₁ c₂ : ConvCert)
  | congLam (x : Nat) (c₁ c₂ : ConvCert)
  | congForall (x : Nat) (c₁ c₂ : ConvCert)
  | congProj (s i : Nat) (c : ConvCert)
  /-- `fun (x : A) => f x ≡ f` for `f : Π (x : A), B`. -/
  | etaLam (cf : TyCert) (cpi : ConvCert)
  /-- `p ≡ q` for `p q : P` and `P : Prop`. -/
  | proofIrrel (cp cq cP : TyCert) (cs : ConvCert)
  deriving Repr, Inhabited

/-- A derivation of `e : A`. -/
inductive TyCert where
  | fvar (x : Nat)
  | sort (u : Level)
  | const (c : Nat) (us : List Level)
  | app (cf : TyCert) (cpi : ConvCert) (ca : TyCert) (cdom : ConvCert)
  | lam (x : Nat) (cA : TyCert) (cs : ConvCert) (cb : TyCert)
  | forallE (x : Nat) (cA : TyCert) (cs : ConvCert) (cB : TyCert) (cs₂ : ConvCert)
  | letE (x : Nat) (cA : TyCert) (cs : ConvCert) (cv : TyCert) (cvA : ConvCert) (cb : TyCert)
  | lit (n : Nat)
  | proj (s i : Nat) (ce : TyCert) (cs : ConvCert)
  | conv (c : TyCert) (cc : ConvCert)
  deriving Repr, Inhabited
end

/-! ## Specification -/

mutual
inductive DefEq (T : TCtx) : LCtx → Expr → Expr → Prop where
  | refl {Γ e} : DefEq T Γ e e
  | symm {Γ a b} : DefEq T Γ a b → DefEq T Γ b a
  | trans {Γ a b c} : DefEq T Γ a b → DefEq T Γ b c → DefEq T Γ a c
  | beta {Γ ty b a} : DefEq T Γ (.app (.lam ty b) a) (Expr.inst1 b a)
  | delta {Γ c us lps v} : T.env.defnVal? c = some (lps, v) → us.length = lps.length →
      DefEq T Γ (.const c us) (v.instLevels lps us)
  | zetaLet {Γ ty v b} : DefEq T Γ (.letE ty v b) (Expr.inst1 b v)
  | zetaFVar {Γ x ty v} : Γ.find? x = some (.ldecl x ty v) → DefEq T Γ (.fvar x) v
  | iota {Γ r us lps ri pre k cus cargs extra rule} :
      T.env.recInfo? r = some (lps, ri) → List.find? (fun rr => rr.ctor == k) ri.rules = some rule →
      us.length = lps.length → pre.length = ri.nparams + ri.nmotives + ri.nminors + ri.nindices →
      cargs.length = ri.nparams + rule.nfields →
      DefEq T Γ (Expr.mkApps (.const r us) (pre ++ [Expr.mkApps (.const k cus) cargs] ++ extra))
        (Expr.mkApps (rule.rhs.instLevels lps us)
          (pre.take (ri.nparams + ri.nmotives + ri.nminors) ++ cargs.drop ri.nparams ++ extra))
  | projStruct {Γ s i k cus cargs info f} : T.env.structInfo? s = some (info, k) →
      cargs[info.nparams + i]? = some f →
      DefEq T Γ (.proj s i (Expr.mkApps (.const k cus) cargs)) f
  | natLitSucc {Γ n nat z sc} : T.env.natIds = some (nat, z, sc) →
      DefEq T Γ (.lit (.natVal (n + 1))) (.app (.const sc []) (.lit (.natVal n)))
  | natLitZero {Γ nat z sc} : T.env.natIds = some (nat, z, sc) →
      DefEq T Γ (.lit (.natVal 0)) (.const z [])
  | sortEq {Γ u v} : Level.equiv u v = true → DefEq T Γ (.sort u) (.sort v)
  | constLevels {Γ c us vs} : Level.equivList us vs = true → DefEq T Γ (.const c us) (.const c vs)
  | congApp {Γ f f' a a'} : DefEq T Γ f f' → DefEq T Γ a a' → DefEq T Γ (.app f a) (.app f' a')
  | congLam {Γ x A A' b b'} : Γ.fresh x = true → DefEq T Γ A A' → DefEq T (.cdecl x A :: Γ) b b' →
      DefEq T Γ (.lam A (Expr.abstractAt x 0 b)) (.lam A' (Expr.abstractAt x 0 b'))
  | congForall {Γ x A A' b b'} : Γ.fresh x = true → DefEq T Γ A A' →
      DefEq T (.cdecl x A :: Γ) b b' →
      DefEq T Γ (.forallE A (Expr.abstractAt x 0 b)) (.forallE A' (Expr.abstractAt x 0 b'))
  | congProj {Γ s i e e'} : DefEq T Γ e e' → DefEq T Γ (.proj s i e) (.proj s i e')
  | etaLam {Γ f A B} : HasType T Γ f (.forallE A B) →
      DefEq T Γ (.lam A (.app (Expr.liftLoose 0 1 f) (.bvar 0))) f
  | proofIrrel {Γ p q P} : HasType T Γ P (.sort .zero) → HasType T Γ p P → HasType T Γ q P →
      DefEq T Γ p q

inductive HasType (T : TCtx) : LCtx → Expr → Expr → Prop where
  | fvar {Γ x d} : Γ.find? x = some d → HasType T Γ (.fvar x) d.ty
  | sort {Γ u} : u.paramsIn T.lps = true → HasType T Γ (.sort u) (.sort (.succ u))
  | const {Γ c us ci} : T.env.find? c = some ci → us.length = ci.lparams.length →
      us.all (Level.paramsIn T.lps) = true →
      HasType T Γ (.const c us) (ci.type.instLevels ci.lparams us)
  | app {Γ f a A B} : HasType T Γ f (.forallE A B) → HasType T Γ a A →
      HasType T Γ (.app f a) (Expr.inst1 B a)
  | lam {Γ x A u b B} : Γ.fresh x = true → HasType T Γ A (.sort u) →
      HasType T (.cdecl x A :: Γ) b B →
      HasType T Γ (.lam A (Expr.abstractAt x 0 b)) (.forallE A (Expr.abstractAt x 0 B))
  | forallE {Γ x A u B v} : Γ.fresh x = true → HasType T Γ A (.sort u) →
      HasType T (.cdecl x A :: Γ) B (.sort v) →
      HasType T Γ (.forallE A (Expr.abstractAt x 0 B)) (.sort (.imax u v))
  | letE {Γ x A u v b B} : Γ.fresh x = true → HasType T Γ A (.sort u) → HasType T Γ v A →
      HasType T (.ldecl x A v :: Γ) b B →
      HasType T Γ (.letE A v (Expr.abstractAt x 0 b)) (Expr.inst1 (Expr.abstractAt x 0 B) v)
  | lit {Γ n nat z sc} : T.env.natIds = some (nat, z, sc) →
      HasType T Γ (.lit (.natVal n)) (.const nat [])
  | proj {Γ s i e us params F} : HasType T Γ e (Expr.mkApps (.const s us) params) →
      projType T.env s us params e i = some F → HasType T Γ (.proj s i e) F
  | conv {Γ e A B} : HasType T Γ e A → DefEq T Γ A B → HasType T Γ e B
end

/-! ## The checker -/

mutual
def checkConv (T : TCtx) (Γ : LCtx) : ConvCert → Option (Expr × Expr)
  | .refl e => some (e, e)
  | .symm c => (checkConv T Γ c).map (fun p => (p.2, p.1))
  | .trans c₁ c₂ => do
    let p ← checkConv T Γ c₁
    let q ← checkConv T Γ c₂
    if p.2 = q.1 then some (p.1, q.2) else none
  | .beta ty b a => some (.app (.lam ty b) a, Expr.inst1 b a)
  | .delta c us =>
    match T.env.defnVal? c with
    | some (lps, v) => if us.length = lps.length then some (.const c us, v.instLevels lps us) else none
    | none => none
  | .zetaLet ty v b => some (.letE ty v b, Expr.inst1 b v)
  | .zetaFVar x =>
    match Γ.find? x with
    | some (.ldecl y _ v) => if y = x then some (.fvar x, v) else none
    | _ => none
  | .iota r us pre k cus cargs extra =>
    match T.env.recInfo? r with
    | some (lps, ri) =>
      match List.find? (fun rr => rr.ctor == k) ri.rules with
      | some rule =>
        if us.length = lps.length ∧ pre.length = ri.nparams + ri.nmotives + ri.nminors + ri.nindices ∧
            cargs.length = ri.nparams + rule.nfields then
          some (Expr.mkApps (.const r us) (pre ++ [Expr.mkApps (.const k cus) cargs] ++ extra),
            Expr.mkApps (rule.rhs.instLevels lps us)
              (pre.take (ri.nparams + ri.nmotives + ri.nminors) ++ cargs.drop ri.nparams ++ extra))
        else none
      | none => none
    | none => none
  | .projStruct s i k cus cargs =>
    match T.env.structInfo? s with
    | some (info, k') =>
      if k' = k then
        match cargs[info.nparams + i]? with
        | some f => some (.proj s i (Expr.mkApps (.const k cus) cargs), f)
        | none => none
      else none
    | none => none
  | .natLitSucc n =>
    match T.env.natIds with
    | some (_, _, sc) => some (.lit (.natVal (n + 1)), .app (.const sc []) (.lit (.natVal n)))
    | none => none
  | .natLitZero =>
    match T.env.natIds with
    | some (_, z, _) => some (.lit (.natVal 0), .const z [])
    | none => none
  | .sortEq u v => if Level.equiv u v = true then some (.sort u, .sort v) else none
  | .constLevels c us vs => if Level.equivList us vs = true then some (.const c us, .const c vs) else none
  | .congApp c₁ c₂ => do
    let p ← checkConv T Γ c₁
    let q ← checkConv T Γ c₂
    some (.app p.1 q.1, .app p.2 q.2)
  | .congLam x c₁ c₂ => do
    let p ← checkConv T Γ c₁
    let q ← checkConv T (.cdecl x p.1 :: Γ) c₂
    if Γ.fresh x = true then
      some (.lam p.1 (Expr.abstractAt x 0 q.1), .lam p.2 (Expr.abstractAt x 0 q.2))
    else none
  | .congForall x c₁ c₂ => do
    let p ← checkConv T Γ c₁
    let q ← checkConv T (.cdecl x p.1 :: Γ) c₂
    if Γ.fresh x = true then
      some (.forallE p.1 (Expr.abstractAt x 0 q.1), .forallE p.2 (Expr.abstractAt x 0 q.2))
    else none
  | .congProj s i c => (checkConv T Γ c).map (fun p => (.proj s i p.1, .proj s i p.2))
  | .etaLam cf cpi => do
    let p ← checkTy T Γ cf
    let q ← checkConv T Γ cpi
    if q.1 = p.2 then
      match q.2 with
      | .forallE A _ => some (.lam A (.app (Expr.liftLoose 0 1 p.1) (.bvar 0)), p.1)
      | _ => none
    else none
  | .proofIrrel cp cq cP cs => do
    let p ← checkTy T Γ cp
    let q ← checkTy T Γ cq
    let r ← checkTy T Γ cP
    let s ← checkConv T Γ cs
    if q.2 = p.2 ∧ r.1 = p.2 ∧ s.1 = r.2 ∧ s.2 = .sort .zero then some (p.1, q.1) else none

def checkTy (T : TCtx) (Γ : LCtx) : TyCert → Option (Expr × Expr)
  | .fvar x =>
    match Γ.find? x with
    | some d => if d.id = x then some (.fvar x, d.ty) else none
    | none => none
  | .sort u => if u.paramsIn T.lps = true then some (.sort u, .sort (.succ u)) else none
  | .const c us =>
    match T.env.find? c with
    | some ci =>
      if us.length = ci.lparams.length ∧ us.all (Level.paramsIn T.lps) = true then
        some (.const c us, ci.type.instLevels ci.lparams us)
      else none
    | none => none
  | .app cf cpi ca cdom => do
    let p ← checkTy T Γ cf
    let q ← checkConv T Γ cpi
    let r ← checkTy T Γ ca
    let s ← checkConv T Γ cdom
    if q.1 = p.2 ∧ s.1 = r.2 then
      match q.2 with
      | .forallE A B => if s.2 = A then some (.app p.1 r.1, Expr.inst1 B r.1) else none
      | _ => none
    else none
  | .lam x cA cs cb => do
    let p ← checkTy T Γ cA
    let q ← checkConv T Γ cs
    let r ← checkTy T (.cdecl x p.1 :: Γ) cb
    if Γ.fresh x = true ∧ q.1 = p.2 then
      match q.2 with
      | .sort _ => some (.lam p.1 (Expr.abstractAt x 0 r.1), .forallE p.1 (Expr.abstractAt x 0 r.2))
      | _ => none
    else none
  | .forallE x cA cs cB cs₂ => do
    let p ← checkTy T Γ cA
    let q ← checkConv T Γ cs
    let r ← checkTy T (.cdecl x p.1 :: Γ) cB
    let s ← checkConv T (.cdecl x p.1 :: Γ) cs₂
    if Γ.fresh x = true ∧ q.1 = p.2 ∧ s.1 = r.2 then
      match q.2, s.2 with
      | .sort u, .sort v => some (.forallE p.1 (Expr.abstractAt x 0 r.1), .sort (.imax u v))
      | _, _ => none
    else none
  | .letE x cA cs cv cvA cb => do
    let p ← checkTy T Γ cA
    let q ← checkConv T Γ cs
    let w ← checkTy T Γ cv
    let t ← checkConv T Γ cvA
    let r ← checkTy T (.ldecl x p.1 w.1 :: Γ) cb
    if Γ.fresh x = true ∧ q.1 = p.2 ∧ t.1 = w.2 ∧ t.2 = p.1 then
      match q.2 with
      | .sort _ =>
        some (.letE p.1 w.1 (Expr.abstractAt x 0 r.1), Expr.inst1 (Expr.abstractAt x 0 r.2) w.1)
      | _ => none
    else none
  | .lit n =>
    match T.env.natIds with
    | some (nat, _, _) => some (.lit (.natVal n), .const nat [])
    | none => none
  | .proj s i ce cs => do
    let p ← checkTy T Γ ce
    let q ← checkConv T Γ cs
    if q.1 = p.2 then
      match Expr.getAppFnArgs q.2 with
      | (.const s' us, params) =>
        if s' = s then (projType T.env s us params p.1 i).map (fun F => (.proj s i p.1, F)) else none
      | _ => none
    else none
  | .conv c cc => do
    let p ← checkTy T Γ c
    let q ← checkConv T Γ cc
    if q.1 = p.2 then some (p.1, q.2) else none
end

/-! ## Soundness -/

theorem mkApps_append (f : Expr) : ∀ (as bs : List Expr),
    Expr.mkApps f (as ++ bs) = Expr.mkApps (Expr.mkApps f as) bs
  | [], _ => rfl
  | a :: as, bs => mkApps_append (.app f a) as bs

theorem mkApps_getAppFnArgs : ∀ (e : Expr),
    Expr.mkApps (Expr.getAppFnArgs e).1 (Expr.getAppFnArgs e).2 = e
  | .app f a => by
      have ih := mkApps_getAppFnArgs f
      simp only [Expr.getAppFnArgs, mkApps_append]
      rw [ih]; rfl
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .lit _
  | .proj _ _ _ => rfl

theorem LCtx.find?_id {Γ : LCtx} {x : Nat} {d : LDecl} (h : Γ.find? x = some d) : d.id = x := by
  have := List.find?_some h
  simpa using this

mutual
theorem checkConv_sound (T : TCtx) : ∀ (Γ : LCtx) (c : ConvCert) (a b : Expr),
    checkConv T Γ c = some (a, b) → DefEq T Γ a b
  | Γ, .refl e, a, b, h => by
    simp only [checkConv, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact .refl
  | Γ, .symm c, a, b, h => by
    simp only [checkConv, Option.map_eq_some_iff] at h
    obtain ⟨⟨p1, p2⟩, hp, he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    exact .symm (checkConv_sound T Γ c _ _ hp)
  | Γ, .trans c₁ c₂, a, b, h => by
    simp only [checkConv, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p1, p2⟩, hp, ⟨q1, q2⟩, hq, h⟩ := h
    split at h
    · rename_i hpq
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp only at hpq; subst hpq
      exact .trans (checkConv_sound T Γ c₁ _ _ hp) (checkConv_sound T Γ c₂ _ _ hq)
    · contradiction
  | Γ, .beta ty bd ar, a, b, h => by
    simp only [checkConv, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact .beta
  | Γ, .delta c us, a, b, h => by
    simp only [checkConv] at h
    split at h
    · rename_i lps v hd
      split at h
      · rename_i hl
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact .delta hd hl
      · contradiction
    · contradiction
  | Γ, .zetaLet ty v bd, a, b, h => by
    simp only [checkConv, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact .zetaLet
  | Γ, .zetaFVar x, a, b, h => by
    simp only [checkConv] at h
    split at h
    · rename_i y ty v hd
      split at h
      · rename_i hy
        subst hy
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact .zetaFVar hd
      · contradiction
    · contradiction
  | Γ, .iota r us pre k cus cargs extra, a, b, h => by
    simp only [checkConv] at h
    split at h
    · rename_i lps ri hr
      split at h
      · rename_i rule hrule
        split at h
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact .iota hr hrule hc.1 hc.2.1 hc.2.2
        · contradiction
      · contradiction
    · contradiction
  | Γ, .projStruct s i k cus cargs, a, b, h => by
    simp only [checkConv] at h
    split at h
    · rename_i info k' hs
      split at h
      · rename_i hk
        subst hk
        split at h
        · rename_i f hf
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact .projStruct hs hf
        · contradiction
      · contradiction
    · contradiction
  | Γ, .natLitSucc n, a, b, h => by
    simp only [checkConv] at h
    split at h
    · rename_i nat z sc hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact .natLitSucc hn
    · contradiction
  | Γ, .natLitZero, a, b, h => by
    simp only [checkConv] at h
    split at h
    · rename_i nat z sc hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact .natLitZero hn
    · contradiction
  | Γ, .sortEq u v, a, b, h => by
    simp only [checkConv] at h
    split at h
    · rename_i hu
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact .sortEq hu
    · contradiction
  | Γ, .constLevels c us vs, a, b, h => by
    simp only [checkConv] at h
    split at h
    · rename_i hu
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact .constLevels hu
    · contradiction
  | Γ, .congApp c₁ c₂, a, b, h => by
    simp only [checkConv, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p1, p2⟩, hp, ⟨q1, q2⟩, hq, h⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact .congApp (checkConv_sound T Γ c₁ _ _ hp) (checkConv_sound T Γ c₂ _ _ hq)
  | Γ, .congLam x c₁ c₂, a, b, h => by
    simp only [checkConv, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p1, p2⟩, hp, ⟨q1, q2⟩, hq, h⟩ := h
    split at h
    · rename_i hx
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact .congLam hx (checkConv_sound T Γ c₁ _ _ hp) (checkConv_sound T _ c₂ _ _ hq)
    · contradiction
  | Γ, .congForall x c₁ c₂, a, b, h => by
    simp only [checkConv, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p1, p2⟩, hp, ⟨q1, q2⟩, hq, h⟩ := h
    split at h
    · rename_i hx
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact .congForall hx (checkConv_sound T Γ c₁ _ _ hp) (checkConv_sound T _ c₂ _ _ hq)
    · contradiction
  | Γ, .congProj s i c, a, b, h => by
    simp only [checkConv, Option.map_eq_some_iff] at h
    obtain ⟨⟨p1, p2⟩, hp, he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    exact .congProj (checkConv_sound T Γ c _ _ hp)
  | Γ, .etaLam cf cpi, a, b, h => by
    simp only [checkConv, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p1, p2⟩, hp, ⟨q1, q2⟩, hq, h⟩ := h
    split at h
    · rename_i hq1
      simp only at hq1; subst hq1
      split at h
      · rename_i A B hpi
        simp only at hpi; subst hpi
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact .etaLam (.conv (checkTy_sound T Γ cf _ _ hp) (checkConv_sound T Γ cpi _ _ hq))
      · contradiction
    · contradiction
  | Γ, .proofIrrel cp cq cP cs, a, b, h => by
    simp only [checkConv, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p1, p2⟩, hp, ⟨q1, q2⟩, hq, ⟨r1, r2⟩, hr, ⟨s1, s2⟩, hs, h⟩ := h
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3, h4⟩ := hc
      simp only at h1 h2 h3 h4; subst h1 h2 h3 h4
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact .proofIrrel (.conv (checkTy_sound T Γ cP _ _ hr) (checkConv_sound T Γ cs _ _ hs))
        (checkTy_sound T Γ cp _ _ hp) (checkTy_sound T Γ cq _ _ hq)
    · contradiction

theorem checkTy_sound (T : TCtx) : ∀ (Γ : LCtx) (c : TyCert) (e A : Expr),
    checkTy T Γ c = some (e, A) → HasType T Γ e A
  | Γ, .fvar x, e, A, h => by
    simp only [checkTy] at h
    split at h
    · rename_i d hd
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact .fvar hd
      · contradiction
    · contradiction
  | Γ, .sort u, e, A, h => by
    simp only [checkTy] at h
    split at h
    · rename_i hu
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact .sort hu
    · contradiction
  | Γ, .const c us, e, A, h => by
    simp only [checkTy] at h
    split at h
    · rename_i ci hc
      split at h
      · rename_i hl
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact .const hc hl.1 hl.2
      · contradiction
    · contradiction
  | Γ, .app cf cpi ca cdom, e, A, h => by
    simp only [checkTy, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p1, p2⟩, hp, ⟨q1, q2⟩, hq, ⟨r1, r2⟩, hr, ⟨s1, s2⟩, hs, h⟩ := h
    split at h
    · rename_i hc
      obtain ⟨h1, h2⟩ := hc
      simp only at h1 h2; subst h1 h2
      split at h
      · rename_i A' B hpi
        simp only at hpi; subst hpi
        split at h
        · rename_i hs2
          simp only at hs2; subst hs2
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact .app (.conv (checkTy_sound T Γ cf _ _ hp) (checkConv_sound T Γ cpi _ _ hq))
            (.conv (checkTy_sound T Γ ca _ _ hr) (checkConv_sound T Γ cdom _ _ hs))
        · contradiction
      · contradiction
    · contradiction
  | Γ, .lam x cA cs cb, e, A, h => by
    simp only [checkTy, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p1, p2⟩, hp, ⟨q1, q2⟩, hq, ⟨r1, r2⟩, hr, h⟩ := h
    split at h
    · rename_i hc
      obtain ⟨hx, h1⟩ := hc
      simp only at h1; subst h1
      split at h
      · rename_i u hu
        simp only at hu; subst hu
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact .lam hx (.conv (checkTy_sound T Γ cA _ _ hp) (checkConv_sound T Γ cs _ _ hq))
          (checkTy_sound T _ cb _ _ hr)
      · contradiction
    · contradiction
  | Γ, .forallE x cA cs cB cs₂, e, A, h => by
    simp only [checkTy, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p1, p2⟩, hp, ⟨q1, q2⟩, hq, ⟨r1, r2⟩, hr, ⟨s1, s2⟩, hs, h⟩ := h
    split at h
    · rename_i hc
      obtain ⟨hx, h1, h2⟩ := hc
      simp only at h1 h2; subst h1 h2
      split at h
      · rename_i u v hu hv
        simp only at hu hv; subst hu hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact .forallE hx (.conv (checkTy_sound T Γ cA _ _ hp) (checkConv_sound T Γ cs _ _ hq))
          (.conv (checkTy_sound T _ cB _ _ hr) (checkConv_sound T _ cs₂ _ _ hs))
      · contradiction
    · contradiction
  | Γ, .letE x cA cs cv cvA cb, e, A, h => by
    simp only [checkTy, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p1, p2⟩, hp, ⟨q1, q2⟩, hq, ⟨w1, w2⟩, hw, ⟨t1, t2⟩, ht, ⟨r1, r2⟩, hr, h⟩ := h
    split at h
    · rename_i hc
      obtain ⟨hx, h1, h2, h3⟩ := hc
      simp only at h1 h2 h3; subst h1 h2 h3
      split at h
      · rename_i u hu
        simp only at hu; subst hu
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact .letE hx (.conv (checkTy_sound T Γ cA _ _ hp) (checkConv_sound T Γ cs _ _ hq))
          (.conv (checkTy_sound T Γ cv _ _ hw) (checkConv_sound T Γ cvA _ _ ht))
          (checkTy_sound T _ cb _ _ hr)
      · contradiction
    · contradiction
  | Γ, .lit n, e, A, h => by
    simp only [checkTy] at h
    split at h
    · rename_i nat z sc hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact .lit hn
    · contradiction
  | Γ, .proj s i ce cs, e, A, h => by
    simp only [checkTy, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p1, p2⟩, hp, ⟨q1, q2⟩, hq, h⟩ := h
    split at h
    · rename_i h1
      simp only at h1; subst h1
      split at h
      · rename_i s' us params hspine
        split at h
        · rename_i hs'
          subst hs'
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨F, hF, he⟩ := h
          simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
          have hq2 : q2 = Expr.mkApps (.const s' us) params := by
            have := mkApps_getAppFnArgs q2
            simp only at hspine
            rw [hspine] at this; exact this.symm
          subst hq2
          exact .proj (.conv (checkTy_sound T Γ ce _ _ hp) (checkConv_sound T Γ cs _ _ hq)) hF
        · contradiction
      · contradiction
    · contradiction
  | Γ, .conv c cc, e, A, h => by
    simp only [checkTy, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p1, p2⟩, hp, ⟨q1, q2⟩, hq, h⟩ := h
    split at h
    · rename_i h1
      simp only at h1; subst h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact .conv (checkTy_sound T Γ c _ _ hp) (checkConv_sound T Γ cc _ _ hq)
    · contradiction
end

/-- **Conversion certificates are sound**: an accepted certificate derives its equation. -/
theorem checkConvCert_sound (T : TCtx) (Γ : LCtx) (c : ConvCert) (a b : Expr)
    (h : checkConv T Γ c = some (a, b)) : DefEq T Γ a b :=
  checkConv_sound T Γ c a b h

end PanZk.ZkLean
