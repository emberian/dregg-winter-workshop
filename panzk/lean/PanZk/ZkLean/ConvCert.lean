/-
# PanZk.ZkLean.ConvCert — certificate-guided typed conversion and type inference

The checker performs no search. The untrusted prover supplies a certificate tree: a `ConvCert`
derives one typed equation `a ≡ b : A`, a `TyCert` derives one judgement `e : A`. The checker
(`checkConv`, `checkTy`) recomputes the equation or judgement from the certificate bottom-up,
checking each step's side conditions, by structural recursion on the certificate. There is no
fuel and no reduction strategy: every `β`, `δ`, `ζ`, `ι` step the derivation uses is named in the
certificate.

Conversion is a typed judgement, `Γ ⊢ a ≡ b : A`, as in Lean4Lean. A step that computes (`δ`, `ζ`,
`ι`, a projection, a literal) starts from a typing of its left-hand side and concludes at that
type; `β` takes the function at a `Π` over the `λ`'s own domain and the argument in that domain;
a congruence of applications takes `f ≡ f' : Π (x : A), B` and `a ≡ a' : A`. No step mentions a
term without a type, and the reduct needs no premise: `HasType.ofDefEq` reads its typing off the
equation. `HasType.conv` moves a term along `A ≡ B : Sort u`, so its target is a type.

An untyped conversion rule here is not a simplification. With `proofIrrel` on a proposition of two
constructors, congruence over an ill-typed large elimination of its recursor and `ι` on both sides
relate any two terms, and an untyped `conv` then inhabits every type
(`PanZk.ZkLean.TypedConvTeeth`).

Binders are opened with explicit local declarations: `cdecl x A` for a `λ`/`Π` variable and
`ldecl x A v` for a `let` variable, so `x` unfolds to `v` (`zetaFVar`) under the `let` that
introduced it.

The specification is the declarative judgement pair `DefEq` / `HasType` (one constructor per
rule); `checkConv_sound` and `checkTy_sound` prove that whatever the checker accepts is derivable.
Iota uses the recursor rules stored in the environment, which only `synthBlock` produces.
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
/-- A derivation of `a ≡ b : A`. -/
inductive ConvCert where
  | refl (c : TyCert)
  | symm (c : ConvCert)
  | trans (c₁ c₂ : ConvCert)
  /-- Change the type along `A ≡ B : Sort u`. -/
  | convType (c cA : ConvCert)
  /-- `(fun (x : A) => b) a ≡ b[a] : B[a]` from `fun (x : A) => b : Π (x : A), B` and `a : A`. -/
  | beta (cf ca : TyCert)
  | delta (c : TyCert)
  | zetaLet (c : TyCert)
  | zetaFVar (x : Nat)
  /-- `rec us pre (ctor cus cargs) extra`, with `pre` = params, motives, minors, indices and
  `cargs` = the constructor's params and fields; `c` types it. -/
  | iota (r : Nat) (us : List Level) (pre : List Expr) (ctor : Nat) (cus : List Level)
      (cargs : List Expr) (extra : List Expr) (c : TyCert)
  | projStruct (s i : Nat) (ctor : Nat) (cus : List Level) (cargs : List Expr) (c : TyCert)
  | natLitSucc (n : Nat) (c : TyCert)
  | natLitZero (c : TyCert)
  | sortEq (v : Level) (c : TyCert)
  | constLevels (vs : List Level) (c : TyCert)
  | congApp (c₁ c₂ : ConvCert)
  | congLam (x : Nat) (c₁ c₂ : ConvCert)
  | congForall (x : Nat) (c₁ c₂ : ConvCert)
  | congProj (s i : Nat) (c : ConvCert)
  /-- `fun (x : A) => f x ≡ f` for `f : Π (x : A), B`. -/
  | etaLam (cf : TyCert)
  /-- `p ≡ q` for `p q : P` and `P : Prop`. -/
  | proofIrrel (cp cq cP : TyCert)
  deriving Repr, Inhabited

/-- A derivation of `e : A`. -/
inductive TyCert where
  | fvar (x : Nat)
  | sort (u : Level)
  | const (c : Nat) (us : List Level)
  | app (cf ca : TyCert)
  | lam (x : Nat) (cA cb : TyCert)
  | forallE (x : Nat) (cA cB : TyCert)
  | letE (x : Nat) (cA cv cb : TyCert)
  | lit (n : Nat)
  | proj (s i : Nat) (ce : TyCert)
  | conv (c : TyCert) (cc : ConvCert)
  /-- The right side of an equation has the equation's type. -/
  | ofDefEq (c : ConvCert)
  deriving Repr, Inhabited
end

/-! ## Specification -/

mutual
/-- `Γ ⊢ a ≡ b : A`. -/
inductive DefEq (T : TCtx) : LCtx → Expr → Expr → Expr → Prop where
  | refl {Γ e A} : HasType T Γ e A → DefEq T Γ e e A
  | symm {Γ a b A} : DefEq T Γ a b A → DefEq T Γ b a A
  | trans {Γ a b c A} : DefEq T Γ a b A → DefEq T Γ b c A → DefEq T Γ a c A
  | convType {Γ a b A B u} : DefEq T Γ a b A → DefEq T Γ A B (.sort u) → DefEq T Γ a b B
  | beta {Γ A b a B} : HasType T Γ (.lam A b) (.forallE A B) → HasType T Γ a A →
      DefEq T Γ (.app (.lam A b) a) (Expr.inst1 b a) (Expr.inst1 B a)
  | delta {Γ c us lps v A} : T.env.defnVal? c = some (lps, v) → us.length = lps.length →
      HasType T Γ (.const c us) A → DefEq T Γ (.const c us) (v.instLevels lps us) A
  | zetaLet {Γ ty v b A} : HasType T Γ (.letE ty v b) A →
      DefEq T Γ (.letE ty v b) (Expr.inst1 b v) A
  | zetaFVar {Γ x ty v} : Γ.find? x = some (.ldecl x ty v) → DefEq T Γ (.fvar x) v ty
  | iota {Γ r us lps ri pre k cus cargs extra rule A} :
      T.env.recInfo? r = some (lps, ri) → List.find? (fun rr => rr.ctor == k) ri.rules = some rule →
      us.length = lps.length → pre.length = ri.nparams + ri.nmotives + ri.nminors + ri.nindices →
      cargs.length = ri.nparams + rule.nfields →
      HasType T Γ (Expr.mkApps (.const r us) (pre ++ [Expr.mkApps (.const k cus) cargs] ++ extra)) A →
      DefEq T Γ (Expr.mkApps (.const r us) (pre ++ [Expr.mkApps (.const k cus) cargs] ++ extra))
        (Expr.mkApps (rule.rhs.instLevels lps us)
          (pre.take (ri.nparams + ri.nmotives + ri.nminors) ++ cargs.drop ri.nparams ++ extra)) A
  | projStruct {Γ s i k cus cargs info f A} : T.env.structInfo? s = some (info, k) →
      cargs[info.nparams + i]? = some f →
      HasType T Γ (.proj s i (Expr.mkApps (.const k cus) cargs)) A →
      DefEq T Γ (.proj s i (Expr.mkApps (.const k cus) cargs)) f A
  | natLitSucc {Γ n nat z sc A} : T.env.natIds = some (nat, z, sc) →
      HasType T Γ (.lit (.natVal (n + 1))) A →
      DefEq T Γ (.lit (.natVal (n + 1))) (.app (.const sc []) (.lit (.natVal n))) A
  | natLitZero {Γ nat z sc A} : T.env.natIds = some (nat, z, sc) →
      HasType T Γ (.lit (.natVal 0)) A → DefEq T Γ (.lit (.natVal 0)) (.const z []) A
  | sortEq {Γ u v A} : Level.equiv u v = true → v.paramsIn T.lps = true →
      HasType T Γ (.sort u) A → DefEq T Γ (.sort u) (.sort v) A
  | constLevels {Γ c us vs A} : Level.equivList us vs = true → vs.all (Level.paramsIn T.lps) = true →
      HasType T Γ (.const c us) A → DefEq T Γ (.const c us) (.const c vs) A
  | congApp {Γ f f' a a' A B} : DefEq T Γ f f' (.forallE A B) → DefEq T Γ a a' A →
      DefEq T Γ (.app f a) (.app f' a') (Expr.inst1 B a)
  | congLam {Γ x A A' u b b' B} : Γ.fresh x = true → DefEq T Γ A A' (.sort u) →
      DefEq T (.cdecl x A :: Γ) b b' B →
      DefEq T Γ (.lam A (Expr.abstractAt x 0 b)) (.lam A' (Expr.abstractAt x 0 b'))
        (.forallE A (Expr.abstractAt x 0 B))
  | congForall {Γ x A A' u b b' v} : Γ.fresh x = true → DefEq T Γ A A' (.sort u) →
      DefEq T (.cdecl x A :: Γ) b b' (.sort v) →
      DefEq T Γ (.forallE A (Expr.abstractAt x 0 b)) (.forallE A' (Expr.abstractAt x 0 b'))
        (.sort (.imax u v))
  | congProj {Γ s i e e' us params F} : DefEq T Γ e e' (Expr.mkApps (.const s us) params) →
      projType T.env s us params e i = some F → DefEq T Γ (.proj s i e) (.proj s i e') F
  | etaLam {Γ f A B} : HasType T Γ f (.forallE A B) →
      DefEq T Γ (.lam A (.app (Expr.liftLoose 0 1 f) (.bvar 0))) f (.forallE A B)
  | proofIrrel {Γ p q P} : HasType T Γ P (.sort .zero) → HasType T Γ p P → HasType T Γ q P →
      DefEq T Γ p q P

/-- `Γ ⊢ e : A`. -/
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
  | conv {Γ e A B u} : HasType T Γ e A → DefEq T Γ A B (.sort u) → HasType T Γ e B
  | ofDefEq {Γ a b A} : DefEq T Γ a b A → HasType T Γ b A
end

/-! ## Derived rules -/

section Derived
variable {T : TCtx} {Γ : LCtx}

/-- The left side of an equation has the equation's type. -/
theorem DefEq.left {a b A : Expr} (h : DefEq T Γ a b A) : HasType T Γ a A := .ofDefEq (.symm h)

/-- The right side of an equation has the equation's type. -/
theorem DefEq.right {a b A : Expr} (h : DefEq T Γ a b A) : HasType T Γ b A := .ofDefEq h

/-- `HasType` is the diagonal of the typed equation. -/
theorem hasType_iff_defEq_self {e A : Expr} : HasType T Γ e A ↔ DefEq T Γ e e A :=
  ⟨.refl, DefEq.right⟩

/-- `β` from the premises of `HasType.lam` and `HasType.app`. -/
theorem DefEq.betaOpen {x : Nat} {A b a B : Expr} {u : Level} (hx : Γ.fresh x = true)
    (hA : HasType T Γ A (.sort u)) (hb : HasType T (.cdecl x A :: Γ) b B) (ha : HasType T Γ a A) :
    DefEq T Γ (.app (.lam A (Expr.abstractAt x 0 b)) a) (Expr.inst1 (Expr.abstractAt x 0 b) a)
      (Expr.inst1 (Expr.abstractAt x 0 B) a) :=
  .beta (.lam hx hA hb) ha

/-- Equal arguments substituted into one body: through the `β`-redexes, at the type read at `a`. -/
theorem DefEq.instArg {A b a a' B : Expr} (hf : HasType T Γ (.lam A b) (.forallE A B))
    (ha : DefEq T Γ a a' A) {u : Level}
    (hB : DefEq T Γ (Expr.inst1 B a') (Expr.inst1 B a) (.sort u)) :
    DefEq T Γ (Expr.inst1 b a) (Expr.inst1 b a') (Expr.inst1 B a) :=
  .trans (.symm (.beta hf ha.left)) (.trans (.congApp (.refl hf) ha) (.convType (.beta hf ha.right) hB))

/-- Congruence of `let` when the bodies agree for every `x : A`: both sides unfold to
`β`-redexes over `fun (x : A) => b`. The two `let`s and the codomain at the second value come
with their typings. -/
theorem DefEq.congLet {x : Nat} {A A' v v' b b' B : Expr} {u w : Level} (hx : Γ.fresh x = true)
    (hA : DefEq T Γ A A' (.sort u)) (hv : DefEq T Γ v v' A)
    (hb : DefEq T (.cdecl x A :: Γ) b b' B)
    (hl : HasType T Γ (.letE A v (Expr.abstractAt x 0 b)) (Expr.inst1 (Expr.abstractAt x 0 B) v))
    (hl' : HasType T Γ (.letE A' v' (Expr.abstractAt x 0 b')) (Expr.inst1 (Expr.abstractAt x 0 B) v))
    (hB : DefEq T Γ (Expr.inst1 (Expr.abstractAt x 0 B) v') (Expr.inst1 (Expr.abstractAt x 0 B) v)
      (.sort w)) :
    DefEq T Γ (.letE A v (Expr.abstractAt x 0 b)) (.letE A' v' (Expr.abstractAt x 0 b'))
      (Expr.inst1 (Expr.abstractAt x 0 B) v) := by
  have hf : DefEq T Γ (.lam A (Expr.abstractAt x 0 b)) (.lam A (Expr.abstractAt x 0 b'))
      (.forallE A (Expr.abstractAt x 0 B)) := .congLam hx (.refl hA.left) hb
  have h1 := DefEq.zetaLet hl
  have h2 := DefEq.zetaLet hl'
  have h3 := DefEq.beta hf.left hv.left
  have h4 := DefEq.convType (DefEq.beta hf.right hv.right) hB
  exact .trans h1 (.trans (.symm h3) (.trans (.congApp hf hv) (.trans h4 (.symm h2))))

end Derived

/-! ## The checker -/

mutual
def checkConv (T : TCtx) (Γ : LCtx) : ConvCert → Option (Expr × Expr × Expr)
  | .refl c => (checkTy T Γ c).map (fun p => (p.1, p.1, p.2))
  | .symm c => (checkConv T Γ c).map (fun p => (p.2.1, p.1, p.2.2))
  | .trans c₁ c₂ => do
    let p ← checkConv T Γ c₁
    let q ← checkConv T Γ c₂
    if p.2.1 = q.1 ∧ q.2.2 = p.2.2 then some (p.1, q.2.1, p.2.2) else none
  | .convType c cA => do
    let p ← checkConv T Γ c
    let q ← checkConv T Γ cA
    match q.2.2 with
    | .sort _ => if q.1 = p.2.2 then some (p.1, p.2.1, q.2.1) else none
    | _ => none
  | .beta cf ca => do
    let p ← checkTy T Γ cf
    let q ← checkTy T Γ ca
    match p with
    | (.lam A b, .forallE A' B) =>
      if A' = A ∧ q.2 = A then some (.app (.lam A b) q.1, Expr.inst1 b q.1, Expr.inst1 B q.1) else none
    | _ => none
  | .delta c => do
    let p ← checkTy T Γ c
    match p.1 with
    | .const c us =>
      match T.env.defnVal? c with
      | some (lps, v) =>
        if us.length = lps.length then some (.const c us, v.instLevels lps us, p.2) else none
      | none => none
    | _ => none
  | .zetaLet c => do
    let p ← checkTy T Γ c
    match p.1 with
    | .letE ty v b => some (.letE ty v b, Expr.inst1 b v, p.2)
    | _ => none
  | .zetaFVar x =>
    match Γ.find? x with
    | some (.ldecl y ty v) => if y = x then some (.fvar x, v, ty) else none
    | _ => none
  | .iota r us pre k cus cargs extra c => do
    let p ← checkTy T Γ c
    match T.env.recInfo? r with
    | some (lps, ri) =>
      match List.find? (fun rr => rr.ctor == k) ri.rules with
      | some rule =>
        if us.length = lps.length ∧ pre.length = ri.nparams + ri.nmotives + ri.nminors + ri.nindices ∧
            cargs.length = ri.nparams + rule.nfields ∧
            p.1 = Expr.mkApps (.const r us) (pre ++ [Expr.mkApps (.const k cus) cargs] ++ extra) then
          some (p.1, Expr.mkApps (rule.rhs.instLevels lps us)
              (pre.take (ri.nparams + ri.nmotives + ri.nminors) ++ cargs.drop ri.nparams ++ extra), p.2)
        else none
      | none => none
    | none => none
  | .projStruct s i k cus cargs c => do
    let p ← checkTy T Γ c
    match T.env.structInfo? s with
    | some (info, k') =>
      if k' = k ∧ p.1 = .proj s i (Expr.mkApps (.const k cus) cargs) then
        match cargs[info.nparams + i]? with
        | some f => some (p.1, f, p.2)
        | none => none
      else none
    | none => none
  | .natLitSucc n c => do
    let p ← checkTy T Γ c
    match T.env.natIds with
    | some (_, _, sc) =>
      if p.1 = .lit (.natVal (n + 1)) then some (p.1, .app (.const sc []) (.lit (.natVal n)), p.2) else none
    | none => none
  | .natLitZero c => do
    let p ← checkTy T Γ c
    match T.env.natIds with
    | some (_, z, _) => if p.1 = .lit (.natVal 0) then some (p.1, .const z [], p.2) else none
    | none => none
  | .sortEq v c => do
    let p ← checkTy T Γ c
    match p.1 with
    | .sort u =>
      if Level.equiv u v = true ∧ v.paramsIn T.lps = true then some (.sort u, .sort v, p.2) else none
    | _ => none
  | .constLevels vs c => do
    let p ← checkTy T Γ c
    match p.1 with
    | .const c us =>
      if Level.equivList us vs = true ∧ vs.all (Level.paramsIn T.lps) = true then
        some (.const c us, .const c vs, p.2)
      else none
    | _ => none
  | .congApp c₁ c₂ => do
    let p ← checkConv T Γ c₁
    let q ← checkConv T Γ c₂
    match p.2.2 with
    | .forallE A B =>
      if q.2.2 = A then some (.app p.1 q.1, .app p.2.1 q.2.1, Expr.inst1 B q.1) else none
    | _ => none
  | .congLam x c₁ c₂ => do
    let p ← checkConv T Γ c₁
    let q ← checkConv T (.cdecl x p.1 :: Γ) c₂
    match p.2.2 with
    | .sort _ =>
      if Γ.fresh x = true then
        some (.lam p.1 (Expr.abstractAt x 0 q.1), .lam p.2.1 (Expr.abstractAt x 0 q.2.1),
          .forallE p.1 (Expr.abstractAt x 0 q.2.2))
      else none
    | _ => none
  | .congForall x c₁ c₂ => do
    let p ← checkConv T Γ c₁
    let q ← checkConv T (.cdecl x p.1 :: Γ) c₂
    match p.2.2, q.2.2 with
    | .sort u, .sort v =>
      if Γ.fresh x = true then
        some (.forallE p.1 (Expr.abstractAt x 0 q.1), .forallE p.2.1 (Expr.abstractAt x 0 q.2.1),
          .sort (.imax u v))
      else none
    | _, _ => none
  | .congProj s i c => do
    let p ← checkConv T Γ c
    match Expr.getAppFnArgs p.2.2 with
    | (.const s' us, params) =>
      if s' = s then
        (projType T.env s us params p.1 i).map (fun F => (.proj s i p.1, .proj s i p.2.1, F))
      else none
    | _ => none
  | .etaLam cf => do
    let p ← checkTy T Γ cf
    match p.2 with
    | .forallE A B => some (.lam A (.app (Expr.liftLoose 0 1 p.1) (.bvar 0)), p.1, .forallE A B)
    | _ => none
  | .proofIrrel cp cq cP => do
    let p ← checkTy T Γ cp
    let q ← checkTy T Γ cq
    let r ← checkTy T Γ cP
    if q.2 = p.2 ∧ r.1 = p.2 ∧ r.2 = .sort .zero then some (p.1, q.1, p.2) else none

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
  | .app cf ca => do
    let p ← checkTy T Γ cf
    let r ← checkTy T Γ ca
    match p.2 with
    | .forallE A B => if r.2 = A then some (.app p.1 r.1, Expr.inst1 B r.1) else none
    | _ => none
  | .lam x cA cb => do
    let p ← checkTy T Γ cA
    let r ← checkTy T (.cdecl x p.1 :: Γ) cb
    match p.2 with
    | .sort _ =>
      if Γ.fresh x = true then
        some (.lam p.1 (Expr.abstractAt x 0 r.1), .forallE p.1 (Expr.abstractAt x 0 r.2))
      else none
    | _ => none
  | .forallE x cA cB => do
    let p ← checkTy T Γ cA
    let r ← checkTy T (.cdecl x p.1 :: Γ) cB
    match p.2, r.2 with
    | .sort u, .sort v =>
      if Γ.fresh x = true then some (.forallE p.1 (Expr.abstractAt x 0 r.1), .sort (.imax u v)) else none
    | _, _ => none
  | .letE x cA cv cb => do
    let p ← checkTy T Γ cA
    let w ← checkTy T Γ cv
    let r ← checkTy T (.ldecl x p.1 w.1 :: Γ) cb
    match p.2 with
    | .sort _ =>
      if Γ.fresh x = true ∧ w.2 = p.1 then
        some (.letE p.1 w.1 (Expr.abstractAt x 0 r.1), Expr.inst1 (Expr.abstractAt x 0 r.2) w.1)
      else none
    | _ => none
  | .lit n =>
    match T.env.natIds with
    | some (nat, _, _) => some (.lit (.natVal n), .const nat [])
    | none => none
  | .proj s i ce => do
    let p ← checkTy T Γ ce
    match Expr.getAppFnArgs p.2 with
    | (.const s' us, params) =>
      if s' = s then (projType T.env s us params p.1 i).map (fun F => (.proj s i p.1, F)) else none
    | _ => none
  | .conv c cc => do
    let p ← checkTy T Γ c
    let q ← checkConv T Γ cc
    match q.2.2 with
    | .sort _ => if q.1 = p.2 then some (p.1, q.2.1) else none
    | _ => none
  | .ofDefEq c => (checkConv T Γ c).map (fun p => (p.2.1, p.2.2))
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

theorem mkApps_of_getAppFnArgs {e f : Expr} {args : List Expr} (h : Expr.getAppFnArgs e = (f, args)) :
    e = Expr.mkApps f args := by
  have := mkApps_getAppFnArgs e
  rw [h] at this; exact this.symm

theorem LCtx.find?_id {Γ : LCtx} {x : Nat} {d : LDecl} (h : Γ.find? x = some d) : d.id = x := by
  have := List.find?_some h
  simpa using this

/-- Split a checker equation into its successful branch. -/
local macro "crack" h:ident : tactic => `(tactic| (
  simp only [checkConv, checkTy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Prod.exists] at $h:ident))

mutual
theorem checkConv_sound (T : TCtx) : ∀ (Γ : LCtx) (c : ConvCert) (a b A : Expr),
    checkConv T Γ c = some (a, b, A) → DefEq T Γ a b A
  | Γ, .refl c, a, b, A, h => by
    crack h; obtain ⟨e, S, hc, he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
    exact .refl (checkTy_sound T Γ c _ _ hc)
  | Γ, .symm c, a, b, A, h => by
    crack h; obtain ⟨p, q, S, hc, he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
    exact .symm (checkConv_sound T Γ c _ _ _ hc)
  | Γ, .trans c₁ c₂, a, b, A, h => by
    crack h; obtain ⟨p, q, S, hp, p', q', S', hq, h⟩ := h
    split at h
    · rename_i hc; obtain ⟨h1, h2⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h h1 h2; subst h1 h2
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .trans (checkConv_sound T Γ c₁ _ _ _ hp) (checkConv_sound T Γ c₂ _ _ _ hq)
    · contradiction
  | Γ, .convType c cA, a, b, A, h => by
    crack h; obtain ⟨p, q, S, hp, p', q', S', hq, h⟩ := h
    split at h
    · rename_i u
      split at h
      · rename_i h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h h1; subst h1
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .convType (checkConv_sound T Γ c _ _ _ hp) (checkConv_sound T Γ cA _ _ _ hq)
      · contradiction
    · contradiction
  | Γ, .beta cf ca, a, b, A, h => by
    crack h; obtain ⟨f, F, hp, x, X, hq, h⟩ := h
    split at h
    · rename_i A₀ b₀ A₁ B heq
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      split at h
      · rename_i hc; obtain ⟨h1, h2⟩ := hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h h1 h2; subst h1 h2
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .beta (checkTy_sound T Γ cf _ _ hp) (checkTy_sound T Γ ca _ _ hq)
      · contradiction
    · contradiction
  | Γ, .delta c, a, b, A, h => by
    crack h; obtain ⟨e, S, hc, h⟩ := h
    split at h
    · rename_i n us
      split at h
      · rename_i lps v hd
        split at h
        · rename_i hl
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .delta hd hl (checkTy_sound T Γ c _ _ hc)
        · contradiction
      · contradiction
    · contradiction
  | Γ, .zetaLet c, a, b, A, h => by
    crack h; obtain ⟨e, S, hc, h⟩ := h
    split at h
    · rename_i ty v bd
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      exact .zetaLet (checkTy_sound T Γ c _ _ hc)
    · contradiction
  | Γ, .zetaFVar x, a, b, A, h => by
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
  | Γ, .iota r us pre k cus cargs extra c, a, b, A, h => by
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
          exact .iota hr hrule h1 h2 h3 (checkTy_sound T Γ c _ _ hc)
        · contradiction
      · contradiction
    · contradiction
  | Γ, .projStruct s i k cus cargs c, a, b, A, h => by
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
          exact .projStruct hs hf (checkTy_sound T Γ c _ _ hc)
        · contradiction
      · contradiction
    · contradiction
  | Γ, .natLitSucc n c, a, b, A, h => by
    crack h; obtain ⟨e, S, hc, h⟩ := h
    split at h
    · rename_i nat z sc hn
      split at h
      · rename_i h1; subst h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact .natLitSucc hn (checkTy_sound T Γ c _ _ hc)
      · contradiction
    · contradiction
  | Γ, .natLitZero c, a, b, A, h => by
    crack h; obtain ⟨e, S, hc, h⟩ := h
    split at h
    · rename_i nat z sc hn
      split at h
      · rename_i h1; subst h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact .natLitZero hn (checkTy_sound T Γ c _ _ hc)
      · contradiction
    · contradiction
  | Γ, .sortEq v c, a, b, A, h => by
    crack h; obtain ⟨e, S, hc, h⟩ := h
    split at h
    · rename_i u
      split at h
      · rename_i hu
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact .sortEq hu.1 hu.2 (checkTy_sound T Γ c _ _ hc)
      · contradiction
    · contradiction
  | Γ, .constLevels vs c, a, b, A, h => by
    crack h; obtain ⟨e, S, hc, h⟩ := h
    split at h
    · rename_i n us
      split at h
      · rename_i hu
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact .constLevels hu.1 hu.2 (checkTy_sound T Γ c _ _ hc)
      · contradiction
    · contradiction
  | Γ, .congApp c₁ c₂, a, b, A, h => by
    crack h; obtain ⟨p, q, S, hp, p', q', S', hq, h⟩ := h
    split at h
    · rename_i A₀ B
      split at h
      · rename_i h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h h1; subst h1
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .congApp (checkConv_sound T Γ c₁ _ _ _ hp) (checkConv_sound T Γ c₂ _ _ _ hq)
      · contradiction
    · contradiction
  | Γ, .congLam x c₁ c₂, a, b, A, h => by
    crack h; obtain ⟨p, q, S, hp, p', q', S', hq, h⟩ := h
    split at h
    · rename_i u
      split at h
      · rename_i hx
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact .congLam hx (checkConv_sound T Γ c₁ _ _ _ hp) (checkConv_sound T _ c₂ _ _ _ hq)
      · contradiction
    · contradiction
  | Γ, .congForall x c₁ c₂, a, b, A, h => by
    crack h; obtain ⟨p, q, S, hp, p', q', S', hq, h⟩ := h
    split at h
    · rename_i u v'
      split at h
      · rename_i hx
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact .congForall hx (checkConv_sound T Γ c₁ _ _ _ hp) (checkConv_sound T _ c₂ _ _ _ hq)
      · contradiction
    · contradiction
  | Γ, .congProj s i c, a, b, A, h => by
    crack h; obtain ⟨p, q, S, hp, h⟩ := h
    split at h
    · rename_i s' us params hspine
      split at h
      · rename_i hs'; subst hs'
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨F, hF, rfl, rfl, rfl⟩ := h
        have hS := mkApps_of_getAppFnArgs hspine
        subst hS
        exact .congProj (checkConv_sound T Γ c _ _ _ hp) hF
      · contradiction
    · contradiction
  | Γ, .etaLam cf, a, b, A, h => by
    crack h; obtain ⟨f, F, hp, h⟩ := h
    split at h
    · rename_i A₀ B
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      exact .etaLam (checkTy_sound T Γ cf _ _ hp)
    · contradiction
  | Γ, .proofIrrel cp cq cP, a, b, A, h => by
    crack h; obtain ⟨p, P, hp, q, Q, hq, r, R, hr, h⟩ := h
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3⟩ := hc
      subst h1 h2 h3
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      exact .proofIrrel (checkTy_sound T Γ cP _ _ hr) (checkTy_sound T Γ cp _ _ hp)
        (checkTy_sound T Γ cq _ _ hq)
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
  | Γ, .app cf ca, e, A, h => by
    crack h; obtain ⟨f, F, hp, x, X, hr, h⟩ := h
    split at h
    · rename_i A₀ B
      split at h
      · rename_i h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h h1; subst h1
        obtain ⟨rfl, rfl⟩ := h
        exact .app (checkTy_sound T Γ cf _ _ hp) (checkTy_sound T Γ ca _ _ hr)
      · contradiction
    · contradiction
  | Γ, .lam x cA cb, e, A, h => by
    crack h; obtain ⟨A₀, S, hp, b, B, hr, h⟩ := h
    split at h
    · rename_i u
      split at h
      · rename_i hx
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact .lam hx (checkTy_sound T Γ cA _ _ hp) (checkTy_sound T _ cb _ _ hr)
      · contradiction
    · contradiction
  | Γ, .forallE x cA cB, e, A, h => by
    crack h; obtain ⟨A₀, S, hp, B, S', hr, h⟩ := h
    split at h
    · rename_i u v'
      split at h
      · rename_i hx
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact .forallE hx (checkTy_sound T Γ cA _ _ hp) (checkTy_sound T _ cB _ _ hr)
      · contradiction
    · contradiction
  | Γ, .letE x cA cv cb, e, A, h => by
    crack h; obtain ⟨A₀, S, hp, v, V, hw, b, B, hr, h⟩ := h
    split at h
    · rename_i u
      split at h
      · rename_i hc; obtain ⟨hx, h1⟩ := hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h h1; subst h1
        obtain ⟨rfl, rfl⟩ := h
        exact .letE hx (checkTy_sound T Γ cA _ _ hp) (checkTy_sound T Γ cv _ _ hw)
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
  | Γ, .proj s i ce, e, A, h => by
    crack h; obtain ⟨p, S, hp, h⟩ := h
    split at h
    · rename_i s' us params hspine
      split at h
      · rename_i hs'; subst hs'
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨F, hF, rfl, rfl⟩ := h
        have hS := mkApps_of_getAppFnArgs hspine
        subst hS
        exact .proj (checkTy_sound T Γ ce _ _ hp) hF
      · contradiction
    · contradiction
  | Γ, .conv c cc, e, A, h => by
    crack h; obtain ⟨p, S, hp, p', q', S', hq, h⟩ := h
    split at h
    · rename_i u
      split at h
      · rename_i h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h h1; subst h1
        obtain ⟨rfl, rfl⟩ := h
        exact .conv (checkTy_sound T Γ c _ _ hp) (checkConv_sound T Γ cc _ _ _ hq)
      · contradiction
    · contradiction
  | Γ, .ofDefEq c, e, A, h => by
    crack h; obtain ⟨p, q, S, hp, he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    exact .ofDefEq (checkConv_sound T Γ c _ _ _ hp)
end

/-- **Conversion certificates are sound**: an accepted certificate derives its equation. -/
theorem checkConvCert_sound (T : TCtx) (Γ : LCtx) (c : ConvCert) (a b A : Expr)
    (h : checkConv T Γ c = some (a, b, A)) : DefEq T Γ a b A :=
  checkConv_sound T Γ c a b A h

end PanZk.ZkLean
