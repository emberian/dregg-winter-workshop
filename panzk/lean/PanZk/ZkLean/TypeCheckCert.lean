/-
# PanZk.ZkLean.TypeCheckCert — certificate-checked declarations

`checkDecl env d cert` admits one declaration into an environment:

* `defn` / `thm`: the name is new, the universe parameters are distinct, type and value are closed
  terms (no loose `bvar`, no `fvar`) whose constants are all already declared, the type is a type
  (`HasType … ty (sort u)`, `u ≡ 0` for a theorem) and the value has that type, each by a
  certificate (`checkDeclCert_sound`).
* `induct`: every name is new and distinct, every declared type and constructor type is a
  well-sorted closed term (constructor types are checked with the block's types in scope), each
  field's sort is certified in the context of the parameters and the earlier fields, and the
  entries are those `synthBlock` computes (`checkDecl_induct`). Recursors therefore enter an
  environment only through synthesis.
* `natLits`: registers `Nat`, `Nat.zero`, `Nat.succ` for literals after checking their exact
  shape.

There is no axiom declaration, so no environment contains `sorryAx` or any other postulate.

The `Prover` namespace at the end produces certificates (with fuel and search); it is untrusted
and is used only to build fixtures. Nothing in the checker calls it.
-/
import PanZk.ZkLean.ConvCert
import PanZk.ZkLean.ExprFast

namespace PanZk.ZkLean

set_option autoImplicit false

inductive Decl where
  | defn (name : Nat) (lps : List Nat) (type value : Expr)
  | thm (name : Nat) (lps : List Nat) (type value : Expr)
  | induct (blk : IndBlock)
  | natLits (nat z succ : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- `ctype` types the declared type at a sort, `cval` types the value at the declared type. -/
structure ValCert where
  ctype : TyCert
  cval : TyCert
  deriving Repr, Inhabited

structure IndDeclCert where
  types : List TyCert
  ctors : List (List TyCert)
  fields : List (List (List TyCert))
  synth : IndCert
  deriving Repr, Inhabited

inductive DeclCert where
  | val (c : ValCert)
  | ind (c : IndDeclCert)
  | none
  deriving Repr, Inhabited

def nodup : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodup xs

/-- No loose bound variable and no free variable. -/
def closedTerm (e : Expr) : Bool := e.bvarRange == 0 && !e.hasFVar

/-- `e : Sort u` by a typing certificate. -/
def checkSort (T : TCtx) (Γ : LCtx) (e : Expr) (c : TyCert) : Option Level :=
  match checkTy T Γ c with
  | some (e', .sort u) => if e' = e then some u else none
  | _ => none

theorem checkSort_sound (T : TCtx) (Γ : LCtx) (e : Expr) (c : TyCert) (u : Level)
    (h : checkSort T Γ e c = some u) : HasType T Γ e (.sort u) := by
  unfold checkSort at h
  split at h
  · rename_i e' u' h1
    split at h
    · rename_i hc
      subst hc
      cases h
      exact checkTy_sound T Γ c _ _ h1
    · contradiction
  · contradiction

/-! ## Definitions and theorems -/

/-- The checks shared by `defn` and `thm`; returns the type's sort. -/
def checkValue (env : Env) (n : Nat) (lps : List Nat) (ty v : Expr) (c : ValCert) : Option Level :=
  if env.contains n = false ∧ nodup lps = true ∧ closedTerm ty = true ∧ closedTerm v = true ∧
      (ty.consts ++ v.consts).all env.contains = true then
    match checkSort ⟨env, lps⟩ [] ty c.ctype, checkTy ⟨env, lps⟩ [] c.cval with
    | some u, some (v', V) => if v' = v ∧ V = ty then some u else none
    | _, _ => none
  else none

theorem checkValue_sound (env : Env) (n : Nat) (lps : List Nat) (ty v : Expr) (c : ValCert)
    (u : Level) (h : checkValue env n lps ty v c = some u) :
    HasType ⟨env, lps⟩ [] ty (.sort u) ∧ HasType ⟨env, lps⟩ [] v ty ∧ env.contains n = false ∧
      closedTerm ty = true ∧ closedTerm v = true := by
  unfold checkValue at h
  split at h
  · rename_i hpre
    split at h
    · rename_i u' v' V hs hv
      split at h
      · rename_i heq
        obtain ⟨rfl, rfl⟩ := heq
        cases h
        exact ⟨checkSort_sound _ _ _ _ _ hs, checkTy_sound _ _ _ _ _ hv,
          hpre.1, hpre.2.2.1, hpre.2.2.2.1⟩
      · contradiction
    · contradiction
  · contradiction

/-! ## Inductive blocks -/

/-- The block's types as opaque inductive constants, for checking constructor types. -/
def tmpEnv (env : Env) (blk : IndBlock) : Env :=
  { env with consts := blk.types.map (fun t =>
      ⟨t.name, blk.lparams, t.type, .induct ⟨blk.nparams, 0, [], blk.types.map (·.name), false, .zero, []⟩⟩)
      ++ env.consts }

/-- Field `i` of constructor type `ct` in the context of the parameters and earlier fields. -/
def fieldCtxs (nparams : Nat) (ct : Expr) : Option (List (LCtx × Expr)) := do
  let (ps, rest) ← Expr.openPis nparams 0 ct
  let (fields, _) ← Expr.openPis (Expr.piArity rest) nparams rest
  pure ((List.range fields.length).zip fields |>.map (fun ifl =>
    (((ps ++ fields.take ifl.1).reverse.map (fun p => LDecl.cdecl p.1 p.2)), ifl.2.2)))

/-- All `(context, field type, certificate, certified sort)` checks of one constructor. -/
def checkFields (T : TCtx) (nparams : Nat) (ct : Expr) (cs : List TyCert)
    (ls : List Level) : Bool :=
  match fieldCtxs nparams ct with
  | some fs =>
    fs.length == cs.length && fs.length == ls.length &&
      ((fs.zip cs).zip ls).all (fun x =>
        match checkSort T x.1.1.1 x.1.1.2 x.1.2 with
        | some l => Level.equiv l x.2
        | none => false)
  | none => false

def allNames (blk : IndBlock) : List Nat :=
  blk.types.flatMap (fun t => t.name :: t.recName :: t.ctors.map (·.1))

def checkIndTyping (env : Env) (blk : IndBlock) (c : IndDeclCert) : Bool :=
  let T : TCtx := ⟨env, blk.lparams⟩
  let Tt : TCtx := ⟨tmpEnv env blk, blk.lparams⟩
  let names := blk.types.map (·.name)
  nodup (allNames blk) && (allNames blk).all (fun n => !env.contains n) && nodup blk.lparams &&
  blk.types.all (fun t => closedTerm t.type && t.type.consts.all env.contains &&
    t.ctors.all (fun k => closedTerm k.2 && k.2.consts.all (fun x => env.contains x || names.contains x))) &&
  blk.types.length == c.types.length &&
  (blk.types.zip c.types).all (fun tc => (checkSort T [] tc.1.type tc.2).isSome) &&
  blk.types.length == c.ctors.length &&
  (blk.types.zip c.ctors).all (fun tc => tc.1.ctors.length == tc.2.length &&
    (tc.1.ctors.zip tc.2).all (fun kc => (checkSort Tt [] kc.1.2 kc.2).isSome)) &&
  blk.types.length == c.fields.length && blk.types.length == c.synth.fieldLvls.length &&
  ((blk.types.zip c.fields).zip c.synth.fieldLvls).all (fun x =>
    x.1.1.ctors.length == x.1.2.length && x.1.1.ctors.length == x.2.length &&
    ((x.1.1.ctors.zip x.1.2).zip x.2).all (fun y => checkFields Tt blk.nparams y.1.1.2 y.1.2 y.2))

/-! ## `Nat` literals -/

def natShapeOk (env : Env) (nat z s : Nat) : Bool :=
  env.natIds == none &&
  env.find? nat == some ⟨nat, [], .sort (.succ .zero),
    .induct ⟨0, 0, [z, s], [nat], true, .succ .zero, []⟩⟩ &&
  env.find? z == some ⟨z, [], .const nat [], .ctor nat 0 0 0⟩ &&
  env.find? s == some ⟨s, [], .forallE (.const nat []) (.const nat []), .ctor nat 1 0 1⟩

/-! ## Declarations -/

def checkDecl (env : Env) : Decl → DeclCert → Option Env
  | .defn n lps ty v, .val c =>
    match checkValue env n lps ty v c with
    | some _ => some { env with consts := ⟨n, lps, ty, .defn v⟩ :: env.consts }
    | none => none
  | .thm n lps ty v, .val c =>
    match checkValue env n lps ty v c with
    | some u =>
      if Level.isZero u = true then some { env with consts := ⟨n, lps, ty, .thm v⟩ :: env.consts }
      else none
    | none => none
  | .induct blk, .ind c =>
    if checkIndTyping env blk c = true then
      (synthBlock env blk c.synth).map (fun es => { env with consts := es ++ env.consts })
    else none
  | .natLits nat z s, .none =>
    if natShapeOk env nat z s = true then some { env with natIds := some (nat, z, s) } else none
  | _, _ => none

/-- **Declaration certificates are sound.** An admitted definition's value has its type, which
is a type; an admitted theorem's type is moreover a proposition. -/
theorem checkDeclCert_sound (env env' : Env) (d : Decl) (c : DeclCert)
    (h : checkDecl env d c = some env') :
    match d with
    | .defn n lps ty v =>
      (∃ u, HasType ⟨env, lps⟩ [] ty (.sort u)) ∧ HasType ⟨env, lps⟩ [] v ty ∧
        env.contains n = false ∧ closedTerm v = true ∧
        env' = { env with consts := ⟨n, lps, ty, .defn v⟩ :: env.consts }
    | .thm n lps ty v =>
      (∃ u, Level.isZero u = true ∧ HasType ⟨env, lps⟩ [] ty (.sort u)) ∧
        HasType ⟨env, lps⟩ [] v ty ∧ env.contains n = false ∧ closedTerm v = true ∧
        env' = { env with consts := ⟨n, lps, ty, .thm v⟩ :: env.consts }
    | .induct blk =>
      ∃ ic entries, synthBlock env blk ic = some entries ∧
        env' = { env with consts := entries ++ env.consts }
    | .natLits nat z s => natShapeOk env nat z s = true ∧ env' = { env with natIds := some (nat, z, s) } := by
  cases d with
  | defn n lps ty v =>
    cases c with
    | val c =>
      simp only [checkDecl] at h
      split at h
      · rename_i u hv
        cases h
        obtain ⟨h1, h2, h3, _, h5⟩ := checkValue_sound _ _ _ _ _ _ _ hv
        exact ⟨⟨u, h1⟩, h2, h3, h5, rfl⟩
      · contradiction
    | ind _ | none => simp [checkDecl] at h
  | thm n lps ty v =>
    cases c with
    | val c =>
      simp only [checkDecl] at h
      split at h
      · rename_i u hv
        split at h
        · rename_i hz
          cases h
          obtain ⟨h1, h2, h3, _, h5⟩ := checkValue_sound _ _ _ _ _ _ _ hv
          exact ⟨⟨u, hz, h1⟩, h2, h3, h5, rfl⟩
        · contradiction
      · contradiction
    | ind _ | none => simp [checkDecl] at h
  | induct blk =>
    cases c with
    | ind c =>
      simp only [checkDecl] at h
      split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨es, hs, rfl⟩ := h
        exact ⟨c.synth, es, hs, rfl⟩
      · contradiction
    | val _ | none => simp [checkDecl] at h
  | natLits nat z s =>
    cases c with
    | none =>
      simp only [checkDecl] at h
      split at h
      · rename_i hn; cases h; exact ⟨hn, rfl⟩
      · contradiction
    | val _ | ind _ => simp [checkDecl] at h

/-- Every recursor an admitted block adds obeys the large-elimination guard. -/
theorem checkDecl_induct (env env' : Env) (blk : IndBlock) (c : IndDeclCert)
    (h : checkDecl env (.induct blk) (.ind c) = some env') :
    ∃ entries, synthBlock env blk c.synth = some entries ∧
      env' = { env with consts := entries ++ env.consts } ∧
      ∀ ci ∈ entries, ∀ ri : RecInfo, ci.kind = .recursor ri →
        ri.largeElim = !smallOnlyOf blk c.synth ∧
          (smallOnlyOf blk c.synth = true → ci.lparams = blk.lparams) := by
  simp only [checkDecl] at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨es, hs, rfl⟩ := h
    exact ⟨es, hs, rfl, synthBlock_recursor_guard env blk c.synth es hs⟩
  · contradiction

/-- A declaration mentioning an undeclared constant (`sorryAx`, say) is refused, whatever the
certificate. -/
theorem checkValue_undeclared (env : Env) (n : Nat) (lps : List Nat) (ty v : Expr) (c : ValCert)
    (k : Nat) (hk : k ∈ ty.consts ++ v.consts) (hnot : env.contains k = false) :
    checkValue env n lps ty v c = none := by
  unfold checkValue
  split
  · rename_i hpre
    have := List.all_eq_true.1 hpre.2.2.2.2 k hk
    rw [hnot] at this; contradiction
  · rfl

/-- A declaration whose type or value has a free variable (a dangling local) is refused,
whatever the certificate. -/
theorem checkValue_dangling (env : Env) (n : Nat) (lps : List Nat) (ty v : Expr) (c : ValCert)
    (hfv : ty.hasFVar = true ∨ v.hasFVar = true) : checkValue env n lps ty v c = none := by
  unfold checkValue
  split
  · rename_i hpre
    have hty := hpre.2.2.1
    have hv := hpre.2.2.2.1
    simp only [closedTerm, Bool.and_eq_true, Bool.not_eq_true'] at hty hv
    rcases hfv with h | h
    · rw [hty.2] at h; contradiction
    · rw [hv.2] at h; contradiction
  · rfl

/-! ## Untrusted certificate producer: conversion search

Search compares terms the way Lean's kernel does, without tracking types, and records the steps
it took as a `Skel`. A skeleton is not a certificate: `Elab` below types every term it mentions
and emits the `ConvCert`. -/

namespace Prover

/-- The steps of a conversion, untyped. -/
inductive Skel where
  | refl (e : Expr)
  | symm (s : Skel)
  | trans (s₁ s₂ : Skel)
  | beta (ty body arg : Expr)
  | delta (c : Nat) (us : List Level)
  | zetaLet (ty val body : Expr)
  | zetaFVar (x : Nat)
  | iota (r : Nat) (us : List Level) (pre : List Expr) (ctor : Nat) (cus : List Level)
      (cargs : List Expr) (extra : List Expr)
  | sortEq (u v : Level)
  | constLevels (c : Nat) (us vs : List Level)
  | congApp (s₁ s₂ : Skel)
  | congLam (x : Nat) (s₁ s₂ : Skel)
  | congForall (x : Nat) (s₁ s₂ : Skel)
  deriving Repr, Inhabited

def freshId (Γ : LCtx) : Nat := Γ.foldl (fun m d => Max.max m (d.id + 1)) 0

/-- One head step with its skeleton. -/
def stepC (env : Env) (Γ : LCtx) : Expr → Option (Skel × Expr)
  | .app f a =>
    match f with
    | .lam ty b => some (.beta ty b a, Expr.inst1 b a)
    | _ => (stepC env Γ f).map (fun p => (.congApp p.1 (.refl a), .app p.2 a))
  | .letE ty v b => some (.zetaLet ty v b, Expr.inst1 b v)
  | .const c us =>
    match env.defnVal? c with
    | some (lps, v) => if us.length = lps.length then some (.delta c us, v.instLevels lps us) else none
    | none => none
  | .fvar x =>
    match Γ.find? x with
    | some (.ldecl _ _ v) => some (.zetaFVar x, v)
    | _ => none
  | _ => none

/-- The reduct of `rec us pre (ctor cus cargs) extra`. -/
def iotaReduct (env : Env) (r : Nat) (us : List Level) (pre : List Expr) (k : Nat)
    (cargs extra : List Expr) : Option Expr := do
  let (lps, ri) ← env.recInfo? r
  let rule ← ri.rules.find? (fun rr => rr.ctor == k)
  if us.length = lps.length ∧ cargs.length = ri.nparams + rule.nfields then
    some (Expr.mkApps (rule.rhs.instLevels lps us)
      (pre.take (ri.nparams + ri.nmotives + ri.nminors) ++ cargs.drop ri.nparams ++ extra))
  else none

/-- An `ι` step at the head of a recursor application, if the major is a constructor
application. -/
def iotaC (env : Env) (e : Expr) : Option (Skel × Expr) :=
  match Expr.getAppFnArgs e with
  | (.const r us, args) => do
    let (_, ri) ← env.recInfo? r
    let n := ri.nparams + ri.nmotives + ri.nminors + ri.nindices
    let major ← args[n]?
    match Expr.getAppFnArgs major with
    | (.const k cus, cargs) =>
      let rhs ← iotaReduct env r us (args.take n) k cargs (args.drop (n + 1))
      some (.iota r us (args.take n) k cus cargs (args.drop (n + 1)), rhs)
    | _ => none
  | _ => none

def whnfC (env : Env) (Γ : LCtx) : Nat → Expr → Skel × Expr
  | 0, e => (.refl e, e)
  | n + 1, e =>
    match stepC env Γ e with
    | some (c, e') => let r := whnfC env Γ n e'; (.trans c r.1, r.2)
    | none =>
      match iotaC env e with
      | some (c, e') => let r := whnfC env Γ n e'; (.trans c r.1, r.2)
      | none => (.refl e, e)

def defeqC (env : Env) : Nat → LCtx → Expr → Expr → Option Skel
  | 0, _, a, b => if a = b then some (.refl a) else none
  | n + 1, Γ, a, b =>
    if a = b then some (.refl a) else
    let (ca, a') := whnfC env Γ n a
    let (cb, b') := whnfC env Γ n b
    let close (c : Skel) : Skel := .trans ca (.trans c (.symm cb))
    if a' = b' then some (close (.refl a')) else
    match a', b' with
    | .app f x, .app g y => do
      let c₁ ← defeqC env n Γ f g
      let c₂ ← defeqC env n Γ x y
      pure (close (.congApp c₁ c₂))
    | .sort u, .sort v => if Level.equiv u v then some (close (.sortEq u v)) else none
    | .const c us, .const d vs =>
      if c = d ∧ Level.equivList us vs then some (close (.constLevels c us vs)) else none
    | .forallE A B, .forallE A' B' => do
      let x := freshId Γ
      let c₁ ← defeqC env n Γ A A'
      let c₂ ← defeqC env n (.cdecl x A :: Γ) (Expr.inst1 B (.fvar x)) (Expr.inst1 B' (.fvar x))
      pure (close (.congForall x c₁ c₂))
    | .lam A B, .lam A' B' => do
      let x := freshId Γ
      let c₁ ← defeqC env n Γ A A'
      let c₂ ← defeqC env n (.cdecl x A :: Γ) (Expr.inst1 B (.fvar x)) (Expr.inst1 B' (.fvar x))
      pure (close (.congLam x c₁ c₂))
    | _, _ => none

/-- One head step that is not an unfolding: `β` or `ζ` of a head `let`. -/
def stepCoreC : Expr → Option (Skel × Expr)
  | .app f a =>
    match f with
    | .lam ty b => some (.beta ty b a, Expr.inst1 b a)
    | _ => (stepCoreC f).map (fun p => (.congApp p.1 (.refl a), .app p.2 a))
  | .letE ty v b => some (.zetaLet ty v b, Expr.inst1 b v)
  | _ => none

/-- Head normal form without unfolding definitions or `let`-bound variables: `β`, `ζ` of a head
`let`, and `ι` of a recursor whose major premise is a constructor application. -/
def whnfCoreC (env : Env) : Nat → Expr → Skel × Expr
  | 0, e => (.refl e, e)
  | n + 1, e =>
    match stepCoreC e with
    | some (c, e') => let r := whnfCoreC env n e'; (.trans c r.1, r.2)
    | none =>
      match iotaC env e with
      | some (c, e') => let r := whnfCoreC env n e'; (.trans c r.1, r.2)
      | none => (.refl e, e)

/-- The head of an application spine can be unfolded (a definition, or a `let`-bound variable);
its rank orders unfoldings: `let`-bound variables first, then later constants. -/
def unfoldRank (env : Env) (Γ : LCtx) (e : Expr) : Option Nat :=
  match (Expr.getAppFnArgs e).1 with
  | .const c _ => (env.defnVal? c).map (fun _ => c)
  | .fvar x =>
    match Γ.find? x with
    | some (.ldecl _ _ _) => some (2 ^ 32 + x)
    | _ => none
  | _ => none

/-- `f a₁ … aₙ ≡ f b₁ … bₙ` from the arguments' skeletons. -/
def congSpine (f : Expr) : List Skel → Skel :=
  List.foldl (fun acc c => .congApp acc c) (.refl f)

/-- Conversion by lazy unfolding: reduce both sides without unfolding, compare, try congruence of
two spines with the same head, and only then unfold the head of higher rank (both, when the ranks
are equal). Untrusted, like everything in `Prover`: incomplete where `defeqC` is complete
(`convC` falls back to `defeqC`), and cheaper when two sides meet before they are unfolded. -/
def lazyDefeqC (env : Env) : Nat → LCtx → Expr → Expr → Option Skel
  | 0, _, a, b => if a = b then some (.refl a) else none
  | n + 1, Γ, a, b =>
    if a = b then some (.refl a) else
    let (ca, a') := whnfCoreC env n a
    let (cb, b') := whnfCoreC env n b
    let close (c : Skel) : Skel := .trans ca (.trans c (.symm cb))
    if a' = b' then some (close (.refl a')) else
    let (fa, as) := Expr.getAppFnArgs a'
    let (fb, bs) := Expr.getAppFnArgs b'
    let cong : Option Skel :=
      if fa = fb ∧ as.length = bs.length ∧ 0 < as.length then
        (List.zip as bs).mapM (fun p => lazyDefeqC env n Γ p.1 p.2) |>.map (congSpine fa)
      else none
    match cong with
    | some c => some (close c)
    | none =>
      let unfold (e : Expr) : Option (Skel × Expr) := stepC env Γ e
      match unfoldRank env Γ a', unfoldRank env Γ b' with
      | some ra, some rb =>
        if ra = rb then do
          let (c₁, a'') ← unfold a'
          let (c₂, b'') ← unfold b'
          let c ← lazyDefeqC env n Γ a'' b''
          pure (close (.trans c₁ (.trans c (.symm c₂))))
        else if rb < ra then do
          let (c₁, a'') ← unfold a'
          let c ← lazyDefeqC env n Γ a'' b'
          pure (close (.trans c₁ c))
        else do
          let (c₂, b'') ← unfold b'
          let c ← lazyDefeqC env n Γ a' b''
          pure (close (.trans c (.symm c₂)))
      | some _, none => do
        let (c₁, a'') ← unfold a'
        let c ← lazyDefeqC env n Γ a'' b'
        pure (close (.trans c₁ c))
      | none, some _ => do
        let (c₂, b'') ← unfold b'
        let c ← lazyDefeqC env n Γ a' b''
        pure (close (.trans c (.symm c₂)))
      | none, none =>
        match a', b' with
        | .sort u, .sort v => if Level.equiv u v then some (close (.sortEq u v)) else none
        | .const c us, .const d vs =>
          if c = d ∧ Level.equivList us vs then some (close (.constLevels c us vs)) else none
        | .forallE A B, .forallE A' B' => do
          let x := freshId Γ
          let c₁ ← lazyDefeqC env n Γ A A'
          let c₂ ← lazyDefeqC env n (.cdecl x A :: Γ) (Expr.inst1 B (.fvar x)) (Expr.inst1 B' (.fvar x))
          pure (close (.congForall x c₁ c₂))
        | .lam A B, .lam A' B' => do
          let x := freshId Γ
          let c₁ ← lazyDefeqC env n Γ A A'
          let c₂ ← lazyDefeqC env n (.cdecl x A :: Γ) (Expr.inst1 B (.fvar x)) (Expr.inst1 B' (.fvar x))
          pure (close (.congLam x c₁ c₂))
        | _, _ => none

/-- A conversion skeleton: `lazyDefeqC` first when `lazy`, then `defeqC`. -/
def convC (env : Env) (lazy : Bool) (n : Nat) (Γ : LCtx) (a b : Expr) : Option Skel :=
  if lazy then (lazyDefeqC env n Γ a b).orElse (fun _ => defeqC env n Γ a b) else defeqC env n Γ a b

/-! ### Elaboration of skeletons into typed certificates

`Elab` types every term a skeleton mentions. After `a ≡ b : A` it remembers `b : A`
(`HasType.ofDefEq`), so the next step of a reduction finds the type of its left-hand side without
inferring the reduct again. A type found by search is compared by search again and the resulting
skeleton elaborated in turn.

The typing read off each step of a reduction contains the steps before it, so the tree of a
certificate can be exponentially larger than the number of steps `Elab` takes. The elaborator is
therefore generic in the certificate: over `listMemo` it builds the trees `TyCert` and `ConvCert`,
which reduce in the kernel, and over a table (`hashMemo` in `PanZk.ZkLean.LeanProver`) it appends one
node to a `CertGraph` for each step it takes, for the producers that walk one. -/

/-- The last step of a typing certificate over the typings `τ` and the equations `κ` it uses: the
constructors of `TyCert`. -/
inductive TyNode (τ κ : Type) where
  | fvar (x : Nat)
  | sort (u : Level)
  | const (c : Nat) (us : List Level)
  | app (cf ca : τ)
  | lam (x : Nat) (cA cb : τ)
  | forallE (x : Nat) (cA cB : τ)
  | letE (x : Nat) (cA cv cb : τ)
  | lit (n : Nat)
  | proj (s i : Nat) (ce : τ)
  | conv (c : τ) (cc : κ)
  | ofDefEq (c : κ)

/-- The last step of an equation's certificate: the constructors of `ConvCert`. -/
inductive ConvNode (τ κ : Type) where
  | refl (c : τ)
  | symm (c : κ)
  | trans (c₁ c₂ : κ)
  | convType (c cA : κ)
  | beta (cf ca : τ)
  | delta (c : τ)
  | zetaLet (c : τ)
  | zetaFVar (x : Nat)
  | iota (r : Nat) (us : List Level) (pre : List Expr) (ctor : Nat) (cus : List Level)
      (cargs : List Expr) (extra : List Expr) (c : τ)
  | projStruct (s i : Nat) (ctor : Nat) (cus : List Level) (cargs : List Expr) (c : τ)
  | natLitSucc (n : Nat) (c : τ)
  | natLitZero (c : τ)
  | sortEq (v : Level) (c : τ)
  | constLevels (vs : List Level) (c : τ)
  | congApp (c₁ c₂ : κ)
  | congLam (x : Nat) (c₁ c₂ : κ)
  | congForall (x : Nat) (c₁ c₂ : κ)
  | congProj (s i : Nat) (c : κ)
  | etaLam (cf : τ)
  | proofIrrel (cp cq cP : τ)

/-- The certificate tree with this last step. -/
def TyNode.tree : TyNode TyCert ConvCert → TyCert
  | .fvar x => .fvar x
  | .sort u => .sort u
  | .const c us => .const c us
  | .app cf ca => .app cf ca
  | .lam x cA cb => .lam x cA cb
  | .forallE x cA cB => .forallE x cA cB
  | .letE x cA cv cb => .letE x cA cv cb
  | .lit n => .lit n
  | .proj s i ce => .proj s i ce
  | .conv c cc => .conv c cc
  | .ofDefEq c => .ofDefEq c

def ConvNode.tree : ConvNode TyCert ConvCert → ConvCert
  | .refl c => .refl c
  | .symm c => .symm c
  | .trans c₁ c₂ => .trans c₁ c₂
  | .convType c cA => .convType c cA
  | .beta cf ca => .beta cf ca
  | .delta c => .delta c
  | .zetaLet c => .zetaLet c
  | .zetaFVar x => .zetaFVar x
  | .iota r us pre k cus cargs extra c => .iota r us pre k cus cargs extra c
  | .projStruct s i k cus cargs c => .projStruct s i k cus cargs c
  | .natLitSucc n c => .natLitSucc n c
  | .natLitZero c => .natLitZero c
  | .sortEq v c => .sortEq v c
  | .constLevels vs c => .constLevels vs c
  | .congApp c₁ c₂ => .congApp c₁ c₂
  | .congLam x c₁ c₂ => .congLam x c₁ c₂
  | .congForall x c₁ c₂ => .congForall x c₁ c₂
  | .congProj s i c => .congProj s i c
  | .etaLam cf => .etaLam cf
  | .proofIrrel cp cq cP => .proofIrrel cp cq cP

/-- The nodes of a certificate graph. A node names the nodes it uses, typings and equations alike, by
their positions, which are smaller than its own. -/
abbrev CertNodes := Array (TyNode Nat Nat ⊕ ConvNode Nat Nat)

/-- A typing certificate as a graph: a part used many times is one node. -/
structure CertGraph where
  nodes : CertNodes
  root : Nat
  deriving Inhabited

def addTy (n : TyNode Nat Nat) : StateM CertNodes Nat := modifyGet fun g => (g.size, g.push (.inl n))
def addConv (n : ConvNode Nat Nat) : StateM CertNodes Nat := modifyGet fun g => (g.size, g.push (.inr n))

mutual
/-- Append the nodes of a tree. -/
def tyNodes : TyCert → StateM CertNodes Nat
  | .fvar x => addTy (.fvar x)
  | .sort u => addTy (.sort u)
  | .const c us => addTy (.const c us)
  | .app cf ca => do addTy (.app (← tyNodes cf) (← tyNodes ca))
  | .lam x cA cb => do addTy (.lam x (← tyNodes cA) (← tyNodes cb))
  | .forallE x cA cB => do addTy (.forallE x (← tyNodes cA) (← tyNodes cB))
  | .letE x cA cv cb => do addTy (.letE x (← tyNodes cA) (← tyNodes cv) (← tyNodes cb))
  | .lit n => addTy (.lit n)
  | .proj s i ce => do addTy (.proj s i (← tyNodes ce))
  | .conv c cc => do addTy (.conv (← tyNodes c) (← convNodes cc))
  | .ofDefEq c => do addTy (.ofDefEq (← convNodes c))

def convNodes : ConvCert → StateM CertNodes Nat
  | .refl c => do addConv (.refl (← tyNodes c))
  | .symm c => do addConv (.symm (← convNodes c))
  | .trans c₁ c₂ => do addConv (.trans (← convNodes c₁) (← convNodes c₂))
  | .convType c cA => do addConv (.convType (← convNodes c) (← convNodes cA))
  | .beta cf ca => do addConv (.beta (← tyNodes cf) (← tyNodes ca))
  | .delta c => do addConv (.delta (← tyNodes c))
  | .zetaLet c => do addConv (.zetaLet (← tyNodes c))
  | .zetaFVar x => addConv (.zetaFVar x)
  | .iota r us pre k cus cargs extra c => do addConv (.iota r us pre k cus cargs extra (← tyNodes c))
  | .projStruct s i k cus cargs c => do addConv (.projStruct s i k cus cargs (← tyNodes c))
  | .natLitSucc n c => do addConv (.natLitSucc n (← tyNodes c))
  | .natLitZero c => do addConv (.natLitZero (← tyNodes c))
  | .sortEq v c => do addConv (.sortEq v (← tyNodes c))
  | .constLevels vs c => do addConv (.constLevels vs (← tyNodes c))
  | .congApp c₁ c₂ => do addConv (.congApp (← convNodes c₁) (← convNodes c₂))
  | .congLam x c₁ c₂ => do addConv (.congLam x (← convNodes c₁) (← convNodes c₂))
  | .congForall x c₁ c₂ => do addConv (.congForall x (← convNodes c₁) (← convNodes c₂))
  | .congProj s i c => do addConv (.congProj s i (← convNodes c))
  | .etaLam cf => do addConv (.etaLam (← tyNodes cf))
  | .proofIrrel cp cq cP => do addConv (.proofIrrel (← tyNodes cp) (← tyNodes cq) (← tyNodes cP))
end

/-- A tree as a graph, one node for each of its nodes. -/
def CertGraph.ofTree (c : TyCert) : CertGraph :=
  let (root, nodes) := (tyNodes c).run #[]
  ⟨nodes, root⟩

/-- A typing with its certificate. -/
structure TyJ (τ : Type := TyCert) where
  c : τ
  e : Expr
  A : Expr
  deriving Repr, Inhabited

/-- A typed equation with its certificate. -/
structure EqJ (κ : Type := ConvCert) where
  c : κ
  a : Expr
  b : Expr
  A : Expr
  deriving Repr, Inhabited

/-- What the elaborator keeps in its state `σ`: the typings already derived, by context and term, and
the certificates `τ`, `κ` it builds. -/
structure Memo (σ τ κ : Type) where
  find? : σ → LCtx → Expr → Option (TyJ τ)
  insert : σ → LCtx → TyJ τ → σ
  /-- A typing of a term at one given type, and a typing moved to a type other than its first. A
  table may keep none of these. -/
  findAt? : σ → LCtx → Expr → Expr → Option (TyJ τ)
  insertAt : σ → LCtx → TyJ τ → σ
  /-- The certificate with a given last step. -/
  ty : TyNode τ κ → σ → τ × σ
  conv : ConvNode τ κ → σ → κ × σ

/-- Association list and certificate trees: reduces in the kernel. -/
def listMemo : Memo (List (LCtx × TyJ)) TyCert ConvCert where
  find? s Γ e := (s.find? (fun p => decide (p.2.e = e ∧ p.1 = Γ))).map (·.2)
  insert s Γ j := (Γ, j) :: s
  findAt? _ _ _ _ := none
  insertAt s _ _ := s
  ty n s := (n.tree, s)
  conv n s := (n.tree, s)

/-- The search the elaborator calls on types. -/
structure Search where
  whnf : LCtx → Expr → Skel × Expr
  conv : LCtx → Expr → Expr → Option Skel
  /-- The variable that opens the binder of a term in a context: above every variable of the context. -/
  fresh : LCtx → Expr → Nat

section Elab
variable {σ τ κ : Type} (M : Memo σ τ κ) (T : TCtx) (S : Search)

abbrev Elab (σ : Type) (α : Type) := StateT σ Option α

def lookup (Γ : LCtx) (e : Expr) : Elab σ (Option (TyJ τ)) := do return M.find? (← get) Γ e

def mkTy (n : TyNode τ κ) : Elab σ τ := modifyGet (M.ty n)
def mkConv (n : ConvNode τ κ) : Elab σ κ := modifyGet (M.conv n)

/-- The typing `e : A` with last step `n`, remembered. -/
def record (Γ : LCtx) (n : TyNode τ κ) (e A : Expr) : Elab σ (TyJ τ) := do
  let j : TyJ τ := ⟨← mkTy M n, e, A⟩
  modify (fun s => M.insert s Γ j)
  return j

/-- Remember `b : A` after `a ≡ b : A`, unless `b` already has a type. -/
def note (Γ : LCtx) (q : EqJ κ) : Elab σ Unit := do
  if (M.find? (← get) Γ q.b).isNone then
    let _ ← record M Γ (.ofDefEq q.c) q.b q.A

mutual
/-- Type `e`. -/
def inferT : Nat → LCtx → Expr → Elab σ (TyJ τ)
  | 0, _, _ => failure
  | n + 1, Γ, e => do
    if let some j ← lookup M Γ e then return j
    match e with
    | .fvar x =>
      match Γ.find? x with
      | some d => record M Γ (.fvar x) e d.ty
      | none => failure
    | .sort u => record M Γ (.sort u) e (.sort (.succ u))
    | .const c us =>
      match T.env.find? c with
      | some ci => record M Γ (.const c us) e (ci.type.instLevels ci.lparams us)
      | none => failure
    | .lit (.natVal k) =>
      match T.env.natIds with
      | some (nat, _, _) => record M Γ (.lit k) e (.const nat [])
      | none => failure
    | .bvar _ => failure
    | .app f a => do
      let jf ← toPi n Γ (← inferT n Γ f)
      match jf.A with
      | .forallE A B =>
        let ja ← castTo n Γ (← inferT n Γ a) A
        record M Γ (.app jf.c ja.c) e (Expr.inst1 B a)
      | _ => failure
    | .lam A b => inferLam n Γ A b
    | .forallE A B => do
      let x := S.fresh Γ e
      let jA ← toSort n Γ (← inferT n Γ A)
      let Γ' := .cdecl x A :: Γ
      let jB ← toSort n Γ' (← inferT n Γ' (Expr.inst1 B (.fvar x)))
      match jA.A, jB.A with
      | .sort u, .sort v => record M Γ (.forallE x jA.c jB.c) e (.sort (.imax u v))
      | _, _ => failure
    | .letE A v b => do
      let x := S.fresh Γ e
      let jA ← toSort n Γ (← inferT n Γ A)
      let jv ← castTo n Γ (← inferT n Γ v) A
      let jb ← inferT n (.ldecl x A v :: Γ) (Expr.inst1 b (.fvar x))
      record M Γ (.letE x jA.c jv.c jb.c) e (Expr.inst1 (Expr.abstractAt x 0 jb.A) v)
    | .proj s i x => do
      let j ← inferT n Γ x
      let (sk, W) := S.whnf Γ j.A
      let j ← castBy n Γ j sk W
      match Expr.getAppFnArgs j.A with
      | (.const _ us, params) =>
        match projType T.env s us params x i with
        | some F => record M Γ (.proj s i j.c) e F
        | none => failure
      | _ => failure

/-- Type `fun (_ : A) => b` at a `Π` over `A` itself. -/
def inferLam : Nat → LCtx → Expr → Expr → Elab σ (TyJ τ)
  | 0, _, _, _ => failure
  | n + 1, Γ, A, b => do
    let x := S.fresh Γ (.lam A b)
    let jA ← toSort n Γ (← inferT n Γ A)
    let jb ← inferT n (.cdecl x A :: Γ) (Expr.inst1 b (.fvar x))
    record M Γ (.lam x jA.c jb.c) (.lam A b) (.forallE A (Expr.abstractAt x 0 jb.A))

/-- Move a typing along the skeleton `sk : j.A ≡ B`. -/
def castBy : Nat → LCtx → TyJ τ → Skel → Expr → Elab σ (TyJ τ)
  | 0, _, _, _, _ => failure
  | n + 1, Γ, j, sk, B => do
    if j.A = B then return j
    let q ← toSortEq n Γ (← elabT n Γ sk)
    return ⟨← mkTy M (.conv j.c q.c), j.e, q.b⟩

/-- Move a typing to a type found convertible by search. -/
def castTo : Nat → LCtx → TyJ τ → Expr → Elab σ (TyJ τ)
  | 0, _, _, _ => failure
  | n + 1, Γ, j, B => do
    if j.A = B then return j
    if let some j' := M.findAt? (← get) Γ j.e B then return j'
    let some sk := S.conv Γ j.A B | failure
    let j' ← castBy n Γ j sk B
    modify (fun s => M.insertAt s Γ j')
    return j'

def toPi : Nat → LCtx → TyJ τ → Elab σ (TyJ τ)
  | 0, _, _ => failure
  | n + 1, Γ, j =>
    match j.A with
    | .forallE _ _ => return j
    | _ => do
      let (sk, W) := S.whnf Γ j.A
      castBy n Γ j sk W

def toSort : Nat → LCtx → TyJ τ → Elab σ (TyJ τ)
  | 0, _, _ => failure
  | n + 1, Γ, j =>
    match j.A with
    | .sort _ => return j
    | _ => do
      let (sk, W) := S.whnf Γ j.A
      castBy n Γ j sk W

/-- Move an equation along the skeleton `sk : q.A ≡ B`. -/
def recastBy : Nat → LCtx → EqJ κ → Skel → Expr → Elab σ (EqJ κ)
  | 0, _, _, _, _ => failure
  | n + 1, Γ, q, sk, B => do
    if q.A = B then return q
    let r ← toSortEq n Γ (← elabT n Γ sk)
    return ⟨← mkConv M (.convType q.c r.c), q.a, q.b, r.b⟩

/-- Move an equation to a type found convertible by search. -/
def recastTo : Nat → LCtx → EqJ κ → Expr → Elab σ (EqJ κ)
  | 0, _, _, _ => failure
  | n + 1, Γ, q, B => do
    if q.A = B then return q
    let some sk := S.conv Γ q.A B | failure
    recastBy n Γ q sk B

/-- An equation of types at a sort. -/
def toSortEq : Nat → LCtx → EqJ κ → Elab σ (EqJ κ)
  | 0, _, _ => failure
  | n + 1, Γ, q =>
    match q.A with
    | .sort _ => return q
    | _ => do
      let (sk, W) := S.whnf Γ q.A
      recastBy n Γ q sk W

/-- Type a skeleton, and remember the type of its right-hand side. -/
def elabT : Nat → LCtx → Skel → Elab σ (EqJ κ)
  | 0, _, _ => failure
  | n + 1, Γ, sk => do
    let q ← elabStep n Γ sk
    note M Γ q
    return q

def elabStep : Nat → LCtx → Skel → Elab σ (EqJ κ)
  | 0, _, _ => failure
  | n + 1, Γ, sk =>
    match sk with
    | .refl e => do
      let j ← inferT n Γ e
      return ⟨← mkConv M (.refl j.c), e, e, j.A⟩
    | .symm s => do
      let q ← elabT n Γ s
      return ⟨← mkConv M (.symm q.c), q.b, q.a, q.A⟩
    | .trans (.refl _) s => elabT n Γ s
    | .trans s (.refl _) => elabT n Γ s
    | .trans s₁ s₂ => do
      let q₁ ← elabT n Γ s₁
      let q₂ ← recastTo n Γ (← elabT n Γ s₂) q₁.A
      return ⟨← mkConv M (.trans q₁.c q₂.c), q₁.a, q₂.b, q₁.A⟩
    | .beta A b a => do
      let jf ← inferT n Γ (.lam A b)
      let jf ← match jf.A with
        | .forallE A' _ => if A' = A then pure jf else inferLam n Γ A b
        | _ => inferLam n Γ A b
      match jf.A with
      | .forallE _ B =>
        let ja ← castTo n Γ (← inferT n Γ a) A
        return ⟨← mkConv M (.beta jf.c ja.c), .app (.lam A b) a, Expr.inst1 b a, Expr.inst1 B a⟩
      | _ => failure
    | .delta c us => do
      let j ← inferT n Γ (.const c us)
      match T.env.defnVal? c with
      | some (lps, v) => return ⟨← mkConv M (.delta j.c), j.e, v.instLevels lps us, j.A⟩
      | none => failure
    | .zetaLet ty v b => do
      let j ← inferT n Γ (.letE ty v b)
      return ⟨← mkConv M (.zetaLet j.c), j.e, Expr.inst1 b v, j.A⟩
    | .zetaFVar x =>
      match Γ.find? x with
      | some (.ldecl _ ty v) => return ⟨← mkConv M (.zetaFVar x), .fvar x, v, ty⟩
      | _ => failure
    | .iota r us pre k cus cargs extra => do
      let e := Expr.mkApps (.const r us) (pre ++ [Expr.mkApps (.const k cus) cargs] ++ extra)
      let j ← inferT n Γ e
      match iotaReduct T.env r us pre k cargs extra with
      | some rhs => return ⟨← mkConv M (.iota r us pre k cus cargs extra j.c), e, rhs, j.A⟩
      | none => failure
    | .sortEq u v => do
      let j ← inferT n Γ (.sort u)
      return ⟨← mkConv M (.sortEq v j.c), .sort u, .sort v, j.A⟩
    | .constLevels c us vs => do
      let j ← inferT n Γ (.const c us)
      return ⟨← mkConv M (.constLevels vs j.c), .const c us, .const c vs, j.A⟩
    | .congApp s₁ s₂ => do
      let q₁ ← elabT n Γ s₁
      let q₁ ← match q₁.A with
        | .forallE _ _ => pure q₁
        | _ => do
          let (sk, W) := S.whnf Γ q₁.A
          recastBy n Γ q₁ sk W
      match q₁.A with
      | .forallE A B =>
        let q₂ ← recastTo n Γ (← elabT n Γ s₂) A
        return ⟨← mkConv M (.congApp q₁.c q₂.c), .app q₁.a q₂.a, .app q₁.b q₂.b,
          Expr.inst1 B q₂.a⟩
      | _ => failure
    | .congLam x s₁ s₂ => do
      let q₁ ← toSortEq n Γ (← elabT n Γ s₁)
      let q₂ ← elabT n (.cdecl x q₁.a :: Γ) s₂
      return ⟨← mkConv M (.congLam x q₁.c q₂.c), .lam q₁.a (Expr.abstractAt x 0 q₂.a),
        .lam q₁.b (Expr.abstractAt x 0 q₂.b), .forallE q₁.a (Expr.abstractAt x 0 q₂.A)⟩
    | .congForall x s₁ s₂ => do
      let q₁ ← toSortEq n Γ (← elabT n Γ s₁)
      let Γ' := .cdecl x q₁.a :: Γ
      let q₂ ← toSortEq n Γ' (← elabT n Γ' s₂)
      match q₁.A, q₂.A with
      | .sort u, .sort v =>
        return ⟨← mkConv M (.congForall x q₁.c q₂.c), .forallE q₁.a (Expr.abstractAt x 0 q₂.a),
          .forallE q₁.b (Expr.abstractAt x 0 q₂.b), .sort (.imax u v)⟩
      | _, _ => failure
end

/-- Type `e` at a sort. -/
def sortT (n : Nat) (Γ : LCtx) (e : Expr) : Elab σ (TyJ τ) := do toSort M T S n Γ (← inferT M T S n Γ e)

/-- Type `e` at `A`. -/
def proveT (n : Nat) (Γ : LCtx) (e A : Expr) : Elab σ (TyJ τ) := do
  castTo M T S n Γ (← inferT M T S n Γ e) A

end Elab

/-! ### Entry points over `whnfC` / `convC` -/

/-- Conversion by `convC env lazy` with search fuel `n`. -/
def searchC (env : Env) (lazy : Bool) (n : Nat) : Search := 
  ⟨fun Γ => whnfC env Γ n, convC env lazy n, fun Γ _ => freshId Γ⟩

/-- Elaboration nests more deeply than search: each step of a reduction is one level. -/
def elabFuel (fuel : Nat) : Nat := 20 * fuel

/-- A typing certificate, with conversions by `convC env lazy`. -/
def inferL (env : Env) (lps : List Nat) (lazy : Bool) (fuel : Nat) (Γ : LCtx) (e : Expr) : Option TyCert :=
  ((inferT listMemo ⟨env, lps⟩ (searchC env lazy fuel) (elabFuel fuel) Γ e).run' []).map (·.c)

def infer (env : Env) (lps : List Nat) : Nat → LCtx → Expr → Option TyCert := inferL env lps false

/-- A certificate of `e : A`. -/
def proveL (env : Env) (lps : List Nat) (lazy : Bool) (fuel : Nat) (Γ : LCtx) (e A : Expr) : Option TyCert :=
  ((proveT listMemo ⟨env, lps⟩ (searchC env lazy fuel) (elabFuel fuel) Γ e A).run' []).map (·.c)

/-- A certificate of `a ≡ b`, at the type elaboration finds. -/
def equate (env : Env) (lps : List Nat) (fuel : Nat) (Γ : LCtx) (a b : Expr) : Option ConvCert := do
  let sk ← defeqC env fuel Γ a b
  ((elabT listMemo ⟨env, lps⟩ (searchC env false fuel) (elabFuel fuel) Γ sk).run' []).map (·.c)

/-- A sort certificate for `e` in `Γ`. -/
def sortC (env : Env) (lps : List Nat) (fuel : Nat) (Γ : LCtx) (e : Expr) : Option (TyCert × Level) := do
  let j ← (sortT listMemo ⟨env, lps⟩ (searchC env false fuel) (elabFuel fuel) Γ e).run' []
  match j.A with
  | .sort u => pure (j.c, u)
  | _ => none

def valueC (env : Env) (lps : List Nat) (fuel : Nat) (ty v : Expr) : Option ValCert := do
  let (ctype, _) ← sortC env lps fuel [] ty
  let cval ← proveL env lps false fuel [] v ty
  pure ⟨ctype, cval⟩

def fieldsC (env : Env) (lps : List Nat) (fuel nparams : Nat) (ct : Expr) :
    Option (List TyCert × List Level) := do
  let fs ← fieldCtxs nparams ct
  let rs ← fs.mapM (fun f => sortC env lps fuel f.1 f.2)
  pure (rs.map (·.1), rs.map (·.2))

/-- An admission certificate for `blk`, with head-step counts `steps` for positivity. -/
def indC (env : Env) (fuel : Nat) (blk : IndBlock) (steps : List (List (List (List Nat)))) :
    Option IndDeclCert := do
  let lps := blk.lparams
  let te := tmpEnv env blk
  let types ← blk.types.mapM (fun t => (sortC env lps fuel [] t.type).map (·.1))
  let ctors ← blk.types.mapM (fun t =>
    t.ctors.mapM (fun k => (sortC te lps fuel [] k.2).map (·.1)))
  let fl ← blk.types.mapM (fun t => t.ctors.mapM (fun k => fieldsC te lps fuel blk.nparams k.2))
  pure ⟨types, ctors, fl.map (·.map (·.1)), ⟨steps, fl.map (·.map (·.2))⟩⟩

/-- Default positivity steps: none at any level, one entry per field. -/
def noSteps (blk : IndBlock) : List (List (List (List Nat))) :=
  blk.types.map (fun t => t.ctors.map (fun k =>
    match Expr.openPis blk.nparams 0 k.2 with
    | some (_, rest) => List.replicate (Expr.piArity rest) []
    | none => []))

end Prover

end PanZk.ZkLean
