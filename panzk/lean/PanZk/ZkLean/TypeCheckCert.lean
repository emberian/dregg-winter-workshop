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

namespace PanZk.ZkLean

set_option autoImplicit false

inductive Decl where
  | defn (name : Nat) (lps : List Nat) (type value : Expr)
  | thm (name : Nat) (lps : List Nat) (type value : Expr)
  | induct (blk : IndBlock)
  | natLits (nat z succ : Nat)
  deriving DecidableEq, Repr, Inhabited

structure ValCert where
  ctype : TyCert
  csort : ConvCert
  cval : TyCert
  cconv : ConvCert
  deriving Repr, Inhabited

structure IndDeclCert where
  types : List (TyCert × ConvCert)
  ctors : List (List (TyCert × ConvCert))
  fields : List (List (List (TyCert × ConvCert)))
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

/-- `e : Sort u` by a typing certificate and a conversion of its type to a sort. -/
def checkSort (T : TCtx) (Γ : LCtx) (e : Expr) (c : TyCert × ConvCert) : Option Level :=
  match checkTy T Γ c.1, checkConv T Γ c.2 with
  | some (e', S), some (S', .sort u) => if e' = e ∧ S' = S then some u else none
  | _, _ => none

theorem checkSort_sound (T : TCtx) (Γ : LCtx) (e : Expr) (c : TyCert × ConvCert) (u : Level)
    (h : checkSort T Γ e c = some u) : HasType T Γ e (.sort u) := by
  unfold checkSort at h
  split at h
  · rename_i e' S S' u' h1 h2
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      cases h
      exact .conv (checkTy_sound T Γ c.1 _ _ h1) (checkConv_sound T Γ c.2 _ _ h2)
    · contradiction
  · contradiction

/-! ## Definitions and theorems -/

/-- The checks shared by `defn` and `thm`; returns the type's sort. -/
def checkValue (env : Env) (n : Nat) (lps : List Nat) (ty v : Expr) (c : ValCert) : Option Level :=
  if env.contains n = false ∧ nodup lps = true ∧ closedTerm ty = true ∧ closedTerm v = true ∧
      (ty.consts ++ v.consts).all env.contains = true then
    match checkSort ⟨env, lps⟩ [] ty (c.ctype, c.csort), checkTy ⟨env, lps⟩ [] c.cval,
        checkConv ⟨env, lps⟩ [] c.cconv with
    | some u, some (v', V), some (V', ty') => if v' = v ∧ V' = V ∧ ty' = ty then some u else none
    | _, _, _ => none
  else none

theorem checkValue_sound (env : Env) (n : Nat) (lps : List Nat) (ty v : Expr) (c : ValCert)
    (u : Level) (h : checkValue env n lps ty v c = some u) :
    HasType ⟨env, lps⟩ [] ty (.sort u) ∧ HasType ⟨env, lps⟩ [] v ty ∧ env.contains n = false ∧
      closedTerm ty = true ∧ closedTerm v = true := by
  unfold checkValue at h
  split at h
  · rename_i hpre
    split at h
    · rename_i u' v' V V' ty' hs hv hc
      split at h
      · rename_i heq
        obtain ⟨rfl, rfl, rfl⟩ := heq
        cases h
        exact ⟨checkSort_sound _ _ _ _ _ hs,
          .conv (checkTy_sound _ _ _ _ _ hv) (checkConv_sound _ _ _ _ _ hc),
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
def checkFields (T : TCtx) (nparams : Nat) (ct : Expr) (cs : List (TyCert × ConvCert))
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

/-! ## Untrusted certificate producer -/

namespace Prover

def freshId (Γ : LCtx) : Nat := Γ.foldl (fun m d => Max.max m (d.id + 1)) 0

/-- One head step with its certificate. -/
def stepC (env : Env) (Γ : LCtx) : Expr → Option (ConvCert × Expr)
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

/-- An `ι` step at the head of a recursor application, if the major is a constructor
application. -/
def iotaC (env : Env) (e : Expr) : Option (ConvCert × Expr) :=
  match Expr.getAppFnArgs e with
  | (.const r us, args) => do
    let (_, ri) ← env.recInfo? r
    let n := ri.nparams + ri.nmotives + ri.nminors + ri.nindices
    let major ← args[n]?
    match Expr.getAppFnArgs major with
    | (.const k cus, cargs) =>
      let c := ConvCert.iota r us (args.take n) k cus cargs (args.drop (n + 1))
      match checkConv ⟨env, []⟩ [] c with
      | some (_, rhs) => some (c, rhs)
      | none => none
    | _ => none
  | _ => none

def whnfC (env : Env) (Γ : LCtx) : Nat → Expr → ConvCert × Expr
  | 0, e => (.refl e, e)
  | n + 1, e =>
    match stepC env Γ e with
    | some (c, e') => let r := whnfC env Γ n e'; (.trans c r.1, r.2)
    | none =>
      match iotaC env e with
      | some (c, e') => let r := whnfC env Γ n e'; (.trans c r.1, r.2)
      | none => (.refl e, e)

def defeqC (env : Env) : Nat → LCtx → Expr → Expr → Option ConvCert
  | 0, _, a, b => if a = b then some (.refl a) else none
  | n + 1, Γ, a, b =>
    if a = b then some (.refl a) else
    let (ca, a') := whnfC env Γ n a
    let (cb, b') := whnfC env Γ n b
    let close (c : ConvCert) : ConvCert := .trans ca (.trans c (.symm cb))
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
def stepCoreC : Expr → Option (ConvCert × Expr)
  | .app f a =>
    match f with
    | .lam ty b => some (.beta ty b a, Expr.inst1 b a)
    | _ => (stepCoreC f).map (fun p => (.congApp p.1 (.refl a), .app p.2 a))
  | .letE ty v b => some (.zetaLet ty v b, Expr.inst1 b v)
  | _ => none

/-- Head normal form without unfolding definitions or `let`-bound variables: `β`, `ζ` of a head
`let`, and `ι` of a recursor whose major premise is a constructor application. -/
def whnfCoreC (env : Env) : Nat → Expr → ConvCert × Expr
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

/-- `f a₁ … aₙ ≡ f b₁ … bₙ` from the arguments' certificates. -/
def congSpine (f : Expr) : List ConvCert → ConvCert :=
  List.foldl (fun acc c => .congApp acc c) (.refl f)

/-- Conversion by lazy unfolding: reduce both sides without unfolding, compare, try congruence of
two spines with the same head, and only then unfold the head of higher rank (both, when the ranks
are equal). Untrusted, like everything in `Prover`: incomplete where `defeqC` is complete
(`inferL` falls back to `defeqC`), and cheaper when two sides meet before they are unfolded. -/
def lazyDefeqC (env : Env) : Nat → LCtx → Expr → Expr → Option ConvCert
  | 0, _, a, b => if a = b then some (.refl a) else none
  | n + 1, Γ, a, b =>
    if a = b then some (.refl a) else
    let (ca, a') := whnfCoreC env n a
    let (cb, b') := whnfCoreC env n b
    let close (c : ConvCert) : ConvCert := .trans ca (.trans c (.symm cb))
    if a' = b' then some (close (.refl a')) else
    let (fa, as) := Expr.getAppFnArgs a'
    let (fb, bs) := Expr.getAppFnArgs b'
    let cong : Option ConvCert :=
      if fa = fb ∧ as.length = bs.length ∧ 0 < as.length then
        (List.zip as bs).mapM (fun p => lazyDefeqC env n Γ p.1 p.2) |>.map (congSpine fa)
      else none
    match cong with
    | some c => some (close c)
    | none =>
      let unfold (e : Expr) : Option (ConvCert × Expr) := stepC env Γ e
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

/-- A conversion certificate: `lazyDefeqC` first when `lazy`, then `defeqC`. -/
def convC (env : Env) (lazy : Bool) (n : Nat) (Γ : LCtx) (a b : Expr) : Option ConvCert :=
  if lazy then (lazyDefeqC env n Γ a b).orElse (fun _ => defeqC env n Γ a b) else defeqC env n Γ a b

/-- A typing certificate, with conversions by `convC env lazy`. -/
def inferL (env : Env) (lps : List Nat) (lazy : Bool) : Nat → LCtx → Expr → Option TyCert
  | 0, _, _ => none
  | n + 1, Γ, e =>
    let T : TCtx := ⟨env, lps⟩
    match e with
    | .fvar x => some (.fvar x)
    | .sort u => some (.sort u)
    | .const c us => some (.const c us)
    | .lit (.natVal k) => some (.lit k)
    | .bvar _ => none
    | .app f a => do
      let cf ← inferL env lps lazy n Γ f
      let (_, F) ← checkTy T Γ cf
      let (cpi, F') := whnfC env Γ n F
      match F' with
      | .forallE A _ =>
        let ca ← inferL env lps lazy n Γ a
        let (_, A') ← checkTy T Γ ca
        let cdom ← convC env lazy n Γ A' A
        pure (.app cf cpi ca cdom)
      | _ => none
    | .lam A b => do
      let x := freshId Γ
      let cA ← inferL env lps lazy n Γ A
      let (_, S) ← checkTy T Γ cA
      let (cs, _) := whnfC env Γ n S
      let cb ← inferL env lps lazy n (.cdecl x A :: Γ) (Expr.inst1 b (.fvar x))
      pure (.lam x cA cs cb)
    | .forallE A B => do
      let x := freshId Γ
      let cA ← inferL env lps lazy n Γ A
      let (_, S) ← checkTy T Γ cA
      let (cs, _) := whnfC env Γ n S
      let Γ' := .cdecl x A :: Γ
      let cB ← inferL env lps lazy n Γ' (Expr.inst1 B (.fvar x))
      let (_, S₂) ← checkTy T Γ' cB
      let (cs₂, _) := whnfC env Γ' n S₂
      pure (.forallE x cA cs cB cs₂)
    | .letE A v b => do
      let x := freshId Γ
      let cA ← inferL env lps lazy n Γ A
      let (_, S) ← checkTy T Γ cA
      let (cs, _) := whnfC env Γ n S
      let cv ← inferL env lps lazy n Γ v
      let (_, V) ← checkTy T Γ cv
      let cvA ← convC env lazy n Γ V A
      let cb ← inferL env lps lazy n (.ldecl x A v :: Γ) (Expr.inst1 b (.fvar x))
      pure (.letE x cA cs cv cvA cb)
    | .proj s i e => do
      let ce ← inferL env lps lazy n Γ e
      let (_, E) ← checkTy T Γ ce
      let (cs, _) := whnfC env Γ n E
      pure (.proj s i ce cs)

def infer (env : Env) (lps : List Nat) : Nat → LCtx → Expr → Option TyCert := inferL env lps false

/-- A sort certificate for `e` in `Γ`. -/
def sortC (env : Env) (lps : List Nat) (fuel : Nat) (Γ : LCtx) (e : Expr) :
    Option (TyCert × ConvCert × Level) := do
  let c ← infer env lps fuel Γ e
  let (_, S) ← checkTy ⟨env, lps⟩ Γ c
  let (cs, S') := whnfC env Γ fuel S
  match S' with
  | .sort u => pure (c, cs, u)
  | _ => none

def valueC (env : Env) (lps : List Nat) (fuel : Nat) (ty v : Expr) : Option ValCert := do
  let (ctype, csort, _) ← sortC env lps fuel [] ty
  let cval ← infer env lps fuel [] v
  let (_, V) ← checkTy ⟨env, lps⟩ [] cval
  let cconv ← defeqC env fuel [] V ty
  pure ⟨ctype, csort, cval, cconv⟩

def fieldsC (env : Env) (lps : List Nat) (fuel nparams : Nat) (ct : Expr) :
    Option (List (TyCert × ConvCert) × List Level) := do
  let fs ← fieldCtxs nparams ct
  let rs ← fs.mapM (fun f => sortC env lps fuel f.1 f.2)
  pure (rs.map (fun r => (r.1, r.2.1)), rs.map (·.2.2))

/-- An admission certificate for `blk`, with head-step counts `steps` for positivity. -/
def indC (env : Env) (fuel : Nat) (blk : IndBlock) (steps : List (List (List (List Nat)))) :
    Option IndDeclCert := do
  let lps := blk.lparams
  let te := tmpEnv env blk
  let types ← blk.types.mapM (fun t => (sortC env lps fuel [] t.type).map (fun r => (r.1, r.2.1)))
  let ctors ← blk.types.mapM (fun t =>
    t.ctors.mapM (fun k => (sortC te lps fuel [] k.2).map (fun r => (r.1, r.2.1))))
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
