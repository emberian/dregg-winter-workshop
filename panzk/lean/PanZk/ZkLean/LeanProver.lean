/-
# PanZk.ZkLean.LeanProver — untrusted: certificate search for terms the Lean kernel accepted

`Prover.whnfC` fires `ι` only when a recursor's major premise is already a constructor
application. The Lean kernel reduces the major premise first, so a term it accepted can need

    Nat.rec z s (evalE (Exp.lit n) st)  ≡  Nat.rec z s n

where the major premise becomes a constructor only after `δ` and `ι` of its own. An interpreter
defined by recursors meets this at every operand.

`whnfM` is `whnfC` with that step: when no head step applies and the head is a recursor whose
major premise is not a constructor application, the major premise is reduced, the reduction is
placed in the spine by congruence, and `ι` fires if a constructor appeared. `defeqM`, `lazyDefeqM`
and `convM` are `defeqC`, `lazyDefeqC` and `convC` over it.

These functions compare untyped terms and record their steps as a `Skel`. `searchM` packages them
as a `Search`, and the elaborator of `PanZk.ZkLean.TypeCheckCert` turns a skeleton into a typed
certificate: `inferM` types a term and `proveM` types it at a given type. Both keep the typings
found so far in a hash table (`hashMemo`), for compiled programs; `listMemo` is the table the kernel
can evaluate. The certificates are directed graphs with much sharing (the left side of each step
is typed by the step before it), so a consumer that walks one as a tree takes time out of
proportion to it; `SlabEmit.Prover.flatten` visits each node once.

Two choices keep the certificates small. Consecutive steps inside the function of an application
are joined under one congruence (`Skel.seq`), and an `ι` step of an applied recursor is an `ι` step of
the recursor application proper under congruences (`iotaM`), which is the step the flat tables hold.

Nothing here is trusted: a certificate is checked by `checkConv` / `checkTy`, or by the rows it is
flattened to.
-/
import PanZk.ZkLean.TypeCheckCert
import PanZk.ZkLean.PtrCache
import Std.Data.HashMap

namespace PanZk.ZkLean.Prover

set_option autoImplicit false

/-- How many binders are nested in a term. -/
def binderHeight : Expr → Nat
  | .app f a => max (binderHeight f) (binderHeight a)
  | .lam A b | .forallE A b => max (binderHeight A) (binderHeight b + 1)
  | .letE A v b => max (max (binderHeight A) (binderHeight v)) (binderHeight b + 1)
  | .proj _ _ e => binderHeight e
  | _ => 0

/-- The variable that opens the outermost binder of `e` in `Γ`. Numbered by depth alone, one closed
term would be opened with other variables in every context, and its substitution rows, which name
no context, written again. From `base` on, the binders of a lemma are numbered from the lemma, not
from the telescope of lemmas around it, which nests deeper than the bound here and stays below
`base`. -/
def freshM (base : Nat) (Γ : LCtx) (e : Expr) : Nat :=
  if binderHeight e ≤ 32 then max (freshId Γ) base else freshId Γ

/-- A recursor application whose major premise is present: the head, the arguments and the
position of the major premise. -/
def recMajor? (env : Env) (e : Expr) : Option (Expr × List Expr × Nat) :=
  match Expr.getAppFnArgs e with
  | (.const r us, args) =>
    match env.recInfo? r with
    | some (_, ri) =>
      let n := ri.nparams + ri.nmotives + ri.nminors + ri.nindices
      if n < args.length then some (.const r us, args, n) else none
    | none => none
  | _ => none

/-- `f ≡ f'` applied to `as`. -/
def congArgs (c : Skel) (as : List Expr) : Skel := as.foldl (fun acc a => .congApp acc (.refl a)) c

/-- `f a₁ … aₙ ≡ f a₁ … aᵢ' … aₙ` from `c : aᵢ ≡ aᵢ'`. -/
def congArgAt (f : Expr) (args : List Expr) (i : Nat) (c : Skel) : Skel :=
  congArgs (.congApp (.refl (Expr.mkApps f (args.take i))) c) (args.drop (i + 1))

/-- `a` then `b`, with two adjacent congruences of one application joined. -/
def Skel.seq : Skel → Skel → Skel
  | .refl _, b => b
  | a, .refl _ => a
  | .congApp f a, .congApp g b => .congApp (seq f g) (seq a b)
  | .trans a b, c => seq a (seq b c)
  | .congApp f a, .trans (.congApp g b) c => .trans (.congApp (seq f g) (seq a b)) c
  | a, b => .trans a b
termination_by structural a => a

/-- `iotaC`, with the arguments after the major premise outside the `ι` step. -/
def iotaM (env : Env) (e : Expr) : Option (Skel × Expr) :=
  match iotaC env e with
  | some (.iota r us pre k cus cargs extra, e') =>
    some (congArgs (.iota r us pre k cus cargs []) extra, e')
  | _ => none

/-- Head normal form with the major premise of a stuck recursor reduced. -/
def whnfM (env : Env) (Γ : LCtx) : Nat → Expr → Skel × Expr
  | 0, e => (.refl e, e)
  | n + 1, e =>
    match stepC env Γ e with
    | some (c, e') => let r := whnfM env Γ n e'; (c.seq r.1, r.2)
    | none =>
      match iotaM env e with
      | some (c, e') => let r := whnfM env Γ n e'; (c.seq r.1, r.2)
      | none =>
        match recMajor? env e with
        | some (f, args, i) =>
          let m := whnfM env Γ n (args.getD i (.sort .zero))
          match iotaM env (Expr.mkApps f (args.set i m.2)) with
          | some (c, e') =>
            let r := whnfM env Γ n e'
            ((congArgAt f args i m.1).seq (c.seq r.1), r.2)
          | none => (.refl e, e)
        | none => (.refl e, e)

/-- `whnfCoreC` with the same step: no head unfolding, but a stuck recursor's major premise is
reduced by `whnfM` (unfolding included), as the kernel does. -/
def whnfCoreM (env : Env) (Γ : LCtx) : Nat → Expr → Skel × Expr
  | 0, e => (.refl e, e)
  | n + 1, e =>
    match stepCoreC e with
    | some (c, e') => let r := whnfCoreM env Γ n e'; (c.seq r.1, r.2)
    | none =>
      match iotaM env e with
      | some (c, e') => let r := whnfCoreM env Γ n e'; (c.seq r.1, r.2)
      | none =>
        match recMajor? env e with
        | some (f, args, i) =>
          let m := whnfM env Γ n (args.getD i (.sort .zero))
          match iotaM env (Expr.mkApps f (args.set i m.2)) with
          | some (c, e') =>
            let r := whnfCoreM env Γ n e'
            ((congArgAt f args i m.1).seq (c.seq r.1), r.2)
          | none => (.refl e, e)
        | none => (.refl e, e)

def defeqM (env : Env) (base : Nat) : Nat → LCtx → Expr → Expr → Option Skel
  | 0, _, a, b => if a = b then some (.refl a) else none
  | n + 1, Γ, a, b =>
    if a = b then some (.refl a) else
    let (ca, a') := whnfM env Γ n a
    let (cb, b') := whnfM env Γ n b
    let close (c : Skel) : Skel := ca.seq (c.seq (.symm cb))
    if a' = b' then some (close (.refl a')) else
    match a', b' with
    | .app f x, .app g y => do
      let c₁ ← defeqM env base n Γ f g
      let c₂ ← defeqM env base n Γ x y
      pure (close (.congApp c₁ c₂))
    | .sort u, .sort v => if Level.equiv u v then some (close (.sortEq u v)) else none
    | .const c us, .const d vs =>
      if c = d ∧ Level.equivList us vs then some (close (.constLevels c us vs)) else none
    | .forallE A B, .forallE A' B' => do
      let x := freshM base Γ (.app a' b')
      let c₁ ← defeqM env base n Γ A A'
      let c₂ ← defeqM env base n (.cdecl x A :: Γ) (Expr.inst1 B (.fvar x)) (Expr.inst1 B' (.fvar x))
      pure (close (.congForall x c₁ c₂))
    | .lam A B, .lam A' B' => do
      let x := freshM base Γ (.app a' b')
      let c₁ ← defeqM env base n Γ A A'
      let c₂ ← defeqM env base n (.cdecl x A :: Γ) (Expr.inst1 B (.fvar x)) (Expr.inst1 B' (.fvar x))
      pure (close (.congLam x c₁ c₂))
    | _, _ => none

/-- Conversion by lazy unfolding, as `lazyDefeqC`, over `whnfCoreM`. -/
def lazyDefeqM (env : Env) (base : Nat) : Nat → LCtx → Expr → Expr → Option Skel
  | 0, _, a, b => if a = b then some (.refl a) else none
  | n + 1, Γ, a, b =>
    if a = b then some (.refl a) else
    let (ca, a') := whnfCoreM env Γ n a
    let (cb, b') := whnfCoreM env Γ n b
    let close (c : Skel) : Skel := ca.seq (c.seq (.symm cb))
    if a' = b' then some (close (.refl a')) else
    let (fa, as) := Expr.getAppFnArgs a'
    let (fb, bs) := Expr.getAppFnArgs b'
    let cong : Option Skel :=
      if fa = fb ∧ as.length = bs.length ∧ 0 < as.length then
        (List.zip as bs).mapM (fun p => lazyDefeqM env base n Γ p.1 p.2) |>.map (congSpine fa)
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
          let c ← lazyDefeqM env base n Γ a'' b''
          pure (close (c₁.seq (c.seq (.symm c₂))))
        else if rb < ra then do
          let (c₁, a'') ← unfold a'
          let c ← lazyDefeqM env base n Γ a'' b'
          pure (close (c₁.seq c))
        else do
          let (c₂, b'') ← unfold b'
          let c ← lazyDefeqM env base n Γ a' b''
          pure (close (c.seq (.symm c₂)))
      | some _, none => do
        let (c₁, a'') ← unfold a'
        let c ← lazyDefeqM env base n Γ a'' b'
        pure (close (c₁.seq c))
      | none, some _ => do
        let (c₂, b'') ← unfold b'
        let c ← lazyDefeqM env base n Γ a' b''
        pure (close (c.seq (.symm c₂)))
      | none, none =>
        match a', b' with
        | .sort u, .sort v => if Level.equiv u v then some (close (.sortEq u v)) else none
        | .const c us, .const d vs =>
          if c = d ∧ Level.equivList us vs then some (close (.constLevels c us vs)) else none
        | .forallE A B, .forallE A' B' => do
          let x := freshM base Γ (.app a' b')
          let c₁ ← lazyDefeqM env base n Γ A A'
          let c₂ ← lazyDefeqM env base n (.cdecl x A :: Γ) (Expr.inst1 B (.fvar x)) (Expr.inst1 B' (.fvar x))
          pure (close (.congForall x c₁ c₂))
        | .lam A B, .lam A' B' => do
          let x := freshM base Γ (.app a' b')
          let c₁ ← lazyDefeqM env base n Γ A A'
          let c₂ ← lazyDefeqM env base n (.cdecl x A :: Γ) (Expr.inst1 B (.fvar x)) (Expr.inst1 B' (.fvar x))
          pure (close (.congLam x c₁ c₂))
        | _, _ => none

/-- A conversion skeleton: `lazyDefeqM` first, then `defeqM`. -/
def convM (env : Env) (n : Nat) (Γ : LCtx) (a b : Expr) (base : Nat := 0) : Option Skel :=
  (lazyDefeqM env base n Γ a b).orElse (fun _ => defeqM env base n Γ a b)

/-! ### Entry points -/

/-- Head normal forms by `whnfM` and conversions by `convM`, with search fuel `n`. -/
def searchM (env : Env) (n : Nat) (base : Nat := 0) : Search :=
  ⟨fun Γ => whnfM env Γ n, fun Γ a b => convM env n Γ a b base, freshM base⟩

deriving instance Hashable for Level
deriving instance Hashable for Lit
deriving instance Hashable for Expr

open PtrCache

/-- A term in its context, as a table key. The hash reads the variables of the context, not their
types and values. -/
structure Key where
  Γ : LCtx
  e : Expr

instance : BEq Key := ⟨fun a b => exprEq a.e b.e && ctxEq a.Γ b.Γ⟩
instance : Hashable Key := ⟨fun k => k.Γ.foldl (fun h d => mixHash h (hash d.id)) (hash k.e)⟩

/-- A closed term with a type of it, as a table key. -/
structure PKey where
  e : Expr
  A : Expr
  deriving Inhabited

instance : BEq PKey := ⟨fun a b => exprEq a.e b.e && exprEq a.A b.A⟩
instance : Hashable PKey := ⟨fun k => mixHash (hash k.e) (hash k.A)⟩

/-- Typings by context and term, typings at a second type, and the closed typings an enclosing `let`
binds, each with its variable: `named` finds those at a term's first type by the term alone (typing a
second type may itself need the term). -/
structure Typings where
  tab : Std.HashMap Key TyJ := {}
  casts : Std.HashMap (Key × PKey) TyJ := {}
  shared : Std.HashMap PKey Nat := {}
  named : Std.HashMap Key (Nat × Expr) := {}
  deriving Inhabited

/-- Typings in a hash table. A term `t : A` that an enclosing `let x : A := t` binds is typed by
`x ≡ t : A` in every context under the `let`. -/
def hashMemo : Memo Typings where
  find? s Γ e := match s.tab[Key.mk Γ e]? with
    | some j => some j
    | none =>
      if s.named.isEmpty then none
      else s.named[Key.mk [] e]?.map fun (x, A) => ⟨.ofDefEq (.zetaFVar x), e, A⟩
  insert s Γ j := { s with tab := s.tab.insert ⟨Γ, j.e⟩ j }
  findAt? s Γ e A := match s.shared[PKey.mk e A]? with
    | some x => some ⟨.ofDefEq (.zetaFVar x), e, A⟩
    | none => s.casts[(Key.mk Γ e, PKey.mk e A)]?
  insertAt s Γ j := { s with casts := s.casts.insert (⟨Γ, j.e⟩, ⟨j.e, j.A⟩) j }

/-- A typing of `e`, with head normal forms by `whnfM` and conversions by `convM`. -/
def inferJ (env : Env) (lps : List Nat) (fuel : Nat) (Γ : LCtx) (e : Expr) : Option TyJ :=
  (inferT hashMemo ⟨env, lps⟩ (searchM env fuel) (elabFuel fuel) Γ e).run' {}

def inferM (env : Env) (lps : List Nat) (fuel : Nat) (Γ : LCtx) (e : Expr) : Option TyCert :=
  (inferJ env lps fuel Γ e).map (·.c)

/-- The type `inferM`'s certificate gives `e`. -/
def typeM (env : Env) (lps : List Nat) (fuel : Nat) (Γ : LCtx) (e : Expr) : Option Expr :=
  (inferJ env lps fuel Γ e).map (·.A)

/-- A certificate of `e : A`. -/
def proveM (env : Env) (lps : List Nat) (fuel : Nat) (Γ : LCtx) (e A : Expr) : Option TyCert :=
  ((proveT hashMemo ⟨env, lps⟩ (searchM env fuel) (elabFuel fuel) Γ e A).run' {}).map (·.c)

/-! ### Closed terms shared by `let`

No rule moves a typing from a context to a larger one, so a closed term used under many binders is
typed again in each context: a recursor's minor premises and rule are, at every `ι` step. A `let`
moves it. Under `let x : A := t in e` the variable `x` unfolds to `t` at `A` in every context
(`zetaFVar`), and `HasType.ofDefEq` reads `t : A` off that equation. `x` need not occur in `e`. -/

/-- Nodes of a term. -/
def termSize : Expr → Nat
  | .app f a | .lam f a | .forallE f a => termSize f + termSize a + 1
  | .letE A v b => termSize A + termSize v + termSize b + 1
  | .proj _ _ e => termSize e + 1
  | _ => 1

/-- `e : A` under a `let` for each of the closed typings `ts`, for closed `e` and `A`. -/
def proveUnder (T : TCtx) (S : Search) (n : Nat) (e A : Expr) : List PKey → LCtx → Elab Typings TyJ
  | [], Γ => proveT hashMemo T S n Γ e A
  | t :: ts, Γ => do
    let first := (← inferT hashMemo T S n Γ t.e).A == t.A
    let j ← proveT hashMemo T S n Γ t.e t.A
    let jT ← sortT hashMemo T S n Γ t.A
    let x := freshId Γ
    modify fun s => { s with
      shared := s.shared.insert t x
      named := if first then s.named.insert ⟨[], t.e⟩ (x, t.A) else s.named }
    let r ← proveUnder T S n e A ts (.ldecl x t.A t.e :: Γ)
    return ⟨.letE x jT.c j.c r.c, .letE t.A t.e (Expr.abstractAt x 0 r.e), A⟩

/-- A certificate of a proof of the closed statement `A`: `e` under `let`s of `ts`, smaller terms
outside. -/
def proveShared (env : Env) (fuel : Nat) (e A : Expr) (ts : List PKey) (base : Nat := 0) :
    Option TyCert :=
  ((proveUnder ⟨env, []⟩ (searchM env fuel base) (elabFuel fuel) e A
    (ts.mergeSort (fun a b => termSize a.e ≤ termSize b.e)) []).run' {}).map (·.c)

end PanZk.ZkLean.Prover
