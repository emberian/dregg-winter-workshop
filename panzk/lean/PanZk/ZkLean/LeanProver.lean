/-
# PanZk.ZkLean.LeanProver — untrusted: certificate search for terms the Lean kernel accepted

`Prover.whnfC` fires `ι` only when a recursor's major premise is already a constructor
application. The Lean kernel reduces the major premise first, so a term it accepted can need

    Nat.rec z s (evalE (Exp.lit n) st)  ≡  Nat.rec z s n

where the major premise becomes a constructor only after `δ` and `ι` of its own. An interpreter
defined by recursors meets this at every operand.

`whnfM` is `whnfC` with that step: when no head step applies and the head is a recursor whose
major premise is not a constructor application, the major premise is reduced, the reduction is
placed in the spine by congruence, and `ι` fires if a constructor appeared. `defeqM`, `lazyDefeqM`,
`convM` and `inferM` are `defeqC`, `lazyDefeqC`, `convC` and `inferL` over it.

Nothing here is trusted: every certificate is checked by `checkConv` / `checkTy`, and by the
circuit. The steps are `congApp`, `refl`, `trans` and `iota`, which the flat tables already hold.
-/
import PanZk.ZkLean.TypeCheckCert

namespace PanZk.ZkLean.Prover

set_option autoImplicit false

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

/-- `f a₁ … aₙ ≡ f a₁ … aᵢ' … aₙ` from `c : aᵢ ≡ aᵢ'`. -/
def congArgAt (f : Expr) (args : List Expr) (i : Nat) (c : ConvCert) : ConvCert :=
  (args.drop (i + 1)).foldl (fun acc a => .congApp acc (.refl a))
    (.congApp (.refl (Expr.mkApps f (args.take i))) c)

/-- Head normal form with the major premise of a stuck recursor reduced. -/
def whnfM (env : Env) (Γ : LCtx) : Nat → Expr → ConvCert × Expr
  | 0, e => (.refl e, e)
  | n + 1, e =>
    match stepC env Γ e with
    | some (c, e') => let r := whnfM env Γ n e'; (.trans c r.1, r.2)
    | none =>
      match iotaC env e with
      | some (c, e') => let r := whnfM env Γ n e'; (.trans c r.1, r.2)
      | none =>
        match recMajor? env e with
        | some (f, args, i) =>
          let m := whnfM env Γ n (args.getD i (.sort .zero))
          match iotaC env (Expr.mkApps f (args.set i m.2)) with
          | some (c, e') =>
            let r := whnfM env Γ n e'
            (.trans (congArgAt f args i m.1) (.trans c r.1), r.2)
          | none => (.refl e, e)
        | none => (.refl e, e)

/-- `whnfCoreC` with the same step: no head unfolding, but a stuck recursor's major premise is
reduced by `whnfM` (unfolding included), as the kernel does. -/
def whnfCoreM (env : Env) (Γ : LCtx) : Nat → Expr → ConvCert × Expr
  | 0, e => (.refl e, e)
  | n + 1, e =>
    match stepCoreC e with
    | some (c, e') => let r := whnfCoreM env Γ n e'; (.trans c r.1, r.2)
    | none =>
      match iotaC env e with
      | some (c, e') => let r := whnfCoreM env Γ n e'; (.trans c r.1, r.2)
      | none =>
        match recMajor? env e with
        | some (f, args, i) =>
          let m := whnfM env Γ n (args.getD i (.sort .zero))
          match iotaC env (Expr.mkApps f (args.set i m.2)) with
          | some (c, e') =>
            let r := whnfCoreM env Γ n e'
            (.trans (congArgAt f args i m.1) (.trans c r.1), r.2)
          | none => (.refl e, e)
        | none => (.refl e, e)

def defeqM (env : Env) : Nat → LCtx → Expr → Expr → Option ConvCert
  | 0, _, a, b => if a = b then some (.refl a) else none
  | n + 1, Γ, a, b =>
    if a = b then some (.refl a) else
    let (ca, a') := whnfM env Γ n a
    let (cb, b') := whnfM env Γ n b
    let close (c : ConvCert) : ConvCert := .trans ca (.trans c (.symm cb))
    if a' = b' then some (close (.refl a')) else
    match a', b' with
    | .app f x, .app g y => do
      let c₁ ← defeqM env n Γ f g
      let c₂ ← defeqM env n Γ x y
      pure (close (.congApp c₁ c₂))
    | .sort u, .sort v => if Level.equiv u v then some (close (.sortEq u v)) else none
    | .const c us, .const d vs =>
      if c = d ∧ Level.equivList us vs then some (close (.constLevels c us vs)) else none
    | .forallE A B, .forallE A' B' => do
      let x := freshId Γ
      let c₁ ← defeqM env n Γ A A'
      let c₂ ← defeqM env n (.cdecl x A :: Γ) (Expr.inst1 B (.fvar x)) (Expr.inst1 B' (.fvar x))
      pure (close (.congForall x c₁ c₂))
    | .lam A B, .lam A' B' => do
      let x := freshId Γ
      let c₁ ← defeqM env n Γ A A'
      let c₂ ← defeqM env n (.cdecl x A :: Γ) (Expr.inst1 B (.fvar x)) (Expr.inst1 B' (.fvar x))
      pure (close (.congLam x c₁ c₂))
    | _, _ => none

/-- Conversion by lazy unfolding, as `lazyDefeqC`, over `whnfCoreM`. -/
def lazyDefeqM (env : Env) : Nat → LCtx → Expr → Expr → Option ConvCert
  | 0, _, a, b => if a = b then some (.refl a) else none
  | n + 1, Γ, a, b =>
    if a = b then some (.refl a) else
    let (ca, a') := whnfCoreM env Γ n a
    let (cb, b') := whnfCoreM env Γ n b
    let close (c : ConvCert) : ConvCert := .trans ca (.trans c (.symm cb))
    if a' = b' then some (close (.refl a')) else
    let (fa, as) := Expr.getAppFnArgs a'
    let (fb, bs) := Expr.getAppFnArgs b'
    let cong : Option ConvCert :=
      if fa = fb ∧ as.length = bs.length ∧ 0 < as.length then
        (List.zip as bs).mapM (fun p => lazyDefeqM env n Γ p.1 p.2) |>.map (congSpine fa)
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
          let c ← lazyDefeqM env n Γ a'' b''
          pure (close (.trans c₁ (.trans c (.symm c₂))))
        else if rb < ra then do
          let (c₁, a'') ← unfold a'
          let c ← lazyDefeqM env n Γ a'' b'
          pure (close (.trans c₁ c))
        else do
          let (c₂, b'') ← unfold b'
          let c ← lazyDefeqM env n Γ a' b''
          pure (close (.trans c (.symm c₂)))
      | some _, none => do
        let (c₁, a'') ← unfold a'
        let c ← lazyDefeqM env n Γ a'' b'
        pure (close (.trans c₁ c))
      | none, some _ => do
        let (c₂, b'') ← unfold b'
        let c ← lazyDefeqM env n Γ a' b''
        pure (close (.trans c (.symm c₂)))
      | none, none =>
        match a', b' with
        | .sort u, .sort v => if Level.equiv u v then some (close (.sortEq u v)) else none
        | .const c us, .const d vs =>
          if c = d ∧ Level.equivList us vs then some (close (.constLevels c us vs)) else none
        | .forallE A B, .forallE A' B' => do
          let x := freshId Γ
          let c₁ ← lazyDefeqM env n Γ A A'
          let c₂ ← lazyDefeqM env n (.cdecl x A :: Γ) (Expr.inst1 B (.fvar x)) (Expr.inst1 B' (.fvar x))
          pure (close (.congForall x c₁ c₂))
        | .lam A B, .lam A' B' => do
          let x := freshId Γ
          let c₁ ← lazyDefeqM env n Γ A A'
          let c₂ ← lazyDefeqM env n (.cdecl x A :: Γ) (Expr.inst1 B (.fvar x)) (Expr.inst1 B' (.fvar x))
          pure (close (.congLam x c₁ c₂))
        | _, _ => none

/-- A conversion certificate: `lazyDefeqM` first, then `defeqM`. -/
def convM (env : Env) (n : Nat) (Γ : LCtx) (a b : Expr) : Option ConvCert :=
  (lazyDefeqM env n Γ a b).orElse (fun _ => defeqM env n Γ a b)

/-- A typing certificate, as `inferL`, with head normal forms by `whnfM` and conversions by
`convM`. -/
def inferM (env : Env) (lps : List Nat) : Nat → LCtx → Expr → Option TyCert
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
      let cf ← inferM env lps n Γ f
      let (_, F) ← checkTy T Γ cf
      let (cpi, F') := whnfM env Γ n F
      match F' with
      | .forallE A _ =>
        let ca ← inferM env lps n Γ a
        let (_, A') ← checkTy T Γ ca
        let cdom ← convM env n Γ A' A
        pure (.app cf cpi ca cdom)
      | _ => none
    | .lam A b => do
      let x := freshId Γ
      let cA ← inferM env lps n Γ A
      let (_, S) ← checkTy T Γ cA
      let (cs, _) := whnfM env Γ n S
      let cb ← inferM env lps n (.cdecl x A :: Γ) (Expr.inst1 b (.fvar x))
      pure (.lam x cA cs cb)
    | .forallE A B => do
      let x := freshId Γ
      let cA ← inferM env lps n Γ A
      let (_, S) ← checkTy T Γ cA
      let (cs, _) := whnfM env Γ n S
      let Γ' := .cdecl x A :: Γ
      let cB ← inferM env lps n Γ' (Expr.inst1 B (.fvar x))
      let (_, S₂) ← checkTy T Γ' cB
      let (cs₂, _) := whnfM env Γ' n S₂
      pure (.forallE x cA cs cB cs₂)
    | .letE A v b => do
      let x := freshId Γ
      let cA ← inferM env lps n Γ A
      let (_, S) ← checkTy T Γ cA
      let (cs, _) := whnfM env Γ n S
      let cv ← inferM env lps n Γ v
      let (_, V) ← checkTy T Γ cv
      let cvA ← convM env n Γ V A
      let cb ← inferM env lps n (.ldecl x A v :: Γ) (Expr.inst1 b (.fvar x))
      pure (.letE x cA cs cv cvA cb)
    | .proj s i e => do
      let ce ← inferM env lps n Γ e
      let (_, E) ← checkTy T Γ ce
      let (cs, _) := whnfM env Γ n E
      pure (.proj s i ce cs)

end PanZk.ZkLean.Prover
