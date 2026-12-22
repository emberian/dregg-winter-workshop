import SailBridge.Around

/-!
# `walk`: a model function, statement by statement

A goal `Wp m σ P` where `m` is a do-block of the model. `walk [facts]` looks at the first statement and applies the one
rule for its head, until a statement has none or the block ends: a register read (`setR` chains are read through, then the
hypotheses in scope, then completeness), a register write, `pure`, a condition that `simp` with the facts decides or that computes, a match on
a constructor, an early-return layer, a call about which a fact `seq (call) σ = .ok a σ'` is given, or a call
named after `unfolding`. Side conditions of a fact (a register's value, completeness) are found the same way. No rule is
tried against a statement of another head, and each step's proof term is built without unification
against the rest of the block.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

section
variable {α β γ : Type} {σ σ' : SState}

theorem wk_ok {x : SailM α} {f : α → SailM β} {a : α} {P : β → SState → Prop} (h : seq x σ = .ok a σ')
    (k : Wp (f a) σ' P) : Wp (x >>= f) σ P := wp_bind (wp_ok h k)
theorem wk_pure {a : α} {f : α → SailM β} {P : β → SState → Prop} (k : Wp (f a) σ P) : Wp (pure a >>= f) σ P := k
theorem wk_eq {x y : SailM α} {f : α → SailM β} {P : β → SState → Prop} (h : x = y) (k : Wp (y >>= f) σ P) :
    Wp (x >>= f) σ P := h ▸ k
theorem wk_assoc {x : SailM α} {g : α → SailM β} {f : β → SailM γ} {P : γ → SState → Prop}
    (k : Wp (x >>= fun a => g a >>= f) σ P) : Wp ((x >>= g) >>= f) σ P := by
  have e : ((x >>= g) >>= f) = (x >>= fun a => g a >>= f) := Free.bind_assoc x g f
  rw [e]; exact k
theorem wk_tail {x : SailM α} {P : α → SState → Prop} (k : Wp (x >>= pure) σ P) : Wp x σ P := by
  have e : (x >>= pure) = x := Free.bind_pure x
  rw [e] at k; exact k

theorem wr_lift {x : SailM α} {k : α → SailME β β} {P : β → SState → Prop}
    (h : Wp (x >>= fun a => SailME.run (k a)) σ P) : Wp (SailME.run (Sail.ArchSem.FreeM.bind (Free.lift x) k)) σ P := by
  have e : SailME.run (Sail.ArchSem.FreeM.bind (Free.lift x) k) = x >>= fun a => SailME.run (k a) := Free.run_bind_lift x k
  rw [e]; exact h
theorem wr_eq {x y : SailME β α} {k : α → SailME β β} {P : β → SState → Prop} (h : x = y)
    (hy : Wp (SailME.run (Sail.ArchSem.FreeM.bind y k)) σ P) : Wp (SailME.run (Sail.ArchSem.FreeM.bind x k)) σ P := h ▸ hy
theorem wr_tail {x : SailME β β} {P : β → SState → Prop}
    (k : Wp (SailME.run (Sail.ArchSem.FreeM.bind x Sail.ArchSem.FreeM.pure)) σ P) : Wp (SailME.run x) σ P := by
  rw [Free.bind_pure] at k; exact k
theorem wr_throw {b : β} {k : α → SailME β β} {P : β → SState → Prop} (h : P b σ) :
    Wp (SailME.run (Sail.ArchSem.FreeM.bind (SailME.throw b) k)) σ P := ⟨b, σ, rfl, h⟩
theorem wr_pure {b : β} {P : β → SState → Prop} (h : P b σ) : Wp (SailME.run (Sail.ArchSem.FreeM.pure b)) σ P := ⟨b, σ, rfl, h⟩

theorem get_other {r r' : Register} {v : RegisterType r} {o : Option (RegisterType r')} (h : r ≠ r') (k : σ.regs.get? r' = o) :
    (setR σ r v).regs.get? r' = o := (setR_other v h).trans k
theorem get_complete (h : Complete σ) (r : Register) : σ.regs.get? r = some ((σ.regs.get? r).get (h r)) :=
  Option.eq_some_of_isSome (h r)

/-! A register is in a state's chain of writes once: writing it again drops the earlier write. -/

theorem setR_ext {σ σ' : SState} (h : ∀ r, σ.regs.get? r = σ'.regs.get? r) (e : { σ with regs := σ'.regs } = σ') : σ = σ' := by
  have : σ.regs = σ'.regs := Std.ExtDHashMap.ext_get? h
  rw [← e, ← this]
theorem get_setR (σ : SState) (r r' : Register) (v : RegisterType r) :
    (setR σ r v).regs.get? r' = if h : r = r' then some (h ▸ v) else σ.regs.get? r' := by
  by_cases h : r = r'
  · subst h; simp [setR_same]
  · simp [setR_other v h, h]
theorem over_here (σ : SState) (r : Register) (v w : RegisterType r) : setR (setR σ r v) r w = setR σ r w := by
  refine setR_ext (fun q => ?_) rfl
  simp only [get_setR]; split <;> rfl
theorem over_there {σ σ' : SState} {r r' : Register} (n : r' ≠ r) (v : RegisterType r') (w : RegisterType r)
    (h : ∀ w, setR σ r w = setR σ' r w) : setR (setR σ r' v) r w = setR (setR σ' r' v) r w := by
  have comm : ∀ τ : SState, setR (setR τ r' v) r w = setR (setR τ r w) r' v := by
    intro τ
    refine setR_ext (fun q => ?_) rfl
    simp only [get_setR]
    by_cases h1 : r = q <;> by_cases h2 : r' = q <;> simp [h1, h2]
    exact absurd (h2.trans h1.symm) n
  rw [comm, comm, h]
theorem write_over {σ σ' : SState} {r : Register} (v : RegisterType r) (h : ∀ w, setR σ r w = setR σ' r w) :
    seq (writeReg r v) σ = .ok () (setR σ' r v) := by rw [write_setR, h]
theorem ite_pure {c : Prop} [Decidable c] (a b : α) : (if c then pure a else pure b : SailM α) = pure (if c then a else b) := by
  split <;> rfl
/-- An update of one register under a condition, as a write of one value. -/
theorem cond_update {c : Prop} [Decidable c] {r : Register} {v : RegisterType r} {f : RegisterType r → RegisterType r}
    (h : σ.regs.get? r = some v) : seq (if c then (do writeReg r (f (← readReg r))) else pure ()) σ =
      .ok () (setR σ r (if c then f v else v)) := by
  split
  · simp only [bind, seq_freeBind, EStateM.bind, readReg_eq h, write_setR]
  · refine congrArg (EStateM.Result.ok ()) (setR_ext (fun q => ?_) rfl)
    rw [get_setR]; split
    · rename_i e; subst e; exact h
    · rfl
theorem cond_read {c : Prop} [Decidable c] {r : Register} {v : RegisterType r} {a : α} {g : RegisterType r → α}
    (h : σ.regs.get? r = some v) : seq (if c then pure a else (do pure (g (← readReg r)))) σ = .ok (if c then a else g v) σ := by
  split
  · rfl
  · simp only [bind, seq_freeBind, EStateM.bind, readReg_eq h]; rfl
theorem ok_congr {σ'' : SState} {x : SailM α} {a : α} (h : seq x σ = .ok a σ') (e : σ' = σ'') : seq x σ = .ok a σ'' := e ▸ h
theorem toBool_bool (b : Bool) : ToBool.toBool b = b := rfl
theorem assert_ok {c : Bool} {msg : String} (h : c = true) : seq (sail_assert c msg) σ = .ok () σ := by subst h; rfl
end

namespace Walk
open Lean Meta Elab Tactic

structure Ctx where
  /-- facts `∀ .., seq x σ = r`, by the head constant of `x` -/
  calls : Array (Name × Expr)
  /-- register values: (state, register, proof) -/
  regs : Array (Expr × Expr × Expr)
  /-- completeness: (state, proof) -/
  complete : Array (Expr × Expr)
  simp : Simp.Context
  procs : Simp.SimprocsArray
  unf : NameSet

/-- `σ.regs.get? r = some v`, as (σ, r, v). -/
def getReg? (ty : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let some (_, l, r) := ty.eq? | return none
  unless l.isAppOf ``Std.ExtDHashMap.get? do return none
  let some v := r.app2? ``Option.some | return none
  let args := l.getAppArgs
  let reg := args.back!
  let m := args[args.size - 2]!
  let σ := match m with
    | .proj _ _ s => s
    | _ => if m.isAppOfArity ``Sail.ArchSem.SequentialState.regs (m.getAppNumArgs) then m.appArg! else m
  return some (σ, reg, v.2)

partial def lookup (c : Ctx) (σ r : Expr) : MetaM (Option (Expr × Expr)) := do
  let σ := σ.consumeMData
  if σ.isAppOfArity ``setR 3 then
    let r' := σ.getArg! 1
    if r' == r then return some (σ.getArg! 2, mkAppN (mkConst ``setR_same) σ.getAppArgs)
    unless r'.isConst && r.isConst do return none
    let some (v, p) ← lookup c (σ.getArg! 0) r | return none
    let ne ← mkDecideProof (mkApp3 (mkConst ``Ne [1]) (mkConst ``Register) r' r)
    let t ← inferType p
    let some (_, _, o) := t.eq? | return none
    return some (v, mkAppN (mkConst ``get_other) #[σ.getArg! 0, r', r, σ.getArg! 2, o, ne, p])
  for (s, q, p) in c.regs do
    if s == σ && q == r then
      let some (_, _, v) ← getReg? (← instantiateMVars (← inferType p)) | continue
      return some (v, p)
  for (s, p) in c.complete do
    if s == σ then
      let pf := mkApp3 (mkConst ``get_complete) σ p r
      let some (_, _, v) ← getReg? (← inferType pf) | return none
      return some (v, pf)
  return none

/-- `σ` without its write of `r`: the state and `∀ w, setR σ r w = setR σ' r w`; `none` if it writes no `r`. -/
partial def strip (σ r : Expr) : MetaM (Option (Expr × Expr)) := do
  unless σ.isAppOfArity ``setR 3 do return none
  let #[τ, r', v] := σ.getAppArgs | return none
  let ty ← mkAppM ``RegisterType #[r]
  if r' == r then
    return some (τ, ← withLocalDeclD `w ty fun w => mkLambdaFVars #[w] (mkAppN (mkConst ``over_here) #[τ, r, v, w]))
  unless r'.isConst && r.isConst do return none
  let some (τ', h) ← strip τ r | return none
  let ne ← mkDecideProof (mkApp3 (mkConst ``Ne [1]) (mkConst ``Register) r' r)
  return some (mkApp3 (mkConst ``setR) τ' r' v, ← withLocalDeclD `w ty fun w =>
    mkLambdaFVars #[w] (mkAppN (mkConst ``over_there) #[τ, τ', r, r', ne, v, w, h]))

partial def completeOf (c : Ctx) (σ : Expr) : MetaM (Option Expr) := do
  if σ.isAppOfArity ``setR 3 then
    let some p ← completeOf c (σ.getArg! 0) | return none
    return some (← mkAppM ``Complete.set #[p, σ.getArg! 1, σ.getArg! 2])
  return (c.complete.find? (·.1 == σ)).map (·.2)

/-- Decide a proposition with the facts. -/
def decideProp (c : Ctx) (p : Expr) : MetaM (Option (Bool × Expr)) := do
  let p ← instantiateMVars p
  -- a condition without variables is computed
  if let some (_, a, b) := p.eq? then
    if b.isConstOf ``Bool.true && !a.hasFVar && !a.hasMVar then
      let v ← try ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) a) catch _ => pure a
      if v.isConstOf ``Bool.true then return some (true, ← mkExpectedTypeHint (← mkEqRefl b) p)
      if v.isConstOf ``Bool.false then return some (false, ← mkExpectedTypeHint (mkConst ``Bool.false_ne_true) (mkNot p))
  let (r, _) ← simp p c.simp c.procs
  if r.expr.isTrue then return some (true, ← mkOfEqTrue (← r.getProof))
  if r.expr.isFalse then return some (false, ← mkOfEqFalse (← r.getProof))
  return none

/-- Prove a side condition of a fact. -/
def side (c : Ctx) (g : MVarId) : MetaM Bool := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  if let some (σ, r, v) ← getReg? ty then
    let some (v', p) ← lookup c σ r | return false
    unless ← isDefEq v v' do return false
    g.assign p; return true
  if ty.isAppOf ``Complete then
    let some p ← completeOf c (← instantiateMVars ty.appArg!) | return false
    g.assign p; return true
  try g.assumption; return true catch _ => pure ()
  if let some (true, p) ← decideProp c ty then g.assign p; return true
  return false

/-- `σ` and the result of a call by one of the facts: (a, σ', proof). -/
def call (c : Ctx) (x σ : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let some h := x.getAppFn.constName? | return none
  for (n, f) in c.calls do
    if n == h then
      let s ← saveState
      let ty ← instantiateMVars (← inferType f)
      let (ms, _, ty) ← forallMetaTelescope ty
      let some (_, l, r) := ty.eq? | continue
      let ok ← (do
        unless l.isAppOfArity ``seq 3 do return false
        unless ← isDefEq (l.getArg! 1) x do return false
        unless ← isDefEq (l.getArg! 2) σ do return false
        for m in ms do
          if !(← m.mvarId!.isAssigned) && (← isProp (← inferType m)) then
            unless ← side c m.mvarId! do return false
        ms.allM (·.mvarId!.isAssigned)) <|> pure false
      if ok then
        let r ← instantiateMVars r
        if r.isAppOf ``EStateM.Result.ok then
          let as := r.getAppArgs
          return some (as[as.size - 2]!, as.back!, ← instantiateMVars (mkAppN f ms))
      s.restore
  return none

def isPure (e : Expr) : Option Expr :=
  if e.isAppOfArity ``Pure.pure 4 then some (e.getArg! 3)
  else if e.isAppOf ``Sail.ArchSem.FreeM.pure then some e.appArg! else none

/-- One way to simplify the head of a statement `x`: a definitional step (`none`) or an equation. -/
def headStep (c : Ctx) (x : Expr) : MetaM (Option (Expr × Option Expr)) := do
  let y ← whnfCore x
  if y != x then return some (y, none)
  if x.isAppOfArity ``ite 5 then
    let a := x.getAppArgs
    let u := x.getAppFn.constLevels!
    let some (b, p) ← decideProp c a[1]! |
      -- two values: the statement returns the conditional one
      let some v := isPure (a[3]!.headBeta) | return none
      let some w := isPure (a[4]!.headBeta) | return none
      let ty ← inferType v
      let y := mkApp a[3]!.headBeta.appFn! (mkAppN (mkConst ``ite [levelOne]) #[ty, a[1]!, a[2]!, v, w])
      let pf ← mkAppOptM ``ite_pure #[ty, a[1]!, a[2]!, v, w]
      return some (y, some pf)
    if b then return some (a[3]!, some (mkAppN (mkConst ``ite_eq_left u) #[a[1]!, a[2]!, p, a[0]!, a[3]!, a[4]!]))
    else return some (a[4]!, some (mkAppN (mkConst ``ite_eq_right u) #[a[1]!, a[2]!, p, a[0]!, a[3]!, a[4]!]))
  if let some h := x.getAppFn.constName? then
    if c.unf.contains h then
      if let some y ← delta? x (· == h) then return some (y.headBeta, none)
    if (← getMatcherInfo? h).isSome then
      let r ← Split.simpMatch x
      if r.expr != x then return some (r.expr, r.proof?)
      -- a scrutinee that computes
      let some app ← matchMatcherApp? x | return none
      let ds : Array Simp.Result ← app.discrs.mapM fun d => do
        let (r, _) ← simp d c.simp c.procs
        -- a truth value without variables is computed
        if r.expr.hasFVar || r.expr.hasMVar || r.expr.isConst then return r
        unless (← whnfR (← inferType r.expr)).isConstOf ``Bool do return r
        let v ← try ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) r.expr) catch _ => pure r.expr
        unless v.isConst do return r
        r.mkEqTrans { expr := v, proof? := some (← mkExpectedTypeHint (← mkEqRefl v) (← mkEq r.expr v)) }
      if (Array.range ds.size).any fun i => ds[i]!.expr != app.discrs[i]! then
        let y := { app with discrs := ds.map Simp.Result.expr }.toExpr
        let mut pf ← mkEqRefl x
        if ds.any (·.proof?.isSome) then
          -- congruence in the discriminants, by rewriting each
          let mut e := x
          for i in [0:ds.size] do
            let d := app.discrs[i]!
            let y' := { app with discrs := (app.discrs.mapIdx fun j d => if j ≤ i then ds[j]!.expr else d) }.toExpr
            let lam ← withLocalDeclD `d (← inferType d) fun v => do
              mkLambdaFVars #[v] { app with discrs := (app.discrs.mapIdx fun j d' => if j < i then ds[j]!.expr else if j = i then v else d') }.toExpr
            let p ← mkCongrArg lam (← ds[i]!.getProof)
            pf ← mkEqTrans pf (← mkExpectedTypeHint p (← mkEq e y'))
            e := y'
          return some (y, some pf)
        return some (y, none)
  return none

def liftHeads : List Name := [``liftM, ``monadLift, ``MonadLiftT.monadLift, ``MonadLift.monadLift,
  ``Sail.ArchSem.PreSail.instMonadLiftPreSailMPreSailME.lift, ``Free.lift]

def isBind (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``Bind.bind 6 then some (e.getArg! 4, e.getArg! 5)
  else if e.isAppOf ``Sail.ArchSem.FreeM.bind then some (e.appFn!.appArg!, e.appArg!) else none
def app1 (f a : Expr) : Expr := (mkApp f a).headBeta

/-- One step on `Wp m σ P`; `none` when there is no rule. -/
def step (c : Ctx) (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOfArity ``Wp 4 do return none
  let #[α, m, σ, P] := ty.getAppArgs | return none
  let goal (α m σ P : Expr) := mkAppN (mkConst ``Wp) #[α, m, σ, P]
  let σT ← inferType σ
  let sub (t : Expr) (k : Expr → MetaM Expr) : MetaM (Option MVarId) := do
    let n ← mkFreshExprSyntheticOpaqueMVar t (← g.getTag)
    g.assign (← k n); return some n.mvarId!
  let wp (α m σ P : Expr) (k : Expr → MetaM Expr) := sub (goal α m σ P) k
  let m' := m.consumeMData.headBeta
  if let .letE _ _ v b _ := m' then return ← wp α (b.instantiate1 v) σ P pure
  if let some (x, f) := isBind m' then
    let .forallE _ αx _ _ ← whnfR (← inferType f) | return none
    let x := x.consumeMData
    if let some (y, h) := isBind x then
      let .forallE _ αy _ _ ← whnfR (← inferType h) | return none
      let b := Expr.lam `a αy (← mkBindS αx α (app1 h (.bvar 0)) f) .default
      return ← wp α (← mkBindS αy α y b) σ P fun n =>
        return mkAppN (mkConst ``wk_assoc) #[αy, αx, α, σ, y, h, f, P, n]
    if let some a := isPure x then
      return ← wp α (app1 f a) σ P fun n => return mkAppN (mkConst ``wk_pure) #[αx, α, σ, a, f, P, n]
    if x.isAppOf ``SailME.run || x.isAppOf ``Sail.ArchSem.PreSail.PreSailME.run then
      let Q := Expr.lam `a αx (.lam `σ' σT (goal α (app1 f (.bvar 1)) (.bvar 0) P) .default) .default
      return ← wp αx x σ Q fun n => return mkAppN (mkConst ``wp_bind) #[αx, α, σ, x, f, P, n]
    let ok (a σ' h : Expr) := wp α (app1 f a) σ' P fun n =>
      return mkAppN (mkConst ``wk_ok) #[αx, α, σ, σ', x, f, a, P, h, n]
    if x.isAppOf ``readReg || x.isAppOf ``Sail.ArchSem.PreSail.readReg then
      let some (v, p) ← lookup c σ x.appArg! | return none
      return ← ok v σ (mkAppN (mkConst ``readReg_eq) #[σ, x.appArg!, v, p])
    if x.isAppOf ``writeReg || x.isAppOf ``Sail.ArchSem.PreSail.writeReg then
      let v := x.appArg!; let r := x.appFn!.appArg!
      if let some (τ, h) ← strip σ r then
        return ← ok (mkConst ``Unit.unit) (mkApp3 (mkConst ``setR) τ r v) (mkAppN (mkConst ``write_over) #[σ, τ, r, v, h])
      return ← ok (mkConst ``Unit.unit) (mkApp3 (mkConst ``setR) σ r v) (mkApp3 (mkConst ``write_setR) σ r v)
    if let some (a, σ', h) ← call c x σ then
      if σ'.isAppOfArity ``setR 3 then
        let #[τ, r, v] := σ'.getAppArgs | return none
        if let some (τ', e) ← strip τ r then
          let σ'' := mkApp3 (mkConst ``setR) τ' r v
          return ← ok a σ'' (mkAppN (mkConst ``ok_congr) #[αx, σ, σ', σ'', x, a, h, mkApp e v |>.headBeta])
      return ← ok a σ' h
    if let some (y, h) ← headStep c x then
      return ← wp α (← mkBindS αx α y f) σ P fun n => match h with
        | none => return n
        | some h => return mkAppN (mkConst ``wk_eq) #[αx, α, σ, x, y, f, P, h, n]
    return none
  if let some a := isPure m' then
    return ← sub (mkApp2 P a σ).headBeta fun n => return mkAppN (mkConst ``wp_pure) #[α, σ, a, P, n]
  if m'.isAppOf ``SailME.run || m'.isAppOf ``Sail.ArchSem.PreSail.PreSailME.run then
    let e := m'.appArg!.consumeMData.headBeta
    let run (e : Expr) := mkApp m'.appFn! e
    if let .letE _ _ v b _ := e then return ← wp α (run (b.instantiate1 v)) σ P pure
    let bindE (x k : Expr) := mkAppM ``Sail.ArchSem.FreeM.bind #[x, k]
    if let some (x, k) := isBind e then
      let .forallE _ αx _ _ ← whnfR (← inferType k) | return none
      let x := x.consumeMData
      if let some (y, h) := isBind x then
        let .forallE _ αy _ _ ← whnfR (← inferType h) | return none
        let b ← withLocalDeclD `a αy fun a => do mkLambdaFVars #[a] (← bindE (app1 h a) k)
        return ← wp α (run (← bindE y b)) σ P fun n =>
          return mkAppN (mkConst ``wpe_assoc) #[αy, α, σ, αx, y, h, k, P, n]
      if let some a := isPure x then return ← wp α (run (app1 k a)) σ P pure
      if x.isAppOf ``SailME.throw || x.isAppOf ``Sail.ArchSem.PreSail.PreSailME.throw then
        let b := x.appArg!
        return ← sub (mkApp2 P b σ).headBeta fun n => return mkAppN (mkConst ``wr_throw) #[αx, α, σ, b, k, P, n]
      if liftHeads.any x.isAppOf then
        let y := x.appArg!
        let b := Expr.lam `a αx (run (app1 k (.bvar 0))) .default
        return ← wp α (← mkBindS αx α y b) σ P fun n => return mkAppN (mkConst ``wr_lift) #[αx, α, σ, y, k, P, n]
      if let some (y, h) ← headStep c x then
        return ← wp α (run (← bindE y k)) σ P fun n => match h with
          | none => return n
          | some h => return mkAppN (mkConst ``wr_eq) #[αx, α, σ, x, y, k, P, h, n]
      return none
    if let some b := isPure e then
      return ← sub (mkApp2 P b σ).headBeta fun n => return mkAppN (mkConst ``wr_pure) #[α, σ, b, P, n]
    let y ← whnfCore e
    if y != e then return ← wp α (run y) σ P pure
    let p ← withLocalDeclD `a α fun a => do mkLambdaFVars #[a] (← mkExpectedPure e a)
    return ← wp α (run (← bindE e p)) σ P fun n => return mkAppN (mkConst ``wr_tail) #[α, σ, e, P, n]
  let y ← whnfCore m'
  if y != m' then return ← wp α y σ P pure
  let p ← mkPureS α
  wp α (← mkBindS α α m' p) σ P fun n => return mkAppN (mkConst ``wk_tail) #[α, σ, m', P, n]
where
  /-- `x >>= f` in `SailM` -/
  mkBindS (α β x f : Expr) : MetaM Expr := do
    let M := mkConst ``SailM [0]
    let inst ← synthInstance (← mkAppM ``Bind #[M])
    return mkAppN (mkConst ``Bind.bind [0, 0]) #[M, inst, α, β, x, f]
  mkPureS (α : Expr) : MetaM Expr := do
    let M := mkConst ``SailM [0]
    let inst ← synthInstance (← mkAppM ``Pure #[M])
    return mkApp3 (mkConst ``Pure.pure [0, 0]) M inst α
  mkExpectedPure (e a : Expr) : MetaM Expr := do
    let t ← whnf (← inferType e)
    let .app (.app (.app (.const n _) eff) inst) _ := t | throwError "walk: {t}"
    unless n == ``Sail.ArchSem.FreeM do throwError "walk: {t}"
    mkAppOptM ``Sail.ArchSem.FreeM.pure #[eff, inst, none, a]

/-- Sort the facts and the hypotheses in scope. -/
def mkCtx (facts : Array Expr) (unf : NameSet) : TacticM Ctx := do
  let mut calls := #[(``sail_assert, mkConst ``assert_ok)]
  let mut regs := #[]
  let mut complete := #[]
  let mut thms ← (← getSimpTheorems).addConst ``toBool_bool
  let mut k := 0
  let hyps := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail) |>.map (·.toExpr)
  for f in facts ++ hyps do
    let ty ← instantiateMVars (← inferType f)
    unless ← isProp ty do continue
    let isFact := k < facts.size
    k := k + 1
    if ty.isAppOf ``Complete then complete := complete.push (ty.appArg!, f); continue
    if let some (σ, r, _) ← getReg? ty then regs := regs.push (σ, r, f); continue
    if isFact then
      let head ← withReducible <| forallTelescopeReducing ty fun _ b => do
        let some (_, l, _) := b.eq? | return none
        unless l.isAppOf ``seq && l.getAppNumArgs == 3 do return none
        return (l.getArg! 1).getAppFn.constName?
      if let some h := head then calls := calls.push (h, f); continue
      thms ← thms.add (.stx (← mkFreshId) .missing) #[] f
  let simp ← Simp.mkContext (config := { decide := true, failIfUnchanged := false }) (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)
  return { calls, regs, complete, simp, procs := #[← Simp.getSimprocs], unf }

def defaultUnf : NameSet := [``andM, ``orM].foldl (·.insert ·) {}

syntax "walk" (num)? "[" term,* "]" ("unfolding" "[" ident,* "]")? : tactic
elab_rules : tactic
  | `(tactic| walk $[$n:num]? [$ts,*] $[unfolding [$us,*]]?) => withMainContext do
    let facts ← ts.getElems.mapM fun t => do
      let e ← elabTerm t none true
      let e ← instantiateMVars e
      if e.hasExprMVar then return (← abstractMVars e).expr
      return e
    let unf ← ((us.map (·.getElems)).getD #[]).foldlM (fun s u => return s.insert (← realizeGlobalConstNoOverloadWithInfo u)) defaultUnf
    let c ← mkCtx facts unf
    let mut g ← getMainGoal
    let mut k := 0
    let max := (n.map (·.getNat)).getD 100000
    while k < max do
      let some g' ← step c g | break
      g := g'; k := k + 1
    if k == 0 then throwError "walk: no rule for the first statement of{indentD (← g.getType)}"
    replaceMainGoal [g]

end Walk

end RvLift.SailBridge
