/-
# PanZk.ZkLean.ProofDag — kernel derivations as one table of judgements

A `CompiledCert` is a list of nodes. Each node applies one rule to earlier nodes and concludes one
judgement: a typing `Γ ⊢ e : A`, an equation `Γ ⊢ a ≡ b : A`, or that `A` is inhabited in `Γ`
(`DagSlot`). Typings and equations share the table: a node cites its premises, conversions included,
by index, so a judgement used many times is checked once. In a certificate tree the typing read off
an equation carries the whole equation, and a chain of reductions repeats its prefix at every step.

Rules that shorten a derivation, beside one rule for each constructor of `TyCert` and `ConvCert`:

* `spine`: a head applied to several arguments. An argument that occurs in the head's codomain may
  be `erased`: the checker recovers it by matching the codomain against the goal and types it itself.
* `certCut`: a closed goal a `ReflectionCutTable` accepts by running its checker. The conclusion has
  no proof term, only the existence of one.

`compiledProofWith_sound`: an accepted table has a proof of its goal in `HasType`.
-/
import PanZk.ZkLean.TypeCheckCert
import PanZk.ZkLean.ClosureNbeAndPropErasure
import Dsig.Tactics.StdAxioms

namespace PanZk.ZkLean.ProofCompiler

open PanZk.ZkLean

set_option autoImplicit false

/-! ## Recovering erased arguments -/

/-- Extract the codomain body after `k` leading `∀` binders. -/
def peekPiBody : Nat → Expr → Option Expr
  | 0, b => some b
  | k + 1, .forallE _ b => peekPiBody k b
  | _ + 1, _ => none

def lookupBinding {α : Type} (bindings : List (Nat × α)) (idx : Nat) : Option α :=
  (bindings.find? (fun p => p.1 == idx)).map Prod.snd

def insertBinding (bindings : List (Nat × Expr)) (idx : Nat) (val : Expr) :
    Option (List (Nat × Expr)) :=
  match lookupBinding bindings idx with
  | some prev => if prev == val then some bindings else none
  | none => some ((idx, val) :: bindings)

/-- First-order matching of the codomain `pat` of a `k`-ary telescope, read under `depth` further
binders, against `target`. Binds the parameters, numbered `0 .. k - 1` from the outside. -/
def matchCodomain (k : Nat) (depth : Nat) (pat target : Expr) (acc : List (Nat × Expr)) :
    Option (List (Nat × Expr)) :=
  match pat, target, acc with
  | .bvar i, target, acc =>
    if i < depth then
      match target with
      | .bvar j => if i == j then some acc else none
      | _ => none
    else if i - depth < k then
      if target.bvarRange == 0 then
        insertBinding acc (k - 1 - (i - depth)) target
      else none
    else none
  | .fvar x, .fvar y, acc => if x == y then some acc else none
  | .sort u, .sort v, acc => if Level.equiv u v then some acc else none
  | .const c₁ us₁, .const c₂ us₂, acc =>
    if c₁ == c₂ && Level.equivList us₁ us₂ then some acc else none
  | .lit l₁, .lit l₂, acc => if l₁ == l₂ then some acc else none
  | .app pf pa, .app tf ta, acc => do
    let acc₁ ← matchCodomain k depth pf tf acc
    matchCodomain k depth pa ta acc₁
  | .lam pA pb, .lam tA tb, acc => do
    let acc₁ ← matchCodomain k depth pA tA acc
    matchCodomain k (depth + 1) pb tb acc₁
  | .forallE pA pb, .forallE tA tb, acc => do
    let acc₁ ← matchCodomain k depth pA tA acc
    matchCodomain k (depth + 1) pb tb acc₁
  | .proj s₁ i₁ pe, .proj s₂ i₂ te, acc =>
    if s₁ == s₂ && i₁ == i₂ then matchCodomain k depth pe te acc else none
  | _, _, _ => none
termination_by structural pat

/-- Whether spine parameter `argPos < k` syntactically occurs in `pat` at binder depth `depth`. -/
def occursParam (k argPos : Nat) (depth : Nat) (pat : Expr) : Bool :=
  match pat with
  | .bvar i => decide (depth ≤ i ∧ i - depth < k ∧ k - 1 - (i - depth) = argPos)
  | .fvar _ | .sort _ | .const _ _ | .lit _ => false
  | .app f a => occursParam k argPos depth f || occursParam k argPos depth a
  | .lam A b | .forallE A b => occursParam k argPos depth A || occursParam k argPos (depth + 1) b
  | .letE A v b =>
    occursParam k argPos depth A || occursParam k argPos depth v ||
      occursParam k argPos (depth + 1) b
  | .proj _ _ e => occursParam k argPos depth e
termination_by structural pat

private theorem lookupBinding_insert_other {acc acc' : List (Nat × Expr)} {idx q : Nat} {val : Expr}
    (hne : idx ≠ q) (hins : insertBinding acc idx val = some acc') :
    lookupBinding acc' q = lookupBinding acc q := by
  unfold insertBinding at hins
  split at hins
  · split at hins
    · cases hins; rfl
    · contradiction
  · cases hins
    have hbeq : (idx == q) = false := beq_eq_false_iff_ne.mpr hne
    simp [lookupBinding, List.find?, hbeq]

/-- A parameter that does not occur in the pattern stays unbound. -/
theorem matchCodomain_unconstrained_none (k argPos : Nat) :
    ∀ (pat target : Expr) (depth : Nat) (acc out : List (Nat × Expr)),
      occursParam k argPos depth pat = false →
      matchCodomain k depth pat target acc = some out →
      lookupBinding out argPos = lookupBinding acc argPos
  | .bvar i, target, depth, acc, out, hocc, hm => by
    unfold matchCodomain at hm
    split at hm
    · split at hm
      · split at hm
        · cases hm; rfl
        · contradiction
      · contradiction
    · rename_i hge
      have hge' : depth ≤ i := Nat.le_of_not_lt hge
      split at hm
      · rename_i hlt
        split at hm
        · have hne : k - 1 - (i - depth) ≠ argPos := by
            simp [occursParam, hge', hlt] at hocc
            exact hocc
          exact lookupBinding_insert_other hne hm
        · contradiction
      · contradiction
  | .fvar _, target, _, acc, out, _, hm => by
    cases target <;> simp [matchCodomain] at hm; obtain ⟨_, rfl⟩ := hm; rfl
  | .sort _, target, _, acc, out, _, hm => by
    cases target <;> simp [matchCodomain] at hm; obtain ⟨_, rfl⟩ := hm; rfl
  | .const _ _, target, _, acc, out, _, hm => by
    cases target <;> simp [matchCodomain] at hm; obtain ⟨_, rfl⟩ := hm; rfl
  | .lit _, target, _, acc, out, _, hm => by
    cases target <;> simp [matchCodomain] at hm; obtain ⟨_, rfl⟩ := hm; rfl
  | .app pf pa, target, depth, acc, out, hocc, hm => by
    cases target with
    | app tf ta =>
      simp only [occursParam, Bool.or_eq_false_iff] at hocc
      simp only [matchCodomain, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
      obtain ⟨acc₁, hm1, hm2⟩ := hm
      rw [matchCodomain_unconstrained_none k argPos pa ta depth acc₁ out hocc.2 hm2,
          matchCodomain_unconstrained_none k argPos pf tf depth acc acc₁ hocc.1 hm1]
    | _ => simp [matchCodomain] at hm
  | .lam pA pb, target, depth, acc, out, hocc, hm => by
    cases target with
    | lam tA tb =>
      simp only [occursParam, Bool.or_eq_false_iff] at hocc
      simp only [matchCodomain, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
      obtain ⟨acc₁, hm1, hm2⟩ := hm
      rw [matchCodomain_unconstrained_none k argPos pb tb (depth + 1) acc₁ out hocc.2 hm2,
          matchCodomain_unconstrained_none k argPos pA tA depth acc acc₁ hocc.1 hm1]
    | _ => simp [matchCodomain] at hm
  | .forallE pA pb, target, depth, acc, out, hocc, hm => by
    cases target with
    | forallE tA tb =>
      simp only [occursParam, Bool.or_eq_false_iff] at hocc
      simp only [matchCodomain, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
      obtain ⟨acc₁, hm1, hm2⟩ := hm
      rw [matchCodomain_unconstrained_none k argPos pb tb (depth + 1) acc₁ out hocc.2 hm2,
          matchCodomain_unconstrained_none k argPos pA tA depth acc acc₁ hocc.1 hm1]
    | _ => simp [matchCodomain] at hm
  | .letE _ _ _, target, _, _, _, _, hm => by
    cases target <;> simp [matchCodomain] at hm
  | .proj s₁ i₁ pe, target, depth, acc, out, hocc, hm => by
    cases target with
    | proj s₂ i₂ te =>
      simp only [occursParam] at hocc
      unfold matchCodomain at hm
      split at hm
      · exact matchCodomain_unconstrained_none k argPos pe te depth acc out hocc hm
      · contradiction
    | _ => simp [matchCodomain] at hm

/-- Type of a recovered argument, by structural recursion and without conversions: sorts,
constants, literals, local variables, applications and `Π`s. -/
def synthInferredArg (env : TCtx) : Nat → LCtx → Expr → Option Expr
  | 0, _, _ => none
  | _ + 1, Γ, .fvar x =>
    match Γ.find? x with
    | some d => if d.id = x then some d.ty else none
    | none => none
  | _ + 1, _, .sort u =>
    if u.paramsIn env.lps then some (.sort (.succ u)) else none
  | _ + 1, _, .const c us =>
    match env.env.find? c with
    | some ci =>
      if us.length = ci.lparams.length ∧ us.all (Level.paramsIn env.lps) = true then
        some (ci.type.instLevels ci.lparams us)
      else none
    | none => none
  | _ + 1, _, .lit (.natVal _) =>
    match env.env.natIds with
    | some (nat, _, _) => some (.const nat [])
    | none => none
  | fuel + 1, Γ, .app f a => do
    let fTy ← synthInferredArg env fuel Γ f
    match fTy with
    | .forallE dom body =>
      let aTy ← synthInferredArg env fuel Γ a
      if aTy = dom then some (Expr.inst1 body a) else none
    | _ => none
  | fuel + 1, Γ, .forallE A B => do
    let sA ← synthInferredArg env fuel Γ A
    match sA with
    | .sort u =>
      let x := Prover.freshId Γ
      if Γ.fresh x = true ∧ B.hasFVarId x = false then
        let sB ← synthInferredArg env fuel (.cdecl x A :: Γ) (Expr.inst1 B (.fvar x))
        match sB with
        | .sort v =>
          if Expr.abstractAt x 0 (Expr.inst1 B (.fvar x)) = B then
            some (.sort (.imax u v))
          else none
        | _ => none
      else none
    | _ => none
  | _ + 1, _, _ => none

theorem synthInferredArg_sound (env : TCtx) :
    ∀ (fuel : Nat) (Γ : LCtx) (e A : Expr),
      synthInferredArg env fuel Γ e = some A → HasType env Γ e A
  | 0, _, _, _, h => by simp [synthInferredArg] at h
  | _ + 1, Γ, .fvar x, A, h => by
    unfold synthInferredArg at h
    split at h
    · rename_i d hd
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact .fvar hd
      · contradiction
    · contradiction
  | _ + 1, Γ, .sort u, A, h => by
    unfold synthInferredArg at h
    split at h
    · rename_i hu; simp only [Option.some.injEq] at h; subst h; exact .sort hu
    · contradiction
  | _ + 1, Γ, .const c us, A, h => by
    unfold synthInferredArg at h
    split at h
    · rename_i ci hci
      split at h
      · rename_i hc; simp only [Option.some.injEq] at h; subst h
        exact .const hci hc.1 hc.2
      · contradiction
    · contradiction
  | _ + 1, Γ, .lit (.natVal n), A, h => by
    unfold synthInferredArg at h
    split at h
    · rename_i nat z sc hn; simp only [Option.some.injEq] at h; subst h; exact .lit hn
    · contradiction
  | fuel + 1, Γ, .app f a, A, h => by
    unfold synthInferredArg at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨fTy, hf, hrest⟩ := h
    split at hrest
    · rename_i dom body
      simp only [Option.bind_eq_some_iff] at hrest
      obtain ⟨aTy, ha, heq⟩ := hrest
      split at heq
      · rename_i hdom; subst hdom
        simp only [Option.some.injEq] at heq; subst heq
        exact .app (synthInferredArg_sound env fuel Γ f _ hf)
          (synthInferredArg_sound env fuel Γ a _ ha)
      · contradiction
    · contradiction
  | fuel + 1, Γ, .forallE A₀ B₀, A, h => by
    unfold synthInferredArg at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨sA, hsA, hrest⟩ := h
    split at hrest
    · rename_i u
      split at hrest
      · rename_i hfr
        simp only [Option.bind_eq_some_iff] at hrest
        obtain ⟨sB, hsB, hrest₂⟩ := hrest
        split at hrest₂
        · rename_i v
          split at hrest₂
          · rename_i habs
            simp only [Option.some.injEq] at hrest₂; subst hrest₂
            rw [← habs]
            exact .forallE hfr.1 (synthInferredArg_sound env fuel Γ A₀ _ hsA)
              (synthInferredArg_sound env fuel _ _ _ hsB)
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  | _ + 1, _, .bvar _, _, h | _ + 1, _, .lam _ _, _, h
  | _ + 1, _, .letE _ _ _, _, h | _ + 1, _, .proj _ _ _, _, h => by
    simp [synthInferredArg] at h

/-- `e : expected`, up to equal levels when both types are sorts. -/
def checkInferredArgType (env : TCtx) (Γ : LCtx) (e expected : Expr) : Bool :=
  match synthInferredArg env 16 Γ e with
  | some ty =>
    if ty = expected then true
    else
      match ty, expected with
      | .sort u, .sort v => Level.equiv u v && u.paramsIn env.lps && v.paramsIn env.lps
      | _, _ => false
  | none => false

theorem checkInferredArgType_sound (env : TCtx) (Γ : LCtx) (e expected : Expr)
    (h : checkInferredArgType env Γ e expected = true) : HasType env Γ e expected := by
  unfold checkInferredArgType at h
  split at h
  · rename_i ty hsyn
    have hTy := synthInferredArg_sound env 16 Γ e ty hsyn
    split at h
    · rename_i heq; subst heq; exact hTy
    · split at h
      · simp only [Bool.and_eq_true] at h
        exact .conv hTy (.sortEq h.1.1 h.2 (.sort h.1.2))
      · contradiction
  · contradiction

/-- `Q : Prop`, checked. -/
def isCertifiedProp (env : TCtx) (Γ : LCtx) (Q : Expr) : Bool :=
  checkInferredArgType env Γ Q (.sort .zero)

theorem isCertifiedProp_sound (env : TCtx) (Γ : LCtx) (Q : Expr)
    (h : isCertifiedProp env Γ Q = true) : HasType env Γ Q (.sort .zero) :=
  checkInferredArgType_sound env Γ Q (.sort .zero) h

/-! ## Reflection cuts -/

/-- A decision procedure for closed goals together with the proof that a goal it accepts is
inhabited. `extractCert?` proposes a certificate word for a goal and is not trusted. -/
structure ReflectionCutTable (env : TCtx) where
  fastCheck : Expr → Nat → Bool
  extractCert? : Expr → Option Nat
  hSound : ∀ (Q : Expr) (cert : Nat), fastCheck Q cert = true → ∃ pf, HasType env [] pf Q

def ReflectionCutTable.empty (env : TCtx) : ReflectionCutTable env where
  fastCheck _ _ := false
  extractCert? _ := none
  hSound _ _ h := by cases h

/-- A sound and complete checker decides its family. -/
theorem metaCertCut_sound_and_complete {α Cert : Type} (Q : α → Prop)
    (fastCheck : α → Cert → Bool)
    (hSound : ∀ x c, fastCheck x c = true → Q x)
    (hComplete : ∀ x, Q x → ∃ c, fastCheck x c = true) (x : α) :
    (∃ c, fastCheck x c = true) ↔ Q x :=
  ⟨fun ⟨c, hc⟩ => hSound x c hc, hComplete x⟩

/-! ## Rules, nodes and their cost -/

inductive SpineArg where
  | erased
  | explicit (argNode : Nat)
  deriving DecidableEq, Repr, Inhabited

def SpineArg.isErased : SpineArg → Bool
  | .erased => true
  | .explicit _ => false

/-- A head applied to `args`, outermost first. -/
structure SpineCert where
  fnNode : Nat
  args : List SpineArg
  deriving DecidableEq, Repr, Inhabited

/-- One rule application; every `Nat` in premise position is the index of an earlier node. -/
inductive CompiledRule where
  | fvar (x : Nat)
  | sort (u : Level)
  | const (c : Nat) (us : List Level)
  | lit (n : Nat)
  | certCut (certWord : Nat)
  | app (fn arg : Nat)
  | spine (sc : SpineCert)
  | lam (x dom body : Nat)
  | forallE (x dom body : Nat)
  | letE (x dom val body : Nat)
  | proj (s i struct : Nat)
  /-- Move the typing `src` along the equation `eq` of its type. -/
  | convJoin (src eq : Nat)
  | ofDefEq (eq : Nat)
  | refl (c : Nat)
  | symm (eq : Nat)
  | trans (eq₁ eq₂ : Nat)
  | convType (eq eqTy : Nat)
  | beta (fn arg : Nat)
  /-- The computation step at the head of the term typed by `c`: `δ`, `ζ` of a `let`, `ι`, a
  projection of a constructor application, or a literal. The term determines the step. -/
  | step (c : Nat)
  | zetaFVar (x : Nat)
  | sortEq (v : Level) (c : Nat)
  | constLevels (vs : List Level) (c : Nat)
  | congApp (eq₁ eq₂ : Nat)
  | congLam (x eq₁ eq₂ : Nat)
  | congForall (x eq₁ eq₂ : Nat)
  | congProj (s i eq : Nat)
  | etaLam (c : Nat)
  | proofIrrel (p q P : Nat)
  deriving DecidableEq, Repr, Inhabited

structure CompiledNode where
  ctx : LCtx
  expectedTy : Expr
  rule : CompiledRule
  deriving Repr, Inhabited

structure CompiledCert where
  steps : List CompiledNode
  rootNode : Nat
  deriving Repr, Inhabited

/-- Rule applications checked. A spine counts its explicit arguments, as the chain of applications
it stands for does. An erased argument is not transmitted and cites no node. -/
def CompiledRule.cost : CompiledRule → Nat
  | .spine sc => Nat.max 1 (sc.args.countP (fun a => !a.isErased))
  | _ => 1

def compiledNodeCost (n : CompiledNode) : Nat := n.rule.cost

theorem compiledNodeCost_pos (n : CompiledNode) : 1 ≤ compiledNodeCost n := by
  unfold compiledNodeCost CompiledRule.cost
  split
  · exact Nat.le_max_left _ _
  · exact Nat.le_refl _

def compiledStepsCost (steps : List CompiledNode) : Nat := (steps.map compiledNodeCost).sum

def compiledCertCost (cert : CompiledCert) : Nat := compiledStepsCost cert.steps

/-! ## Judgements -/

/-- What a node concluded. `term? = some e` with `rhs? = none` is `ctx ⊢ e : ty`; with
`rhs? = some b` it is `ctx ⊢ e ≡ b : ty`, which also types `e`. `term? = none` says only that `ty`
is inhabited. -/
structure DagSlot where
  ctx : LCtx
  term? : Option Expr
  ty : Expr
  rhs? : Option Expr := none
  deriving DecidableEq, Repr, Inhabited

def DagSlot.Valid (env : TCtx) (s : DagSlot) : Prop :=
  match s.rhs?, s.term? with
  | some b, some a => DefEq env s.ctx a b s.ty
  | some _, none => False
  | none, some e => HasType env s.ctx e s.ty
  | none, none => ∃ pf, HasType env s.ctx pf s.ty

/-- A valid slot read as a typing, dropping the right side of an equation. -/
theorem DagSlot.Valid.typing {env : TCtx} {Γ : LCtx} {t r : Option Expr} {A : Expr}
    (h : (DagSlot.mk Γ t A r).Valid env) : (DagSlot.mk Γ t A none).Valid env := by
  cases r with
  | none => exact h
  | some b =>
    cases t with
    | none => exact h.elim
    | some a => exact DefEq.left h

theorem DagSlot.valid_exists {env : TCtx} {s : DagSlot} (h : s.Valid env) :
    ∃ pf, HasType env s.ctx pf s.ty := by
  obtain ⟨Γ, t, A, r⟩ := s
  replace h := h.typing
  cases t with
  | none => exact h
  | some e => exact ⟨e, h⟩

theorem DagSlot.valid_conv {env : TCtx} {Γ : LCtx} {t : Option Expr} {A B : Expr} {u : Level}
    (hs : (DagSlot.mk Γ t A none).Valid env) (hc : DefEq env Γ A B (.sort u)) :
    (DagSlot.mk Γ t B none).Valid env := by
  cases t with
  | some e => exact HasType.conv hs hc
  | none => obtain ⟨pf, hpf⟩ := hs; exact ⟨pf, .conv hpf hc⟩

/-- Premise `i` as a typing in `Γ` with its term. -/
def typed? (done : List DagSlot) (Γ : LCtx) (i : Nat) : Option (Expr × Expr) := do
  let s ← done[i]?
  if s.ctx = Γ then s.term?.map (fun e => (e, s.ty)) else none

/-- Premise `i` as an equation in `Γ`. -/
def eqn? (done : List DagSlot) (Γ : LCtx) (i : Nat) : Option (Expr × Expr × Expr) := do
  let s ← done[i]?
  if s.ctx = Γ then
    match s.term?, s.rhs? with
    | some a, some b => some (a, b, s.ty)
    | _, _ => none
  else none

section Premises
variable {env : TCtx} {done : List DagSlot} (hdone : ∀ s ∈ done, s.Valid env)
include hdone

theorem typed?_sound {Γ : LCtx} {i : Nat} {e A : Expr} (h : typed? done Γ i = some (e, A)) :
    HasType env Γ e A := by
  simp only [typed?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨Γ', t, A', r⟩, hs, h⟩ := h
  have hv := (hdone _ (List.mem_of_getElem? hs)).typing
  split at h
  · rename_i hΓ
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h hΓ
    obtain ⟨e', ht, rfl, rfl⟩ := h
    subst hΓ ht
    exact hv
  · contradiction

theorem eqn?_sound {Γ : LCtx} {i : Nat} {a b A : Expr} (h : eqn? done Γ i = some (a, b, A)) :
    DefEq env Γ a b A := by
  simp only [eqn?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨Γ', t, A', r⟩, hs, h⟩ := h
  have hv := hdone _ (List.mem_of_getElem? hs)
  split at h
  · rename_i hΓ
    simp only at h hΓ
    subst hΓ
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact hv
    · contradiction
  · contradiction

end Premises

/-! ## Spines -/

/-- Apply the function `curTerm? : curPi` to the remaining arguments, the first of which is number
`idx`. An argument without a term can only be passed to a codomain that does not depend on it. -/
def walkSpineArgs (env : TCtx) (Γ : LCtx) (done : List DagSlot) (bindings : List (Nat × Expr))
    (idx : Nat) (args : List SpineArg) (curTerm? : Option Expr) (curPi : Expr) :
    Option (Option Expr × Expr) :=
  match args, curPi with
  | [], curPi => some (curTerm?, curPi)
  | arg :: rest, .forallE dom body =>
    match arg with
    | .erased =>
      match lookupBinding bindings idx with
      | some a =>
        if checkInferredArgType env Γ a dom then
          walkSpineArgs env Γ done bindings (idx + 1) rest
            (curTerm?.map (fun f => .app f a)) (Expr.inst1 body a)
        else none
      | none => none
    | .explicit argNode =>
      match done[argNode]? with
      | some argSlot =>
        if argSlot.ctx = Γ ∧ argSlot.ty = dom then
          match argSlot.term? with
          | some a =>
            walkSpineArgs env Γ done bindings (idx + 1) rest
              (curTerm?.map (fun f => .app f a)) (Expr.inst1 body a)
          | none =>
            if body.bvarRange = 0 then
              walkSpineArgs env Γ done bindings (idx + 1) rest none body
            else none
        else none
      | none => none
  | _ :: _, _ => none
termination_by structural args

/-- `walkSpineArgs` with the substitution into the codomain suspended until a domain or the result
needs it. Substitution can expose a `Π` at a variable head, so the plain walk resumes where the
source telescope runs out. -/
def walkDelayed (env : TCtx) (Γ : LCtx) (done : List DagSlot) (bindings : List (Nat × Expr))
    (idx : Nat) (args : List SpineArg) (term : Option Expr) (P : Expr) (σ : List Expr) :
    Option (Option Expr × Expr) :=
  match args with
  | [] => some (term, ClosureNbeAndPropErasure.psubst 0 σ P)
  | arg :: rest =>
    match P with
    | .forallE A B =>
      let dom := ClosureNbeAndPropErasure.psubst 0 σ A
      let next := fun a =>
        walkDelayed env Γ done bindings (idx + 1) rest (term.map (fun f => .app f a)) B (a :: σ)
      match arg with
      | .erased =>
        match lookupBinding bindings idx with
        | some a => if checkInferredArgType env Γ a dom then next a else none
        | none => none
      | .explicit i =>
        match done[i]? with
        | some s =>
          if s.ctx = Γ ∧ s.ty = dom then
            match s.term? with
            | some a => next a
            | none =>
              let body := ClosureNbeAndPropErasure.psubst 1 σ B
              if body.bvarRange = 0 then
                walkSpineArgs env Γ done bindings (idx + 1) rest none body
              else none
          else none
        | none => none
    | _ => walkSpineArgs env Γ done bindings idx (arg :: rest) term
        (ClosureNbeAndPropErasure.psubst 0 σ P)
termination_by structural args

open ClosureNbeAndPropErasure in
theorem walkDelayed_eq (env : TCtx) (Γ : LCtx) (done : List DagSlot) (bindings : List (Nat × Expr))
    (idx : Nat) (args : List SpineArg) (term : Option Expr) (P : Expr) (σ : List Expr) :
    walkDelayed env Γ done bindings idx args term P σ =
      walkSpineArgs env Γ done bindings idx args term (psubst 0 σ P) := by
  induction args generalizing idx term P σ with
  | nil => simp only [walkDelayed, walkSpineArgs]
  | cons arg rest ih =>
    cases P <;> try simp only [walkDelayed]
    case forallE A B =>
      cases arg <;> simp only [psubst, walkSpineArgs, ih,
        Expr.inst1, instAt_psubst_succ]

def walkCompiled (env : TCtx) (Γ : LCtx) (done : List DagSlot) (bindings : List (Nat × Expr))
    (idx : Nat) (args : List SpineArg) (term : Option Expr) (P : Expr) :=
  walkDelayed env Γ done bindings idx args term P []

/-- The kernel unfolds the plain walk; compiled code runs the delayed one. -/
@[csimp] theorem walkSpineArgs_eq_compiled : walkSpineArgs = walkCompiled := by
  funext env Γ done bindings idx args term P
  simp only [walkCompiled, walkDelayed_eq, ClosureNbeAndPropErasure.psubst_nil]

#assert_std_axioms walkSpineArgs_eq_compiled

theorem walkSpineArgs_sound (env : TCtx) (Γ : LCtx) (done : List DagSlot)
    (hdone : ∀ s ∈ done, s.Valid env) (bindings : List (Nat × Expr)) :
    ∀ (idx : Nat) (args : List SpineArg) (curTerm? outTerm? : Option Expr) (curPi outPi : Expr),
      (DagSlot.mk Γ curTerm? curPi none).Valid env →
      walkSpineArgs env Γ done bindings idx args curTerm? curPi = some (outTerm?, outPi) →
      (DagSlot.mk Γ outTerm? outPi none).Valid env
  | _, [], curTerm?, outTerm?, curPi, outPi, hcur, hw => by
    simp only [walkSpineArgs, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw; exact hcur
  | idx, arg :: rest, curTerm?, outTerm?, curPi, outPi, hcur, hw => by
    have happ : ∀ {dom body a : Expr}, (DagSlot.mk Γ curTerm? (.forallE dom body) none).Valid env →
        HasType env Γ a dom →
        (DagSlot.mk Γ (curTerm?.map (fun f => .app f a)) (Expr.inst1 body a) none).Valid env := by
      intro dom body a hf ha
      cases curTerm? with
      | some f => exact HasType.app hf ha
      | none => obtain ⟨f, hf⟩ := hf; exact ⟨.app f a, .app hf ha⟩
    cases curPi with
    | forallE dom body =>
      cases arg with
      | erased =>
        dsimp only [walkSpineArgs] at hw
        split at hw <;> (try contradiction)
        rename_i a _
        split at hw <;> (try contradiction)
        rename_i hinf
        exact walkSpineArgs_sound env Γ done hdone bindings (idx + 1) rest _ outTerm? _ outPi
          (happ hcur (checkInferredArgType_sound env Γ a dom hinf)) hw
      | explicit argNode =>
        dsimp only [walkSpineArgs] at hw
        split at hw <;> (try contradiction)
        rename_i argSlot hget
        split at hw <;> (try contradiction)
        rename_i hcond
        have hArg := hdone argSlot (List.mem_of_getElem? hget)
        obtain ⟨argCtx, argTerm?, argTy, argRhs⟩ := argSlot
        obtain ⟨rfl, rfl⟩ := hcond
        replace hArg := hArg.typing
        cases argTerm? with
        | some a =>
          exact walkSpineArgs_sound env _ done hdone bindings (idx + 1) rest _ outTerm? _ outPi
            (happ hcur hArg) hw
        | none =>
          dsimp only at hw
          split at hw <;> (try contradiction)
          rename_i hrng
          obtain ⟨a, ha⟩ := hArg
          obtain ⟨f, hf⟩ := DagSlot.valid_exists hcur
          have h1 := HasType.app hf ha
          dsimp only [Expr.inst1] at h1
          rw [Expr.instAt_of_range_le body 0 a (by omega)] at h1
          exact walkSpineArgs_sound env _ done hdone bindings (idx + 1) rest none outTerm? body outPi
            ⟨.app f a, h1⟩ hw
    | _ => simp [walkSpineArgs] at hw

/-- A spine at `goal`. The goal is used only to recover erased arguments; the conclusion is the type
the walk computes. -/
def checkSpine (env : TCtx) (Γ : LCtx) (done : List DagSlot) (sc : SpineCert) (goal : Expr) :
    Option DagSlot :=
  match done[sc.fnNode]? with
  | none => none
  | some fnSlot =>
    if fnSlot.ctx = Γ then
      let bindOpt :=
        if sc.args.any SpineArg.isErased then
          (peekPiBody sc.args.length fnSlot.ty).bind
            (fun codomain => matchCodomain sc.args.length 0 codomain goal [])
        else some []
      match bindOpt with
      | none => none
      | some bindings =>
        match walkSpineArgs env Γ done bindings 0 sc.args fnSlot.term? fnSlot.ty with
        | none => none
        | some (outTerm?, outTy) => some ⟨Γ, outTerm?, outTy, none⟩
    else none

theorem checkSpine_sound (env : TCtx) (Γ : LCtx) (done : List DagSlot)
    (hdone : ∀ s ∈ done, s.Valid env) (sc : SpineCert) (goal : Expr) (out : DagSlot)
    (h : checkSpine env Γ done sc goal = some out) : out.Valid env := by
  unfold checkSpine at h
  split at h
  · contradiction
  · rename_i fnSlot hfn
    split at h <;> (try contradiction)
    rename_i hΓ
    dsimp only at h
    split at h <;> (try contradiction)
    split at h <;> (try contradiction)
    rename_i outTerm? outTy hwalk
    simp only [Option.some.injEq] at h; subst h
    have hv := hdone fnSlot (List.mem_of_getElem? hfn)
    obtain ⟨fc, ft, fty, fr⟩ := fnSlot
    simp only at hΓ; subst hΓ
    exact walkSpineArgs_sound env _ done hdone _ 0 sc.args ft outTerm? fty outTy hv.typing hwalk

private theorem walkSpineArgs_rejects_none_binding {idx_target : Nat}
    (env : TCtx) (Γ : LCtx) (done : List DagSlot)
    (bindings : List (Nat × Expr)) (hNone : lookupBinding bindings idx_target = none) :
    ∀ (idx : Nat) (args : List SpineArg) (curTerm? : Option Expr) (curPi : Expr),
      args[idx_target - idx]? = some .erased →
      idx ≤ idx_target →
      walkSpineArgs env Γ done bindings idx args curTerm? curPi = none
  | _, [], _, _, hget, _ => by simp at hget
  | idx, arg :: rest, curTerm?, curPi, hget, hle => by
    cases curPi with
    | forallE dom body =>
      by_cases heq : idx_target = idx
      · subst heq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        simp [walkSpineArgs, hNone]
      · have hgt : idx < idx_target := Nat.lt_of_le_of_ne hle (Ne.symm heq)
        have hsub : idx_target - idx = (idx_target - (idx + 1)) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ] at hget
        have ih := fun ct cp =>
          walkSpineArgs_rejects_none_binding env Γ done bindings hNone (idx + 1) rest ct cp hget (by omega)
        cases arg with
        | erased =>
          dsimp only [walkSpineArgs]
          cases lookupBinding bindings idx with
          | none => rfl
          | some a =>
            dsimp only
            split
            · exact ih _ _
            · rfl
        | explicit argNode =>
          dsimp only [walkSpineArgs]
          cases done[argNode]? with
          | none => rfl
          | some argSlot =>
            dsimp only
            split
            · cases argSlot.term? with
              | some _ => exact ih _ _
              | none =>
                dsimp only
                split
                · exact ih _ _
                · rfl
            · rfl
    | _ => simp [walkSpineArgs]

/-- **An argument the codomain does not mention cannot be erased**, whatever the goal: the premise
`h : False` of `False.elim : ∀ (C : Prop), False → C` has to be given. -/
theorem tooth_erased_unconstrained_premise_rejected (env : TCtx) (Γ : LCtx) (done : List DagSlot)
    (sc : SpineCert) (fnSlot : DagSlot) (goal codomain : Expr) (i : Nat)
    (hfn : done[sc.fnNode]? = some fnSlot)
    (hpeek : peekPiBody sc.args.length fnSlot.ty = some codomain)
    (hErased : sc.args[i]? = some .erased)
    (hUnconstrained : occursParam sc.args.length i 0 codomain = false) :
    checkSpine env Γ done sc goal = none := by
  have hany : sc.args.any SpineArg.isErased = true := by
    rw [List.any_eq_true]
    exact ⟨.erased, List.mem_of_getElem? hErased, rfl⟩
  unfold checkSpine
  rw [hfn]
  dsimp only
  split
  · simp only [hpeek, Option.bind_some]
    cases hbind : matchCodomain sc.args.length 0 codomain goal [] with
    | none => rfl
    | some bindings =>
      dsimp only
      have hNone : lookupBinding bindings i = none := by
        rw [matchCodomain_unconstrained_none sc.args.length i codomain goal 0 [] bindings
          hUnconstrained hbind]
        rfl
      rw [walkSpineArgs_rejects_none_binding (idx_target := i) env Γ done bindings hNone
        0 sc.args fnSlot.term? fnSlot.ty (by simpa using hErased) (Nat.zero_le i)]
  · rfl

/-! ## Computation steps -/

private theorem list_split_at_elem {α : Type} : ∀ (xs : List α) (n : Nat) (x : α),
    xs[n]? = some x → xs = xs.take n ++ [x] ++ xs.drop (n + 1)
  | [], _, _, h => by simp at h
  | y :: ys, 0, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; rfl
  | y :: ys, n + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := list_split_at_elem ys n x h
    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    exact congrArg (y :: ·) ih

/-- The reduct of a recursor applied to a constructor application. -/
def iotaStep? (env : Env) (e : Expr) : Option Expr :=
  match Expr.getAppFnArgs e with
  | (.const r us, args) =>
    match env.recInfo? r with
    | some (lps, ri) =>
      let n := ri.nparams + ri.nmotives + ri.nminors + ri.nindices
      match args[n]? with
      | some major =>
        match Expr.getAppFnArgs major with
        | (.const k _, cargs) =>
          match List.find? (fun rr => rr.ctor == k) ri.rules with
          | some rule =>
            if us.length = lps.length ∧ (args.take n).length = n ∧
                cargs.length = ri.nparams + rule.nfields then
              some (Expr.mkApps (rule.rhs.instLevels lps us)
                ((args.take n).take (ri.nparams + ri.nmotives + ri.nminors) ++
                  cargs.drop ri.nparams ++ args.drop (n + 1)))
            else none
          | none => none
        | _ => none
      | none => none
    | none => none
  | _ => none

/-- The computation step at the head of a term, `β` and unfolding a `let` variable excepted. -/
def headStep? (env : Env) : Expr → Option Expr
  | .const c us =>
    match env.defnVal? c with
    | some (lps, v) => if us.length = lps.length then some (v.instLevels lps us) else none
    | none => none
  | .letE _ v b => some (Expr.inst1 b v)
  | .proj s i e =>
    match env.structInfo? s, Expr.getAppFnArgs e with
    | some (info, k), (.const k' _, cargs) => if k' = k then cargs[info.nparams + i]? else none
    | _, _ => none
  | .lit (.natVal n) =>
    match env.natIds with
    | some (_, z, sc) =>
      match n with
      | 0 => some (.const z [])
      | n + 1 => some (.app (.const sc []) (.lit (.natVal n)))
    | none => none
  | .app f a => iotaStep? env (.app f a)
  | _ => none

theorem iotaStep?_sound {T : TCtx} {Γ : LCtx} {e e' A : Expr} (hty : HasType T Γ e A)
    (h : iotaStep? T.env e = some e') : DefEq T Γ e e' A := by
  unfold iotaStep? at h
  split at h <;> (try contradiction)
  rename_i r us args hcur
  split at h <;> (try contradiction)
  rename_i lps ri hrec
  dsimp only at h
  split at h <;> (try contradiction)
  rename_i major hmaj
  split at h <;> (try contradiction)
  rename_i k cus cargs hmajSp
  split at h <;> (try contradiction)
  rename_i rule hrule
  split at h <;> (try contradiction)
  rename_i hcond
  simp only [Option.some.injEq] at h; subst h
  have he := mkApps_of_getAppFnArgs hcur
  rw [list_split_at_elem args _ major hmaj, mkApps_of_getAppFnArgs hmajSp] at he
  subst he
  exact .iota hrec hrule hcond.1 hcond.2.1 hcond.2.2 hty

theorem headStep?_sound {T : TCtx} {Γ : LCtx} {e e' A : Expr} (hty : HasType T Γ e A)
    (h : headStep? T.env e = some e') : DefEq T Γ e e' A := by
  unfold headStep? at h
  split at h
  · split at h <;> (try contradiction)
    rename_i hd
    split at h <;> (try contradiction)
    rename_i hl
    simp only [Option.some.injEq] at h; subst h
    exact .delta hd hl hty
  · simp only [Option.some.injEq] at h; subst h
    exact .zetaLet hty
  · split at h <;> (try contradiction)
    rename_i hs hsp
    split at h <;> (try contradiction)
    rename_i hk; subst hk
    have he := mkApps_of_getAppFnArgs hsp
    subst he
    exact .projStruct hs h hty
  · split at h <;> (try contradiction)
    rename_i hn
    split at h <;> (simp only [Option.some.injEq] at h; subst h)
    · exact .natLitZero hn hty
    · exact .natLitSucc hn hty
  · exact iotaStep?_sound hty h
  · contradiction

/-! ## The checker -/

/-- The typing `p.1 : p.2`. -/
def tySlot (Γ : LCtx) (p : Expr × Expr) : DagSlot := ⟨Γ, some p.1, p.2, none⟩

/-- The equation `q.1 ≡ q.2.1 : q.2.2`. -/
def eqSlot (Γ : LCtx) (q : Expr × Expr × Expr) : DagSlot := ⟨Γ, some q.1, q.2.2, some q.2.1⟩

/-- The judgement a rule concludes from the premises in `done`. The goal is read by `certCut` and by
a spine with erased arguments. -/
def evalRule (env : TCtx) (cuts : ReflectionCutTable env) (done : List DagSlot) (Γ : LCtx)
    (goal : Expr) : CompiledRule → Option DagSlot
  | .fvar x =>
    match Γ.find? x with
    | some d => if d.id = x then some (tySlot Γ (.fvar x, d.ty)) else none
    | none => none
  | .sort u => if u.paramsIn env.lps = true then some (tySlot Γ (.sort u, .sort (.succ u))) else none
  | .const c us =>
    match env.env.find? c with
    | some ci =>
      if us.length = ci.lparams.length ∧ us.all (Level.paramsIn env.lps) = true then
        some (tySlot Γ (.const c us, ci.type.instLevels ci.lparams us))
      else none
    | none => none
  | .lit n =>
    match env.env.natIds with
    | some (nat, _, _) => some (tySlot Γ (.lit (.natVal n), .const nat []))
    | none => none
  | .certCut w => if Γ = [] ∧ cuts.fastCheck goal w = true then some ⟨[], none, goal, none⟩ else none
  | .app f a => do
    let p ← typed? done Γ f
    let r ← typed? done Γ a
    match p.2 with
    | .forallE A B => if r.2 = A then some (tySlot Γ (.app p.1 r.1, Expr.inst1 B r.1)) else none
    | _ => none
  | .spine sc => checkSpine env Γ done sc goal
  | .lam x d b => do
    let p ← typed? done Γ d
    let r ← typed? done (.cdecl x p.1 :: Γ) b
    match p.2 with
    | .sort _ =>
      if Γ.fresh x = true then
        some (tySlot Γ (.lam p.1 (Expr.abstractAt x 0 r.1), .forallE p.1 (Expr.abstractAt x 0 r.2)))
      else none
    | _ => none
  | .forallE x d b => do
    let p ← typed? done Γ d
    let r ← typed? done (.cdecl x p.1 :: Γ) b
    match p.2, r.2 with
    | .sort u, .sort v =>
      if Γ.fresh x = true then
        some (tySlot Γ (.forallE p.1 (Expr.abstractAt x 0 r.1), .sort (.imax u v)))
      else none
    | _, _ => none
  | .letE x d v b => do
    let p ← typed? done Γ d
    let w ← typed? done Γ v
    let r ← typed? done (.ldecl x p.1 w.1 :: Γ) b
    match p.2 with
    | .sort _ =>
      if Γ.fresh x = true ∧ w.2 = p.1 then
        some (tySlot Γ (.letE p.1 w.1 (Expr.abstractAt x 0 r.1),
          Expr.inst1 (Expr.abstractAt x 0 r.2) w.1))
      else none
    | _ => none
  | .proj s i st => do
    let p ← typed? done Γ st
    match Expr.getAppFnArgs p.2 with
    | (.const s' us, params) =>
      if s' = s then (projType env.env s us params p.1 i).map (fun F => tySlot Γ (.proj s i p.1, F))
      else none
    | _ => none
  | .convJoin src eq => do
    let s ← done[src]?
    let q ← eqn? done Γ eq
    match q.2.2 with
    | .sort _ => if s.ctx = Γ ∧ q.1 = s.ty then some ⟨Γ, s.term?, q.2.1, none⟩ else none
    | _ => none
  | .ofDefEq eq => (eqn? done Γ eq).map (fun q => tySlot Γ q.2)
  | .refl c => (typed? done Γ c).map (fun p => eqSlot Γ (p.1, p.1, p.2))
  | .symm eq => (eqn? done Γ eq).map (fun q => eqSlot Γ (q.2.1, q.1, q.2.2))
  | .trans e₁ e₂ => do
    let p ← eqn? done Γ e₁
    let q ← eqn? done Γ e₂
    if p.2.1 = q.1 ∧ q.2.2 = p.2.2 then some (eqSlot Γ (p.1, q.2.1, p.2.2)) else none
  | .convType e eTy => do
    let p ← eqn? done Γ e
    let q ← eqn? done Γ eTy
    match q.2.2 with
    | .sort _ => if q.1 = p.2.2 then some (eqSlot Γ (p.1, p.2.1, q.2.1)) else none
    | _ => none
  | .beta f a => do
    let p ← typed? done Γ f
    let q ← typed? done Γ a
    match p with
    | (.lam A b, .forallE A' B) =>
      if A' = A ∧ q.2 = A then
        some (eqSlot Γ (.app (.lam A b) q.1, Expr.inst1 b q.1, Expr.inst1 B q.1))
      else none
    | _ => none
  | .step c => do
    let p ← typed? done Γ c
    (headStep? env.env p.1).map (fun e' => eqSlot Γ (p.1, e', p.2))
  | .zetaFVar x =>
    match Γ.find? x with
    | some (.ldecl y ty v) => if y = x then some (eqSlot Γ (.fvar x, v, ty)) else none
    | _ => none
  | .sortEq v c => do
    let p ← typed? done Γ c
    match p.1 with
    | .sort u =>
      if Level.equiv u v = true ∧ v.paramsIn env.lps = true then some (eqSlot Γ (.sort u, .sort v, p.2))
      else none
    | _ => none
  | .constLevels vs c => do
    let p ← typed? done Γ c
    match p.1 with
    | .const c us =>
      if Level.equivList us vs = true ∧ vs.all (Level.paramsIn env.lps) = true then
        some (eqSlot Γ (.const c us, .const c vs, p.2))
      else none
    | _ => none
  | .congApp e₁ e₂ => do
    let p ← eqn? done Γ e₁
    let q ← eqn? done Γ e₂
    match p.2.2 with
    | .forallE A B =>
      if q.2.2 = A then some (eqSlot Γ (.app p.1 q.1, .app p.2.1 q.2.1, Expr.inst1 B q.1)) else none
    | _ => none
  | .congLam x e₁ e₂ => do
    let p ← eqn? done Γ e₁
    let q ← eqn? done (.cdecl x p.1 :: Γ) e₂
    match p.2.2 with
    | .sort _ =>
      if Γ.fresh x = true then
        some (eqSlot Γ (.lam p.1 (Expr.abstractAt x 0 q.1), .lam p.2.1 (Expr.abstractAt x 0 q.2.1),
          .forallE p.1 (Expr.abstractAt x 0 q.2.2)))
      else none
    | _ => none
  | .congForall x e₁ e₂ => do
    let p ← eqn? done Γ e₁
    let q ← eqn? done (.cdecl x p.1 :: Γ) e₂
    match p.2.2, q.2.2 with
    | .sort u, .sort v =>
      if Γ.fresh x = true then
        some (eqSlot Γ (.forallE p.1 (Expr.abstractAt x 0 q.1),
          .forallE p.2.1 (Expr.abstractAt x 0 q.2.1), .sort (.imax u v)))
      else none
    | _, _ => none
  | .congProj s i e => do
    let p ← eqn? done Γ e
    match Expr.getAppFnArgs p.2.2 with
    | (.const s' us, params) =>
      if s' = s then
        (projType env.env s us params p.1 i).map (fun F => eqSlot Γ (.proj s i p.1, .proj s i p.2.1, F))
      else none
    | _ => none
  | .etaLam c => do
    let p ← typed? done Γ c
    match p.2 with
    | .forallE A B =>
      some (eqSlot Γ (.lam A (.app (Expr.liftLoose 0 1 p.1) (.bvar 0)), p.1, .forallE A B))
    | _ => none
  | .proofIrrel cp cq cP => do
    let p ← typed? done Γ cp
    let q ← typed? done Γ cq
    let r ← typed? done Γ cP
    if q.2 = p.2 ∧ r.1 = p.2 ∧ r.2 = .sort .zero then some (eqSlot Γ (p.1, q.1, p.2)) else none

/-- A node concludes what its rule does, at the type it states. -/
def evalCompiledNode (env : TCtx) (cuts : ReflectionCutTable env) (done : List DagSlot)
    (n : CompiledNode) : Option DagSlot := do
  let s ← evalRule env cuts done n.ctx n.expectedTy n.rule
  if s.ty = n.expectedTy then some s else none

def evalCompiledSteps (env : TCtx) (cuts : ReflectionCutTable env) (done : List DagSlot) :
    List CompiledNode → Option (List DagSlot)
  | [] => some done
  | n :: ns => do
    let slot ← evalCompiledNode env cuts done n
    evalCompiledSteps env cuts (done ++ [slot]) ns

/-- The table checks and its root is `T` in `Γ`. -/
def ChecksCompiledCertWith (env : TCtx) (cuts : ReflectionCutTable env) (Γ : LCtx)
    (cert : CompiledCert) (T : Expr) : Bool :=
  match evalCompiledSteps env cuts [] cert.steps with
  | some slots =>
    match slots[cert.rootNode]? with
    | some root => decide (root.ctx = Γ ∧ root.ty = T)
    | none => false
  | none => false

def ChecksCompiledCert (env : TCtx) (Γ : LCtx) (cert : CompiledCert) (T : Expr) : Bool :=
  ChecksCompiledCertWith env (ReflectionCutTable.empty env) Γ cert T

/-! ## Soundness -/

/-- Split a rule's evaluation into its successful branch. -/
local macro "crack" h:ident : tactic => `(tactic| (
  simp only [evalRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Prod.exists] at $h:ident))

theorem evalRule_sound (env : TCtx) (cuts : ReflectionCutTable env) (done : List DagSlot)
    (hdone : ∀ s ∈ done, s.Valid env) (Γ : LCtx) (goal : Expr) (r : CompiledRule) (out : DagSlot)
    (h : evalRule env cuts done Γ goal r = some out) : out.Valid env := by
  have ht : ∀ {Γ i e A}, typed? done Γ i = some (e, A) → HasType env Γ e A := typed?_sound hdone
  have he : ∀ {Γ i a b A}, eqn? done Γ i = some (a, b, A) → DefEq env Γ a b A := eqn?_sound hdone
  cases r with
  | fvar x =>
    crack h; split at h <;> (try contradiction)
    rename_i d hd
    split at h <;> (try contradiction)
    cases h; exact HasType.fvar hd
  | sort u =>
    crack h; split at h <;> (try contradiction)
    rename_i hu; cases h; exact HasType.sort hu
  | const c us =>
    crack h; split at h <;> (try contradiction)
    rename_i ci hc
    split at h <;> (try contradiction)
    rename_i hl; cases h; exact HasType.const hc hl.1 hl.2
  | lit n =>
    crack h; split at h <;> (try contradiction)
    rename_i hn; cases h; exact HasType.lit hn
  | certCut w =>
    crack h; split at h <;> (try contradiction)
    rename_i hc; cases h; exact cuts.hSound goal w hc.2
  | app f a =>
    crack h; obtain ⟨p, P, hp, q, Q, hq, h⟩ := h
    split at h <;> (try contradiction)
    rename_i A B
    split at h <;> (try contradiction)
    rename_i hQ; subst hQ; cases h
    exact HasType.app (ht hp) (ht hq)
  | spine sc => exact checkSpine_sound env Γ done hdone sc goal out h
  | lam x d b =>
    crack h; obtain ⟨p, P, hp, q, Q, hq, h⟩ := h
    split at h <;> (try contradiction)
    rename_i u
    split at h <;> (try contradiction)
    rename_i hx; cases h
    exact HasType.lam hx (ht hp) (ht hq)
  | forallE x d b =>
    crack h; obtain ⟨p, P, hp, q, Q, hq, h⟩ := h
    split at h <;> (try contradiction)
    rename_i u v
    split at h <;> (try contradiction)
    rename_i hx; cases h
    exact HasType.forallE hx (ht hp) (ht hq)
  | letE x d v b =>
    crack h; obtain ⟨p, P, hp, w, W, hw, q, Q, hq, h⟩ := h
    split at h <;> (try contradiction)
    rename_i u
    split at h <;> (try contradiction)
    rename_i hx; obtain ⟨hx, hW⟩ := hx; subst hW; cases h
    exact HasType.letE hx (ht hp) (ht hw) (ht hq)
  | proj s i st =>
    crack h; obtain ⟨p, P, hp, h⟩ := h
    split at h <;> (try contradiction)
    rename_i s' us params hs
    split at h <;> (try contradiction)
    rename_i hs'; subst hs'
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨F, hF, rfl⟩ := h
    have hP := mkApps_of_getAppFnArgs hs
    subst hP
    exact HasType.proj (ht hp) hF
  | convJoin src eq =>
    crack h; obtain ⟨s, hs, A, B, S, hq, h⟩ := h
    split at h <;> (try contradiction)
    rename_i u
    split at h <;> (try contradiction)
    rename_i hc
    have hv := hdone s (List.mem_of_getElem? hs)
    obtain ⟨sc, st, sty, sr⟩ := s
    simp only at hc; obtain ⟨h1, h2⟩ := hc; subst h1 h2; cases h
    exact DagSlot.valid_conv hv.typing (he hq)
  | ofDefEq eq =>
    crack h; obtain ⟨a, b, A, hq, rfl⟩ := h
    exact DefEq.right (he hq)
  | refl c =>
    crack h; obtain ⟨p, P, hp, rfl⟩ := h
    exact DefEq.refl (ht hp)
  | symm eq =>
    crack h; obtain ⟨a, b, A, hq, rfl⟩ := h
    exact DefEq.symm (he hq)
  | trans e₁ e₂ =>
    crack h; obtain ⟨a, b, A, h₁, b', d, A', h₂, h⟩ := h
    split at h <;> (try contradiction)
    rename_i hc; obtain ⟨h1, h2⟩ := hc; subst h1 h2; cases h
    exact DefEq.trans (he h₁) (he h₂)
  | convType e eTy =>
    crack h; obtain ⟨a, b, A, h₁, A', B, S, h₂, h⟩ := h
    split at h <;> (try contradiction)
    rename_i u
    split at h <;> (try contradiction)
    rename_i hc; subst hc; cases h
    exact DefEq.convType (he h₁) (he h₂)
  | beta f a =>
    crack h; obtain ⟨p, P, hp, q, Q, hq, h⟩ := h
    split at h <;> (try contradiction)
    rename_i A b A' B hP
    split at h <;> (try contradiction)
    rename_i hc
    simp only [Prod.mk.injEq] at hP hc; obtain ⟨rfl, rfl⟩ := hP; obtain ⟨rfl, rfl⟩ := hc; cases h
    exact DefEq.beta (ht hp) (ht hq)
  | step c =>
    crack h; obtain ⟨p, P, hp, e', hs, rfl⟩ := h
    exact headStep?_sound (ht hp) hs
  | zetaFVar x =>
    crack h; split at h <;> (try contradiction)
    rename_i y ty v hd
    split at h <;> (try contradiction)
    rename_i hy; subst hy; cases h; exact DefEq.zetaFVar hd
  | sortEq v c =>
    crack h; obtain ⟨p, P, hp, h⟩ := h
    split at h <;> (try contradiction)
    rename_i u
    split at h <;> (try contradiction)
    rename_i hc; cases h
    exact DefEq.sortEq hc.1 hc.2 (ht hp)
  | constLevels vs c =>
    crack h; obtain ⟨p, P, hp, h⟩ := h
    split at h <;> (try contradiction)
    rename_i k us
    split at h <;> (try contradiction)
    rename_i hc; cases h
    exact DefEq.constLevels hc.1 hc.2 (ht hp)
  | congApp e₁ e₂ =>
    crack h; obtain ⟨f, f', F, h₁, a, a', X, h₂, h⟩ := h
    split at h <;> (try contradiction)
    rename_i A B
    split at h <;> (try contradiction)
    rename_i hX; subst hX; cases h
    exact DefEq.congApp (he h₁) (he h₂)
  | congLam x e₁ e₂ =>
    crack h; obtain ⟨A, A', S, h₁, b, b', B, h₂, h⟩ := h
    split at h <;> (try contradiction)
    rename_i u
    split at h <;> (try contradiction)
    rename_i hx; cases h
    exact DefEq.congLam hx (he h₁) (he h₂)
  | congForall x e₁ e₂ =>
    crack h; obtain ⟨A, A', S, h₁, b, b', B, h₂, h⟩ := h
    split at h <;> (try contradiction)
    rename_i u v
    split at h <;> (try contradiction)
    rename_i hx; cases h
    exact DefEq.congForall hx (he h₁) (he h₂)
  | congProj s i e =>
    crack h; obtain ⟨a, b, S, h₁, h⟩ := h
    split at h <;> (try contradiction)
    rename_i s' us params hs
    split at h <;> (try contradiction)
    rename_i hs'; subst hs'
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨F, hF, rfl⟩ := h
    have hS := mkApps_of_getAppFnArgs hs
    subst hS
    exact DefEq.congProj (he h₁) hF
  | etaLam c =>
    crack h; obtain ⟨p, P, hp, h⟩ := h
    split at h <;> (try contradiction)
    rename_i A B; cases h
    exact DefEq.etaLam (ht hp)
  | proofIrrel cp cq cP =>
    crack h; obtain ⟨p, P, hp, q, Q, hq, r, R, hr, h⟩ := h
    split at h <;> (try contradiction)
    rename_i hc; obtain ⟨h1, h2, h3⟩ := hc; subst h1 h2 h3; cases h
    exact DefEq.proofIrrel (ht hr) (ht hp) (ht hq)

theorem evalCompiledNode_sound (env : TCtx) (cuts : ReflectionCutTable env) (done : List DagSlot)
    (hdone : ∀ s ∈ done, s.Valid env) (n : CompiledNode) (out : DagSlot)
    (h : evalCompiledNode env cuts done n = some out) : out.Valid env := by
  simp only [evalCompiledNode, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s, hs, h⟩ := h
  split at h
  · cases h; exact evalRule_sound env cuts done hdone _ _ _ _ hs
  · contradiction

theorem evalCompiledSteps_sound (env : TCtx) (cuts : ReflectionCutTable env) :
    ∀ (done : List DagSlot) (steps : List CompiledNode) (out : List DagSlot),
      (∀ s ∈ done, s.Valid env) →
      evalCompiledSteps env cuts done steps = some out →
      ∀ s ∈ out, s.Valid env
  | done, [], out, hd, h => by simp only [evalCompiledSteps, Option.some.injEq] at h; subst h; exact hd
  | done, n :: ns, out, hd, h => by
    simp only [evalCompiledSteps, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨slot, hnode, hrest⟩ := h
    refine evalCompiledSteps_sound env cuts (done ++ [slot]) ns out ?_ hrest
    intro s hs
    rcases List.mem_append.mp hs with h1 | h2
    · exact hd s h1
    · simp only [List.mem_singleton] at h2; subst s
      exact evalCompiledNode_sound env cuts done hd n slot hnode

/-- **An accepted table proves its goal.** -/
theorem compiledProofWith_sound (env : TCtx) (cuts : ReflectionCutTable env) (Γ : LCtx)
    (cert : CompiledCert) (T : Expr)
    (hok : ChecksCompiledCertWith env cuts Γ cert T = true) :
    ∃ pf, HasType env Γ pf T := by
  unfold ChecksCompiledCertWith at hok
  split at hok <;> (try contradiction)
  rename_i slots heval
  split at hok <;> (try contradiction)
  rename_i root hroot
  obtain ⟨rfl, rfl⟩ := of_decide_eq_true hok
  have hAll := evalCompiledSteps_sound env cuts [] cert.steps slots (by simp) heval
  exact DagSlot.valid_exists (hAll root (List.mem_of_getElem? hroot))

theorem compiledProof_sound (env : TCtx) (cert : CompiledCert) (T : Expr)
    (hok : ChecksCompiledCert env [] cert T = true) :
    ∃ pf, HasType env [] pf T :=
  compiledProofWith_sound env (ReflectionCutTable.empty env) [] cert T hok

/-! ## Refusals -/

/-- A cut under a non-empty context, or whose checker says no, is refused. -/
theorem tooth_forged_certcut_rejected (env : TCtx) (cuts : ReflectionCutTable env)
    (done : List DagSlot) (Γ : LCtx) (T : Expr) (cw : Nat)
    (hBad : Γ ≠ [] ∨ cuts.fastCheck T cw = false) :
    evalCompiledNode env cuts done ⟨Γ, T, .certCut cw⟩ = none := by
  have h : ¬ (Γ = [] ∧ cuts.fastCheck T cw = true) := by
    rintro ⟨h1, h2⟩
    rcases hBad with h | h
    · exact h h1
    · rw [h2] at h; contradiction
  simp only [evalCompiledNode, evalRule]
  rw [ite_eq_right h]
  rfl

/-- A conversion is refused unless its premise is an equation of types that starts at the type
being converted. -/
theorem tooth_conversion_elsewhere_rejected (env : TCtx) (cuts : ReflectionCutTable env)
    (done : List DagSlot) (Γ : LCtx) (T : Expr) (src eq : Nat) (s : DagSlot)
    (hs : done[src]? = some s)
    (hBad : ∀ B u, eqn? done Γ eq ≠ some (s.ty, B, .sort u)) :
    evalCompiledNode env cuts done ⟨Γ, T, .convJoin src eq⟩ = none := by
  cases h : evalCompiledNode env cuts done ⟨Γ, T, .convJoin src eq⟩ with
  | none => rfl
  | some out =>
    simp only [evalCompiledNode, evalRule, hs, Option.bind_eq_bind, Option.bind_some,
      Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨_, ⟨A, B, S, hq, h⟩, _⟩ := h
    split at h <;> (try contradiction)
    rename_i u
    split at h <;> (try contradiction)
    rename_i hc
    rw [hc.2] at hq
    exact absurd hq (hBad B u)

/-- A congruence of applications is refused unless its function side is an equation at a `Π` whose
domain is the type of the argument side. -/
theorem tooth_untyped_congruence_rejected (env : TCtx) (cuts : ReflectionCutTable env)
    (done : List DagSlot) (Γ : LCtx) (T : Expr) (e₁ e₂ : Nat)
    (hBad : ∀ f f' a a' A B, eqn? done Γ e₁ = some (f, f', .forallE A B) →
      eqn? done Γ e₂ ≠ some (a, a', A)) :
    evalCompiledNode env cuts done ⟨Γ, T, .congApp e₁ e₂⟩ = none := by
  cases h : evalCompiledNode env cuts done ⟨Γ, T, .congApp e₁ e₂⟩ with
  | none => rfl
  | some out =>
    simp only [evalCompiledNode, evalRule, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Prod.exists] at h
    obtain ⟨_, ⟨f, f', F, h₁, a, a', X, h₂, h⟩, _⟩ := h
    split at h <;> (try contradiction)
    rename_i A B
    split at h <;> (try contradiction)
    rename_i hX
    rw [hX] at h₂
    exact absurd h₂ (hBad f f' a a' A B h₁)

end PanZk.ZkLean.ProofCompiler

#assert_std_axioms
  PanZk.ZkLean.ProofCompiler.matchCodomain_unconstrained_none
  PanZk.ZkLean.ProofCompiler.checkInferredArgType_sound
  PanZk.ZkLean.ProofCompiler.isCertifiedProp_sound
  PanZk.ZkLean.ProofCompiler.metaCertCut_sound_and_complete
  PanZk.ZkLean.ProofCompiler.evalRule_sound
  PanZk.ZkLean.ProofCompiler.evalCompiledNode_sound
  PanZk.ZkLean.ProofCompiler.evalCompiledSteps_sound
  PanZk.ZkLean.ProofCompiler.compiledProofWith_sound
  PanZk.ZkLean.ProofCompiler.compiledProof_sound
  PanZk.ZkLean.ProofCompiler.tooth_erased_unconstrained_premise_rejected
  PanZk.ZkLean.ProofCompiler.tooth_forged_certcut_rejected
  PanZk.ZkLean.ProofCompiler.tooth_conversion_elsewhere_rejected
  PanZk.ZkLean.ProofCompiler.tooth_untyped_congruence_rejected
