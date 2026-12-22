/-
# PanZk.ZkLean.ProofCompiler — from a certificate tree to a short table of judgements

`compileTyCertWith` turns a kernel certificate `c : TyCert` of `pf : T` into a `CompiledCert` that
concludes `T` (`PanZk.ZkLean.ProofDag` checks it):

* `lowerBaselineDag` emits one node per judgement of the tree, equations and the typings inside them
  included. It always succeeds on a checked certificate (`lowerBaselineDag_complete`) and never costs
  more than the tree (`rawBaselineCert_cost_le`). A judgement met again is cited, not derived again.
* `elimScaffolding` contracts the proof's `let`s and `β`-redexes first.
* `lowerOptimizedDag` changes the proof while keeping its goal: one proof for each proposition in a
  context, spines with recovered arguments, reflection cuts.
* `quotientPropDagWith` cites the cheapest proof of each proposition and drops unreachable nodes;
  `shareExact` merges nodes whose judgements became equal.

Each pass after the first is kept only if the checker accepts its result at no greater cost, so the
compiler is complete (`compileTyCertWith_complete`, `compileKnownProof_complete`) and its output costs
at most the baseline (`compileKnownProof_cost_nonincreasing`).

`compileShared` is the entry for certificates too large to unfold as trees.
-/
import PanZk.ZkLean.CertScaffolding
import PanZk.ZkLean.ProofDag
import PanZk.ZkLean.UpgradePolicyProgram
import Std.Data.HashMap

namespace PanZk.ZkLean.ProofCompiler

open PanZk.ZkLean

set_option autoImplicit false

/-! ## Tables under construction -/

theorem evalCompiledSteps_prefix (env : TCtx) (cuts : ReflectionCutTable env) :
    ∀ (done : List DagSlot) (steps : List CompiledNode) (out : List DagSlot),
      evalCompiledSteps env cuts done steps = some out →
      out.length = done.length + steps.length ∧
        ∀ i < done.length, out[i]? = done[i]?
  | done, [], out, h => by
    simp only [evalCompiledSteps, Option.some.injEq] at h
    subst h
    exact ⟨by simp, fun _ _ => rfl⟩
  | done, n :: ns, out, h => by
    simp only [evalCompiledSteps, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨slot, _, hrest⟩ := h
    obtain ⟨hlen, hget⟩ := evalCompiledSteps_prefix env cuts (done ++ [slot]) ns out hrest
    refine ⟨by simp at hlen; simp; omega, fun i hi => ?_⟩
    rw [hget i (by simp; omega)]
    exact List.getElem?_append_left hi

theorem evalCompiledSteps_append (env : TCtx) (cuts : ReflectionCutTable env) :
    ∀ (steps₁ steps₂ : List CompiledNode) (done mid : List DagSlot),
      evalCompiledSteps env cuts done steps₁ = some mid →
      evalCompiledSteps env cuts done (steps₁ ++ steps₂) =
        evalCompiledSteps env cuts mid steps₂
  | [], steps₂, done, mid, h => by
    simp only [evalCompiledSteps, Option.some.injEq] at h
    subst h; rfl
  | n :: ns, steps₂, done, mid, h => by
    simp only [evalCompiledSteps, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨slot, hnode, hrest⟩ := h
    simp only [List.cons_append, evalCompiledSteps, hnode]
    exact evalCompiledSteps_append env cuts ns steps₂ (done ++ [slot]) mid hrest


theorem compiledStepsCost_append (xs ys : List CompiledNode) :
    compiledStepsCost (xs ++ ys) = compiledStepsCost xs + compiledStepsCost ys := by
  simp [compiledStepsCost]

/-- Nodes with the judgements they conclude. -/
structure Build where
  nodes : List CompiledNode
  slots : List DagSlot
  deriving Repr, Inhabited

def Build.empty : Build := ⟨[], []⟩

def Build.OK (env : TCtx) (cuts : ReflectionCutTable env) (B : Build) : Prop :=
  evalCompiledSteps env cuts [] B.nodes = some B.slots

/-- Equality of judgements, deciding the parts that differ most often first. -/
def DagSlot.same (s t : DagSlot) : Bool :=
  s.term? == t.term? && s.rhs? == t.rhs? && s.ty == t.ty && s.ctx == t.ctx

theorem DagSlot.same_eq {s t : DagSlot} (h : s.same t = true) : s = t := by
  obtain ⟨_, _, _, _⟩ := s
  obtain ⟨_, _, _, _⟩ := t
  simp only [DagSlot.same, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  subst h1 h2 h3 h4
  rfl

/-- The index of judgement `s`, adding `n` for it when there is none. -/
def Build.add (B : Build) (n : CompiledNode) (s : DagSlot) : Build × Nat :=
  match B.slots.findIdx? (·.same s) with
  | some i => (B, i)
  | none => (⟨B.nodes ++ [n], B.slots ++ [s]⟩, B.slots.length)

/-- Apply `r` to nodes of `B`, at `goal` where the rule reads one. -/
def Build.push {env : TCtx} (cuts : ReflectionCutTable env) (Γ : LCtx) (goal : Expr)
    (r : CompiledRule) (B : Build) : Option (Build × Nat) := do
  let s ← evalRule env cuts B.slots Γ goal r
  return B.add ⟨Γ, s.ty, r⟩ s

/-- Apply a rule that reads no goal. -/
def Build.rule (env : TCtx) (Γ : LCtx) (r : CompiledRule) (B : Build) : Option (Build × Nat) :=
  B.push (.empty env) Γ (.sort .zero) r

/-- The term of node `i`. -/
def Build.term? (B : Build) (i : Nat) : Option Expr := (B.slots[i]?).bind (·.term?)

/-- `B'` extends `B` at cost at most `k`, and its node `i` concludes `s`. -/
structure Grows (env : TCtx) (cuts : ReflectionCutTable env) (B B' : Build) (s : DagSlot) (i k : Nat) :
    Prop where
  ok : B'.OK env cuts
  pre : ∃ ext, B'.slots = B.slots ++ ext
  get : B'.slots[i]? = some s
  cost : compiledStepsCost B'.nodes ≤ compiledStepsCost B.nodes + k

section Grows
variable {env : TCtx} {cuts : ReflectionCutTable env}

theorem Grows.keep {B B' : Build} {s t : DagSlot} {i j k : Nat} (g : Grows env cuts B B' s i k)
    (h : B.slots[j]? = some t) : B'.slots[j]? = some t := by
  obtain ⟨ext, he⟩ := g.pre
  rw [he, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

theorem Grows.trans {B B₁ B₂ : Build} {s t : DagSlot} {i j k l : Nat}
    (g : Grows env cuts B B₁ s i k) (g' : Grows env cuts B₁ B₂ t j l) :
    Grows env cuts B B₂ t j (k + l) := by
  obtain ⟨e₁, h₁⟩ := g.pre
  obtain ⟨e₂, h₂⟩ := g'.pre
  exact ⟨g'.ok, ⟨e₁ ++ e₂, by rw [h₂, h₁, List.append_assoc]⟩, g'.get, by
    have := g.cost; have := g'.cost; omega⟩

theorem Grows.mono {B B' : Build} {s : DagSlot} {i k l : Nat} (g : Grows env cuts B B' s i k)
    (h : k ≤ l) : Grows env cuts B B' s i l :=
  ⟨g.ok, g.pre, g.get, Nat.le_trans g.cost (by omega)⟩

theorem Build.add_grows {B : Build} (hB : B.OK env cuts) {n : CompiledNode} {s : DagSlot}
    (h : evalCompiledNode env cuts B.slots n = some s) :
    Grows env cuts B (B.add n s).1 s (B.add n s).2 (compiledNodeCost n) := by
  unfold Build.add
  split
  · rename_i i hi
    rw [List.findIdx?_eq_some_iff_getElem] at hi
    obtain ⟨hlt, hs, _⟩ := hi
    exact ⟨hB, ⟨[], by simp⟩, by
      rw [List.getElem?_eq_getElem hlt, DagSlot.same_eq hs], Nat.le_add_right _ _⟩
  · refine ⟨?_, ⟨[s], rfl⟩, by simp, ?_⟩
    · show evalCompiledSteps env cuts [] (B.nodes ++ [n]) = _
      rw [evalCompiledSteps_append env cuts B.nodes [n] [] B.slots hB]
      simp [evalCompiledSteps, h]
    · simp [compiledStepsCost]

theorem Build.rule_grows {B : Build} (hB : B.OK env cuts) {Γ : LCtx} {r : CompiledRule} {s : DagSlot}
    (hr : r.cost = 1) (h : ∀ cuts goal, evalRule env cuts B.slots Γ goal r = some s) :
    ∃ B' i, B.rule env Γ r = some (B', i) ∧ Grows env cuts B B' s i 1 := by
  refine ⟨(B.add ⟨Γ, s.ty, r⟩ s).1, (B.add ⟨Γ, s.ty, r⟩ s).2, by simp [Build.rule, Build.push, h], ?_⟩
  have := Build.add_grows hB (n := ⟨Γ, s.ty, r⟩) (s := s) (by simp [evalCompiledNode, h])
  simpa only [compiledNodeCost, hr] using this

theorem typed?_of_get {done : List DagSlot} {Γ : LCtx} {i : Nat} {p : Expr × Expr}
    (h : done[i]? = some (tySlot Γ p)) : typed? done Γ i = some p := by
  simp [typed?, h, tySlot]

theorem eqn?_of_get {done : List DagSlot} {Γ : LCtx} {i : Nat} {q : Expr × Expr × Expr}
    (h : done[i]? = some (eqSlot Γ q)) : eqn? done Γ i = some q := by
  simp [eqn?, h, eqSlot]

theorem Build.term?_of_get {B : Build} {Γ : LCtx} {i : Nat} {p : Expr × Expr}
    (h : B.slots[i]? = some (tySlot Γ p)) : B.term? i = some p.1 := by
  simp [Build.term?, h, tySlot]

theorem Build.term?_of_eq {B : Build} {Γ : LCtx} {i : Nat} {q : Expr × Expr × Expr}
    (h : B.slots[i]? = some (eqSlot Γ q)) : B.term? i = some q.1 := by
  simp [Build.term?, h, eqSlot]

end Grows

/-! ## Lowering a certificate judgement by judgement -/

mutual
def lowerBaselineConv (env : TCtx) (Γ : LCtx) : ConvCert → Build → Option (Build × Nat)
  | .zetaFVar x, B => B.rule env Γ (.zetaFVar x)
  | .refl c, B => do
    let (B, i) ← lowerBaselineDag env Γ c B
    B.rule env Γ (.refl i)
  | .symm c, B => do
    let (B, i) ← lowerBaselineConv env Γ c B
    B.rule env Γ (.symm i)
  | .trans c₁ c₂, B => do
    let (B, i) ← lowerBaselineConv env Γ c₁ B
    let (B, j) ← lowerBaselineConv env Γ c₂ B
    B.rule env Γ (.trans i j)
  | .convType c₁ c₂, B => do
    let (B, i) ← lowerBaselineConv env Γ c₁ B
    let (B, j) ← lowerBaselineConv env Γ c₂ B
    B.rule env Γ (.convType i j)
  | .beta c₁ c₂, B => do
    let (B, i) ← lowerBaselineDag env Γ c₁ B
    let (B, j) ← lowerBaselineDag env Γ c₂ B
    B.rule env Γ (.beta i j)
  | .delta c, B | .zetaLet c, B | .iota _ _ _ _ _ _ _ c, B | .projStruct _ _ _ _ _ c, B
  | .natLitSucc _ c, B | .natLitZero c, B => do
    let (B, i) ← lowerBaselineDag env Γ c B
    B.rule env Γ (.step i)
  | .sortEq v c, B => do
    let (B, i) ← lowerBaselineDag env Γ c B
    B.rule env Γ (.sortEq v i)
  | .constLevels vs c, B => do
    let (B, i) ← lowerBaselineDag env Γ c B
    B.rule env Γ (.constLevels vs i)
  | .congApp c₁ c₂, B => do
    let (B, i) ← lowerBaselineConv env Γ c₁ B
    let (B, j) ← lowerBaselineConv env Γ c₂ B
    B.rule env Γ (.congApp i j)
  | .congLam x c₁ c₂, B => do
    let (B, i) ← lowerBaselineConv env Γ c₁ B
    let A ← B.term? i
    let (B, j) ← lowerBaselineConv env (.cdecl x A :: Γ) c₂ B
    B.rule env Γ (.congLam x i j)
  | .congForall x c₁ c₂, B => do
    let (B, i) ← lowerBaselineConv env Γ c₁ B
    let A ← B.term? i
    let (B, j) ← lowerBaselineConv env (.cdecl x A :: Γ) c₂ B
    B.rule env Γ (.congForall x i j)
  | .congProj s k c, B => do
    let (B, i) ← lowerBaselineConv env Γ c B
    B.rule env Γ (.congProj s k i)
  | .etaLam c, B => do
    let (B, i) ← lowerBaselineDag env Γ c B
    B.rule env Γ (.etaLam i)
  | .proofIrrel cp cq cP, B => do
    let (B, i) ← lowerBaselineDag env Γ cp B
    let (B, j) ← lowerBaselineDag env Γ cq B
    let (B, k) ← lowerBaselineDag env Γ cP B
    B.rule env Γ (.proofIrrel i j k)

/-- One rule per certificate constructor; the result is the extended table and the node of `c`. -/
def lowerBaselineDag (env : TCtx) (Γ : LCtx) : TyCert → Build → Option (Build × Nat)
  | .fvar x, B => B.rule env Γ (.fvar x)
  | .sort u, B => B.rule env Γ (.sort u)
  | .const c us, B => B.rule env Γ (.const c us)
  | .lit n, B => B.rule env Γ (.lit n)
  | .app c₁ c₂, B => do
    let (B, i) ← lowerBaselineDag env Γ c₁ B
    let (B, j) ← lowerBaselineDag env Γ c₂ B
    B.rule env Γ (.app i j)
  | .lam x cA cb, B => do
    let (B, i) ← lowerBaselineDag env Γ cA B
    let A ← B.term? i
    let (B, j) ← lowerBaselineDag env (.cdecl x A :: Γ) cb B
    B.rule env Γ (.lam x i j)
  | .forallE x cA cB, B => do
    let (B, i) ← lowerBaselineDag env Γ cA B
    let A ← B.term? i
    let (B, j) ← lowerBaselineDag env (.cdecl x A :: Γ) cB B
    B.rule env Γ (.forallE x i j)
  | .letE x cA cv cb, B => do
    let (B, i) ← lowerBaselineDag env Γ cA B
    let (B, j) ← lowerBaselineDag env Γ cv B
    let A ← B.term? i
    let v ← B.term? j
    let (B, k) ← lowerBaselineDag env (.ldecl x A v :: Γ) cb B
    B.rule env Γ (.letE x i j k)
  | .proj s k c, B => do
    let (B, i) ← lowerBaselineDag env Γ c B
    B.rule env Γ (.proj s k i)
  | .conv c cc, B => do
    let (B, i) ← lowerBaselineDag env Γ c B
    let (B, j) ← lowerBaselineConv env Γ cc B
    B.rule env Γ (.convJoin i j)
  | .ofDefEq c, B => do
    let (B, i) ← lowerBaselineConv env Γ c B
    B.rule env Γ (.ofDefEq i)
end

theorem iotaStep?_complete {env : Env} {r k : Nat} {us cus : List Level} {pre cargs extra : List Expr}
    {lps : List Nat} {ri : RecInfo} {rule : RecRule}
    (hr : env.recInfo? r = some (lps, ri))
    (hrule : List.find? (fun rr => rr.ctor == k) ri.rules = some rule)
    (h1 : us.length = lps.length)
    (h2 : pre.length = ri.nparams + ri.nmotives + ri.nminors + ri.nindices)
    (h3 : cargs.length = ri.nparams + rule.nfields) :
    iotaStep? env (Expr.mkApps (.const r us) (pre ++ [Expr.mkApps (.const k cus) cargs] ++ extra)) =
      some (Expr.mkApps (rule.rhs.instLevels lps us)
        (pre.take (ri.nparams + ri.nmotives + ri.nminors) ++ cargs.drop ri.nparams ++ extra)) := by
  have hget : (pre ++ [Expr.mkApps (.const k cus) cargs] ++ extra)[pre.length]? =
      some (Expr.mkApps (.const k cus) cargs) := by simp
  have htake : (pre ++ [Expr.mkApps (.const k cus) cargs] ++ extra).take pre.length = pre := by simp
  have hdrop : (pre ++ [Expr.mkApps (.const k cus) cargs] ++ extra).drop (pre.length + 1) = extra := by
    rw [List.drop_append_of_le_length (by simp)]; simp
  simp only [iotaStep?, getAppFnArgs_mkApps_const, hr]
  rw [← h2, hget]
  simp only [getAppFnArgs_mkApps_const, hrule, htake, hdrop]
  rw [ite_eq_left ⟨h1, trivial, h3⟩]

theorem mkApps_cons_app : ∀ (as : List Expr) (f a : Expr), ∃ g b, Expr.mkApps f (a :: as) = .app g b
  | [], f, a => ⟨f, a, rfl⟩
  | b :: bs, f, a => mkApps_cons_app bs (.app f a) b

/-- An application takes its head step by `ι`. -/
theorem headStep?_mkApps (env : Env) (f : Expr) (pre extra : List Expr) (m : Expr) :
    headStep? env (Expr.mkApps f (pre ++ [m] ++ extra)) =
      iotaStep? env (Expr.mkApps f (pre ++ [m] ++ extra)) := by
  obtain ⟨g, b, h⟩ : ∃ g b, Expr.mkApps f (pre ++ [m] ++ extra) = .app g b := by
    cases pre with
    | nil => exact mkApps_cons_app _ _ _
    | cons a as => exact mkApps_cons_app _ _ _
  rw [h]; rfl

/-- Split a checker equation into its successful branch. -/
local macro "crack" h:ident : tactic => `(tactic| (
  simp only [checkConv, checkTy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Prod.exists] at $h:ident))

/-- Evaluate a rule whose premises are looked up, from the checker's successful branch `h`. -/
local macro "rule_eval" h:ident "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro cuts goal
  simp only [evalRule, Option.bind_eq_bind, Option.bind_some, Option.map_some, $ts,*]
  (repeat' (split at $h:ident)) <;> first
    | contradiction
    | (simp only [Option.some.injEq, Option.map_eq_some_iff] at $h:ident
       first | subst $h:ident | obtain ⟨_, _, rfl⟩ := $h:ident
       simp_all)))

section Complete
variable (env : TCtx) (cuts : ReflectionCutTable env)

private theorem lower_step {Γ : LCtx} {c : TyCert} {B : Build} {e e' A : Expr} {k : Nat}
    (ih : ∃ B' i, lowerBaselineDag env Γ c B = some (B', i) ∧ Grows env cuts B B' (tySlot Γ (e, A)) i k)
    (hs : headStep? env.env e = some e') :
    ∃ B' i, (do let (B, i) ← lowerBaselineDag env Γ c B; B.rule env Γ (.step i)) = some (B', i) ∧
      Grows env cuts B B' (eqSlot Γ (e, e', A)) i (1 + k) := by
  obtain ⟨B₁, i, l₁, g₁⟩ := ih
  obtain ⟨B₂, n, l₂, g₂⟩ := Build.rule_grows (cuts := cuts) g₁.ok (Γ := Γ) (r := .step i)
    (s := eqSlot Γ (e, e', A)) rfl (by
      intro cuts goal; simp [evalRule, typed?_of_get g₁.get, hs])
  exact ⟨B₂, n, by simp [l₁, l₂], (g₁.trans g₂).mono (by omega)⟩

mutual
theorem lowerBaselineConv_complete : ∀ (c : ConvCert) (Γ : LCtx) (r : Expr × Expr × Expr) (B : Build),
    checkConv env Γ c = some r → B.OK env cuts →
    ∃ B' i, lowerBaselineConv env Γ c B = some (B', i) ∧
      Grows env cuts B B' (eqSlot Γ r) i (convCertCost c)
  | .zetaFVar x, Γ, r, B, h, hB => by
    simp only [checkConv] at h
    exact Build.rule_grows hB rfl (by rule_eval h [])
  | .refl c, Γ, r, B, h, hB => by
    crack h; obtain ⟨e, A, h₁, rfl⟩ := h
    obtain ⟨B₁, i, l₁, g₁⟩ := lowerBaselineDag_complete c Γ _ B h₁ hB
    obtain ⟨B₂, n, l₂, g₂⟩ := Build.rule_grows (cuts := cuts) g₁.ok (Γ := Γ) (r := .refl i)
      (s := eqSlot Γ (e, e, A)) rfl (by intro cuts goal; simp [evalRule, typed?_of_get g₁.get])
    exact ⟨B₂, n, by simp [lowerBaselineConv, l₁, l₂],
      (g₁.trans g₂).mono (by simp only [convCertCost]; omega)⟩
  | .symm c, Γ, r, B, h, hB => by
    crack h; obtain ⟨a, b, A, h₁, rfl⟩ := h
    obtain ⟨B₁, i, l₁, g₁⟩ := lowerBaselineConv_complete c Γ _ B h₁ hB
    obtain ⟨B₂, n, l₂, g₂⟩ := Build.rule_grows (cuts := cuts) g₁.ok (Γ := Γ) (r := .symm i)
      (s := eqSlot Γ (b, a, A)) rfl (by intro cuts goal; simp [evalRule, eqn?_of_get g₁.get])
    exact ⟨B₂, n, by simp [lowerBaselineConv, l₁, l₂],
      (g₁.trans g₂).mono (by simp only [convCertCost]; omega)⟩
  | .trans c₁ c₂, Γ, r, B, h, hB => by
    crack h; obtain ⟨a, b, A, h₁, b', d, A', h₂, h⟩ := h
    obtain ⟨B₁, i, l₁, g₁⟩ := lowerBaselineConv_complete c₁ Γ _ B h₁ hB
    obtain ⟨B₂, j, l₂, g₂⟩ := lowerBaselineConv_complete c₂ Γ _ B₁ h₂ g₁.ok
    obtain ⟨B₃, n, l₃, g₃⟩ := Build.rule_grows (cuts := cuts) g₂.ok (Γ := Γ) (r := .trans i j)
      (s := eqSlot Γ r) rfl (by
        rule_eval h [eqn?_of_get (g₂.keep g₁.get), eqn?_of_get g₂.get])
    exact ⟨B₃, n, by simp [lowerBaselineConv, l₁, l₂, l₃],
      (g₁.trans (g₂.trans g₃)).mono (by simp only [convCertCost]; omega)⟩
  | .convType c₁ c₂, Γ, r, B, h, hB => by
    crack h; obtain ⟨a, b, A, h₁, A', C, S, h₂, h⟩ := h
    obtain ⟨B₁, i, l₁, g₁⟩ := lowerBaselineConv_complete c₁ Γ _ B h₁ hB
    obtain ⟨B₂, j, l₂, g₂⟩ := lowerBaselineConv_complete c₂ Γ _ B₁ h₂ g₁.ok
    obtain ⟨B₃, n, l₃, g₃⟩ := Build.rule_grows (cuts := cuts) g₂.ok (Γ := Γ) (r := .convType i j)
      (s := eqSlot Γ r) rfl (by
        rule_eval h [eqn?_of_get (g₂.keep g₁.get), eqn?_of_get g₂.get])
    exact ⟨B₃, n, by simp [lowerBaselineConv, l₁, l₂, l₃],
      (g₁.trans (g₂.trans g₃)).mono (by simp only [convCertCost]; omega)⟩
  | .beta c₁ c₂, Γ, r, B, h, hB => by
    crack h; obtain ⟨f, F, h₁, a, A, h₂, h⟩ := h
    obtain ⟨B₁, i, l₁, g₁⟩ := lowerBaselineDag_complete c₁ Γ _ B h₁ hB
    obtain ⟨B₂, j, l₂, g₂⟩ := lowerBaselineDag_complete c₂ Γ _ B₁ h₂ g₁.ok
    obtain ⟨B₃, n, l₃, g₃⟩ := Build.rule_grows (cuts := cuts) g₂.ok (Γ := Γ) (r := .beta i j)
      (s := eqSlot Γ r) rfl (by
        rule_eval h [typed?_of_get (g₂.keep g₁.get), typed?_of_get g₂.get])
    exact ⟨B₃, n, by simp [lowerBaselineConv, l₁, l₂, l₃],
      (g₁.trans (g₂.trans g₃)).mono (by simp only [convCertCost]; omega)⟩
  | .delta c, Γ, r, B, h, hB => by
    crack h; obtain ⟨e, A, h₁, h⟩ := h
    have ih := lowerBaselineDag_complete c Γ _ B h₁ hB
    split at h <;> (try contradiction)
    split at h <;> (try contradiction)
    rename_i hd
    split at h <;> (try contradiction)
    rename_i hl
    simp only [Option.some.injEq] at h; subst h
    simpa only [lowerBaselineConv, convCertCost] using lower_step env cuts ih (by simp [headStep?, hd, hl])
  | .zetaLet c, Γ, r, B, h, hB => by
    crack h; obtain ⟨e, A, h₁, h⟩ := h
    have ih := lowerBaselineDag_complete c Γ _ B h₁ hB
    split at h <;> (try contradiction)
    simp only [Option.some.injEq] at h; subst h
    simpa only [lowerBaselineConv, convCertCost] using lower_step env cuts ih (by simp [headStep?])
  | .iota _ _ _ _ _ _ _ c, Γ, r, B, h, hB => by
    crack h; obtain ⟨e, A, h₁, h⟩ := h
    have ih := lowerBaselineDag_complete c Γ _ B h₁ hB
    split at h <;> (try contradiction)
    rename_i hr
    split at h <;> (try contradiction)
    rename_i hrule
    split at h <;> (try contradiction)
    rename_i hc
    obtain ⟨h1, h2, h3, rfl⟩ := hc
    simp only [Option.some.injEq] at h; subst h
    simpa only [lowerBaselineConv, convCertCost] using lower_step env cuts ih (by
      rw [headStep?_mkApps]; exact iotaStep?_complete hr hrule h1 h2 h3)
  | .projStruct _ _ _ _ _ c, Γ, r, B, h, hB => by
    crack h; obtain ⟨e, A, h₁, h⟩ := h
    have ih := lowerBaselineDag_complete c Γ _ B h₁ hB
    split at h <;> (try contradiction)
    rename_i hs
    split at h <;> (try contradiction)
    rename_i hc
    obtain ⟨rfl, rfl⟩ := hc
    split at h <;> (try contradiction)
    rename_i hf
    simp only [Option.some.injEq] at h; subst h
    simpa only [lowerBaselineConv, convCertCost] using lower_step env cuts ih (by simp [headStep?, hs, getAppFnArgs_mkApps_const, hf])
  | .natLitSucc _ c, Γ, r, B, h, hB => by
    crack h; obtain ⟨e, A, h₁, h⟩ := h
    have ih := lowerBaselineDag_complete c Γ _ B h₁ hB
    split at h <;> (try contradiction)
    rename_i hn
    split at h <;> (try contradiction)
    rename_i he; subst he
    simp only [Option.some.injEq] at h; subst h
    simpa only [lowerBaselineConv, convCertCost] using lower_step env cuts ih (by simp [headStep?, hn])
  | .natLitZero c, Γ, r, B, h, hB => by
    crack h; obtain ⟨e, A, h₁, h⟩ := h
    have ih := lowerBaselineDag_complete c Γ _ B h₁ hB
    split at h <;> (try contradiction)
    rename_i hn
    split at h <;> (try contradiction)
    rename_i he; subst he
    simp only [Option.some.injEq] at h; subst h
    simpa only [lowerBaselineConv, convCertCost] using lower_step env cuts ih (by simp [headStep?, hn])
  | .sortEq v c, Γ, r, B, h, hB => by
    crack h; obtain ⟨e, A, h₁, h⟩ := h
    obtain ⟨B₁, i, l₁, g₁⟩ := lowerBaselineDag_complete c Γ _ B h₁ hB
    obtain ⟨B₂, n, l₂, g₂⟩ := Build.rule_grows (cuts := cuts) g₁.ok (Γ := Γ) (r := .sortEq v i)
      (s := eqSlot Γ r) rfl (by rule_eval h [typed?_of_get g₁.get])
    exact ⟨B₂, n, by simp [lowerBaselineConv, l₁, l₂],
      (g₁.trans g₂).mono (by simp only [convCertCost]; omega)⟩
  | .constLevels vs c, Γ, r, B, h, hB => by
    crack h; obtain ⟨e, A, h₁, h⟩ := h
    obtain ⟨B₁, i, l₁, g₁⟩ := lowerBaselineDag_complete c Γ _ B h₁ hB
    obtain ⟨B₂, n, l₂, g₂⟩ := Build.rule_grows (cuts := cuts) g₁.ok (Γ := Γ) (r := .constLevels vs i)
      (s := eqSlot Γ r) rfl (by rule_eval h [typed?_of_get g₁.get])
    exact ⟨B₂, n, by simp [lowerBaselineConv, l₁, l₂],
      (g₁.trans g₂).mono (by simp only [convCertCost]; omega)⟩
  | .congApp c₁ c₂, Γ, r, B, h, hB => by
    crack h; obtain ⟨f, f', F, h₁, a, a', A, h₂, h⟩ := h
    obtain ⟨B₁, i, l₁, g₁⟩ := lowerBaselineConv_complete c₁ Γ _ B h₁ hB
    obtain ⟨B₂, j, l₂, g₂⟩ := lowerBaselineConv_complete c₂ Γ _ B₁ h₂ g₁.ok
    obtain ⟨B₃, n, l₃, g₃⟩ := Build.rule_grows (cuts := cuts) g₂.ok (Γ := Γ) (r := .congApp i j)
      (s := eqSlot Γ r) rfl (by
        rule_eval h [eqn?_of_get (g₂.keep g₁.get), eqn?_of_get g₂.get])
    exact ⟨B₃, n, by simp [lowerBaselineConv, l₁, l₂, l₃],
      (g₁.trans (g₂.trans g₃)).mono (by simp only [convCertCost]; omega)⟩
  | .congLam x c₁ c₂, Γ, r, B, h, hB => by
    crack h; obtain ⟨A, A', S, h₁, b, b', C, h₂, h⟩ := h
    obtain ⟨B₁, i, l₁, g₁⟩ := lowerBaselineConv_complete c₁ Γ _ B h₁ hB
    obtain ⟨B₂, j, l₂, g₂⟩ := lowerBaselineConv_complete c₂ _ _ B₁ h₂ g₁.ok
    obtain ⟨B₃, n, l₃, g₃⟩ := Build.rule_grows (cuts := cuts) g₂.ok (Γ := Γ) (r := .congLam x i j)
      (s := eqSlot Γ r) rfl (by
        rule_eval h [eqn?_of_get (g₂.keep g₁.get), eqn?_of_get g₂.get])
    exact ⟨B₃, n, by simp [lowerBaselineConv, l₁, l₂, l₃, Build.term?_of_eq g₁.get],
      (g₁.trans (g₂.trans g₃)).mono (by simp only [convCertCost]; omega)⟩
  | .congForall x c₁ c₂, Γ, r, B, h, hB => by
    crack h; obtain ⟨A, A', S, h₁, b, b', C, h₂, h⟩ := h
    obtain ⟨B₁, i, l₁, g₁⟩ := lowerBaselineConv_complete c₁ Γ _ B h₁ hB
    obtain ⟨B₂, j, l₂, g₂⟩ := lowerBaselineConv_complete c₂ _ _ B₁ h₂ g₁.ok
    obtain ⟨B₃, n, l₃, g₃⟩ := Build.rule_grows (cuts := cuts) g₂.ok (Γ := Γ) (r := .congForall x i j)
      (s := eqSlot Γ r) rfl (by
        rule_eval h [eqn?_of_get (g₂.keep g₁.get), eqn?_of_get g₂.get])
    exact ⟨B₃, n, by simp [lowerBaselineConv, l₁, l₂, l₃, Build.term?_of_eq g₁.get],
      (g₁.trans (g₂.trans g₃)).mono (by simp only [convCertCost]; omega)⟩
  | .congProj s k c, Γ, r, B, h, hB => by
    crack h; obtain ⟨a, b, A, h₁, h⟩ := h
    obtain ⟨B₁, i, l₁, g₁⟩ := lowerBaselineConv_complete c Γ _ B h₁ hB
    obtain ⟨B₂, n, l₂, g₂⟩ := Build.rule_grows (cuts := cuts) g₁.ok (Γ := Γ) (r := .congProj s k i)
      (s := eqSlot Γ r) rfl (by rule_eval h [eqn?_of_get g₁.get])
    exact ⟨B₂, n, by simp [lowerBaselineConv, l₁, l₂],
      (g₁.trans g₂).mono (by simp only [convCertCost]; omega)⟩
  | .etaLam c, Γ, r, B, h, hB => by
    crack h; obtain ⟨e, A, h₁, h⟩ := h
    obtain ⟨B₁, i, l₁, g₁⟩ := lowerBaselineDag_complete c Γ _ B h₁ hB
    obtain ⟨B₂, n, l₂, g₂⟩ := Build.rule_grows (cuts := cuts) g₁.ok (Γ := Γ) (r := .etaLam i)
      (s := eqSlot Γ r) rfl (by rule_eval h [typed?_of_get g₁.get])
    exact ⟨B₂, n, by simp [lowerBaselineConv, l₁, l₂],
      (g₁.trans g₂).mono (by simp only [convCertCost]; omega)⟩
  | .proofIrrel cp cq cP, Γ, r, B, h, hB => by
    crack h; obtain ⟨p, P, h₁, q, Q, h₂, s, S, h₃, h⟩ := h
    obtain ⟨B₁, i, l₁, g₁⟩ := lowerBaselineDag_complete cp Γ _ B h₁ hB
    obtain ⟨B₂, j, l₂, g₂⟩ := lowerBaselineDag_complete cq Γ _ B₁ h₂ g₁.ok
    obtain ⟨B₃, k, l₃, g₃⟩ := lowerBaselineDag_complete cP Γ _ B₂ h₃ g₂.ok
    obtain ⟨B₄, n, l₄, g₄⟩ := Build.rule_grows (cuts := cuts) g₃.ok (Γ := Γ) (r := .proofIrrel i j k)
      (s := eqSlot Γ r) rfl (by
        rule_eval h [typed?_of_get (g₃.keep (g₂.keep g₁.get)), typed?_of_get (g₃.keep g₂.get),
          typed?_of_get g₃.get])
    exact ⟨B₄, n, by simp [lowerBaselineConv, l₁, l₂, l₃, l₄],
      (g₁.trans (g₂.trans (g₃.trans g₄))).mono (by simp only [convCertCost]; omega)⟩

/-- The table extended by a checked certificate concludes its judgement, at a cost no greater than the
certificate's. -/
theorem lowerBaselineDag_complete : ∀ (c : TyCert) (Γ : LCtx) (r : Expr × Expr) (B : Build),
    checkTy env Γ c = some r → B.OK env cuts →
    ∃ B' i, lowerBaselineDag env Γ c B = some (B', i) ∧
      Grows env cuts B B' (tySlot Γ r) i (tyCertCost c)
  | .fvar x, Γ, r, B, h, hB => by
    simp only [checkTy] at h
    exact Build.rule_grows hB rfl (by rule_eval h [])
  | .sort u, Γ, r, B, h, hB => by
    simp only [checkTy] at h
    exact Build.rule_grows hB rfl (by rule_eval h [])
  | .const c us, Γ, r, B, h, hB => by
    simp only [checkTy] at h
    exact Build.rule_grows hB rfl (by rule_eval h [])
  | .lit n, Γ, r, B, h, hB => by
    simp only [checkTy] at h
    exact Build.rule_grows hB rfl (by rule_eval h [])
  | .app c₁ c₂, Γ, r, B, h, hB => by
    crack h; obtain ⟨f, F, h₁, a, A, h₂, h⟩ := h
    obtain ⟨B₁, i, l₁, g₁⟩ := lowerBaselineDag_complete c₁ Γ _ B h₁ hB
    obtain ⟨B₂, j, l₂, g₂⟩ := lowerBaselineDag_complete c₂ Γ _ B₁ h₂ g₁.ok
    obtain ⟨B₃, n, l₃, g₃⟩ := Build.rule_grows (cuts := cuts) g₂.ok (Γ := Γ) (r := .app i j)
      (s := tySlot Γ r) rfl (by
        rule_eval h [typed?_of_get (g₂.keep g₁.get), typed?_of_get g₂.get])
    exact ⟨B₃, n, by simp [lowerBaselineDag, l₁, l₂, l₃],
      (g₁.trans (g₂.trans g₃)).mono (by simp only [tyCertCost]; omega)⟩
  | .lam x c₁ c₂, Γ, r, B, h, hB => by
    crack h; obtain ⟨A, S, h₁, b, C, h₂, h⟩ := h
    obtain ⟨B₁, i, l₁, g₁⟩ := lowerBaselineDag_complete c₁ Γ _ B h₁ hB
    obtain ⟨B₂, j, l₂, g₂⟩ := lowerBaselineDag_complete c₂ _ _ B₁ h₂ g₁.ok
    obtain ⟨B₃, n, l₃, g₃⟩ := Build.rule_grows (cuts := cuts) g₂.ok (Γ := Γ) (r := .lam x i j)
      (s := tySlot Γ r) rfl (by
        rule_eval h [typed?_of_get (g₂.keep g₁.get), typed?_of_get g₂.get])
    exact ⟨B₃, n, by simp [lowerBaselineDag, l₁, l₂, l₃, Build.term?_of_get g₁.get],
      (g₁.trans (g₂.trans g₃)).mono (by simp only [tyCertCost]; omega)⟩
  | .forallE x c₁ c₂, Γ, r, B, h, hB => by
    crack h; obtain ⟨A, S, h₁, b, C, h₂, h⟩ := h
    obtain ⟨B₁, i, l₁, g₁⟩ := lowerBaselineDag_complete c₁ Γ _ B h₁ hB
    obtain ⟨B₂, j, l₂, g₂⟩ := lowerBaselineDag_complete c₂ _ _ B₁ h₂ g₁.ok
    obtain ⟨B₃, n, l₃, g₃⟩ := Build.rule_grows (cuts := cuts) g₂.ok (Γ := Γ) (r := .forallE x i j)
      (s := tySlot Γ r) rfl (by
        rule_eval h [typed?_of_get (g₂.keep g₁.get), typed?_of_get g₂.get])
    exact ⟨B₃, n, by simp [lowerBaselineDag, l₁, l₂, l₃, Build.term?_of_get g₁.get],
      (g₁.trans (g₂.trans g₃)).mono (by simp only [tyCertCost]; omega)⟩
  | .letE x cA cv cb, Γ, r, B, h, hB => by
    crack h; obtain ⟨A, S, h₁, v, V, h₂, b, C, h₃, h⟩ := h
    obtain ⟨B₁, i, l₁, g₁⟩ := lowerBaselineDag_complete cA Γ _ B h₁ hB
    obtain ⟨B₂, j, l₂, g₂⟩ := lowerBaselineDag_complete cv Γ _ B₁ h₂ g₁.ok
    obtain ⟨B₃, k, l₃, g₃⟩ := lowerBaselineDag_complete cb _ _ B₂ h₃ g₂.ok
    obtain ⟨B₄, n, l₄, g₄⟩ := Build.rule_grows (cuts := cuts) g₃.ok (Γ := Γ) (r := .letE x i j k)
      (s := tySlot Γ r) rfl (by
        rule_eval h [typed?_of_get (g₃.keep (g₂.keep g₁.get)), typed?_of_get (g₃.keep g₂.get),
          typed?_of_get g₃.get])
    exact ⟨B₄, n, by
      simp [lowerBaselineDag, l₁, l₂, l₃, l₄, Build.term?_of_get (g₂.keep g₁.get),
        Build.term?_of_get g₂.get],
      (g₁.trans (g₂.trans (g₃.trans g₄))).mono (by simp only [tyCertCost]; omega)⟩
  | .proj s k c, Γ, r, B, h, hB => by
    crack h; obtain ⟨e, A, h₁, h⟩ := h
    obtain ⟨B₁, i, l₁, g₁⟩ := lowerBaselineDag_complete c Γ _ B h₁ hB
    obtain ⟨B₂, n, l₂, g₂⟩ := Build.rule_grows (cuts := cuts) g₁.ok (Γ := Γ) (r := .proj s k i)
      (s := tySlot Γ r) rfl (by rule_eval h [typed?_of_get g₁.get])
    exact ⟨B₂, n, by simp [lowerBaselineDag, l₁, l₂],
      (g₁.trans g₂).mono (by simp only [tyCertCost]; omega)⟩
  | .conv c cc, Γ, r, B, h, hB => by
    crack h; obtain ⟨e, A, h₁, A', C, S, h₂, h⟩ := h
    obtain ⟨B₁, i, l₁, g₁⟩ := lowerBaselineDag_complete c Γ _ B h₁ hB
    obtain ⟨B₂, j, l₂, g₂⟩ := lowerBaselineConv_complete cc Γ _ B₁ h₂ g₁.ok
    obtain ⟨B₃, n, l₃, g₃⟩ := Build.rule_grows (cuts := cuts) g₂.ok (Γ := Γ) (r := .convJoin i j)
      (s := tySlot Γ r) rfl (by
        rule_eval h [g₂.keep g₁.get, eqn?_of_get g₂.get, tySlot])
    exact ⟨B₃, n, by simp [lowerBaselineDag, l₁, l₂, l₃],
      (g₁.trans (g₂.trans g₃)).mono (by simp only [tyCertCost]; omega)⟩
  | .ofDefEq c, Γ, r, B, h, hB => by
    crack h; obtain ⟨a, b, A, h₁, rfl⟩ := h
    obtain ⟨B₁, i, l₁, g₁⟩ := lowerBaselineConv_complete c Γ _ B h₁ hB
    obtain ⟨B₂, n, l₂, g₂⟩ := Build.rule_grows (cuts := cuts) g₁.ok (Γ := Γ) (r := .ofDefEq i)
      (s := tySlot Γ (b, A)) rfl (by intro cuts goal; simp [evalRule, eqn?_of_get g₁.get])
    exact ⟨B₂, n, by simp [lowerBaselineDag, l₁, l₂],
      (g₁.trans g₂).mono (by simp only [tyCertCost]; omega)⟩
end

end Complete

/-- The table of `c`, before any optimization. -/
def rawBaselineCert (env : TCtx) (c : TyCert) : CompiledCert :=
  match lowerBaselineDag env [] c .empty with
  | some (B, root) => ⟨B.nodes, root⟩
  | none => ⟨[], 0⟩

theorem rawBaselineCert_complete (env : TCtx) (cuts : ReflectionCutTable env)
    (c : TyCert) (pf T : Expr) (hc : checkTy env [] c = some (pf, T)) :
    ChecksCompiledCertWith env cuts [] (rawBaselineCert env c) T = true := by
  obtain ⟨B, root, hlow, g⟩ := lowerBaselineDag_complete env cuts c [] _ .empty hc rfl
  have hok : evalCompiledSteps env cuts [] B.nodes = some B.slots := g.ok
  simp [rawBaselineCert, ChecksCompiledCertWith, hlow, hok, g.get, tySlot]

/-- The table costs at most the certificate tree. -/
theorem rawBaselineCert_cost_le (env : TCtx) (c : TyCert) (pf T : Expr)
    (hc : checkTy env [] c = some (pf, T)) :
    compiledCertCost (rawBaselineCert env c) ≤ tyCertCost c := by
  obtain ⟨B, root, hlow, g⟩ := lowerBaselineDag_complete env (.empty env) c [] _ .empty hc rfl
  have h := g.cost
  simp only [rawBaselineCert, hlow, compiledCertCost]
  simpa [Build.empty, compiledStepsCost] using h

/-! ## One proof for each proposition -/

/-- Premises of a rule, in order. -/
def CompiledRule.premises : CompiledRule → List Nat
  | .fvar _ | .sort _ | .const _ _ | .lit _ | .certCut _ | .zetaFVar _ => []
  | .spine sc => sc.fnNode :: sc.args.filterMap (fun
    | .erased => none
    | .explicit i => some i)
  | .proj _ _ i | .ofDefEq i | .refl i | .symm i | .step i | .sortEq _ i | .constLevels _ i
  | .congProj _ _ i | .etaLam i => [i]
  | .app i j | .lam _ i j | .forallE _ i j | .convJoin i j | .trans i j | .convType i j | .beta i j
  | .congApp i j | .congLam _ i j | .congForall _ i j => [i, j]
  | .letE _ i j k | .proofIrrel i j k => [i, j, k]

/-- Renumber the premises of a rule. -/
def CompiledRule.mapPremises? (f : Nat → Option Nat) : CompiledRule → Option CompiledRule
  | .fvar x => some (.fvar x)
  | .sort u => some (.sort u)
  | .const c us => some (.const c us)
  | .lit n => some (.lit n)
  | .certCut w => some (.certCut w)
  | .zetaFVar x => some (.zetaFVar x)
  | .spine sc => do
    let fn ← f sc.fnNode
    let args ← sc.args.mapM (fun
      | .erased => some .erased
      | .explicit i => (f i).map .explicit)
    return .spine ⟨fn, args⟩
  | .proj s k i => return .proj s k (← f i)
  | .ofDefEq i => return .ofDefEq (← f i)
  | .refl i => return .refl (← f i)
  | .symm i => return .symm (← f i)
  | .step i => return .step (← f i)
  | .sortEq v i => return .sortEq v (← f i)
  | .constLevels vs i => return .constLevels vs (← f i)
  | .congProj s k i => return .congProj s k (← f i)
  | .etaLam i => return .etaLam (← f i)
  | .app i j => return .app (← f i) (← f j)
  | .lam x i j => return .lam x (← f i) (← f j)
  | .forallE x i j => return .forallE x (← f i) (← f j)
  | .convJoin i j => return .convJoin (← f i) (← f j)
  | .trans i j => return .trans (← f i) (← f j)
  | .convType i j => return .convType (← f i) (← f j)
  | .beta i j => return .beta (← f i) (← f j)
  | .congApp i j => return .congApp (← f i) (← f j)
  | .congLam x i j => return .congLam x (← f i) (← f j)
  | .congForall x i j => return .congForall x (← f i) (← f j)
  | .letE x i j k => return .letE x (← f i) (← f j) (← f k)
  | .proofIrrel i j k => return .proofIrrel (← f i) (← f j) (← f k)

def remapRuleIndices (remap : List (Nat × Nat)) (r : CompiledRule) : Option CompiledRule :=
  r.mapPremises? (lookupBinding remap)

/-- Cost of each node with everything below it, a node counted once per citation. -/
def computeSubDagCosts (steps : List CompiledNode) : List Nat :=
  steps.foldl (fun acc n =>
    acc ++ [n.rule.premises.foldl (fun s i => s + acc.getD i 0) (compiledNodeCost n)]) []

/-- The cheapest node that proves the proposition `Q` in `ctx`. -/
def findMinCostPropRep (env : TCtx) (steps : List CompiledNode) (costs : List Nat)
    (ctx : LCtx) (Q : Expr) : Option Nat :=
  if !isCertifiedProp env ctx Q then none
  else
    let best := (steps.zipIdx).foldl (fun (cur : Option (Nat × Nat)) (node, idx) =>
      if node.expectedTy == Q && node.ctx == ctx then
        let c := costs.getD idx (compiledNodeCost node)
        match cur with
        | none => some (idx, c)
        | some (_, bestC) => if c < bestC then some (idx, c) else cur
      else cur) none
    best.map Prod.fst

/-- For each of `k` arguments of a head of type `P`, whether the rest of the type mentions it. -/
def dependentArgs : Nat → Expr → List Bool
  | 0, _ => []
  | k + 1, .forallE _ body => (body.bvarRange != 0) :: dependentArgs k (Expr.inst1 body (.sort .zero))
  | k + 1, _ => List.replicate (k + 1) true

def headType (steps : List CompiledNode) (fn : Nat) : Expr :=
  (steps[fn]?.map (·.expectedTy)).getD (.sort .zero)

/-- Premises whose term the conclusion mentions, assuming nothing cites the conclusion's own term. -/
def exactPremises (steps : List CompiledNode) : CompiledRule → List Nat
  | .app fn arg => if (dependentArgs 1 (headType steps fn)).any id then [arg] else []
  | .spine sc =>
    (sc.args.zip (dependentArgs sc.args.length (headType steps sc.fnNode))).filterMap (fun
      | (.explicit i, true) => some i
      | _ => none)
  | .lam _ d _ => [d]
  | .letE _ d v _ => [d, v]
  | .convJoin _ eq => [eq]
  | r => r.premises

/-- Nodes whose term must stay as it is: those a type or an equation mentions. -/
def exactNodes (steps : List CompiledNode) : Array Bool :=
  (steps.zipIdx).reverse.foldl (fun marks (n, i) =>
    let ps := if marks.getD i false then n.rule.premises else exactPremises steps n.rule
    ps.foldl (fun m p => m.set! p true) marks) (Array.replicate steps.length false)

/-- Cite the cheapest proof of each proposition a rule takes as a premise it does not depend on. -/
def redirectPropPremises (env : TCtx) (steps : List CompiledNode) (costs : List Nat)
    (r : CompiledRule) : CompiledRule :=
  let rep (i : Nat) : Nat :=
    match steps[i]? with
    | some n => (findMinCostPropRep env steps costs n.ctx n.expectedTy).getD i
    | none => i
  let exact := exactPremises steps r
  match r with
  | .app fn arg => .app (rep fn) (if exact.contains arg then arg else rep arg)
  | .spine sc =>
    .spine { sc with args := sc.args.map (fun
      | .explicit i => .explicit (if exact.contains i then i else rep i)
      | .erased => .erased) }
  | .convJoin src eq => .convJoin (rep src) eq
  | .lam x d b => .lam x d (rep b)
  | .letE x d v b => .letE x d v (rep b)
  | r => r

/-- Copy the nodes reachable from `idx`, premises first, each once. -/
def emitReachableDag (steps : List CompiledNode) :
    Nat → Nat → List CompiledNode → List (Nat × Nat) →
      Option (Nat × List CompiledNode × List (Nat × Nat))
  | 0, _, _, _ => none
  | fuel + 1, idx, outSteps, remap =>
    match lookupBinding remap idx with
    | some newIdx => some (newIdx, outSteps, remap)
    | none => do
      let node ← steps[idx]?
      let (out₁, remap₁) ← node.rule.premises.foldlM
        (fun (acc : List CompiledNode × List (Nat × Nat)) p => do
          let (_, o', r') ← emitReachableDag steps fuel p acc.1 acc.2
          pure (o', r'))
        (outSteps, remap)
      let rule' ← remapRuleIndices remap₁ node.rule
      let myNewIdx := out₁.length
      pure (myNewIdx, out₁ ++ [{ node with rule := rule' }], (idx, myNewIdx) :: remap₁)

/-- Renumber the nodes of `D`, whose judgements are `slots`, to follow the table `prior`. A judgement
already present is cited. -/
def internSlots? (prior slots : List DagSlot) (D : CompiledCert) : Option CompiledCert := do
  let mut seen := prior.toArray
  let mut remap : List (Nat × Nat) := []
  let mut out := #[]
  for s in slots, n in D.steps, i in [:D.steps.length] do
    let mut idx := seen.size
    match seen.findIdx? (·.same s) with
    | some j => idx := j
    | none =>
      let rule ← remapRuleIndices remap n.rule
      seen := seen.push s
      out := out.push { n with rule }
    remap := (i, idx) :: remap
  return ⟨out.toList, ← lookupBinding remap D.rootNode⟩

def checkedRoot (env : TCtx) (cuts : ReflectionCutTable env) (D : CompiledCert) :
    Option DagSlot := do
  let slots ← evalCompiledSteps env cuts [] D.steps
  slots[D.rootNode]?

/-- Merge the nodes of `D` with equal judgements. The root judgement, proof term included, is
unchanged. -/
def shareExact (env : TCtx) (cuts : ReflectionCutTable env) (D : CompiledCert) : CompiledCert :=
  match evalCompiledSteps env cuts [] D.steps with
  | none => D
  | some slots =>
    match internSlots? [] slots D, slots[D.rootNode]? with
    | some D', some s =>
      if compiledCertCost D' < compiledCertCost D ∧ D'.steps.length ≤ D.steps.length ∧
          checkedRoot env cuts D' = some s then D' else D
    | _, _ => D

theorem shareExact_checkedRoot (env : TCtx) (cuts : ReflectionCutTable env) (D : CompiledCert) :
    checkedRoot env cuts (shareExact env cuts D) = checkedRoot env cuts D := by
  unfold shareExact
  split
  · rfl
  · rename_i slots h
    split
    · rename_i D' s _ hs
      split
      · rename_i ok
        rw [ok.2.2]
        simp [checkedRoot, h, hs]
      · rfl
    · rfl

theorem shareExact_checks (env : TCtx) (cuts : ReflectionCutTable env)
    (Γ : LCtx) (D : CompiledCert) (T : Expr) :
    ChecksCompiledCertWith env cuts Γ (shareExact env cuts D) T =
      ChecksCompiledCertWith env cuts Γ D T := by
  have aux (c : CompiledCert) : ChecksCompiledCertWith env cuts Γ c T =
      match checkedRoot env cuts c with
      | some r => decide (r.ctx = Γ ∧ r.ty = T)
      | none => false := by
    unfold ChecksCompiledCertWith checkedRoot
    cases evalCompiledSteps env cuts [] c.steps <;> rfl
  rw [aux, aux D, shareExact_checkedRoot]

theorem shareExact_bounds (env : TCtx) (cuts : ReflectionCutTable env) (D : CompiledCert) :
    compiledCertCost (shareExact env cuts D) ≤ compiledCertCost D ∧
    (shareExact env cuts D).steps.length ≤ D.steps.length := by
  unfold shareExact
  split
  · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · split
    · split
      · rename_i ok
        exact ⟨Nat.le_of_lt ok.1, ok.2.1⟩
      · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩

#assert_std_axioms shareExact_checkedRoot
#assert_std_axioms shareExact_checks
#assert_std_axioms shareExact_bounds

/-- Cite the cheapest proof of every proposition and drop what is no longer cited. Kept only if the
result checks and costs no more. -/
def quotientPropDagWith (env : TCtx) (cuts : ReflectionCutTable env) (Γ : LCtx)
    (D : CompiledCert) (T : Expr) : CompiledCert :=
  let costs := computeSubDagCosts D.steps
  let exact := exactNodes D.steps
  let redirectedSteps := (D.steps.zipIdx).map (fun (n, i) =>
    if exact.getD i true then n
    else { n with rule := redirectPropPremises env D.steps costs n.rule })
  let newRootOld :=
    match D.steps[D.rootNode]? with
    | some rN => (findMinCostPropRep env D.steps costs rN.ctx rN.expectedTy).getD D.rootNode
    | none => D.rootNode
  match emitReachableDag redirectedSteps (redirectedSteps.length + 1) newRootOld [] [] with
  | some (root', compactSteps, _) =>
    let D' : CompiledCert := ⟨compactSteps, root'⟩
    if compiledCertCost D' ≤ compiledCertCost D && ChecksCompiledCertWith env cuts Γ D' T then D'
    else D
  | none => D

def quotientPropDag (env : TCtx) (Γ : LCtx) (D : CompiledCert) (T : Expr) : CompiledCert :=
  quotientPropDagWith env (ReflectionCutTable.empty env) Γ D T

theorem quotientPropDagWith_preserves_check (env : TCtx) (cuts : ReflectionCutTable env)
    (Γ : LCtx) (D : CompiledCert) (T : Expr)
    (hok : ChecksCompiledCertWith env cuts Γ D T = true) :
    ChecksCompiledCertWith env cuts Γ (quotientPropDagWith env cuts Γ D T) T = true := by
  unfold quotientPropDagWith
  dsimp only
  split
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact hcond.2
    · exact hok
  · exact hok

theorem quotientPropDagWith_cost_nonincreasing (env : TCtx) (cuts : ReflectionCutTable env)
    (Γ : LCtx) (D : CompiledCert) (T : Expr) :
    compiledCertCost (quotientPropDagWith env cuts Γ D T) ≤ compiledCertCost D := by
  unfold quotientPropDagWith
  dsimp only
  split
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact hcond.1
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem quotientPropDag_preserves_check (env : TCtx) (Γ : LCtx) (D : CompiledCert) (T : Expr)
    (hok : ChecksCompiledCert env Γ D T = true) :
    ChecksCompiledCert env Γ (quotientPropDag env Γ D T) T = true :=
  quotientPropDagWith_preserves_check env (ReflectionCutTable.empty env) Γ D T hok

theorem quotientPropDag_cost_nonincreasing (env : TCtx) (Γ : LCtx) (D : CompiledCert) (T : Expr) :
    compiledCertCost (quotientPropDag env Γ D T) ≤ compiledCertCost D :=
  quotientPropDagWith_cost_nonincreasing env (ReflectionCutTable.empty env) Γ D T

/-! ## Lowering that changes the proof -/

/-- Head and arguments of a chain of applications, outermost argument last. -/
def collectAppSpine : TyCert → TyCert × List TyCert
  | .app cf ca =>
    let (hd, rest) := collectAppSpine cf
    (hd, rest ++ [ca])
  | c => (c, [])

/-- Which arguments of a head of type `P` the checker can recover from the goal. -/
def erasableArgs (env : TCtx) (Γ : LCtx) (P : Expr) (args : List Expr) (goal : Expr) : List Bool :=
  match (peekPiBody args.length P).bind (fun cod => matchCodomain args.length 0 cod goal []) with
  | none => args.map (fun _ => false)
  | some bindings => go bindings 0 P args
where
  go (bindings : List (Nat × Expr)) : Nat → Expr → List Expr → List Bool
    | idx, .forallE dom body, a :: rest =>
      (lookupBinding bindings idx == some a && checkInferredArgType env Γ a dom) ::
        go bindings (idx + 1) (Expr.inst1 body a) rest
    | _, _, rest => rest.map (fun _ => false)

/-- A goal needs no derivation when a cut accepts it, or when it is a proposition the table already
proves in this context. -/
def knownGoal? {env : TCtx} (cuts : ReflectionCutTable env) (Γ : LCtx) (goal : Expr) (B : Build) :
    Option (Build × Nat) :=
  let cut : Option (Build × Nat) := do
    guard Γ.isEmpty
    let w ← cuts.extractCert? goal
    B.push cuts Γ goal (.certCut w)
  match cut with
  | some r => some r
  | none =>
    match B.slots.findIdx? (fun s => s.ty == goal && s.ctx == Γ) with
    | some i => if isCertifiedProp env Γ goal then some (B, i) else none
    | none => none

/-- Prove the type of `c` in the table `B`, reusing proofs of propositions, cutting goals the
reflection table decides, and erasing recoverable arguments. Domains, `let` values and conversions
are lowered exactly. If the result is not a proof of the goal, for example because a type depends on
a proof that was replaced, `c` itself is lowered exactly. -/
def lowerOptimizedDag (env : TCtx) (cuts : ReflectionCutTable env) :
    Nat → LCtx → TyCert → Build → Option (Build × Nat)
  | 0, Γ, c, B => lowerBaselineDag env Γ c B
  | fuel + 1, Γ, c, B => do
    let (_, goal) ← checkTy env Γ c
    match knownGoal? cuts Γ goal B with
    | some r => some r
    | none =>
      let attempt : Option (Build × Nat) :=
        match c with
        | .app _ _ => do
          let (hd, args) := collectAppSpine c
          let (B, fn) ← lowerOptimizedDag env cuts fuel Γ hd B
          let (B, idxs) ← args.foldlM (fun (p : Build × List Nat) ca => do
            let (B, i) ← lowerOptimizedDag env cuts fuel Γ ca p.1
            return (B, p.2 ++ [i])) (B, [])
          let fnSlot ← B.slots[fn]?
          let terms ← args.mapM (fun ca => (checkTy env Γ ca).map (·.1))
          let erase := erasableArgs env Γ fnSlot.ty terms goal
          if 2 ≤ erase.count true || (fn :: idxs).any (fun i => (B.term? i).isNone) then
            B.push cuts Γ goal (.spine ⟨fn, (idxs.zip erase).map (fun
              | (_, true) => .erased
              | (i, false) => .explicit i)⟩)
          else
            idxs.foldlM (fun (p : Build × Nat) i => p.1.rule env Γ (.app p.2 i)) (B, fn)
        | .lam x cA cb => do
          let (B, d) ← lowerBaselineDag env Γ cA B
          let A ← B.term? d
          let (B, b) ← lowerOptimizedDag env cuts fuel (.cdecl x A :: Γ) cb B
          B.rule env Γ (.lam x d b)
        | .letE x cA cv cb => do
          let (B, d) ← lowerBaselineDag env Γ cA B
          let (B, i) ← lowerBaselineDag env Γ cv B
          let A ← B.term? d
          let v ← B.term? i
          let (B, b) ← lowerOptimizedDag env cuts fuel (.ldecl x A v :: Γ) cb B
          B.rule env Γ (.letE x d i b)
        | .conv c cc => do
          let (B, i) ← lowerOptimizedDag env cuts fuel Γ c B
          let (B, j) ← lowerBaselineConv env Γ cc B
          B.rule env Γ (.convJoin i j)
        | _ => none
      match attempt with
      | some (B', i) =>
        if (B'.slots[i]?).any (fun s => s.ty == goal && s.ctx == Γ) then some (B', i)
        else lowerBaselineDag env Γ c B
      | none => lowerBaselineDag env Γ c B

/-! ## The compiler -/

/-- Everything but the final merge of equal judgements. -/
def compileBeforeExact (env : TCtx) (cuts : ReflectionCutTable env) (c : TyCert) (T : Expr) :
    CompiledCert :=
  let base := rawBaselineCert env c
  let c₁ := elimScaffolding env [] c
  let base₁ := rawBaselineCert env c₁
  let bestBase :=
    if compiledCertCost base₁ ≤ compiledCertCost base &&
        ChecksCompiledCertWith env cuts [] base₁ T then base₁
    else base
  let optCand : CompiledCert :=
    match lowerOptimizedDag env cuts (tyCertCost c₁ + 4) [] c₁ .empty with
    | some (B, root) => quotientPropDagWith env cuts [] ⟨B.nodes, root⟩ T
    | none => quotientPropDagWith env cuts [] bestBase T
  if compiledCertCost optCand ≤ compiledCertCost bestBase &&
      ChecksCompiledCertWith env cuts [] optCand T then
    optCand
  else
    quotientPropDagWith env cuts [] bestBase T

/-- Compile a certificate of `T`. -/
def compileTyCertWith (env : TCtx) (cuts : ReflectionCutTable env) (c : TyCert) (T : Expr) :
    CompiledCert :=
  shareExact env cuts (compileBeforeExact env cuts c T)

def compileTyCert (env : TCtx) (c : TyCert) (T : Expr) : CompiledCert :=
  compileTyCertWith env (ReflectionCutTable.empty env) c T

/-- The compiled table of a checked certificate is accepted at the same goal. -/
theorem compileTyCertWith_complete (env : TCtx) (cuts : ReflectionCutTable env)
    (c : TyCert) (pf T : Expr) (hc : checkTy env [] c = some (pf, T)) :
    ChecksCompiledCertWith env cuts [] (compileTyCertWith env cuts c T) T = true := by
  have hBase := rawBaselineCert_complete env cuts c pf T hc
  unfold compileTyCertWith
  rw [shareExact_checks]
  unfold compileBeforeExact
  let bestBase :=
    if (decide (compiledCertCost (rawBaselineCert env (elimScaffolding env [] c)) ≤
          compiledCertCost (rawBaselineCert env c)) &&
        ChecksCompiledCertWith env cuts [] (rawBaselineCert env (elimScaffolding env [] c)) T) = true
    then rawBaselineCert env (elimScaffolding env [] c)
    else rawBaselineCert env c
  have hBest : ChecksCompiledCertWith env cuts [] bestBase T = true := by
    dsimp only [bestBase]
    split
    · rename_i hc1; simp only [Bool.and_eq_true] at hc1; exact hc1.2
    · exact hBase
  let optCand : CompiledCert :=
    match lowerOptimizedDag env cuts (tyCertCost (elimScaffolding env [] c) + 4) []
        (elimScaffolding env [] c) .empty with
    | some (B, root) => quotientPropDagWith env cuts [] ⟨B.nodes, root⟩ T
    | none => quotientPropDagWith env cuts [] bestBase T
  change ChecksCompiledCertWith env cuts []
    (if (decide (compiledCertCost optCand ≤ compiledCertCost bestBase) &&
        ChecksCompiledCertWith env cuts [] optCand T) = true then optCand
     else quotientPropDagWith env cuts [] bestBase T) T = true
  split
  · rename_i hopt; simp only [Bool.and_eq_true] at hopt; exact hopt.2
  · exact quotientPropDagWith_preserves_check env cuts [] bestBase T hBest

/-- The output costs at most the baseline table, hence at most the certificate tree. -/
theorem compileKnownProof_cost_nonincreasing (env : TCtx) (cuts : ReflectionCutTable env)
    (c : TyCert) (T : Expr) :
    compiledCertCost (compileTyCertWith env cuts c T) ≤ compiledCertCost (rawBaselineCert env c) := by
  unfold compileTyCertWith
  refine Nat.le_trans (shareExact_bounds _ _ _).1 ?_
  unfold compileBeforeExact
  let bestBase :=
    if (decide (compiledCertCost (rawBaselineCert env (elimScaffolding env [] c)) ≤
          compiledCertCost (rawBaselineCert env c)) &&
        ChecksCompiledCertWith env cuts [] (rawBaselineCert env (elimScaffolding env [] c)) T) = true
    then rawBaselineCert env (elimScaffolding env [] c)
    else rawBaselineCert env c
  have hBestLe : compiledCertCost bestBase ≤ compiledCertCost (rawBaselineCert env c) := by
    dsimp only [bestBase]
    split
    · rename_i hc1; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1; exact hc1.1
    · exact Nat.le_refl _
  let optCand : CompiledCert :=
    match lowerOptimizedDag env cuts (tyCertCost (elimScaffolding env [] c) + 4) []
        (elimScaffolding env [] c) .empty with
    | some (B, root) => quotientPropDagWith env cuts [] ⟨B.nodes, root⟩ T
    | none => quotientPropDagWith env cuts [] bestBase T
  change compiledCertCost
    (if (decide (compiledCertCost optCand ≤ compiledCertCost bestBase) &&
        ChecksCompiledCertWith env cuts [] optCand T) = true then optCand
     else quotientPropDagWith env cuts [] bestBase T) ≤ compiledCertCost (rawBaselineCert env c)
  split
  · rename_i hopt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hopt
    exact Nat.le_trans hopt.1 hBestLe
  · exact Nat.le_trans (quotientPropDagWith_cost_nonincreasing env cuts [] bestBase T) hBestLe

theorem compileTyCertWith_cost_le (env : TCtx) (cuts : ReflectionCutTable env) (c : TyCert)
    (pf T : Expr) (hc : checkTy env [] c = some (pf, T)) :
    compiledCertCost (compileTyCertWith env cuts c T) ≤ tyCertCost c :=
  Nat.le_trans (compileKnownProof_cost_nonincreasing env cuts c T)
    (rawBaselineCert_cost_le env c pf T hc)

/-- Compile a proof term by searching for its certificate with fuel `fuel`. -/
def compileKnownProofExec (fuel : Nat) (env : TCtx) (cuts : ReflectionCutTable env)
    (pf T : Expr) : Option CompiledCert := do
  let c ← Prover.proveL env.env env.lps true fuel [] pf T
  if checkTy env [] c = some (pf, T) then some (compileTyCertWith env cuts c T) else none

theorem compileKnownProofExec_sound_cert (fuel : Nat) (env : TCtx) (cuts : ReflectionCutTable env)
    (pf T : Expr) (out : CompiledCert)
    (h : compileKnownProofExec fuel env cuts pf T = some out) :
    ChecksCompiledCertWith env cuts [] out T = true := by
  simp only [compileKnownProofExec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, _, h⟩ := h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h; subst h
    exact compileTyCertWith_complete env cuts c pf T hc
  · contradiction

/-- Compile a proof term: by search, and where search gives up, from any certificate there is. -/
noncomputable def compileKnownProofWith (env : TCtx) (cuts : ReflectionCutTable env)
    (pf T : Expr) : CompiledCert :=
  match compileKnownProofExec 64 env cuts pf T with
  | some compiled => compiled
  | none =>
    open Classical in
    if h : ∃ c : TyCert, checkTy env [] c = some (pf, T) then
      compileTyCertWith env cuts (Classical.choose h) T
    else
      ⟨[], 0⟩

noncomputable def compileKnownProof (env : TCtx) (pf T : Expr) : CompiledCert :=
  compileKnownProofWith env (ReflectionCutTable.empty env) pf T

/-- Every kernel proof compiles to an accepted table. -/
theorem compileKnownProofWith_complete (env : TCtx) (cuts : ReflectionCutTable env)
    (pf T : Expr) (h : HasType env [] pf T) :
    ChecksCompiledCertWith env cuts [] (compileKnownProofWith env cuts pf T) T = true := by
  unfold compileKnownProofWith
  cases hexec : compileKnownProofExec 64 env cuts pf T with
  | some compiled =>
    exact compileKnownProofExec_sound_cert 64 env cuts pf T compiled hexec
  | none =>
    dsimp only
    have hex : ∃ c : TyCert, checkTy env [] c = some (pf, T) := hasType_complete env h
    simp only [hex, ↓reduceDIte]
    exact compileTyCertWith_complete env cuts (Classical.choose hex) pf T (Classical.choose_spec hex)

theorem compileKnownProof_complete (env : TCtx) (pf T : Expr)
    (h : HasType env [] pf T) :
    ChecksCompiledCert env [] (compileKnownProof env pf T) T = true :=
  compileKnownProofWith_complete env (ReflectionCutTable.empty env) pf T h

/-! ## Certificate graphs

A certificate found by search is a small graph (`Prover.CertGraph`) whose tree can be exponentially
larger: the typing read off each step of a reduction contains the steps before it. `lowerShared`
computes the baseline table visiting each node once per context. Its result is not trusted:
`compileShared` checks the table. -/

deriving instance Hashable for Level
deriving instance Hashable for Lit
deriving instance Hashable for Expr

/-- A table under construction, with its judgements by hash, the contexts met so far (`0` is empty,
the others by parent, variable and the nodes of its type and value), and the node of each certificate
already visited in a context. -/
structure Lowering where
  nodes : Array CompiledNode := #[]
  slots : Array DagSlot := #[]
  bySlot : Std.HashMap UInt64 (List Nat) := {}
  ctxs : Array LCtx := #[[]]
  ctxIds : Std.HashMap (Nat × Nat × Nat × Option Nat) Nat := {}
  done : Std.HashMap (Nat × Nat) Nat := {}

abbrev LowerM := StateT Lowering Option

/-- Apply `r` in context `g`. -/
def LowerM.rule (env : TCtx) (g : Nat) (r : CompiledRule) : LowerM Nat := do
  let s ← get
  let Γ := s.ctxs[g]!
  let ps := r.premises
  let prem ← ps.mapM (fun i => (s.slots[i]? : Option DagSlot))
  let loc ← (r.mapPremises? (fun i => ps.idxOf? i) : Option CompiledRule)
  let j ← (evalRule env (.empty env) prem Γ (.sort .zero) loc : Option DagSlot)
  let h := mixHash (hash j.term?) (mixHash (hash j.rhs?) (hash j.ty))
  let same := s.bySlot.getD h []
  match same.find? (fun i => (s.slots[i]!).same j) with
  | some i => return i
  | none =>
    let i := s.slots.size
    set { s with nodes := s.nodes.push ⟨Γ, j.ty, r⟩, slots := s.slots.push j, bySlot := s.bySlot.insert h (i :: same) }
    return i

/-- Context `g` with a variable whose type is the term of node `d` and value that of `v`. -/
def LowerM.bind (g x d : Nat) (v : Option Nat) : LowerM Nat := do
  let s ← get
  match s.ctxIds[(g, x, d, v)]? with
  | some i => return i
  | none =>
    let A ← (s.slots[d]?.bind (·.term?) : Option Expr)
    let dcl ← (match v with
      | none => some (.cdecl x A)
      | some v => (s.slots[v]?.bind (·.term?)).map (.ldecl x A) : Option LDecl)
    let i := s.ctxs.size
    set { s with ctxs := s.ctxs.push (dcl :: s.ctxs[g]!), ctxIds := s.ctxIds.insert (g, x, d, v) i }
    return i

/-- Run `m` for node `a` of the certificate in context `g` the first time only. -/
def LowerM.once (a g : Nat) (m : Unit → LowerM Nat) : LowerM Nat := do
  match (← get).done[(a, g)]? with
  | some i => return i
  | none =>
    let i ← m ()
    modify fun s => { s with done := s.done.insert (a, g) i }
    return i

mutual
partial def lowerConvM (env : TCtx) (G : Prover.CertGraph) (g c : Nat) : LowerM Nat := .once c g fun _ => do
  let rule := LowerM.rule env g
  let some (.inr n) := G.nodes[c]? | failure
  match n with
  | .zetaFVar x => rule (.zetaFVar x)
  | .refl c => rule (.refl (← lowerTyM env G g c))
  | .symm c => rule (.symm (← lowerConvM env G g c))
  | .trans c₁ c₂ => rule (.trans (← lowerConvM env G g c₁) (← lowerConvM env G g c₂))
  | .convType c₁ c₂ => rule (.convType (← lowerConvM env G g c₁) (← lowerConvM env G g c₂))
  | .beta c₁ c₂ => rule (.beta (← lowerTyM env G g c₁) (← lowerTyM env G g c₂))
  | .delta c | .zetaLet c | .iota _ _ _ _ _ _ _ c | .projStruct _ _ _ _ _ c | .natLitSucc _ c
  | .natLitZero c => rule (.step (← lowerTyM env G g c))
  | .sortEq v c => rule (.sortEq v (← lowerTyM env G g c))
  | .constLevels vs c => rule (.constLevels vs (← lowerTyM env G g c))
  | .congApp c₁ c₂ => rule (.congApp (← lowerConvM env G g c₁) (← lowerConvM env G g c₂))
  | .congLam x c₁ c₂ => do
    let i ← lowerConvM env G g c₁
    rule (.congLam x i (← lowerConvM env G (← .bind g x i none) c₂))
  | .congForall x c₁ c₂ => do
    let i ← lowerConvM env G g c₁
    rule (.congForall x i (← lowerConvM env G (← .bind g x i none) c₂))
  | .congProj s k c => rule (.congProj s k (← lowerConvM env G g c))
  | .etaLam c => rule (.etaLam (← lowerTyM env G g c))
  | .proofIrrel cp cq cP => rule (.proofIrrel (← lowerTyM env G g cp) (← lowerTyM env G g cq) (← lowerTyM env G g cP))

partial def lowerTyM (env : TCtx) (G : Prover.CertGraph) (g c : Nat) : LowerM Nat := .once c g fun _ => do
  let rule := LowerM.rule env g
  let some (.inl n) := G.nodes[c]? | failure
  match n with
  | .fvar x => rule (.fvar x)
  | .sort u => rule (.sort u)
  | .const k us => rule (.const k us)
  | .lit n => rule (.lit n)
  | .app c₁ c₂ => rule (.app (← lowerTyM env G g c₁) (← lowerTyM env G g c₂))
  | .lam x cA cb => do
    let i ← lowerTyM env G g cA
    rule (.lam x i (← lowerTyM env G (← .bind g x i none) cb))
  | .forallE x cA cb => do
    let i ← lowerTyM env G g cA
    rule (.forallE x i (← lowerTyM env G (← .bind g x i none) cb))
  | .letE x cA cv cb => do
    let i ← lowerTyM env G g cA
    let j ← lowerTyM env G g cv
    rule (.letE x i j (← lowerTyM env G (← .bind g x i (some j)) cb))
  | .proj s k c => rule (.proj s k (← lowerTyM env G g c))
  | .conv c cc => rule (.convJoin (← lowerTyM env G g c) (← lowerConvM env G g cc))
  | .ofDefEq c => rule (.ofDefEq (← lowerConvM env G g c))
end

/-- The baseline table of `c`, visiting each node of `c` once in each context. -/
def lowerShared (env : TCtx) (c : Prover.CertGraph) : Option CompiledCert := do
  let (i, s) ← (lowerTyM env c 0 c.root).run {}
  return ⟨s.nodes.toList, i⟩

/-- Compile a certificate graph, as search returns it. Nothing here unfolds the certificate as a tree, so the
passes on trees (`elimScaffolding`, `lowerOptimizedDag`) are not run. -/
def compileShared (env : TCtx) (cuts : ReflectionCutTable env) (c : Prover.CertGraph) (T : Expr) :
    Option CompiledCert := do
  let D ← lowerShared env c
  if ChecksCompiledCertWith env cuts [] D T = true then
    some (shareExact env cuts (quotientPropDagWith env cuts [] D T))
  else none

theorem compileShared_checks (env : TCtx) (cuts : ReflectionCutTable env) (c : Prover.CertGraph) (T : Expr)
    (out : CompiledCert) (h : compileShared env cuts c T = some out) :
    ChecksCompiledCertWith env cuts [] out T = true := by
  simp only [compileShared, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨D, _, h⟩ := h
  split at h
  · rename_i hD
    simp only [Option.some.injEq] at h; subst h
    rw [shareExact_checks]
    exact quotientPropDagWith_preserves_check env cuts [] D T hD
  · contradiction

end PanZk.ZkLean.ProofCompiler

#assert_std_axioms
  PanZk.ZkLean.ProofCompiler.lowerBaselineConv_complete
  PanZk.ZkLean.ProofCompiler.lowerBaselineDag_complete
  PanZk.ZkLean.ProofCompiler.rawBaselineCert_complete
  PanZk.ZkLean.ProofCompiler.rawBaselineCert_cost_le
  PanZk.ZkLean.ProofCompiler.quotientPropDagWith_preserves_check
  PanZk.ZkLean.ProofCompiler.quotientPropDagWith_cost_nonincreasing
  PanZk.ZkLean.ProofCompiler.quotientPropDag_preserves_check
  PanZk.ZkLean.ProofCompiler.quotientPropDag_cost_nonincreasing
  PanZk.ZkLean.ProofCompiler.compileTyCertWith_complete
  PanZk.ZkLean.ProofCompiler.compileKnownProof_cost_nonincreasing
  PanZk.ZkLean.ProofCompiler.compileTyCertWith_cost_le
  PanZk.ZkLean.ProofCompiler.compileKnownProofWith_complete
  PanZk.ZkLean.ProofCompiler.compileKnownProof_complete
  PanZk.ZkLean.ProofCompiler.compileShared_checks
