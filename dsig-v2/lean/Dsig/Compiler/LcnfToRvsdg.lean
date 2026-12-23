import Dsig.Compiler.Rvsdg
import Dsig.Tactics.StdAxioms

/-! # Structured LCNF to regions

Lowers A-normal-form code with conditionals, multi-way branches and tail-recursive loops
(`LcnfCode`) to an `RvsdgRegion`.

* `evalLcnf_eq_evalRvsdg`: the region returns the code's value and leaves the same store.
* `lowerLcnfToRvsdg_linear`: code accepted by the state-token checker `checkLcnfLinearState` lowers
  to a region accepted by `checkRegionLinearity`.
* `lowerLcnfToRvsdg_nodes_length`: the number of top-level nodes; copies and erased bindings add none.
-/
namespace Dsig.Compiler

open Dsig.Piop
open CommRingOps LawfulCommRing

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-! ## 1. The code, and its state-token checker -/

/-- How often a binding may be used: `.zero` for erased types and proofs, `.one` for a state token,
`.many` for a value. -/
inductive LcnfQty where
  | zero
  | one
  | many
  deriving DecidableEq, Repr, Inhabited

/-- An argument: a de Bruijn variable, a constant, an erased term, or the state token `id`. -/
inductive LcnfArg (R : Type) where
  | bvar (idx : Nat)
  | const (val : R)
  | erased
  | stateTok (id : Nat)
  deriving DecidableEq, Repr

/-- Binary operations; `eqZero` ignores its second argument. -/
inductive LcnfBinOp where
  | add
  | sub
  | mul
  | eqZero
  deriving DecidableEq, Repr

/-- What a `let` may bind. `prim id` is the operation the environment gives the number `id`. -/
inductive LcnfLetVal (R : Type) where
  | arg (a : LcnfArg R)
  | binOp (op : LcnfBinOp) (lhs rhs : LcnfArg R)
  | lutLookup (tableId : Nat) (idx : LcnfArg R)
  | prim (id : Nat) (args : List (LcnfArg R))
  | stateRead (tok : LcnfArg R) (addr : LcnfArg R)
  | stateWrite (tok : LcnfArg R) (addr val : LcnfArg R)
  deriving DecidableEq, Repr

/-- A loop body: bindings, then the continue flag and the next loop variables. -/
inductive LcnfThetaBody (R : Type) where
  | yield (cont : LcnfArg R) (nextVars : List (LcnfArg R))
  | letValue (val : LcnfLetVal R) (rest : LcnfThetaBody R)
  deriving Repr

/-- A code block. `jpLoop` runs `loopBody` from `initArgs` at most `maxIter` times and binds all the
final loop variables in `body`, variable 0 of the loop at index 0. -/
inductive LcnfCode (R : Type) where
  | ret (a : LcnfArg R)
  | letValue (val : LcnfLetVal R) (body : LcnfCode R)
  | ifBool (cond : LcnfArg R) (whenFalse whenTrue : LcnfCode R)
  | cases (scrut : LcnfArg R) (arms : List (LcnfCode R))
  | jpLoop (initArgs : List (LcnfArg R)) (maxIter : Nat)
      (loopBody : LcnfThetaBody R) (body : LcnfCode R)
  deriving Repr

/-- The live token after a binding, or `none` if a state operation does not use the live token. -/
def checkLcnfLetLinear {R : Type} (tokId : Nat) : LcnfLetVal R → Option Nat
  | .stateRead (.stateTok id) _ | .stateWrite (.stateTok id) _ _ =>
    if id == tokId then some (tokId + 1) else none
  | .stateRead _ _ | .stateWrite _ _ _ => none
  | .arg (.stateTok id) => if id == tokId then some tokId else none
  | _ => some tokId

def checkThetaBodyLinear {R : Type} (tokId : Nat) : LcnfThetaBody R → Option Nat
  | .yield _ _ => some tokId
  | .letValue v rest => do
    let tokId' ← checkLcnfLetLinear tokId v
    checkThetaBodyLinear tokId' rest

mutual
/-- The live token after a block that starts with token `tokId`, or `none` if a state operation uses
another token or two branches end at different ones. A loop's body starts from the token live at the
loop, and the code after the loop continues from the token the body ends with. -/
def checkLcnfLinearState {R : Type} (tokId : Nat) : LcnfCode R → Option Nat
  | .ret (.stateTok id) => if id == tokId then some tokId else none
  | .ret _ => some tokId
  | .letValue v body => do
    let tokId' ← checkLcnfLetLinear tokId v
    checkLcnfLinearState tokId' body
  | .ifBool _ wf wt =>
    match checkLcnfLinearState tokId wf, checkLcnfLinearState tokId wt with
    | some t1, some t2 => if t1 == t2 then some t1 else none
    | _, _ => none
  | .cases _ arms => checkLcnfArmsLinear tokId arms
  | .jpLoop _ _ loopBody body => do
    let tokId' ← checkThetaBodyLinear tokId loopBody
    checkLcnfLinearState tokId' body
termination_by c => (sizeOf c, 0)
decreasing_by
  all_goals simp_wf; omega

def checkLcnfArmsLinear {R : Type} (tokId : Nat) : List (LcnfCode R) → Option Nat
  | [] => some tokId
  | c :: [] => checkLcnfLinearState tokId c
  | c :: cs =>
    match checkLcnfLinearState tokId c, checkLcnfArmsLinear tokId cs with
    | some t1, some t2 => if t1 == t2 then some t1 else none
    | _, _ => none
termination_by arms => (sizeOf arms, 0)
decreasing_by
  all_goals simp_wf; omega
end

/-! ## 2. Evaluation and lowering -/

def evalLcnfArg {R : Type} [CommRingOps R] (varVals : List R) : LcnfArg R → R
  | .bvar idx => varVals[idx]?.getD zero
  | .const v => v
  | .erased => zero
  | .stateTok _ => zero

def evalLcnfLet {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (varVals : List R) (st : LinStore R) : LcnfLetVal R → R × LinStore R
  | .arg a => (evalLcnfArg varVals a, st)
  | .binOp .add a b => (add (evalLcnfArg varVals a) (evalLcnfArg varVals b), st)
  | .binOp .sub a b => (sub (evalLcnfArg varVals a) (evalLcnfArg varVals b), st)
  | .binOp .mul a b => (mul (evalLcnfArg varVals a) (evalLcnfArg varVals b), st)
  | .binOp .eqZero a _ => (if evalLcnfArg varVals a = zero then one else zero, st)
  | .lutLookup tid i => (env.lutLookup tid (evalLcnfArg varVals i), st)
  | .prim id args => (env.coprocEval id (args.map (evalLcnfArg varVals)), st)
  | .stateRead _ addr =>
    (readLinStore st (env.valToIndex (evalLcnfArg varVals addr)), st)
  | .stateWrite _ addr val =>
    let a := env.valToIndex (evalLcnfArg varVals addr)
    let v := evalLcnfArg varVals val
    (v, writeLinStore st a v)

def evalThetaBodyLcnf {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (varVals : List R) (st : LinStore R) :
    LcnfThetaBody R → (R × List R) × LinStore R
  | .yield cont nexts => ((evalLcnfArg varVals cont, nexts.map (evalLcnfArg varVals)), st)
  | .letValue v rest =>
    let (val, st') := evalLcnfLet env varVals st v
    evalThetaBodyLcnf env (val :: varVals) st' rest

def runLcnfLoop {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (loopBody : LcnfThetaBody R) :
    Nat → List R → LinStore R → List R × LinStore R
  | 0, curVals, st => (curVals, st)
  | k + 1, curVals, st =>
    let ((cont, nextVals), st') := evalThetaBodyLcnf env curVals st loopBody
    if env.valToIndex cont == 0 then (nextVals, st')
    else runLcnfLoop env loopBody k nextVals st'

mutual
/-- The value a block returns and the store it leaves. -/
def evalLcnf {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (varVals : List R) (st : LinStore R) :
    LcnfCode R → R × LinStore R
  | .ret a => (evalLcnfArg varVals a, st)
  | .letValue v body =>
    let (val, st') := evalLcnfLet env varVals st v
    evalLcnf env (val :: varVals) st' body
  | .ifBool cond wf wt =>
    if env.valToIndex (evalLcnfArg varVals cond) == 0 then
      evalLcnf env varVals st wf
    else
      evalLcnf env varVals st wt
  | .cases scrut arms =>
    evalLcnfArm env (env.valToIndex (evalLcnfArg varVals scrut)) varVals st arms
  | .jpLoop initArgs maxIter loopBody body =>
    let initVals := initArgs.map (evalLcnfArg varVals)
    let (finalVals, st') := runLcnfLoop env loopBody maxIter initVals st
    evalLcnf env (finalVals ++ varVals) st' body
termination_by c => (sizeOf c, 0)
decreasing_by
  all_goals simp_wf; omega

def evalLcnfArm {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) : Nat → List R → LinStore R → List (LcnfCode R) → R × LinStore R
  | _, _, st, [] => (zero, st)
  | 0, varVals, st, c :: _ => evalLcnf env varVals st c
  | _ + 1, varVals, st, c :: [] => evalLcnf env varVals st c
  | k + 1, varVals, st, _ :: cs => evalLcnfArm env k varVals st cs
termination_by _ _ _ arms => (sizeOf arms, 0)
decreasing_by
  all_goals simp_wf; omega
end

/-- The port of an argument, `varPorts` giving those of the variables. Tokens and erased terms have none. -/
def lowerLcnfArg {R : Type} (varPorts : List (PortRef R)) : LcnfArg R → PortRef R
  | .bvar idx => varPorts[idx]?.getD .erased
  | .const v => .const v
  | .erased => .erased
  | .stateTok _ => .erased

/-- The node of a binding. A state operation whose token argument is not a token lowers to a node the
region checker refuses. -/
def lowerLcnfLetOp {R : Type} [CommRingOps R] (varPorts : List (PortRef R)) : LcnfLetVal R → RvsdgNode R
  | .arg a => .simple (.scale one (lowerLcnfArg varPorts a)) none
  | .binOp .add a b => .simple (.add (lowerLcnfArg varPorts a) (lowerLcnfArg varPorts b)) none
  | .binOp .sub a b => .simple (.sub (lowerLcnfArg varPorts a) (lowerLcnfArg varPorts b)) none
  | .binOp .mul a b => .simple (.mul (lowerLcnfArg varPorts a) (lowerLcnfArg varPorts b)) none
  | .binOp .eqZero a _ => .simple (.eqZero (lowerLcnfArg varPorts a)) none
  | .lutLookup tid i => .simple (.lutQuery tid (lowerLcnfArg varPorts i)) none
  | .prim id args => .simple (.coprocCall id (args.map (lowerLcnfArg varPorts))) none
  | .stateRead (.stateTok id) addr =>
    .simple (.stateRead ⟨id⟩ (lowerLcnfArg varPorts addr)) (some ⟨id + 1⟩)
  | .stateRead _ addr =>
    .simple (.stateRead ⟨0⟩ (lowerLcnfArg varPorts addr)) none
  | .stateWrite (.stateTok id) addr val =>
    .simple (.stateWrite ⟨id⟩ (lowerLcnfArg varPorts addr) (lowerLcnfArg varPorts val)) (some ⟨id + 1⟩)
  | .stateWrite _ addr val =>
    .simple (.stateWrite ⟨0⟩ (lowerLcnfArg varPorts addr) (lowerLcnfArg varPorts val)) none

/-- The nodes of a loop body and its outputs, the continue flag first. -/
def lowerThetaBodyNodes {R : Type} [CommRingOps R] (varPorts : List (PortRef R)) (curIdx : Nat) :
    LcnfThetaBody R → List (RvsdgNode R) × List (PortRef R)
  | .yield cont nexts =>
    ([], lowerLcnfArg varPorts cont :: nexts.map (lowerLcnfArg varPorts))
  | .letValue (.arg a) rest =>
    lowerThetaBodyNodes (lowerLcnfArg varPorts a :: varPorts) curIdx rest
  | .letValue v rest =>
    let n := lowerLcnfLetOp varPorts v
    let (ns, outs) := lowerThetaBodyNodes (.node curIdx :: varPorts) (curIdx + 1) rest
    (n :: ns, outs)

/-- Entry and exit tokens of a block that starts at token `tok` and ends at `out`: none when it does
not advance the state. -/
def blockTokens (tok : Nat) : Option Nat → Option StatePort × Option StatePort
  | some t => if tok < t then (some ⟨tok⟩, some ⟨t⟩) else (none, none)
  | none => (none, none)

/-- The live token after a binding, unchanged if the checker refuses it. -/
def nextToken {R : Type} (tok : Nat) (v : LcnfLetVal R) : Nat := (checkLcnfLetLinear tok v).getD tok

def lowerThetaRegion {R : Type} [CommRingOps R] (numLoopVars tok : Nat) (tb : LcnfThetaBody R) : RvsdgRegion R :=
  let initPorts := (List.range numLoopVars).map PortRef.input
  let (ns, outs) := lowerThetaBodyNodes initPorts 0 tb
  let toks := blockTokens tok (checkThetaBodyLinear tok tb)
  .mk numLoopVars toks.1 ns outs toks.2

mutual
/-- The nodes of a block and the port of its result. `varPorts` are the ports of the variables,
`curIdx` the number of values the region has produced so far, `tok` the live token. A copy or an
erased binding adds no node. -/
def lowerLcnfNodes {R : Type} [CommRingOps R] (varPorts : List (PortRef R)) (curIdx tok : Nat) :
    LcnfCode R → List (RvsdgNode R) × PortRef R
  | .ret a => ([], lowerLcnfArg varPorts a)
  | .letValue (.arg a) body =>
    lowerLcnfNodes (lowerLcnfArg varPorts a :: varPorts) curIdx tok body
  | .letValue v body =>
    let n := lowerLcnfLetOp varPorts v
    let (ns, out) := lowerLcnfNodes (.node curIdx :: varPorts) (curIdx + 1) (nextToken tok v) body
    (n :: ns, out)
  | .ifBool cond wf wt =>
    let armF := lowerLcnfSubregion varPorts.length tok wf
    let armT := lowerLcnfSubregion varPorts.length tok wt
    let toks := blockTokens tok (checkLcnfLinearState tok wf)
    ([.gamma (lowerLcnfArg varPorts cond) varPorts toks.1 [armF, armT] [0] toks.2], .node curIdx)
  | .cases scrut arms =>
    let armRegs := lowerLcnfArmRegions varPorts.length tok arms
    let toks := blockTokens tok (checkLcnfArmsLinear tok arms)
    ([.gamma (lowerLcnfArg varPorts scrut) varPorts toks.1 armRegs [0] toks.2], .node curIdx)
  | .jpLoop initArgs maxIter loopBody body =>
    let n := initArgs.length
    let out := checkThetaBodyLinear tok loopBody
    let toks := blockTokens tok out
    let thetaNode : RvsdgNode R :=
      .theta (initArgs.map (lowerLcnfArg varPorts)) toks.1 maxIter (lowerThetaRegion n tok loopBody)
        (List.range n) toks.2
    let (ns, res) := lowerLcnfNodes ((List.range n).map (fun i => .node (curIdx + i)) ++ varPorts)
      (curIdx + n) (out.getD tok) body
    (thetaNode :: ns, res)
termination_by c => (sizeOf c, 0)
decreasing_by
  all_goals simp_wf; omega

def lowerLcnfSubregion {R : Type} [CommRingOps R] (numVars tok : Nat) (c : LcnfCode R) : RvsdgRegion R :=
  let initPorts := (List.range numVars).map PortRef.input
  let (ns, out) := lowerLcnfNodes initPorts 0 tok c
  let toks := blockTokens tok (checkLcnfLinearState tok c)
  .mk numVars toks.1 ns [out] toks.2
termination_by (sizeOf c, 1)
decreasing_by simp_wf; omega

def lowerLcnfArmRegions {R : Type} [CommRingOps R] (numVars tok : Nat) : List (LcnfCode R) → List (RvsdgRegion R)
  | [] => []
  | c :: cs => lowerLcnfSubregion numVars tok c :: lowerLcnfArmRegions numVars tok cs
termination_by arms => (sizeOf arms, 0)
decreasing_by
  all_goals simp_wf; omega
end

/-- The region of a block with `numParams` variables, whose first state token is `tok`. -/
def lowerLcnfToRvsdg {R : Type} [CommRingOps R] (numParams : Nat) (c : LcnfCode R) (tok : Nat := 0) :
    RvsdgRegion R :=
  lowerLcnfSubregion numParams tok c

/-! ## 3. Size of the lowered region -/

/-- One node for each binding that is not a copy, each conditional and each loop of the top level. -/
def LcnfCode.nodeCount {R : Type} : LcnfCode R → Nat
  | .ret _ => 0
  | .letValue (.arg _) body => body.nodeCount
  | .letValue _ body => body.nodeCount + 1
  | .ifBool _ _ _ | .cases _ _ => 1
  | .jpLoop _ _ _ body => body.nodeCount + 1

private theorem lowerLcnfNodes_length {R : Type} [CommRingOps R] :
    ∀ (c : LcnfCode R) (varPorts : List (PortRef R)) (curIdx tok : Nat),
      (lowerLcnfNodes varPorts curIdx tok c).1.length = c.nodeCount
  | .ret _, _, _, _ | .ifBool _ _ _, _, _, _ | .cases _ _, _, _, _ => by
    simp [lowerLcnfNodes, LcnfCode.nodeCount]
  | .letValue v body, varPorts, curIdx, tok => by
    cases v <;> simp [lowerLcnfNodes, LcnfCode.nodeCount, lowerLcnfNodes_length body]
  | .jpLoop _ _ _ body, varPorts, curIdx, tok => by
    simp [lowerLcnfNodes, LcnfCode.nodeCount, lowerLcnfNodes_length body]

/-- The lowered region has `nodeCount` top-level nodes. -/
theorem lowerLcnfToRvsdg_nodes_length {R : Type} [CommRingOps R] (numParams tok : Nat) (c : LcnfCode R) :
    (lowerLcnfToRvsdg numParams c tok).nodes.length = c.nodeCount := by
  simp [lowerLcnfToRvsdg, lowerLcnfSubregion, RvsdgRegion.nodes, lowerLcnfNodes_length]

/-! ## 4. The region computes what the code computes -/

/-- A port that reads one of the first `B` values, or no value. -/
def PortBounded {R : Type} (B : Nat) : PortRef R → Prop
  | .node idx => idx < B
  | _ => True

private theorem portBounded_mono {R : Type} {B₁ B₂ : Nat} (h : B₁ ≤ B₂) {p : PortRef R}
    (hp : PortBounded B₁ p) : PortBounded B₂ p := by
  cases p with
  | node idx => exact Nat.lt_of_lt_of_le hp h
  | input _ | const _ | erased => trivial

private theorem evalPortRef_append_right {R : Type} [CommRingOps R]
    (inVals nodeVals extra : List R) {p : PortRef R} (hp : PortBounded nodeVals.length p) :
    evalPortRef inVals (nodeVals ++ extra) p = evalPortRef inVals nodeVals p := by
  cases p with
  | input _ | const _ | erased => rfl
  | node idx =>
    dsimp only [PortBounded] at hp
    simp [evalPortRef, List.getElem?_append_left hp]

/-- Reading a list at all its positions gives it back. -/
private theorem selectVals_range {R : Type} [CommRingOps R] (vals : List R) :
    selectVals (List.range vals.length) vals = vals := by
  apply List.ext_getElem
  · simp [selectVals]
  · intro i hi1 hi2
    simp [selectVals, List.getElem?_eq_getElem hi2]

/-- The ports of `new` values appended after `nodeVals`, before older variables, read as `new`
followed by the older values. -/
private theorem newPorts_eval {R : Type} [CommRingOps R] {inVals nodeVals varVals : List R}
    {varPorts : List (PortRef R)} (new : List R)
    (hEnv : varPorts.map (evalPortRef inVals nodeVals) = varVals)
    (hBnd : ∀ p ∈ varPorts, PortBounded nodeVals.length p) :
    ((List.range new.length).map (fun i => PortRef.node (nodeVals.length + i)) ++ varPorts).map
        (evalPortRef inVals (nodeVals ++ new)) = new ++ varVals := by
  rw [List.map_append]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [evalPortRef, List.getElem?_append_right, List.getElem?_eq_getElem hi2]
  · rw [← hEnv]
    exact List.map_congr_left fun p hp => evalPortRef_append_right inVals nodeVals new (hBnd p hp)

private theorem newPorts_bounded {R : Type} {varPorts : List (PortRef R)} {B : Nat} (n : Nat)
    (hBnd : ∀ p ∈ varPorts, PortBounded B p) :
    ∀ p ∈ (List.range n).map (fun i => PortRef.node (B + i)) ++ varPorts, PortBounded (B + n) p := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · rcases List.mem_map.mp h with ⟨i, hi, rfl⟩
    have := List.mem_range.mp hi
    dsimp [PortBounded]
    omega
  · exact portBounded_mono (by omega) (hBnd p h)

private theorem initPorts_eval {R : Type} [CommRingOps R] (vals nodeVals : List R) :
    ((List.range vals.length).map PortRef.input).map (evalPortRef vals nodeVals) = vals := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp [evalPortRef, List.getElem?_eq_getElem hi2]

private theorem initPorts_bounded {R : Type} (n B : Nat) :
    ∀ p ∈ (List.range n).map (PortRef.input (R := R)), PortBounded B p := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨_, _, rfl⟩
  trivial

private theorem lowerLcnfArg_bounded {R : Type} {B : Nat} {varPorts : List (PortRef R)}
    (hvp : ∀ p ∈ varPorts, PortBounded B p) (a : LcnfArg R) :
    PortBounded B (lowerLcnfArg varPorts a) := by
  cases a with
  | const _ | erased | stateTok _ => trivial
  | bvar idx =>
    simp only [lowerLcnfArg]
    by_cases h : idx < varPorts.length
    · simp only [List.getElem?_eq_getElem h, Option.getD_some]
      exact hvp varPorts[idx] (List.getElem_mem h)
    · have hNone : varPorts[idx]? = none := List.getElem?_eq_none (by omega)
      simp [hNone, PortBounded]

private theorem lowerLcnfArg_eval {R : Type} [CommRingOps R]
    {inVals nodeVals varVals : List R} {varPorts : List (PortRef R)}
    (hEnv : varPorts.map (evalPortRef inVals nodeVals) = varVals) (a : LcnfArg R) :
    evalPortRef inVals nodeVals (lowerLcnfArg varPorts a) = evalLcnfArg varVals a := by
  cases a with
  | const _ | erased | stateTok _ => rfl
  | bvar idx =>
    have hLen : varPorts.length = varVals.length := by rw [← hEnv, List.length_map]
    simp only [lowerLcnfArg, evalLcnfArg]
    by_cases h : idx < varPorts.length
    · have h2 : idx < varVals.length := hLen ▸ h
      rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem h2]
      simp only [Option.getD_some]
      have hGet := congrArg (fun l => l[idx]?) hEnv
      simp only [List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some,
        List.getElem?_eq_getElem h2, Option.some.injEq] at hGet
      exact hGet
    · have h2 : ¬ (idx < varVals.length) := by omega
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      rfl

private theorem lowerLcnfLetOp_eval {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) {inVals nodeVals varVals : List R} {varPorts : List (PortRef R)}
    (hEnv : varPorts.map (evalPortRef inVals nodeVals) = varVals)
    (st : LinStore R) (v : LcnfLetVal R) :
    evalNode env inVals nodeVals st (lowerLcnfLetOp varPorts v) =
      ([(evalLcnfLet env varVals st v).1], (evalLcnfLet env varVals st v).2) := by
  cases v with
  | arg a =>
    simp [lowerLcnfLetOp, evalNode, evalSimpleOp, evalLcnfLet,
      lowerLcnfArg_eval hEnv a, one_mul]
  | binOp op a b =>
    cases op with
    | eqZero =>
      simp [lowerLcnfLetOp, evalNode, evalSimpleOp, evalLcnfLet, lowerLcnfArg_eval hEnv a]
    | add | sub | mul =>
      simp [lowerLcnfLetOp, evalNode, evalSimpleOp, evalLcnfLet,
        lowerLcnfArg_eval hEnv a, lowerLcnfArg_eval hEnv b]
  | lutLookup tid i =>
    simp [lowerLcnfLetOp, evalNode, evalSimpleOp, evalLcnfLet, lowerLcnfArg_eval hEnv i]
  | prim id args =>
    have h : (evalPortRef inVals nodeVals ∘ lowerLcnfArg varPorts) = evalLcnfArg varVals :=
      funext (lowerLcnfArg_eval hEnv)
    simp [lowerLcnfLetOp, evalNode, evalSimpleOp, evalLcnfLet, h]
  | stateRead tok addr =>
    cases tok <;>
      simp [lowerLcnfLetOp, evalNode, evalSimpleOp, evalLcnfLet, lowerLcnfArg_eval hEnv addr]
  | stateWrite tok addr val =>
    cases tok <;>
      simp [lowerLcnfLetOp, evalNode, evalSimpleOp, evalLcnfLet,
        lowerLcnfArg_eval hEnv addr, lowerLcnfArg_eval hEnv val]

private theorem lowerThetaBodyNodes_sim {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) (inVals : List R) :
    ∀ (tb : LcnfThetaBody R) (varPorts : List (PortRef R)) (nodeVals varVals : List R) (st : LinStore R),
      varPorts.map (evalPortRef inVals nodeVals) = varVals →
      (∀ p ∈ varPorts, PortBounded nodeVals.length p) →
      let (ns, outs) := lowerThetaBodyNodes varPorts nodeVals.length tb
      let (nv', st') := evalNodes env inVals ns nodeVals st
      let ((cont, nextVals), stL) := evalThetaBodyLcnf env varVals st tb
      outs.map (evalPortRef inVals nv') = cont :: nextVals ∧ st' = stL
  | .yield cont nexts, varPorts, nodeVals, varVals, st, hEnv, _ => by
    have hMap : (nexts.map (lowerLcnfArg varPorts)).map (evalPortRef inVals nodeVals) =
        nexts.map (evalLcnfArg varVals) := by
      induction nexts with
      | nil => rfl
      | cons a as ih => simp [lowerLcnfArg_eval hEnv a, ih]
    simp [lowerThetaBodyNodes, evalNodes, evalThetaBodyLcnf, lowerLcnfArg_eval hEnv cont, hMap]
  | .letValue (.arg a) rest, varPorts, nodeVals, varVals, st, hEnv, hBnd => by
    have hEnv' : (lowerLcnfArg varPorts a :: varPorts).map (evalPortRef inVals nodeVals) =
        evalLcnfArg varVals a :: varVals := by
      simp [lowerLcnfArg_eval hEnv a, hEnv]
    have hBnd' : ∀ p ∈ lowerLcnfArg varPorts a :: varPorts, PortBounded nodeVals.length p := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hm
      · exact lowerLcnfArg_bounded hBnd a
      · exact hBnd p hm
    simpa [lowerThetaBodyNodes, evalThetaBodyLcnf, evalLcnfLet] using
      lowerThetaBodyNodes_sim env inVals rest (lowerLcnfArg varPorts a :: varPorts) nodeVals
        (evalLcnfArg varVals a :: varVals) st hEnv' hBnd'
  | .letValue v rest, varPorts, nodeVals, varVals, st, hEnv, hBnd => by
    cases hv : v with
    | arg a =>
      subst hv
      have hEnv' : (lowerLcnfArg varPorts a :: varPorts).map (evalPortRef inVals nodeVals) =
          evalLcnfArg varVals a :: varVals := by simp [lowerLcnfArg_eval hEnv a, hEnv]
      have hBnd' : ∀ p ∈ lowerLcnfArg varPorts a :: varPorts, PortBounded nodeVals.length p := by
        intro p hp; rcases List.mem_cons.mp hp with rfl | hm
        · exact lowerLcnfArg_bounded hBnd a
        · exact hBnd p hm
      simpa [lowerThetaBodyNodes, evalThetaBodyLcnf, evalLcnfLet] using
        lowerThetaBodyNodes_sim env inVals rest _ nodeVals _ st hEnv' hBnd'
    | binOp op a b | lutLookup a b | prim a b | stateRead a b | stateWrite a b _ =>
      let step := evalLcnfLet env varVals st v
      have hStep := lowerLcnfLetOp_eval env hEnv st v
      let nv₁ := nodeVals ++ [step.1]
      have hLen₁ : nv₁.length = nodeVals.length + 1 := by simp [nv₁]
      have hEnv₁ : (PortRef.node nodeVals.length :: varPorts).map (evalPortRef inVals nv₁) =
          step.1 :: varVals := by
        have hHead : evalPortRef inVals nv₁ (.node nodeVals.length) = step.1 := by
          simp [nv₁, evalPortRef]
        have hTail : varPorts.map (evalPortRef inVals nv₁) = varVals := by
          rw [← hEnv]
          exact List.map_congr_left fun p hp => evalPortRef_append_right inVals nodeVals [step.1] (hBnd p hp)
        simp [hHead, hTail]
      have hBnd₁ : ∀ p ∈ (PortRef.node nodeVals.length :: varPorts), PortBounded nv₁.length p := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hm
        · dsimp [PortBounded]; omega
        · exact portBounded_mono (by omega) (hBnd p hm)
      have ih := lowerThetaBodyNodes_sim env inVals rest (.node nodeVals.length :: varPorts)
        nv₁ (step.1 :: varVals) step.2 hEnv₁ hBnd₁
      rw [hLen₁] at ih
      subst hv
      simpa [lowerThetaBodyNodes, evalNodes, hStep, step, nv₁, evalThetaBodyLcnf] using ih

/-- The loop body yields `N` next variables. -/
def thetaBodyHasArity {R : Type} (N : Nat) : LcnfThetaBody R → Bool
  | .yield _ nexts => decide (nexts.length = N)
  | .letValue _ rest => thetaBodyHasArity N rest

mutual
/-- Every loop yields as many next variables as it has initial ones. -/
def LcnfCode.wf {R : Type} : LcnfCode R → Bool
  | .ret _ => true
  | .letValue _ body => body.wf
  | .ifBool _ wf wt => wf.wf && wt.wf
  | .cases _ arms => lcnfArmsWf arms
  | .jpLoop initArgs _ loopBody body =>
    thetaBodyHasArity initArgs.length loopBody && body.wf
termination_by c => (sizeOf c, 0)
decreasing_by
  all_goals simp_wf; omega

def lcnfArmsWf {R : Type} : List (LcnfCode R) → Bool
  | [] => true
  | c :: cs => c.wf && lcnfArmsWf cs
termination_by arms => (sizeOf arms, 0)
decreasing_by
  all_goals simp_wf; omega
end

private theorem evalThetaBodyLcnf_len {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) {N : Nat} :
    ∀ (tb : LcnfThetaBody R) (varVals : List R) (st : LinStore R),
      thetaBodyHasArity N tb = true →
      (evalThetaBodyLcnf env varVals st tb).1.2.length = N
  | .yield _ nexts, _, _, h => by
    simp only [thetaBodyHasArity, decide_eq_true_eq] at h
    simp [evalThetaBodyLcnf, h]
  | .letValue v rest, varVals, st, h =>
    evalThetaBodyLcnf_len env rest _ _ h

private theorem runLcnfLoop_len {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) {N : Nat} (tb : LcnfThetaBody R) (hAr : thetaBodyHasArity N tb = true) :
    ∀ (k : Nat) (curVals : List R) (st : LinStore R), curVals.length = N →
      (runLcnfLoop env tb k curVals st).1.length = N
  | 0, _, _, h => h
  | k + 1, curVals, st, _ => by
    simp only [runLcnfLoop]
    split
    · exact evalThetaBodyLcnf_len env tb curVals st hAr
    · exact runLcnfLoop_len env tb hAr k _ _ (evalThetaBodyLcnf_len env tb curVals st hAr)

private theorem runLcnfLoop_sim {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) {N : Nat} (tok : Nat) (tb : LcnfThetaBody R) (hAr : thetaBodyHasArity N tb = true) :
    ∀ (k : Nat) (curVals : List R) (st : LinStore R),
      curVals.length = N →
      evalThetaSteps env (lowerThetaRegion N tok tb) k curVals st =
        runLcnfLoop env tb k curVals st
  | 0, _, _, _ => by simp [evalThetaSteps, runLcnfLoop]
  | k + 1, curVals, st, hLen => by
    have hInitEnv : ((List.range N).map PortRef.input).map (evalPortRef curVals []) = curVals := by
      rw [← hLen]; exact initPorts_eval curVals []
    have hSim := lowerThetaBodyNodes_sim env curVals tb ((List.range N).map PortRef.input)
      [] curVals st hInitEnv (initPorts_bounded N 0)
    let stepL := evalThetaBodyLcnf env curVals st tb
    have hReg : evalRegion env (lowerThetaRegion N tok tb) curVals st =
        (stepL.1.1 :: stepL.1.2, stepL.2) := by
      simp only [lowerThetaRegion]
      rcases hL : lowerThetaBodyNodes ((List.range N).map PortRef.input) 0 tb with ⟨ns, outs⟩
      dsimp only [List.length_nil] at hSim
      rw [hL] at hSim
      simp only [evalRegion]
      exact Prod.ext hSim.1 hSim.2
    simp only [evalThetaSteps, hReg, List.getElem?_cons_zero, Option.getD_some,
      List.drop_succ_cons, List.drop_zero, runLcnfLoop]
    have hNextLen : stepL.1.2.length = N := evalThetaBodyLcnf_len env tb curVals st hAr
    by_cases hc : env.valToIndex stepL.1.1 = 0
    · simp [stepL, hc]
    · have hb : (env.valToIndex stepL.1.1 == 0) = false := beq_eq_false_iff_ne.mpr hc
      simp only [stepL, hb, Bool.false_eq_true, ↓reduceIte]
      exact runLcnfLoop_sim env tok tb hAr k stepL.1.2 stepL.2 hNextLen

mutual
private theorem lowerLcnfNodes_sim {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) (inVals : List R) :
    ∀ (c : LcnfCode R) (tok : Nat) (varPorts : List (PortRef R)) (nodeVals varVals : List R)
      (st : LinStore R),
      c.wf = true →
      varPorts.map (evalPortRef inVals nodeVals) = varVals →
      (∀ p ∈ varPorts, PortBounded nodeVals.length p) →
      let (ns, out) := lowerLcnfNodes varPorts nodeVals.length tok c
      let (nv', st') := evalNodes env inVals ns nodeVals st
      (evalPortRef inVals nv' out, st') = evalLcnf env varVals st c ∧
      PortBounded nv'.length out
  | .ret a, tok, varPorts, nodeVals, varVals, st, _, hEnv, hBnd => by
    simp [lowerLcnfNodes, evalNodes, evalLcnf, lowerLcnfArg_eval hEnv a,
      lowerLcnfArg_bounded hBnd a]
  | .letValue (.arg a) body, tok, varPorts, nodeVals, varVals, st, hWf, hEnv, hBnd => by
    simp only [LcnfCode.wf] at hWf
    have hEnv' : (lowerLcnfArg varPorts a :: varPorts).map (evalPortRef inVals nodeVals) =
        evalLcnfArg varVals a :: varVals := by simp [lowerLcnfArg_eval hEnv a, hEnv]
    have hBnd' : ∀ p ∈ lowerLcnfArg varPorts a :: varPorts, PortBounded nodeVals.length p := by
      intro p hp; rcases List.mem_cons.mp hp with rfl | hm
      · exact lowerLcnfArg_bounded hBnd a
      · exact hBnd p hm
    simpa [lowerLcnfNodes, evalLcnf, evalLcnfLet] using
      lowerLcnfNodes_sim env inVals body tok (lowerLcnfArg varPorts a :: varPorts)
        nodeVals (evalLcnfArg varVals a :: varVals) st hWf hEnv' hBnd'
  | .letValue v body, tok, varPorts, nodeVals, varVals, st, hWf, hEnv, hBnd => by
    cases hv : v with
    | arg a =>
      subst hv
      simp only [LcnfCode.wf] at hWf
      have hEnv' : (lowerLcnfArg varPorts a :: varPorts).map (evalPortRef inVals nodeVals) =
          evalLcnfArg varVals a :: varVals := by simp [lowerLcnfArg_eval hEnv a, hEnv]
      have hBnd' : ∀ p ∈ lowerLcnfArg varPorts a :: varPorts, PortBounded nodeVals.length p := by
        intro p hp; rcases List.mem_cons.mp hp with rfl | hm
        · exact lowerLcnfArg_bounded hBnd a
        · exact hBnd p hm
      simpa [lowerLcnfNodes, evalLcnf, evalLcnfLet] using
        lowerLcnfNodes_sim env inVals body tok _ nodeVals _ st hWf hEnv' hBnd'
    | binOp op a b | lutLookup a b | prim a b | stateRead a b | stateWrite a b _ =>
      simp only [LcnfCode.wf] at hWf
      let step := evalLcnfLet env varVals st v
      have hStep := lowerLcnfLetOp_eval env hEnv st v
      let nv₁ := nodeVals ++ [step.1]
      have hLen₁ : nv₁.length = nodeVals.length + 1 := by simp [nv₁]
      have hEnv₁ : (PortRef.node nodeVals.length :: varPorts).map (evalPortRef inVals nv₁) =
          step.1 :: varVals := by
        have hHead : evalPortRef inVals nv₁ (.node nodeVals.length) = step.1 := by simp [nv₁, evalPortRef]
        have hTail : varPorts.map (evalPortRef inVals nv₁) = varVals := by
          rw [← hEnv]
          exact List.map_congr_left fun p hp => evalPortRef_append_right inVals nodeVals [step.1] (hBnd p hp)
        simp [hHead, hTail]
      have hBnd₁ : ∀ p ∈ (PortRef.node nodeVals.length :: varPorts), PortBounded nv₁.length p := by
        intro p hp; rcases List.mem_cons.mp hp with rfl | hm
        · dsimp [PortBounded]; omega
        · exact portBounded_mono (by omega) (hBnd p hm)
      have ih := lowerLcnfNodes_sim env inVals body (nextToken tok v) (.node nodeVals.length :: varPorts)
        nv₁ (step.1 :: varVals) step.2 hWf hEnv₁ hBnd₁
      rw [hLen₁] at ih
      subst hv
      simpa [lowerLcnfNodes, evalNodes, hStep, step, nv₁, evalLcnf] using ih
  | .ifBool cond wf wt, tok, varPorts, nodeVals, varVals, st, hWf, hEnv, _ => by
    simp only [LcnfCode.wf, Bool.and_eq_true] at hWf
    have hLen : varPorts.length = varVals.length := by rw [← hEnv, List.length_map]
    have hSimF := lowerLcnfSubregion_sim env tok wf varVals st hWf.1
    have hSimT := lowerLcnfSubregion_sim env tok wt varVals st hWf.2
    have hCond := lowerLcnfArg_eval hEnv cond
    simp only [lowerLcnfNodes, hLen, evalNodes, evalNode, hEnv, hCond, evalLcnf]
    cases hSel : env.valToIndex (evalLcnfArg varVals cond) with
    | zero =>
      simp [evalGammaArm, selectVals, hSimF, evalPortRef, PortBounded]
    | succ k =>
      cases k <;> simp [evalGammaArm, selectVals, hSimT, evalPortRef, PortBounded]
  | .cases scrut arms, tok, varPorts, nodeVals, varVals, st, hWf, hEnv, _ => by
    simp only [LcnfCode.wf] at hWf
    have hLen : varPorts.length = varVals.length := by rw [← hEnv, List.length_map]
    have hScrut := lowerLcnfArg_eval hEnv scrut
    have hArm := lowerLcnfArms_sim env tok (env.valToIndex (evalLcnfArg varVals scrut)) varVals st arms hWf
    simp only [lowerLcnfNodes, hLen, evalNodes, evalNode, hEnv, hScrut, evalLcnf]
    rcases hRes : evalLcnfArm env (env.valToIndex (evalLcnfArg varVals scrut)) varVals st arms with ⟨rv, rst⟩
    rw [hRes] at hArm
    cases hGa : evalGammaArm env (env.valToIndex (evalLcnfArg varVals scrut)) varVals st
        (lowerLcnfArmRegions varVals.length tok arms) with
    | mk gOuts gst =>
      rw [hGa] at hArm
      simp [selectVals, hArm.1, hArm.2, evalPortRef, PortBounded]
  | .jpLoop initArgs maxIter loopBody body, tok, varPorts, nodeVals, varVals, st, hWf, hEnv, hBnd => by
    simp only [LcnfCode.wf, Bool.and_eq_true] at hWf
    have hInitMap : (initArgs.map (lowerLcnfArg varPorts)).map (evalPortRef inVals nodeVals) =
        initArgs.map (evalLcnfArg varVals) := by
      rw [List.map_map]
      exact List.map_congr_left fun a _ => lowerLcnfArg_eval hEnv a
    let initVals := initArgs.map (evalLcnfArg varVals)
    have hInitLen : initVals.length = initArgs.length := by simp [initVals]
    have hLoop := runLcnfLoop_sim env tok loopBody hWf.1 maxIter initVals st hInitLen
    have hLoopLen := runLcnfLoop_len env loopBody hWf.1 maxIter initVals st hInitLen
    rcases hRun : runLcnfLoop env loopBody maxIter initVals st with ⟨finals, st'⟩
    rw [hRun] at hLoop hLoopLen
    dsimp only at hLoopLen
    have hNode : evalNode env inVals nodeVals st
        (.theta (initArgs.map (lowerLcnfArg varPorts))
          (blockTokens tok (checkThetaBodyLinear tok loopBody)).1 maxIter
          (lowerThetaRegion initArgs.length tok loopBody) (List.range initArgs.length)
          (blockTokens tok (checkThetaBodyLinear tok loopBody)).2) = (finals, st') := by
      simp only [evalNode, hInitMap]
      rw [show initArgs.map (evalLcnfArg varVals) = initVals from rfl, hLoop, ← hLoopLen,
        selectVals_range]
    have ih := lowerLcnfNodes_sim env inVals body ((checkThetaBodyLinear tok loopBody).getD tok)
      ((List.range finals.length).map (fun i => .node (nodeVals.length + i)) ++ varPorts)
      (nodeVals ++ finals) (finals ++ varVals) st' hWf.2 (newPorts_eval finals hEnv hBnd)
      (by rw [List.length_append]; exact newPorts_bounded finals.length hBnd)
    rw [List.length_append, hLoopLen] at ih
    simpa only [lowerLcnfNodes, evalNodes, hNode, evalLcnf,
      show initArgs.map (evalLcnfArg varVals) = initVals from rfl, hRun] using ih
termination_by c _ _ _ _ _ _ _ _ => (sizeOf c, 0)
decreasing_by
  all_goals simp_wf; omega

private theorem lowerLcnfSubregion_sim {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) (tok : Nat) (c : LcnfCode R) (varVals : List R) (st : LinStore R)
    (hWf : c.wf = true) :
    evalRegion env (lowerLcnfSubregion varVals.length tok c) varVals st =
      let (v, st') := evalLcnf env varVals st c
      ([v], st') := by
  have hSim := lowerLcnfNodes_sim env varVals c tok
    ((List.range varVals.length).map PortRef.input) [] varVals st
    hWf (initPorts_eval varVals []) (initPorts_bounded varVals.length 0)
  simp only [lowerLcnfSubregion]
  rcases hL : lowerLcnfNodes ((List.range varVals.length).map PortRef.input) 0 tok c with ⟨ns, out⟩
  dsimp only [List.length_nil] at hSim
  rw [hL] at hSim
  rcases hEv : evalNodes env varVals ns [] st with ⟨nv', st'⟩
  rw [hEv] at hSim
  rcases hLc : evalLcnf env varVals st c with ⟨lv, lst⟩
  rw [hLc] at hSim
  have hEq := Prod.mk.inj hSim.1
  simp [evalRegion, hEv, hEq.1, hEq.2]
termination_by (sizeOf c, 1)
decreasing_by simp_wf; omega

private theorem lowerLcnfArms_sim {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) (tok : Nat) :
    ∀ (k : Nat) (varVals : List R) (st : LinStore R) (arms : List (LcnfCode R)),
      lcnfArmsWf arms = true →
      let (gOuts, gst) := evalGammaArm env k varVals st (lowerLcnfArmRegions varVals.length tok arms)
      let (lv, lst) := evalLcnfArm env k varVals st arms
      gOuts[0]?.getD zero = lv ∧ gst = lst
  | _, _, _, [], _ => by simp [lowerLcnfArmRegions, evalGammaArm, evalLcnfArm]
  | 0, varVals, st, c :: cs, hWf => by
    simp only [lcnfArmsWf, Bool.and_eq_true] at hWf
    simp [lowerLcnfArmRegions, evalGammaArm, evalLcnfArm,
      lowerLcnfSubregion_sim env tok c varVals st hWf.1]
  | _ + 1, varVals, st, c :: [], hWf => by
    simp only [lcnfArmsWf, Bool.and_eq_true] at hWf
    simp [lowerLcnfArmRegions, evalGammaArm, evalLcnfArm,
      lowerLcnfSubregion_sim env tok c varVals st hWf.1]
  | k + 1, varVals, st, c :: c₂ :: cs, hWf => by
    rw [lcnfArmsWf] at hWf
    have hTail : lcnfArmsWf (c₂ :: cs) = true := (Bool.and_eq_true _ _).mp hWf |>.2
    simpa [lowerLcnfArmRegions, evalGammaArm, evalLcnfArm] using
      lowerLcnfArms_sim env tok k varVals st (c₂ :: cs) hTail
termination_by _ _ _ arms _ => (sizeOf arms, 0)
decreasing_by
  all_goals simp_wf; omega
end

/-- For code whose loops have consistent arity, the lowered region returns the code's value, and
leaves its store, on every assignment of the variables and every store. The tokens play no part. -/
theorem evalLcnf_eq_evalRvsdg {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) (c : LcnfCode R) (varVals : List R) (st : LinStore R) (tok : Nat)
    (hWf : c.wf = true) :
    evalRegion env (lowerLcnfToRvsdg varVals.length c tok) varVals st =
      let (v, st') := evalLcnf env varVals st c
      ([v], st') :=
  lowerLcnfSubregion_sim env tok c varVals st hWf

/-! ## 5. Accepted code lowers to an accepted region -/

private theorem checkLcnfLetLinear_le {R : Type} {tok t : Nat} {v : LcnfLetVal R}
    (h : checkLcnfLetLinear tok v = some t) : tok ≤ t := by
  unfold checkLcnfLetLinear at h
  split at h <;> (try split at h) <;> cases h <;> omega

/-- A binding's node takes the live token to the next one; when the token does not move, the node is
stateless and is accepted under any live token. -/
private theorem lowerLcnfLetOp_linear {R : Type} [CommRingOps R] (varPorts : List (PortRef R))
    {tok t : Nat} {v : LcnfLetVal R} (h : checkLcnfLetLinear tok v = some t) :
    checkNodeLinearity (some ⟨tok⟩) (lowerLcnfLetOp varPorts v) = some (some ⟨t⟩) ∧
    (t = tok → checkNodeLinearity none (lowerLcnfLetOp varPorts v) = some none) := by
  cases v with
  | arg a =>
    have ht : t = tok := by
      cases a <;> simp only [checkLcnfLetLinear, Option.some.injEq] at h
      all_goals first
        | exact h.symm
        | (split at h <;> cases h; rfl)
    subst ht
    exact ⟨by simp [lowerLcnfLetOp, checkNodeLinearity, checkSimpleOpLinearity],
      fun _ => by simp [lowerLcnfLetOp, checkNodeLinearity, checkSimpleOpLinearity]⟩
  | binOp op a b =>
    simp only [checkLcnfLetLinear, Option.some.injEq] at h
    subst h
    cases op <;> simp [lowerLcnfLetOp, checkNodeLinearity, checkSimpleOpLinearity]
  | lutLookup _ _ | prim _ _ =>
    simp only [checkLcnfLetLinear, Option.some.injEq] at h
    subst h
    simp [lowerLcnfLetOp, checkNodeLinearity, checkSimpleOpLinearity]
  | stateRead a _ | stateWrite a _ _ =>
    cases a <;> simp only [checkLcnfLetLinear, reduceCtorEq] at h
    split at h <;> cases h
    rename_i hid
    have hid := beq_iff_eq.mp hid
    subst hid
    exact ⟨by simp [lowerLcnfLetOp, checkNodeLinearity, checkSimpleOpLinearity], fun h => by omega⟩

/-- What the two checkers agree on for a list of nodes that takes token `tok` to `t`. -/
private def NodesLinear {R : Type} (tok t : Nat) (ns : List (RvsdgNode R)) : Prop :=
  tok ≤ t ∧ checkNodesLinearity (some ⟨tok⟩) ns = some (some ⟨t⟩) ∧
    (t = tok → checkNodesLinearity none ns = some none)

private theorem NodesLinear.nil {R : Type} (tok : Nat) : NodesLinear tok tok ([] : List (RvsdgNode R)) :=
  ⟨Nat.le_refl _, by simp [checkNodesLinearity], fun _ => by simp [checkNodesLinearity]⟩

private theorem NodesLinear.cons {R : Type} {tok mid t : Nat} {n : RvsdgNode R} {ns : List (RvsdgNode R)}
    (hle : tok ≤ mid) (h1 : checkNodeLinearity (some ⟨tok⟩) n = some (some ⟨mid⟩))
    (h2 : mid = tok → checkNodeLinearity none n = some none) (h : NodesLinear mid t ns) :
    NodesLinear tok t (n :: ns) := by
  obtain ⟨hle', ha, hb⟩ := h
  refine ⟨Nat.le_trans hle hle', by simp only [checkNodesLinearity, h1, ha], fun ht => ?_⟩
  simp only [checkNodesLinearity, h2 (by omega), hb (by omega)]

/-- A region built from such nodes with `blockTokens` as its tokens is accepted. -/
private theorem NodesLinear.region {R : Type} {tok t : Nat} {ns : List (RvsdgNode R)}
    (h : NodesLinear tok t ns) (n : Nat) (outs : List (PortRef R)) :
    checkRegionLinearity (.mk n (blockTokens tok (some t)).1 ns outs (blockTokens tok (some t)).2) = true := by
  obtain ⟨hle, ha, hb⟩ := h
  simp only [checkRegionLinearity, blockTokens]
  by_cases hlt : tok < t
  · simp [hlt, ha]
  · simp [hlt, hb (by omega)]

private theorem lowerThetaBodyNodes_linear {R : Type} [CommRingOps R] :
    ∀ (tb : LcnfThetaBody R) (varPorts : List (PortRef R)) (curIdx tok t : Nat),
      checkThetaBodyLinear tok tb = some t →
      NodesLinear tok t (lowerThetaBodyNodes varPorts curIdx tb).1
  | .yield _ _, _, _, tok, t, h => by
    simp only [checkThetaBodyLinear, Option.some.injEq] at h
    subst h
    exact .nil tok
  | .letValue v rest, varPorts, curIdx, tok, t, h => by
    simp only [checkThetaBodyLinear, bind, Option.bind] at h
    cases hv : checkLcnfLetLinear tok v with
    | none => rw [hv] at h; cases h
    | some mid =>
      rw [hv] at h
      have hn := lowerLcnfLetOp_linear varPorts hv
      cases v with
      | arg a =>
        have hm : mid = tok := by
          cases a <;> simp only [checkLcnfLetLinear, Option.some.injEq] at hv
          all_goals first
            | exact hv.symm
            | (split at hv <;> cases hv; rfl)
        subst hm
        exact lowerThetaBodyNodes_linear rest _ _ _ _ h
      | binOp _ _ _ | lutLookup _ _ | prim _ _ | stateRead _ _ | stateWrite _ _ _ =>
        exact .cons (checkLcnfLetLinear_le hv) hn.1 hn.2 (lowerThetaBodyNodes_linear rest _ _ _ _ h)

/-- A conditional over arms that all end at `t`. -/
private theorem gamma_linear {R : Type} {tok t : Nat} {arms : List (RvsdgRegion R)}
    (hle : tok ≤ t) (hne : arms = [] → t = tok)
    (hArms : ∀ r ∈ arms, r.stateIn = (blockTokens tok (some t)).1 ∧
      r.stateOut = (blockTokens tok (some t)).2 ∧ checkRegionLinearity r = true)
    (pred : PortRef R) (ins : List (PortRef R)) (outs : List Nat) :
    let n : RvsdgNode R :=
      .gamma pred ins (blockTokens tok (some t)).1 arms outs (blockTokens tok (some t)).2
    checkNodeLinearity (some ⟨tok⟩) n = some (some ⟨t⟩) ∧
      (t = tok → checkNodeLinearity none n = some none) := by
  by_cases hlt : tok < t
  · refine ⟨?_, fun h => by omega⟩
    simp only [blockTokens, hlt, ↓reduceIte] at hArms ⊢
    have hS : checkStatefulArms ⟨tok⟩ ⟨t⟩ arms = true := by
      clear hne
      induction arms with
      | nil => simp [checkStatefulArms]
      | cons r rs ih =>
        have hr := hArms r List.mem_cons_self
        simp [checkStatefulArms, hr.1, hr.2.1, hr.2.2,
          ih fun x hx => hArms x (List.mem_cons_of_mem _ hx)]
    have hE : arms.isEmpty = false := by
      cases arms with
      | nil => exact absurd (hne rfl) (by omega)
      | cons _ _ => rfl
    simp [checkNodeLinearity, hE, hlt, hS]
  · have ht : t = tok := by omega
    subst ht
    simp only [blockTokens, Nat.lt_irrefl, ↓reduceIte] at hArms ⊢
    have hS : checkStatelessArms arms = true := by
      clear hne
      induction arms with
      | nil => simp [checkStatelessArms]
      | cons r rs ih =>
        have hr := hArms r List.mem_cons_self
        simp [checkStatelessArms, hr.1, hr.2.1, hr.2.2,
          ih fun x hx => hArms x (List.mem_cons_of_mem _ hx)]
    simp [checkNodeLinearity, hS]

mutual
private theorem lowerLcnfNodes_linear {R : Type} [CommRingOps R] :
    ∀ (c : LcnfCode R) (varPorts : List (PortRef R)) (curIdx tok t : Nat),
      checkLcnfLinearState tok c = some t →
      NodesLinear tok t (lowerLcnfNodes varPorts curIdx tok c).1
  | .ret a, varPorts, curIdx, tok, t, h => by
    have ht : t = tok := by
      cases a <;> simp only [checkLcnfLinearState, Option.some.injEq] at h
      all_goals first
        | exact h.symm
        | (split at h <;> cases h; rfl)
    subst ht
    simp only [lowerLcnfNodes]
    exact .nil t
  | .letValue v body, varPorts, curIdx, tok, t, h => by
    simp only [checkLcnfLinearState, bind, Option.bind] at h
    cases hv : checkLcnfLetLinear tok v with
    | none => rw [hv] at h; cases h
    | some mid =>
      rw [hv] at h
      have hn := lowerLcnfLetOp_linear varPorts hv
      cases v with
      | arg a =>
        have hm : mid = tok := by
          cases a <;> simp only [checkLcnfLetLinear, Option.some.injEq] at hv
          all_goals first
            | exact hv.symm
            | (split at hv <;> cases hv; rfl)
        subst hm
        simp only [lowerLcnfNodes]
        exact lowerLcnfNodes_linear body _ _ _ _ h
      | binOp _ _ _ | lutLookup _ _ | prim _ _ | stateRead _ _ | stateWrite _ _ _ =>
        simp only [lowerLcnfNodes, nextToken, hv, Option.getD_some]
        exact .cons (checkLcnfLetLinear_le hv) hn.1 hn.2 (lowerLcnfNodes_linear body _ _ _ _ h)
  | .ifBool cond wf wt, varPorts, curIdx, tok, t, h => by
    have hBoth : checkLcnfLinearState tok wf = some t ∧ checkLcnfLinearState tok wt = some t := by
      rw [checkLcnfLinearState] at h
      cases h1 : checkLcnfLinearState tok wf <;> cases h2 : checkLcnfLinearState tok wt <;>
        rw [h1, h2] at h <;> simp only [reduceCtorEq] at h
      split at h <;> cases h
      rename_i he
      exact ⟨rfl, by rw [beq_iff_eq.mp he]⟩
    have hF := lowerLcnfSubregion_linear wf varPorts.length tok t hBoth.1
    have hT := lowerLcnfSubregion_linear wt varPorts.length tok t hBoth.2
    have hg := gamma_linear (arms := [lowerLcnfSubregion varPorts.length tok wf,
        lowerLcnfSubregion varPorts.length tok wt]) hF.1 (fun h => by cases h)
      (by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hF.2
        · rw [List.mem_singleton.mp hr]; exact hT.2)
      (lowerLcnfArg varPorts cond) varPorts [0]
    simp only [lowerLcnfNodes, hBoth.1]
    exact .cons hF.1 hg.1 hg.2 (.nil t)
  | .cases scrut arms, varPorts, curIdx, tok, t, h => by
    rw [checkLcnfLinearState] at h
    have hA := lowerLcnfArms_linear arms varPorts.length tok t h
    have hg := gamma_linear (arms := lowerLcnfArmRegions varPorts.length tok arms) hA.1 hA.2.1 hA.2.2
      (lowerLcnfArg varPorts scrut) varPorts [0]
    simp only [lowerLcnfNodes, h]
    exact .cons hA.1 hg.1 hg.2 (.nil t)
  | .jpLoop initArgs maxIter loopBody body, varPorts, curIdx, tok, t, h => by
    simp only [checkLcnfLinearState, bind, Option.bind] at h
    cases hb : checkThetaBodyLinear tok loopBody with
    | none => rw [hb] at h; cases h
    | some mid =>
      rw [hb] at h
      have hN := lowerThetaBodyNodes_linear loopBody
        ((List.range initArgs.length).map PortRef.input) 0 tok mid hb
      have hR := hN.region initArgs.length (lowerThetaBodyNodes
        ((List.range initArgs.length).map PortRef.input) 0 loopBody).2
      simp only [lowerLcnfNodes, hb, Option.getD_some]
      refine .cons hN.1 ?_ (fun ht => ?_) (lowerLcnfNodes_linear body _ _ _ _ h)
      · by_cases hlt : tok < mid
        · simp only [blockTokens, hlt, ↓reduceIte] at hR
          simp [checkNodeLinearity, lowerThetaRegion, hb, blockTokens, hlt, RvsdgRegion.stateIn,
            RvsdgRegion.stateOut, hR]
        · have ht : mid = tok := by have := hN.1; omega
          subst ht
          simp only [blockTokens, Nat.lt_irrefl, ↓reduceIte] at hR
          simp [checkNodeLinearity, lowerThetaRegion, hb, blockTokens, RvsdgRegion.stateIn,
            RvsdgRegion.stateOut, hR]
      · subst ht
        simp only [blockTokens, Nat.lt_irrefl, ↓reduceIte] at hR
        simp [checkNodeLinearity, lowerThetaRegion, hb, blockTokens, RvsdgRegion.stateIn,
          RvsdgRegion.stateOut, hR]
termination_by c => (sizeOf c, 0)
decreasing_by
  all_goals simp_wf; omega

private theorem lowerLcnfSubregion_linear {R : Type} [CommRingOps R] (c : LcnfCode R)
    (numVars tok t : Nat) (h : checkLcnfLinearState tok c = some t) :
    tok ≤ t ∧ (lowerLcnfSubregion numVars tok c).stateIn = (blockTokens tok (some t)).1 ∧
      (lowerLcnfSubregion numVars tok c).stateOut = (blockTokens tok (some t)).2 ∧
      checkRegionLinearity (lowerLcnfSubregion numVars tok c) = true := by
  have hN := lowerLcnfNodes_linear c ((List.range numVars).map PortRef.input) 0 tok t h
  simp only [lowerLcnfSubregion, h, RvsdgRegion.stateIn, RvsdgRegion.stateOut]
  exact ⟨hN.1, trivial, trivial, hN.region _ _⟩
termination_by (sizeOf c, 1)
decreasing_by simp_wf; omega

private theorem lowerLcnfArms_linear {R : Type} [CommRingOps R] :
    ∀ (arms : List (LcnfCode R)) (numVars tok t : Nat),
      checkLcnfArmsLinear tok arms = some t →
      tok ≤ t ∧ (lowerLcnfArmRegions numVars tok arms = [] → t = tok) ∧
      ∀ r ∈ lowerLcnfArmRegions numVars tok arms,
        r.stateIn = (blockTokens tok (some t)).1 ∧ r.stateOut = (blockTokens tok (some t)).2 ∧
          checkRegionLinearity r = true
  | [], numVars, tok, t, h => by
    simp only [checkLcnfArmsLinear, Option.some.injEq] at h
    subst h
    simp [lowerLcnfArmRegions]
  | c :: [], numVars, tok, t, h => by
    rw [checkLcnfArmsLinear] at h
    have hc := lowerLcnfSubregion_linear c numVars tok t h
    refine ⟨hc.1, by simp [lowerLcnfArmRegions], fun r hr => ?_⟩
    simp only [lowerLcnfArmRegions, List.mem_singleton] at hr
    subst hr
    exact hc.2
  | c :: c₂ :: cs, numVars, tok, t, h => by
    rw [checkLcnfArmsLinear] at h
    · cases h1 : checkLcnfLinearState tok c <;> cases h2 : checkLcnfArmsLinear tok (c₂ :: cs) <;>
        rw [h1, h2] at h <;> simp only [reduceCtorEq] at h
      split at h <;> cases h
      rename_i he
      have he := beq_iff_eq.mp he
      subst he
      have hc := lowerLcnfSubregion_linear c numVars tok _ h1
      have hs := lowerLcnfArms_linear (c₂ :: cs) numVars tok _ h2
      refine ⟨hc.1, by simp [lowerLcnfArmRegions], fun r hr => ?_⟩
      rw [lowerLcnfArmRegions] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hc.2
      · exact hs.2.2 r hr
    · simp
termination_by arms => (sizeOf arms, 0)
decreasing_by
  all_goals simp_wf; omega
end

/-- Code the token checker accepts from `tok` lowers to a region the region checker accepts, so its
state bus balances (`checkRegionLinearity_balanced`). -/
theorem lowerLcnfToRvsdg_linear {R : Type} [CommRingOps R] (numParams : Nat) (c : LcnfCode R)
    {tok t : Nat} (h : checkLcnfLinearState tok c = some t) :
    checkRegionLinearity (lowerLcnfToRvsdg numParams c tok) = true :=
  (lowerLcnfSubregion_linear c numParams tok t h).2.2.2

#assert_std_axioms lowerLcnfToRvsdg_nodes_length evalLcnf_eq_evalRvsdg lowerLcnfToRvsdg_linear

end Dsig.Compiler
