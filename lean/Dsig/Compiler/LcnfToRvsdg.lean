import Dsig.Compiler.Rvsdg
import Dsig.Compiler.SlottedEgraph
import Dsig.Tooth

/-! # `Dsig.Compiler.LcnfToRvsdg` — Structured `LCNF` Frontend Bridge to `RvsdgRegion`

Lowers structured Lean Compiler Normal Form (`LcnfCode`, modeled directly after `Obend.Lower.LCNF`)
into `RvsdgRegion` with exact quantitative and control-flow preservation:
1. **Quantitative Parameter & Binding Erasure (`LcnfQty.zero`)**:
   - `.zero`-quantity erased proof/type bindings (`LcnfLetVal.erased` / `LcnfArg.erased`) emit
     **`0` nodes and `0` physical wires** in the lowered `RvsdgRegion` (`PortRef.erased`).
2. **Single-Threaded Linear State Conservation (`LcnfQty.one`)**:
   - `checkLcnfLinearState` statically verifies single-threaded `.stateTok` consumption across
     `stateRead`, `stateWrite`, `ifBool`, and `cases`, lowering `.stateTok` directly to `StatePort`.
3. **Structured Control Flow Without `PC`/`JUMP` Columns (`ifBool`, `cases`, tail-recursive `jpLoop`)**:
   - `letValue` -> SSA dataflow / LUT / state node,
   - `ifBool` / `cases` -> predicated `RvsdgNode.gamma` SESE region mux,
   - `tailLoop` (`jpDecl` + tail `jmp`) -> tail-controlled `RvsdgNode.theta` loop region!
4. **Master Simulation Theorem (`evalLcnf_eq_evalRvsdg`)**:
   - Exact value + linear-store simulation `evalLcnf env varVals st code = evalRegion ...`!
-/
namespace Dsig.Compiler

open Dsig.Piop
open CommRingOps LawfulCommRing

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-! ## 1. Structured `LCNF` AST, Quantities & Linear State Checker -/

/-- Quantitative usage grade in LCNF (`Obend.Lower.LCNF.LcnfQuantity`):
* `.zero`: compile-time type / `Prop` proof (`0` runtime wires),
* `.one`: linear single-threaded state token (`StatePort`),
* `.many`: unrestricted computational value. -/
inductive LcnfQty where
  | zero
  | one
  | many
  deriving DecidableEq, Repr, Inhabited

/-- Atomic LCNF argument (`bvar` de Bruijn variable, ring constant, `.zero` erased, `.one` stateTok). -/
inductive LcnfArg (R : Type) where
  | bvar (idx : Nat)
  | const (val : R)
  | erased
  | stateTok (id : Nat)
  deriving DecidableEq, Repr

/-- Primitive binary ring/comparison ops in LCNF. -/
inductive LcnfBinOp where
  | add
  | sub
  | mul
  | eqZero
  deriving DecidableEq, Repr

/-- ANF `letValue` right-hand side in LCNF. -/
inductive LcnfLetVal (R : Type) where
  | arg (a : LcnfArg R)
  | binOp (op : LcnfBinOp) (lhs rhs : LcnfArg R)
  | lutLookup (tableId : Nat) (idx : LcnfArg R)
  | stateRead (tok : LcnfArg R) (addr : LcnfArg R)
  | stateWrite (tok : LcnfArg R) (addr val : LcnfArg R)
  deriving DecidableEq, Repr

/-- Body of a tail-recursive LCNF join-point loop (`jpDecl` + conditional `jmp`):
    executes ANF `letValue` bindings (including `stateRead`/`stateWrite` and LUT lookups) and yields
    `(contFlag, nextLoopArgs)`. -/
inductive LcnfThetaBody (R : Type) where
  | yield (cont : LcnfArg R) (nextVars : List (LcnfArg R))
  | letValue (val : LcnfLetVal R) (rest : LcnfThetaBody R)
  deriving Repr

/-- Structured LCNF code block (`letValue`, `ifBool`, multi-arm `cases`, tail-recursive `jpLoop`, `ret`). -/
inductive LcnfCode (R : Type) where
  | ret (a : LcnfArg R)
  | letValue (val : LcnfLetVal R) (body : LcnfCode R)
  | ifBool (cond : LcnfArg R) (whenFalse whenTrue : LcnfCode R)
  | cases (scrut : LcnfArg R) (arms : List (LcnfCode R))
  | jpLoop (initArgs : List (LcnfArg R)) (maxIter : Nat)
      (loopBody : LcnfThetaBody R) (body : LcnfCode R)
  deriving Repr

/-- Static `.one`-quantity linear state-token checker (`checkLcnfLinearState`), matching `Obend`:
    verifies single-threaded consumption and branch agreement on outgoing token IDs. -/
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
    let _ ← checkThetaBodyLinear tokId loopBody
    checkLcnfLinearState tokId body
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

/-! ## 2. Operational Semantics of `LcnfCode` (`evalLcnf`) & Lowering to `RvsdgRegion` (`lowerLcnfToRvsdg`) -/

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
    evalLcnf env (finalVals[0]?.getD zero :: varVals) st' body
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

/-- Lower an atomic `LcnfArg` under `varPorts`: `.erased` lowers to `.erased` (`0` physical wires!). -/
def lowerLcnfArg {R : Type} (varPorts : List (PortRef R)) : LcnfArg R → PortRef R
  | .bvar idx => varPorts[idx]?.getD .erased
  | .const v => .const v
  | .erased => .erased
  | .stateTok _ => .erased

/-- Lower a non-copy `LcnfLetVal` into a primitive `RvsdgNode.simple`. -/
def lowerLcnfLetOp {R : Type} [CommRingOps R] (varPorts : List (PortRef R)) : LcnfLetVal R → RvsdgNode R
  | .arg a => .simple (.scale one (lowerLcnfArg varPorts a)) none
  | .binOp .add a b => .simple (.add (lowerLcnfArg varPorts a) (lowerLcnfArg varPorts b)) none
  | .binOp .sub a b => .simple (.sub (lowerLcnfArg varPorts a) (lowerLcnfArg varPorts b)) none
  | .binOp .mul a b => .simple (.mul (lowerLcnfArg varPorts a) (lowerLcnfArg varPorts b)) none
  | .binOp .eqZero a _ => .simple (.eqZero (lowerLcnfArg varPorts a)) none
  | .lutLookup tid i => .simple (.lutQuery tid (lowerLcnfArg varPorts i)) none
  | .stateRead (.stateTok id) addr =>
    .simple (.stateRead ⟨id⟩ (lowerLcnfArg varPorts addr)) (some ⟨id + 1⟩)
  | .stateRead _ addr =>
    .simple (.stateRead ⟨0⟩ (lowerLcnfArg varPorts addr)) none
  | .stateWrite (.stateTok id) addr val =>
    .simple (.stateWrite ⟨id⟩ (lowerLcnfArg varPorts addr) (lowerLcnfArg varPorts val)) (some ⟨id + 1⟩)
  | .stateWrite _ addr val =>
    .simple (.stateWrite ⟨0⟩ (lowerLcnfArg varPorts addr) (lowerLcnfArg varPorts val)) none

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

def lowerThetaRegion {R : Type} [CommRingOps R] (numLoopVars : Nat) (tb : LcnfThetaBody R) : RvsdgRegion R :=
  let initPorts := (List.range numLoopVars).map PortRef.input
  let (ns, outs) := lowerThetaBodyNodes initPorts 0 tb
  .mk numLoopVars none ns outs none

mutual
/-- Lower `LcnfCode` into SSA `RvsdgNode`s + output `PortRef`.
    Note: `.letValue (.arg .erased) body` emits **`0` nodes** and binds `.erased` (`0` wires)! -/
def lowerLcnfNodes {R : Type} [CommRingOps R] (varPorts : List (PortRef R)) (curIdx : Nat) :
    LcnfCode R → List (RvsdgNode R) × PortRef R
  | .ret a => ([], lowerLcnfArg varPorts a)
  | .letValue (.arg a) body =>
    lowerLcnfNodes (lowerLcnfArg varPorts a :: varPorts) curIdx body
  | .letValue v body =>
    let n := lowerLcnfLetOp varPorts v
    let (ns, out) := lowerLcnfNodes (.node curIdx :: varPorts) (curIdx + 1) body
    (n :: ns, out)
  | .ifBool cond wf wt =>
    let armF := lowerLcnfSubregion varPorts.length wf
    let armT := lowerLcnfSubregion varPorts.length wt
    ([.gamma (lowerLcnfArg varPorts cond) varPorts none [armF, armT] 0 none], .node curIdx)
  | .cases scrut arms =>
    let armRegs := lowerLcnfArmRegions varPorts.length arms
    ([.gamma (lowerLcnfArg varPorts scrut) varPorts none armRegs 0 none], .node curIdx)
  | .jpLoop initArgs maxIter loopBody body =>
    let initPorts := initArgs.map (lowerLcnfArg varPorts)
    let thetaReg := lowerThetaRegion initArgs.length loopBody
    let thetaNode : RvsdgNode R := .theta initPorts none maxIter thetaReg 0 none
    let (ns, out) := lowerLcnfNodes (.node curIdx :: varPorts) (curIdx + 1) body
    (thetaNode :: ns, out)
termination_by c => (sizeOf c, 0)
decreasing_by
  all_goals simp_wf; omega

def lowerLcnfSubregion {R : Type} [CommRingOps R] (numVars : Nat) (c : LcnfCode R) : RvsdgRegion R :=
  let initPorts := (List.range numVars).map PortRef.input
  let (ns, out) := lowerLcnfNodes initPorts 0 c
  .mk numVars none ns [out] none
termination_by (sizeOf c, 1)
decreasing_by simp_wf; omega

def lowerLcnfArmRegions {R : Type} [CommRingOps R] (numVars : Nat) : List (LcnfCode R) → List (RvsdgRegion R)
  | [] => []
  | c :: cs => lowerLcnfSubregion numVars c :: lowerLcnfArmRegions numVars cs
termination_by arms => (sizeOf arms, 0)
decreasing_by
  all_goals simp_wf; omega
end

/-- Top-level structured `LCNF ~> RvsdgRegion` compiler (`lowerLcnfToRvsdg`). -/
def lowerLcnfToRvsdg {R : Type} [CommRingOps R] (numParams : Nat) (c : LcnfCode R) : RvsdgRegion R :=
  lowerLcnfSubregion numParams c

/-! ## 3. Quantitative `.zero` Erasure Proof & SSA Simulation Lemmas -/

/-- `.zero`-quantity erased bindings emit `0` RVSDG nodes (`lcnf_zero_erased_zero_nodes`). -/
theorem lcnf_zero_erased_zero_nodes {R : Type} [CommRingOps R] (numParams : Nat) (body : LcnfCode R) :
    (lowerLcnfToRvsdg numParams (.letValue (.arg .erased) body)).nodes.length =
      (lowerLcnfNodes (.erased :: (List.range numParams).map PortRef.input) 0 body).1.length := by
  simp [lowerLcnfToRvsdg, lowerLcnfSubregion, lowerLcnfNodes, lowerLcnfArg, RvsdgRegion.nodes]

theorem lcnf_erased_ret_zero_nodes {R : Type} [CommRingOps R] (numParams : Nat) :
    (lowerLcnfToRvsdg (R := R) numParams (.letValue (.arg .erased) (.ret (.bvar 0)))).nodes = [] ∧
    (lowerLcnfToRvsdg (R := R) numParams (.letValue (.arg .erased) (.ret (.bvar 0)))).outputs = [.erased] := by
  simp [lowerLcnfToRvsdg, lowerLcnfSubregion, lowerLcnfNodes, lowerLcnfArg,
    RvsdgRegion.nodes, RvsdgRegion.outputs]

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

private theorem evalNodes_grow {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (inVals : List R) :
    ∀ (ns : List (RvsdgNode R)) (nodeVals : List R) (st : LinStore R),
      ∃ extra : List R,
        (evalNodes env inVals ns nodeVals st).1 = nodeVals ++ extra ∧
        extra.length = ns.length
  | [], nodeVals, st => ⟨[], by simp [evalNodes], rfl⟩
  | n :: ns, nodeVals, st => by
    let res := evalNode env inVals nodeVals st n
    obtain ⟨extra, heq, hlen⟩ := evalNodes_grow env inVals ns (nodeVals ++ [res.1]) res.2
    refine ⟨res.1 :: extra, ?_, by simp [hlen]⟩
    simp only [evalNodes, res]
    rw [heq, List.append_assoc]; rfl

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
    evalNode env inVals nodeVals st (lowerLcnfLetOp varPorts v) = evalLcnfLet env varVals st v := by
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
  | stateRead tok addr =>
    cases tok <;>
      simp [lowerLcnfLetOp, evalNode, evalSimpleOp, evalLcnfLet, lowerLcnfArg_eval hEnv addr]
  | stateWrite tok addr val =>
    cases tok <;>
      simp [lowerLcnfLetOp, evalNode, evalSimpleOp, evalLcnfLet,
        lowerLcnfArg_eval hEnv addr, lowerLcnfArg_eval hEnv val]

/-! ## 4. Master `LCNF ~> RvsdgRegion` Simulation Theorem (`evalLcnf_eq_evalRvsdg`) -/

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
    | binOp op a b | lutLookup a b | stateRead a b | stateWrite a b _ =>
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

/-- Well-formedness check that a tail-recursive `LcnfThetaBody` yields `N` loop-carried arguments
    and every `LcnfCode.jpLoop` matches its `initArgs.length`. -/
def thetaBodyHasArity {R : Type} (N : Nat) : LcnfThetaBody R → Bool
  | .yield _ nexts => decide (nexts.length = N)
  | .letValue _ rest => thetaBodyHasArity N rest

mutual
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

private theorem runLcnfLoop_sim {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) {N : Nat} (tb : LcnfThetaBody R) (hAr : thetaBodyHasArity N tb = true) :
    ∀ (k : Nat) (curVals : List R) (st : LinStore R),
      curVals.length = N →
      evalThetaSteps env (lowerThetaRegion N tb) k curVals st =
        runLcnfLoop env tb k curVals st
  | 0, _, _, _ => by simp [evalThetaSteps, runLcnfLoop]
  | k + 1, curVals, st, hLen => by
    have hInitEnv : ((List.range N).map PortRef.input).map (evalPortRef curVals []) = curVals := by
      rw [← hLen]; exact initPorts_eval curVals []
    have hSim := lowerThetaBodyNodes_sim env curVals tb ((List.range N).map PortRef.input)
      [] curVals st hInitEnv (initPorts_bounded N 0)
    let stepL := evalThetaBodyLcnf env curVals st tb
    have hReg : evalRegion env (lowerThetaRegion N tb) curVals st =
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
      exact runLcnfLoop_sim env tb hAr k stepL.1.2 stepL.2 hNextLen

mutual
private theorem lowerLcnfNodes_sim {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) (inVals : List R) :
    ∀ (c : LcnfCode R) (varPorts : List (PortRef R)) (nodeVals varVals : List R) (st : LinStore R),
      c.wf = true →
      varPorts.map (evalPortRef inVals nodeVals) = varVals →
      (∀ p ∈ varPorts, PortBounded nodeVals.length p) →
      let (ns, out) := lowerLcnfNodes varPorts nodeVals.length c
      let (nv', st') := evalNodes env inVals ns nodeVals st
      (evalPortRef inVals nv' out, st') = evalLcnf env varVals st c ∧
      PortBounded nv'.length out
  | .ret a, varPorts, nodeVals, varVals, st, _, hEnv, hBnd => by
    simp [lowerLcnfNodes, evalNodes, evalLcnf, lowerLcnfArg_eval hEnv a,
      lowerLcnfArg_bounded hBnd a]
  | .letValue (.arg a) body, varPorts, nodeVals, varVals, st, hWf, hEnv, hBnd => by
    simp only [LcnfCode.wf] at hWf
    have hEnv' : (lowerLcnfArg varPorts a :: varPorts).map (evalPortRef inVals nodeVals) =
        evalLcnfArg varVals a :: varVals := by simp [lowerLcnfArg_eval hEnv a, hEnv]
    have hBnd' : ∀ p ∈ lowerLcnfArg varPorts a :: varPorts, PortBounded nodeVals.length p := by
      intro p hp; rcases List.mem_cons.mp hp with rfl | hm
      · exact lowerLcnfArg_bounded hBnd a
      · exact hBnd p hm
    simpa [lowerLcnfNodes, evalLcnf, evalLcnfLet] using
      lowerLcnfNodes_sim env inVals body (lowerLcnfArg varPorts a :: varPorts)
        nodeVals (evalLcnfArg varVals a :: varVals) st hWf hEnv' hBnd'
  | .letValue v body, varPorts, nodeVals, varVals, st, hWf, hEnv, hBnd => by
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
        lowerLcnfNodes_sim env inVals body _ nodeVals _ st hWf hEnv' hBnd'
    | binOp op a b | lutLookup a b | stateRead a b | stateWrite a b _ =>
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
      have ih := lowerLcnfNodes_sim env inVals body (.node nodeVals.length :: varPorts)
        nv₁ (step.1 :: varVals) step.2 hWf hEnv₁ hBnd₁
      rw [hLen₁] at ih
      subst hv
      simpa [lowerLcnfNodes, evalNodes, hStep, step, nv₁, evalLcnf] using ih
  | .ifBool cond wf wt, varPorts, nodeVals, varVals, st, hWf, hEnv, _ => by
    simp only [LcnfCode.wf, Bool.and_eq_true] at hWf
    have hLen : varPorts.length = varVals.length := by rw [← hEnv, List.length_map]
    have hSimF := lowerLcnfSubregion_sim env wf varVals st hWf.1
    have hSimT := lowerLcnfSubregion_sim env wt varVals st hWf.2
    have hCond := lowerLcnfArg_eval hEnv cond
    simp only [lowerLcnfNodes, hLen, evalNodes, evalNode, hEnv, hCond, evalLcnf]
    cases hSel : env.valToIndex (evalLcnfArg varVals cond) with
    | zero =>
      simp [evalGammaArm, hSimF, evalPortRef, PortBounded]
    | succ k =>
      cases k <;> simp [evalGammaArm, hSimT, evalPortRef, PortBounded]
  | .cases scrut arms, varPorts, nodeVals, varVals, st, hWf, hEnv, _ => by
    simp only [LcnfCode.wf] at hWf
    have hLen : varPorts.length = varVals.length := by rw [← hEnv, List.length_map]
    have hScrut := lowerLcnfArg_eval hEnv scrut
    have hArm := lowerLcnfArms_sim env (env.valToIndex (evalLcnfArg varVals scrut)) varVals st arms hWf
    simp only [lowerLcnfNodes, hLen, evalNodes, evalNode, hEnv, hScrut, evalLcnf]
    rcases hRes : evalLcnfArm env (env.valToIndex (evalLcnfArg varVals scrut)) varVals st arms with ⟨rv, rst⟩
    rw [hRes] at hArm
    cases hGa : evalGammaArm env (env.valToIndex (evalLcnfArg varVals scrut)) varVals st
        (lowerLcnfArmRegions varVals.length arms) with
    | mk gOuts gst =>
      rw [hGa] at hArm
      simp [hArm.1, hArm.2, evalPortRef, PortBounded]
  | .jpLoop initArgs maxIter loopBody body, varPorts, nodeVals, varVals, st, hWf, hEnv, hBnd => by
    simp only [LcnfCode.wf, Bool.and_eq_true] at hWf
    have hInitMap : (initArgs.map (lowerLcnfArg varPorts)).map (evalPortRef inVals nodeVals) =
        initArgs.map (evalLcnfArg varVals) := by
      rw [List.map_map]
      exact List.map_congr_left fun a _ => lowerLcnfArg_eval hEnv a
    let initVals := initArgs.map (evalLcnfArg varVals)
    have hInitLen : initVals.length = initArgs.length := by simp [initVals]
    have hLoop := runLcnfLoop_sim env loopBody hWf.1 maxIter initVals st hInitLen
    let loopRes := runLcnfLoop env loopBody maxIter initVals st
    let v0 := loopRes.1[0]?.getD zero
    let nv₁ := nodeVals ++ [v0]
    have hLen₁ : nv₁.length = nodeVals.length + 1 := by simp [nv₁]
    have hEnv₁ : (PortRef.node nodeVals.length :: varPorts).map (evalPortRef inVals nv₁) =
        v0 :: varVals := by
      have hHead : evalPortRef inVals nv₁ (.node nodeVals.length) = v0 := by simp [nv₁, evalPortRef]
      have hTail : varPorts.map (evalPortRef inVals nv₁) = varVals := by
        rw [← hEnv]
        exact List.map_congr_left fun p hp => evalPortRef_append_right inVals nodeVals [v0] (hBnd p hp)
      simp [hHead, hTail]
    have hBnd₁ : ∀ p ∈ (PortRef.node nodeVals.length :: varPorts), PortBounded nv₁.length p := by
      intro p hp; rcases List.mem_cons.mp hp with rfl | hm
      · dsimp [PortBounded]; omega
      · exact portBounded_mono (by omega) (hBnd p hm)
    have ih := lowerLcnfNodes_sim env inVals body (.node nodeVals.length :: varPorts)
      nv₁ (v0 :: varVals) loopRes.2 hWf.2 hEnv₁ hBnd₁
    rw [hLen₁] at ih
    simpa [lowerLcnfNodes, evalNodes, evalNode, hInitMap, initVals, hLoop, loopRes, v0, nv₁, evalLcnf] using ih
termination_by c _ _ _ _ _ _ _ => (sizeOf c, 0)
decreasing_by
  all_goals simp_wf; omega

private theorem lowerLcnfSubregion_sim {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) (c : LcnfCode R) (varVals : List R) (st : LinStore R)
    (hWf : c.wf = true) :
    evalRegion env (lowerLcnfSubregion varVals.length c) varVals st =
      let (v, st') := evalLcnf env varVals st c
      ([v], st') := by
  have hSim := lowerLcnfNodes_sim env varVals c
    ((List.range varVals.length).map PortRef.input) [] varVals st
    hWf (initPorts_eval varVals []) (initPorts_bounded varVals.length 0)
  simp only [lowerLcnfSubregion]
  rcases hL : lowerLcnfNodes ((List.range varVals.length).map PortRef.input) 0 c with ⟨ns, out⟩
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
    (env : RvsdgEnv R) :
    ∀ (k : Nat) (varVals : List R) (st : LinStore R) (arms : List (LcnfCode R)),
      lcnfArmsWf arms = true →
      let (gOuts, gst) := evalGammaArm env k varVals st (lowerLcnfArmRegions varVals.length arms)
      let (lv, lst) := evalLcnfArm env k varVals st arms
      gOuts[0]?.getD zero = lv ∧ gst = lst
  | _, _, _, [], _ => by simp [lowerLcnfArmRegions, evalGammaArm, evalLcnfArm]
  | 0, varVals, st, c :: cs, hWf => by
    simp only [lcnfArmsWf, Bool.and_eq_true] at hWf
    simp [lowerLcnfArmRegions, evalGammaArm, evalLcnfArm,
      lowerLcnfSubregion_sim env c varVals st hWf.1]
  | _ + 1, varVals, st, c :: [], hWf => by
    simp only [lcnfArmsWf, Bool.and_eq_true] at hWf
    simp [lowerLcnfArmRegions, evalGammaArm, evalLcnfArm,
      lowerLcnfSubregion_sim env c varVals st hWf.1]
  | k + 1, varVals, st, c :: c₂ :: cs, hWf => by
    rw [lcnfArmsWf] at hWf
    have hTail : lcnfArmsWf (c₂ :: cs) = true := (Bool.and_eq_true _ _).mp hWf |>.2
    simpa [lowerLcnfArmRegions, evalGammaArm, evalLcnfArm] using
      lowerLcnfArms_sim env k varVals st (c₂ :: cs) hTail
termination_by _ _ _ arms _ => (sizeOf arms, 0)
decreasing_by
  all_goals simp_wf; omega
end

/-- **Master `LCNF ~> RvsdgRegion` Simulation Theorem (`evalLcnf_eq_evalRvsdg`)**:
    For every well-formed structured `LcnfCode` block (covering ANF `letValue`, `.zero` erasure,
    `.one` linear state reads/writes, `ifBool`/`cases` `γ`-muxes, and tail-recursive `jpLoop` `θ`-loops),
    evaluating `lowerLcnfToRvsdg` on `(varVals, st)` simulates `evalLcnf` identically! -/
theorem evalLcnf_eq_evalRvsdg {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) (c : LcnfCode R) (varVals : List R) (st : LinStore R)
    (hWf : c.wf = true) :
    evalRegion env (lowerLcnfToRvsdg varVals.length c) varVals st =
      let (v, st') := evalLcnf env varVals st c
      ([v], st') :=
  lowerLcnfSubregion_sim env c varVals st hWf

end Dsig.Compiler
