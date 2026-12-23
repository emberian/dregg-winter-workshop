import Dsig.Piop.Core
import Dsig.Piop.Ir
import Dsig.Category.HypergraphOptic
import Dsig.Category.OpenPiop
import Dsig.Tactics.StdAxioms

/-! # Structured regions with state tokens

A Regionalized Value-State Dependence Graph: a region is a list of nodes in evaluation order over any
`CommRingOps R`. A node is a simple operation, a conditional over regions (`gamma`) or a
tail-controlled loop (`theta`). A node yields a list of values, so a conditional with several results
runs its arm once.

* `evalRegion` is the meaning: output values and the final key-value store.
* State operations are ordered by `StatePort` tokens. `checkRegionLinearity` checks that each token is
  consumed once, and `checkRegionLinearity_balanced` says the region's token bus then balances.
* `theta_rank_descent_stabilizes`: a loop whose continuing steps decrease a rank is not cut off by a
  budget above that rank.
* Acyclic linear regions also compile to an `AdjointOptic` through `OpenHypergraph`, with forward
  value and transpose (`rvsdgRegion_to_openHypergraph_sound`). The optic is a function; nothing here
  counts or commits witness columns.
-/
namespace Dsig.Compiler

open Dsig.Piop
open Dsig.Category
open CommRingOps LawfulCommRing

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-! ## 1. Ports, state tokens and simple operations -/

/-- How often a port may be used: `.zero` for erased types and proofs, `.one` for a state token,
`.many` for a value. -/
inductive WireQty where
  | zero
  | one
  | many
  deriving DecidableEq, Repr, Inhabited

/-- A state token: the state after `id` transitions. -/
structure StatePort where
  id : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A value read inside a region. `.input i` is the region's argument `i`. `.node i` is value `i` of
the list the earlier nodes have produced, each node appending its `RvsdgNode.numOuts` values. `.erased`
stands for an erased argument and reads as `zero`; an index out of range also reads as `zero`. -/
inductive PortRef (R : Type) where
  | input (idx : Nat)
  | node (idx : Nat)
  | const (val : R)
  | erased
  deriving DecidableEq, Repr

/-- The tables, the coprocessors, and the reading of a ring element as a branch selector or address. -/
structure RvsdgEnv (R : Type) [CommRingOps R] where
  lutLookup : Nat → R → R := fun _ _ => zero
  coprocEval : Nat → List R → R := fun _ _ => zero
  valToIndex : R → Nat := fun _ => 0

/-- The key-value store that state operations read and write. -/
abbrev LinStore (R : Type) := List (Nat × R)

def readLinStore {R : Type} [CommRingOps R] (st : LinStore R) (addr : Nat) : R :=
  match st.find? (fun p => p.1 == addr) with
  | some (_, v) => v
  | none => zero

def writeLinStore {R : Type} (st : LinStore R) (addr : Nat) (val : R) : LinStore R :=
  (addr, val) :: st.filter (fun p => p.1 != addr)

/-- Operations without subregions. `eqZero` returns `one` or `zero`; `bitAnd` and `bitXor` act on the
`valToIndex` readings; `stateRead` and `stateWrite` consume the token `tokIn`. -/
inductive RvsdgOp (R : Type) where
  | const (val : R)
  | add (lhs rhs : PortRef R)
  | sub (lhs rhs : PortRef R)
  | mul (lhs rhs : PortRef R)
  | scale (coeff : R) (src : PortRef R)
  | eqZero (src : PortRef R)
  | bitAnd (lhs rhs : PortRef R)
  | bitXor (lhs rhs : PortRef R)
  | lutQuery (tableId : Nat) (idx : PortRef R)
  | coprocCall (coprocId : Nat) (args : List (PortRef R))
  | stateRead (tokIn : StatePort) (addr : PortRef R)
  | stateWrite (tokIn : StatePort) (addr val : PortRef R)
  deriving DecidableEq, Repr

/-! ## 2. Regions and nodes -/

mutual
/-- A region with `numInputs` value arguments. `nodes` are in evaluation order, `outputs` are read
after the last one. `stateIn` and `stateOut` are the first and last state tokens, `none` for a region
that touches no state. -/
inductive RvsdgRegion (R : Type) where
  | mk
    (numInputs : Nat)
    (stateIn : Option StatePort)
    (nodes : List (RvsdgNode R))
    (outputs : List (PortRef R))
    (stateOut : Option StatePort)
  deriving Repr

/-- A node. `outIdxs` lists which results of the chosen arm, or of the finished loop, the node yields.

* `gamma` evaluates the arm at index `valToIndex pred`, the last arm when the index is past the end.
* `theta` runs `body` on the loop variables, at most `maxIter` times. `body` returns
  `cont :: next variables` and the loop repeats while `valToIndex cont ≠ 0`. -/
inductive RvsdgNode (R : Type) where
  | simple (op : RvsdgOp R) (stateOut : Option StatePort := none)
  | gamma
      (pred : PortRef R)
      (inputs : List (PortRef R))
      (stateIn : Option StatePort)
      (arms : List (RvsdgRegion R))
      (outIdxs : List Nat := [0])
      (stateOut : Option StatePort := none)
  | theta
      (initInputs : List (PortRef R))
      (stateIn : Option StatePort)
      (maxIter : Nat)
      (body : RvsdgRegion R)
      (outIdxs : List Nat := [0])
      (stateOut : Option StatePort := none)
  deriving Repr
end

/-- The number of values a node appends. -/
def RvsdgNode.numOuts {R : Type} : RvsdgNode R → Nat
  | .simple _ _ => 1
  | .gamma _ _ _ _ outIdxs _ | .theta _ _ _ _ outIdxs _ => outIdxs.length

/-! ## 3. Evaluation -/

/-- The entries of `vals` at the positions `idxs`, `zero` where there is none. -/
def selectVals {R : Type} [CommRingOps R] (idxs : List Nat) (vals : List R) : List R :=
  idxs.map (fun j => vals[j]?.getD zero)

def RvsdgRegion.numInputs {R : Type} : RvsdgRegion R → Nat
  | .mk n _ _ _ _ => n

def RvsdgRegion.stateIn {R : Type} : RvsdgRegion R → Option StatePort
  | .mk _ s _ _ _ => s

def RvsdgRegion.nodes {R : Type} : RvsdgRegion R → List (RvsdgNode R)
  | .mk _ _ ns _ _ => ns

def RvsdgRegion.outputs {R : Type} : RvsdgRegion R → List (PortRef R)
  | .mk _ _ _ outs _ => outs

def RvsdgRegion.stateOut {R : Type} : RvsdgRegion R → Option StatePort
  | .mk _ _ _ _ so => so

def evalPortRef {R : Type} [CommRingOps R] (inVals nodeVals : List R) : PortRef R → R
  | .input idx => inVals[idx]?.getD zero
  | .node idx => nodeVals[idx]?.getD zero
  | .const val => val
  | .erased => zero

def evalSimpleOp {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (inVals nodeVals : List R) (st : LinStore R) :
    RvsdgOp R → R × LinStore R
  | .const v => (v, st)
  | .add a b => (add (evalPortRef inVals nodeVals a) (evalPortRef inVals nodeVals b), st)
  | .sub a b => (sub (evalPortRef inVals nodeVals a) (evalPortRef inVals nodeVals b), st)
  | .mul a b => (mul (evalPortRef inVals nodeVals a) (evalPortRef inVals nodeVals b), st)
  | .scale c a => (mul c (evalPortRef inVals nodeVals a), st)
  | .eqZero a => (if evalPortRef inVals nodeVals a = zero then one else zero, st)
  | .bitAnd a b =>
    let va := env.valToIndex (evalPortRef inVals nodeVals a)
    let vb := env.valToIndex (evalPortRef inVals nodeVals b)
    (natToRing (Nat.land va vb), st)
  | .bitXor a b =>
    let va := env.valToIndex (evalPortRef inVals nodeVals a)
    let vb := env.valToIndex (evalPortRef inVals nodeVals b)
    (natToRing (Nat.xor va vb), st)
  | .lutQuery tid idx => (env.lutLookup tid (evalPortRef inVals nodeVals idx), st)
  | .coprocCall cid args => (env.coprocEval cid (args.map (evalPortRef inVals nodeVals)), st)
  | .stateRead _ addr =>
    let a := env.valToIndex (evalPortRef inVals nodeVals addr)
    (readLinStore st a, st)
  | .stateWrite _ addr val =>
    let a := env.valToIndex (evalPortRef inVals nodeVals addr)
    let v := evalPortRef inVals nodeVals val
    (v, writeLinStore st a v)

mutual
/-- The outputs of a region on `inVals` from store `st`, and the store it leaves. -/
def evalRegion {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) : RvsdgRegion R → List R → LinStore R → List R × LinStore R
  | .mk _ _ ns outs _, inVals, st =>
    let (nodeVals, st') := evalNodes env inVals ns [] st
    (outs.map (evalPortRef inVals nodeVals), st')
termination_by r => (sizeOf r, 0)
decreasing_by simp_wf; omega

/-- Run the nodes in order, appending each node's values to `nodeVals`. -/
def evalNodes {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (inVals : List R) :
    List (RvsdgNode R) → List R → LinStore R → List R × LinStore R
  | [], nodeVals, st => (nodeVals, st)
  | n :: ns, nodeVals, st =>
    let (vs, st') := evalNode env inVals nodeVals st n
    evalNodes env inVals ns (nodeVals ++ vs) st'
termination_by ns => (sizeOf ns, 0)
decreasing_by
  all_goals simp_wf; omega

/-- The values a node yields, `numOuts` of them, and the store after it. -/
def evalNode {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (inVals nodeVals : List R) (st : LinStore R) :
    RvsdgNode R → List R × LinStore R
  | .simple op _ =>
    let (v, st') := evalSimpleOp env inVals nodeVals st op
    ([v], st')
  | .gamma pred inputs _ arms outIdxs _ =>
    let sel := env.valToIndex (evalPortRef inVals nodeVals pred)
    let armIn := inputs.map (evalPortRef inVals nodeVals)
    let (armOuts, st') := evalGammaArm env sel armIn st arms
    (selectVals outIdxs armOuts, st')
  | .theta initInputs _ maxIter body outIdxs _ =>
    let initVals := initInputs.map (evalPortRef inVals nodeVals)
    let (finalVals, st') := evalThetaSteps env body maxIter initVals st
    (selectVals outIdxs finalVals, st')
termination_by n => (sizeOf n, 0)
decreasing_by
  all_goals simp_wf; omega

/-- Evaluate the arm with the given index, the last one when the index is past the end. -/
def evalGammaArm {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) : Nat → List R → LinStore R → List (RvsdgRegion R) → List R × LinStore R
  | _, _, st, [] => ([], st)
  | 0, armIn, st, r :: _ => evalRegion env r armIn st
  | _ + 1, armIn, st, r :: [] => evalRegion env r armIn st
  | k + 1, armIn, st, _ :: rs => evalGammaArm env k armIn st rs
termination_by _ _ _ arms => (sizeOf arms, 0)
decreasing_by
  all_goals simp_wf; omega

/-- Run a loop body at most the given number of times, stopping when it returns a zero flag. -/
def evalThetaSteps {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (body : RvsdgRegion R) :
    Nat → List R → LinStore R → List R × LinStore R
  | 0, curVals, st => (curVals, st)
  | k + 1, curVals, st =>
    let (outs, st') := evalRegion env body curVals st
    let cont := outs[0]?.getD zero
    let nextVals := outs.drop 1
    if env.valToIndex cont == 0 then (nextVals, st')
    else evalThetaSteps env body k nextVals st'
termination_by k => (sizeOf body, k + 1)
decreasing_by
  all_goals simp_wf; omega
end

/-- One node's values: as many as `numOuts` says. -/
theorem evalNode_length {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (inVals nodeVals : List R) (st : LinStore R) (n : RvsdgNode R) :
    (evalNode env inVals nodeVals st n).1.length = n.numOuts := by
  cases n <;> simp [evalNode, RvsdgNode.numOuts, selectVals]

/-- If every step that asks to continue decreases `rankOf`, a loop entered at rank at most `r` gives
the same values and store under every budget `M ≥ r + 1`: it stops by its own flag. -/
theorem theta_rank_descent_stabilizes {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (body : RvsdgRegion R) (rankOf : List R → Nat)
    (hDesc : ∀ vals st,
      env.valToIndex ((evalRegion env body vals st).1[0]?.getD zero) ≠ 0 →
      rankOf ((evalRegion env body vals st).1.drop 1) < rankOf vals) :
    ∀ (r : Nat) (vals : List R) (st : LinStore R) (M : Nat),
      rankOf vals ≤ r → r + 1 ≤ M →
      evalThetaSteps env body M vals st = evalThetaSteps env body (r + 1) vals st := by
  intro r
  induction r with
  | zero =>
    intro vals st M hr hM
    cases M with
    | zero => omega
    | succ m =>
      rw [evalThetaSteps, evalThetaSteps]
      let res := evalRegion env body vals st
      by_cases hCont : env.valToIndex (res.1[0]?.getD zero) = 0
      · simp [res, hCont]
      · exfalso
        have hlt := hDesc vals st hCont
        omega
  | succ r ih =>
    intro vals st M hr hM
    cases M with
    | zero => omega
    | succ m =>
      rw [evalThetaSteps, evalThetaSteps]
      by_cases hCont : env.valToIndex ((evalRegion env body vals st).1[0]?.getD zero) = 0
      · simp [hCont]
      · have hlt : rankOf ((evalRegion env body vals st).1.drop 1) ≤ r := by
          have hd := hDesc vals st hCont
          omega
        have hb : (env.valToIndex ((evalRegion env body vals st).1[0]?.getD zero) == 0) = false :=
          beq_eq_false_iff_ne.mpr hCont
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact ih ((evalRegion env body vals st).1.drop 1) (evalRegion env body vals st).2 m hlt (by omega)

/-- `theta_rank_descent_stabilizes` with each decrease of the rank shown by an accepted `W`-bit
`checkBeforeBound` witness. -/
theorem theta_beforeBound_witness_terminates {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (body : RvsdgRegion R) (rankOf : List R → Nat) (W : Nat)
    (bitsOf : List R → LinStore R → List Fp61)
    (hBefore : ∀ vals st,
      env.valToIndex ((evalRegion env body vals st).1[0]?.getD zero) ≠ 0 →
      checkBeforeBound ⟨rankOf ((evalRegion env body vals st).1.drop 1), rankOf vals, W⟩ (bitsOf vals st) = true)
    (vals : List R) (st : LinStore R) (M : Nat) (hM : rankOf vals + 1 ≤ M) :
    evalThetaSteps env body M vals st =
      evalThetaSteps env body (rankOf vals + 1) vals st :=
  theta_rank_descent_stabilizes env body rankOf
    (fun v s hc => checkBeforeBound_sound (hBefore v s hc))
    (rankOf vals) vals st M (Nat.le_refl _) hM

/-! ## 4. State tokens are used once, and the state bus balances -/

/-- The live token after a simple operation, or `none` if it breaks the discipline: a state operation
must consume the live token and produce the next one; any other operation carries no token. -/
def checkSimpleOpLinearity {R : Type} (liveTok : Option StatePort)
    (op : RvsdgOp R) (stateOut : Option StatePort) : Option (Option StatePort) :=
  match op with
  | .stateRead tokIn _ | .stateWrite tokIn _ _ =>
    match liveTok, stateOut with
    | some cur, some nxt =>
      if cur == tokIn && nxt.id == tokIn.id + 1 then some (some nxt) else none
    | _, _ => none
  | _ =>
    match stateOut with
    | none => some liveTok
    | some _ => none

mutual
/-- The nodes of a region consume and produce state tokens in one chain from `stateIn` to `stateOut`,
in its subregions as well. -/
def checkRegionLinearity {R : Type} : RvsdgRegion R → Bool
  | .mk _ stateIn ns _ stateOut =>
    match checkNodesLinearity stateIn ns with
    | some finalTok => finalTok == stateOut
    | none => false
termination_by r => (sizeOf r, 0)
decreasing_by simp_wf; omega

def checkNodesLinearity {R : Type} (liveTok : Option StatePort) :
    List (RvsdgNode R) → Option (Option StatePort)
  | [] => some liveTok
  | n :: ns =>
    match checkNodeLinearity liveTok n with
    | some nxtTok => checkNodesLinearity nxtTok ns
    | none => none
termination_by ns => (sizeOf ns, 0)
decreasing_by
  all_goals simp_wf; omega

def checkNodeLinearity {R : Type} (liveTok : Option StatePort) :
    RvsdgNode R → Option (Option StatePort)
  | .simple op stateOut => checkSimpleOpLinearity liveTok op stateOut
  | .gamma _ _ stateIn arms _ stateOut =>
    match stateIn, stateOut with
    | none, none =>
      if checkStatelessArms arms then some liveTok else none
    | some tokIn, some tokOut =>
      if liveTok == some tokIn && !arms.isEmpty && decide (tokIn.id < tokOut.id) &&
         checkStatefulArms tokIn tokOut arms then
        some (some tokOut)
      else
        none
    | _, _ => none
  | .theta _ stateIn _ body _ stateOut =>
    match stateIn, stateOut with
    | none, none =>
      if body.stateIn.isNone && body.stateOut.isNone && checkRegionLinearity body then
        some liveTok
      else
        none
    | some tokIn, some tokOut =>
      if liveTok == some tokIn && decide (tokIn.id < tokOut.id) &&
         body.stateIn == some tokIn && body.stateOut.isSome && checkRegionLinearity body then
        some (some tokOut)
      else
        none
    | _, _ => none
termination_by n => (sizeOf n, 0)
decreasing_by
  all_goals simp_wf; omega

def checkStatelessArms {R : Type} : List (RvsdgRegion R) → Bool
  | [] => true
  | r :: rs =>
    r.stateIn.isNone && r.stateOut.isNone && checkRegionLinearity r && checkStatelessArms rs
termination_by arms => (sizeOf arms, 0)
decreasing_by
  all_goals simp_wf; omega

/-- Every arm of a stateful conditional starts at `tokIn` and ends at `tokOut`. -/
def checkStatefulArms {R : Type} (tokIn tokOut : StatePort) : List (RvsdgRegion R) → Bool
  | [] => true
  | r :: rs =>
    (r.stateIn == some tokIn) && (r.stateOut == some tokOut) &&
    checkRegionLinearity r && checkStatefulArms tokIn tokOut rs
termination_by arms => (sizeOf arms, 0)
decreasing_by
  all_goals simp_wf; omega
end

/-- A node's interactions on the state bus: it demands the token it consumes and supplies the one it
produces. A conditional or loop is one transition here; its body has its own bus. -/
def stateNodeBus {R : Type} : RvsdgNode R → Boundary
  | .simple (.stateRead tokIn _) (some tokOut)
  | .simple (.stateWrite tokIn _ _) (some tokOut)
  | .gamma _ _ (some tokIn) _ _ (some tokOut)
  | .theta _ (some tokIn) _ _ _ (some tokOut) =>
    [.query (Fp61.ofNat tokIn.id), .table (Fp61.ofNat tokOut.id) 1]
  | _ => []

/-- The state bus of a region: the entry token is supplied, the exit token demanded, and each node
adds `stateNodeBus`. -/
def regionStateBoundary {R : Type} (reg : RvsdgRegion R) : Boundary :=
  let entrySupply : Boundary := match reg.stateIn with
    | some t => [.table (Fp61.ofNat t.id) 1]
    | none => []
  let exitDemand : Boundary := match reg.stateOut with
    | some t => [.query (Fp61.ofNat t.id)]
    | none => []
  entrySupply ++ (reg.nodes.foldr (fun n acc => stateNodeBus n ++ acc) []) ++ exitDemand

private theorem balance_query (k a : Fp61) (es : Boundary) :
    balance k (.query a :: es) = (if k = a then 1 else 0) + balance k es := by
  by_cases h : k = a
  · subst h
    simp [balance, mass, BusInteraction.key, BusInteraction.demand, BusInteraction.supply]
    omega
  · simp [balance, mass, BusInteraction.key, h]

private theorem balance_supply (k a : Fp61) (es : Boundary) :
    balance k (.table a 1 :: es) = balance k es - (if k = a then 1 else 0) := by
  by_cases h : k = a
  · subst h
    simp [balance, mass, BusInteraction.key, BusInteraction.demand, BusInteraction.supply]
    omega
  · simp [balance, mass, BusInteraction.key, h]

private theorem balance_nil (k : Fp61) : balance k [] = 0 := rfl

/-- What a live token contributes at key `k`. -/
private def tokenAt (k : Fp61) : Option StatePort → Int
  | some t => if k = Fp61.ofNat t.id then 1 else 0
  | none => 0

private theorem stateNodeBus_balance {R : Type} (k : Fp61) (tok tok' : Option StatePort)
    (n : RvsdgNode R) (h : checkNodeLinearity tok n = some tok') :
    balance k (stateNodeBus n) = tokenAt k tok - tokenAt k tok' := by
  cases n with
  | simple op stOut =>
    cases op with
    | stateRead _ _ | stateWrite _ _ _ =>
      cases tok <;> cases stOut <;>
        simp only [checkNodeLinearity, checkSimpleOpLinearity, reduceCtorEq] at h
      split at h <;> cases h
      rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [stateNodeBus, balance_query, balance_supply, balance_nil, tokenAt, hc.1]
      omega
    | _ =>
      cases stOut <;> simp only [checkNodeLinearity, checkSimpleOpLinearity, reduceCtorEq] at h
      cases h
      simp only [stateNodeBus, balance_nil]
      omega
  | gamma _ _ stIn _ _ stOut =>
    cases stIn <;> cases stOut <;> simp only [checkNodeLinearity, reduceCtorEq] at h <;>
      split at h <;> cases h
    · simp only [stateNodeBus, balance_nil]; omega
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [stateNodeBus, balance_query, balance_supply, balance_nil, tokenAt, hc.1.1.1]; omega
  | theta _ stIn _ _ _ stOut =>
    cases stIn <;> cases stOut <;> simp only [checkNodeLinearity, reduceCtorEq] at h <;>
      split at h <;> cases h
    · simp only [stateNodeBus, balance_nil]; omega
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [stateNodeBus, balance_query, balance_supply, balance_nil, tokenAt, hc.1.1.1.1]; omega

private theorem nodesBus_balance {R : Type} (k : Fp61) :
    ∀ (ns : List (RvsdgNode R)) (tok tok' : Option StatePort),
      checkNodesLinearity tok ns = some tok' →
      balance k (ns.foldr (fun n acc => stateNodeBus n ++ acc) []) = tokenAt k tok - tokenAt k tok'
  | [], tok, tok', h => by
    simp only [checkNodesLinearity, Option.some.injEq] at h
    subst h
    show (0 : Int) = _
    omega
  | n :: ns, tok, tok', h => by
    simp only [checkNodesLinearity] at h
    cases hn : checkNodeLinearity tok n with
    | none => rw [hn] at h; cases h
    | some t =>
      rw [hn] at h
      rw [List.foldr_cons, balance_append, stateNodeBus_balance k tok t n hn,
        nodesBus_balance k ns t tok' h]
      omega

/-- A region that passes the linearity check has a balanced state bus: at every key, demand equals
supply. The converse fails, since the bus records only token numbers modulo the field order and does
not look inside subregions. -/
theorem checkRegionLinearity_balanced {R : Type} (reg : RvsdgRegion R)
    (h : checkRegionLinearity reg = true) (k : Fp61) : balance k (regionStateBoundary reg) = 0 := by
  obtain ⟨numIn, stIn, ns, outs, stOut⟩ := reg
  simp only [checkRegionLinearity] at h
  cases hn : checkNodesLinearity stIn ns with
  | none => rw [hn] at h; cases h
  | some tok =>
    rw [hn] at h
    have ht : tok = stOut := beq_iff_eq.mp h
    subst ht
    simp only [regionStateBoundary, RvsdgRegion.stateIn, RvsdgRegion.stateOut, RvsdgRegion.nodes,
      balance_append, nodesBus_balance k ns stIn tok hn]
    cases stIn <;> cases tok <;>
      simp only [balance_query, balance_supply, balance_nil, tokenAt] <;> omega

/-- Two writes that both consume token 0 fail the check and unbalance the bus; chained as
`0 → 1 → 2` they pass both. -/
example :
    let forkedReg : RvsdgRegion Fp61 :=
      .mk 2 (some ⟨0⟩)
        [ .simple (.stateWrite ⟨0⟩ (.const Fp61.zero) (.input 0)) (some ⟨1⟩)
        , .simple (.stateWrite ⟨0⟩ (.const Fp61.one) (.input 1)) (some ⟨2⟩) ]
        [.node 1] (some ⟨2⟩)
    let linearReg : RvsdgRegion Fp61 :=
      .mk 2 (some ⟨0⟩)
        [ .simple (.stateWrite ⟨0⟩ (.const Fp61.zero) (.input 0)) (some ⟨1⟩)
        , .simple (.stateWrite ⟨1⟩ (.const Fp61.one) (.input 1)) (some ⟨2⟩) ]
        [.node 1] (some ⟨2⟩)
    let poles := [Fp61.ofNat 0, Fp61.ofNat 1, Fp61.ofNat 2]
    let samples := [Fp61.ofNat 10, Fp61.ofNat 11, Fp61.ofNat 12]
    checkRegionLinearity forkedReg = false ∧
    checkBoundary poles samples (regionStateBoundary forkedReg) = false ∧
    checkRegionLinearity linearReg = true ∧
    checkBoundary poles samples (regionStateBoundary linearReg) = true := by
  dsimp only
  simp only [checkRegionLinearity, checkNodesLinearity, checkNodeLinearity, checkSimpleOpLinearity]
  decide

/-- A conditional whose arms end at different tokens fails the check, and so does a read that reuses
the token the conditional consumed. With equal arms and a read of the new token it passes. -/
example :
    let armExit1 : RvsdgRegion Fp61 :=
      .mk 1 (some ⟨0⟩) [.simple (.stateWrite ⟨0⟩ (.const Fp61.zero) (.input 0)) (some ⟨1⟩)]
        [.node 0] (some ⟨1⟩)
    let armExit2 : RvsdgRegion Fp61 :=
      .mk 1 (some ⟨0⟩)
        [ .simple (.stateWrite ⟨0⟩ (.const Fp61.zero) (.input 0)) (some ⟨1⟩)
        , .simple (.stateWrite ⟨1⟩ (.const Fp61.one) (.input 0)) (some ⟨2⟩) ]
        [.node 1] (some ⟨2⟩)
    let unmuxedGammaReg : RvsdgRegion Fp61 :=
      .mk 2 (some ⟨0⟩)
        [.gamma (.input 0) [.input 1] (some ⟨0⟩) [armExit1, armExit2] [0] (some ⟨1⟩)]
        [.node 0] (some ⟨1⟩)
    let postGammaReuseReg : RvsdgRegion Fp61 :=
      .mk 2 (some ⟨0⟩)
        [ .gamma (.input 0) [.input 1] (some ⟨0⟩) [armExit1, armExit1] [0] (some ⟨1⟩)
        , .simple (.stateRead ⟨0⟩ (.const Fp61.zero)) (some ⟨1⟩) ]
        [.node 1] (some ⟨1⟩)
    let validGammaStateReg : RvsdgRegion Fp61 :=
      .mk 2 (some ⟨0⟩)
        [ .gamma (.input 0) [.input 1] (some ⟨0⟩) [armExit1, armExit1] [0] (some ⟨1⟩)
        , .simple (.stateRead ⟨1⟩ (.const Fp61.zero)) (some ⟨2⟩) ]
        [.node 1] (some ⟨2⟩)
    checkRegionLinearity unmuxedGammaReg = false ∧
    checkRegionLinearity postGammaReuseReg = false ∧
    checkRegionLinearity validGammaStateReg = true := by
  dsimp only
  simp only [checkRegionLinearity, checkNodesLinearity, checkNodeLinearity,
    checkSimpleOpLinearity, checkStatefulArms]
  decide

/-- A stateful conditional with two results: the chosen arm runs once, so it writes once, and the
following node reads both results. -/
example :
    let env : RvsdgEnv Fp61 := { valToIndex := Fp61.val }
    let arm : Fp61 → RvsdgRegion Fp61 := fun c =>
      .mk 1 (some ⟨0⟩)
        [ .simple (.stateRead ⟨0⟩ (.const Fp61.zero)) (some ⟨1⟩)
        , .simple (.stateWrite ⟨1⟩ (.const Fp61.zero) (.const c)) (some ⟨2⟩) ]
        [.node 0, .node 1] (some ⟨2⟩)
    let reg : RvsdgRegion Fp61 :=
      .mk 2 (some ⟨0⟩)
        [ .gamma (.input 0) [.input 1] (some ⟨0⟩) [arm (Fp61.ofNat 10), arm (Fp61.ofNat 20)] [0, 1]
            (some ⟨2⟩)
        , .simple (.add (.node 0) (.node 1)) ]
        [.node 2] (some ⟨2⟩)
    checkRegionLinearity reg = true ∧
    evalRegion env reg [Fp61.one, Fp61.zero] [(0, Fp61.ofNat 5)] =
      ([Fp61.ofNat 25], [(0, Fp61.ofNat 20)]) := by
  dsimp only
  simp only [checkRegionLinearity, checkNodesLinearity, checkNodeLinearity, checkSimpleOpLinearity,
    checkStatefulArms, evalRegion, evalNodes, evalNode, evalSimpleOp, evalPortRef]
  rw [show Fp61.val (([Fp61.one, Fp61.zero] : List Fp61)[0]?.getD zero) = 0 + 1 from by decide]
  simp only [evalGammaArm, evalRegion, evalNodes, evalNode, evalSimpleOp, evalPortRef]
  decide

/-- One field element for a token and the value it carries: `epoch + 1024 * value`. -/
def packStateTuple (epoch : StatePort) (val : Fp61) : Fp61 :=
  Fp61.add (Fp61.ofNat epoch.id) (Fp61.mul (Fp61.ofNat 1024) val)

private theorem packStateTuple_inj (t : StatePort) {a b : Fp61}
    (h : packStateTuple t a = packStateTuple t b) : a = b := by
  have h1 : mul (Fp61.ofNat 1024) a = mul (Fp61.ofNat 1024) b := add_left_cancel h
  have h2 := congrArg (mul (Fp61.ofNat 2285594403076571137)) h1
  rw [← mul_assoc, ← mul_assoc,
    show mul (Fp61.ofNat 2285594403076571137) (Fp61.ofNat 1024) = (one : Fp61) by decide, one_mul, one_mul] at h2
  exact h2

/-- The state bus of a two-armed conditional with selector `sel`, 0 or 1: the arm for 0 enters with
multiplicity `1 - sel` and the arm for 1 with `sel`, so only the arm that runs consumes `tokIn` and
supplies its value under `tokOut`. -/
def predicatedGammaWriteBus (sel : Nat) (tokIn tokOut : StatePort)
    (vInit vFalse vTrue vReadOut : Fp61) : Boundary :=
  let mFalse := 1 - sel
  let mTrue := sel
  let entry : Boundary := [.table (packStateTuple tokIn vInit) 1]
  let falseArm : Boundary := if mFalse == 0 then [] else
    [.query (packStateTuple tokIn vInit), .table (packStateTuple tokOut vFalse) mFalse]
  let trueArm : Boundary := if mTrue == 0 then [] else
    [.query (packStateTuple tokIn vInit), .table (packStateTuple tokOut vTrue) mTrue]
  let exit : Boundary := [.query (packStateTuple tokOut vReadOut)]
  entry ++ falseArm ++ trueArm ++ exit

/-- The bus balances exactly when the value read after the conditional is the one the arm that ran
wrote, for every token and value. -/
theorem predicatedGammaWriteBus_balanced_iff (sel : Bool) (tokIn tokOut : StatePort)
    (vInit vFalse vTrue vReadOut : Fp61) :
    (∀ k, balance k (predicatedGammaWriteBus sel.toNat tokIn tokOut vInit vFalse vTrue vReadOut) = 0) ↔
      vReadOut = if sel then vTrue else vFalse := by
  have key : ∀ (a b c : Fp61),
      (∀ k, balance k [.table a 1, .query a, .table b 1, .query c] = 0) ↔ c = b := by
    intro a b c
    have hBal : ∀ k, balance k [.table a 1, .query a, .table b 1, .query c] =
        (if k = c then 1 else 0) - (if k = b then 1 else 0) := by
      intro k
      simp only [balance_query, balance_supply, balance_nil]
      omega
    constructor
    · intro h
      have hc := h c
      rw [hBal] at hc
      by_cases hb : c = b
      · exact hb
      · simp [hb] at hc
    · rintro rfl k
      rw [hBal]
      omega
  cases sel
  · exact (key _ _ _).trans ⟨packStateTuple_inj tokOut, fun h => h ▸ rfl⟩
  · exact (key _ _ _).trans ⟨packStateTuple_inj tokOut, fun h => h ▸ rfl⟩

/-- The bus with both arms at multiplicity 1 whatever the selector. It consumes `tokIn` twice, so it
does not describe a conditional; the example below shows it unbalanced. -/
def eagerUnpredicatedGammaWriteBus (tokIn tokOut : StatePort)
    (vInit vFalse vTrue vReadOut : Fp61) : Boundary :=
  [ .table (packStateTuple tokIn vInit) 1
  , .query (packStateTuple tokIn vInit)
  , .table (packStateTuple tokOut vFalse) 1
  , .query (packStateTuple tokIn vInit)
  , .table (packStateTuple tokOut vTrue) 1
  , .query (packStateTuple tokOut vReadOut) ]

example :
    balance (packStateTuple ⟨0⟩ (Fp61.ofNat 7))
      (eagerUnpredicatedGammaWriteBus ⟨0⟩ ⟨1⟩ (Fp61.ofNat 7) (Fp61.ofNat 11) (Fp61.ofNat 99)
        (Fp61.ofNat 11)) = 1 := by
  decide

/-! ## 5. Quadratic splines

`compileOneProverSplineRegion` reads the interval's coefficients and knot from public tables at `x`,
so one party must hold `x`. When `x` is shared among three parties the evaluation uses distributed
comparison keys instead: a dealer knows the mask `r`, the two evaluators open `x + r`, and the dealer
must not see `x + r`, since subtracting `r` gives `x`. `checkSpdzMac` is the evaluators' check on
the opened result. -/

/-- Table numbers and contents of a piecewise quadratic: coefficients and knot of the interval of `x`. -/
structure SplineTables (R : Type) where
  c0TblId   : Nat := 0
  c1TblId   : Nat := 1
  c2TblId   : Nat := 2
  knotTblId : Nat := 3
  c0Of      : R → R
  c1Of      : R → R
  c2Of      : R → R
  knotOf    : R → R

def mkSplineEnv {R : Type} [CommRingOps R] (spec : SplineTables R) : RvsdgEnv R where
  lutLookup := fun tid x =>
    if tid == spec.c0TblId then spec.c0Of x
    else if tid == spec.c1TblId then spec.c1Of x
    else if tid == spec.c2TblId then spec.c2Of x
    else if tid == spec.knotTblId then spec.knotOf x
    else zero

/-- `c0(x) + c1(x) * (x - knot(x)) + c2(x) * (x - knot(x))²`: four table reads and six ring operations. -/
def compileOneProverSplineRegion (R : Type) (c0Id c1Id c2Id knotId : Nat) : RvsdgRegion R :=
  .mk 1 none
    [ .simple (.lutQuery c0Id (.input 0))
    , .simple (.lutQuery c1Id (.input 0))
    , .simple (.lutQuery c2Id (.input 0))
    , .simple (.lutQuery knotId (.input 0))
    , .simple (.sub (.input 0) (.node 3))
    , .simple (.mul (.node 1) (.node 4))
    , .simple (.mul (.node 4) (.node 4))
    , .simple (.mul (.node 2) (.node 6))
    , .simple (.add (.node 0) (.node 5))
    , .simple (.add (.node 8) (.node 7)) ]
    [.node 9] none

/-- The spline region computes the quadratic, when the tables carry the numbers 0 to 3. -/
theorem oneProverSplineRegion_eval_exact {R : Type} [LawfulCommRing R] [DecidableEq R]
    (spec : SplineTables R) (x : R)
    (hIds : spec.c0TblId = 0 ∧ spec.c1TblId = 1 ∧ spec.c2TblId = 2 ∧ spec.knotTblId = 3) :
    let delta := sub x (spec.knotOf x)
    (evalRegion (mkSplineEnv spec) (compileOneProverSplineRegion R 0 1 2 3) [x] []).1 =
      [add (add (spec.c0Of x) (mul (spec.c1Of x) delta))
           (mul (spec.c2Of x) (mul delta delta))] := by
  rcases hIds with ⟨h0, h1, h2, h3⟩
  simp [compileOneProverSplineRegion, evalRegion, evalNodes, evalNode, evalSimpleOp,
    evalPortRef, mkSplineEnv, h0, h1, h2, h3]

/-- The authentication check on additive shares: the tag shares sum to `α` times the value. -/
def checkSpdzMac {R : Type} [CommRingOps R] [DecidableEq R]
    (α y₀ y₁ m₀ m₁ : R) : Bool :=
  decide (add m₀ m₁ = mul α (add y₀ y₁))

/-- If the check accepts `y₀, y₁` with tag shares `m₀, m₁`, it accepts the value moved by `δ` with the
same tag shares exactly when `α * δ = 0`; in a field with `α ≠ 0`, only when nothing moved. An
adversary that may also move the tag must guess `α * δ`, which is not treated here. -/
theorem checkSpdzMac_shift_iff {R : Type} [LawfulCommRing R] [DecidableEq R]
    (α y₀ y₁ m₀ m₁ δ : R) (h : checkSpdzMac α y₀ y₁ m₀ m₁ = true) :
    checkSpdzMac α (add y₀ δ) y₁ m₀ m₁ = true ↔ mul α δ = zero := by
  simp only [checkSpdzMac, decide_eq_true_eq] at h ⊢
  rw [h, show add (add y₀ δ) y₁ = add (add y₀ y₁) δ by rw [add_assoc, add_comm δ, ← add_assoc],
    left_distrib α (add y₀ y₁) δ]
  constructor
  · intro h1
    exact (add_left_cancel ((add_zero _).trans h1)).symm
  · intro h1
    rw [h1, add_zero]

/-! ## 6. Acyclic linear regions as open hypergraphs and adjoint optics -/

/-- A linear operation over the `W` values computed so far. -/
inductive LinearRvsdgOp (R : Type) (W : Nat) where
  | zeroConst
  | scale (c : R) (src : Fin W)
  | add (lhs rhs : Fin W)
  | sub (lhs rhs : Fin W)

def evalLinearOp {R : Type} [CommRingOps R] {W : Nat}
    (w : Vec R W) : LinearRvsdgOp R W → R
  | .zeroConst => zero
  | .scale c u => mul c (w u)
  | .add u v => add (w u) (w v)
  | .sub u v => sub (w u) (w v)

def snocVec {R : Type} {W : Nat} (w : Vec R W) (val : R) : Vec R (W + 1) :=
  appendVec w (fun _ : Fin 1 => val)

/-- One layer that copies `W` values and appends `α₁ * w₀[s₁] + α₂ * w₀[s₂]`. Wire 0 is never
injected and reads zero, wires `1 .. W` are the inputs, wires `1 + W .. 2W + 1` the outputs. -/
def twoTermExtendHypergraph {R : Type} [CommRingOps R] (W : Nat)
    (s₁ : Fin (1 + W)) (α₁ : R) (s₂ : Fin (1 + W)) (α₂ : R) :
    OpenHypergraph R ((1 + W) + (W + 1)) (W + 2) W (W + 1) where
  inPort := fun i => ⟨1 + i.1, by omega⟩
  outPort := fun j => ⟨(1 + W) + j.1, by omega⟩
  s := fun e =>
    if h : e.1 < W then ⟨1 + e.1, by omega⟩
    else if e.1 = W then ⟨s₁.1, by omega⟩
    else ⟨s₂.1, by omega⟩
  t := fun e =>
    if h : e.1 < W then ⟨(1 + W) + e.1, by omega⟩
    else ⟨(1 + W) + W, by omega⟩
  weight := fun e =>
    if e.1 < W then one
    else if e.1 = W then α₁
    else α₂

/-- A linear operation as one such layer. -/
def linearOpToOpenHypergraph {R : Type} [CommRingOps R] {W : Nat} :
    LinearRvsdgOp R W → OpenHypergraph R ((1 + W) + (W + 1)) (W + 2) W (W + 1)
  | .zeroConst => twoTermExtendHypergraph W ⟨0, by omega⟩ zero ⟨0, by omega⟩ zero
  | .scale c u => twoTermExtendHypergraph W ⟨1 + u.1, by omega⟩ c ⟨0, by omega⟩ zero
  | .add u v => twoTermExtendHypergraph W ⟨1 + u.1, by omega⟩ one ⟨1 + v.1, by omega⟩ one
  | .sub u v => twoTermExtendHypergraph W ⟨1 + u.1, by omega⟩ one ⟨1 + v.1, by omega⟩ (neg one)

private theorem inject_twoTerm_zero {R : Type} [LawfulCommRing R] (W : Nat) (w : Vec R W) :
    injectInputs (fun i : Fin W => (⟨1 + i.1, by omega⟩ : Fin ((1 + W) + (W + 1)))) w ⟨0, by omega⟩ = zero := by
  unfold injectInputs
  rw [finSum_congr (g := fun _ => zero)]
  · exact finSum_zero W
  · intro i
    have hne : (⟨1 + i.1, by omega⟩ : Fin ((1 + W) + (W + 1))) ≠ ⟨0, by omega⟩ :=
      fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp only [hne, ↓reduceIte]

private theorem inject_twoTerm_port {R : Type} [LawfulCommRing R] (W : Nat) (w : Vec R W) (u : Fin W) :
    injectInputs (fun i : Fin W => (⟨1 + i.1, by omega⟩ : Fin ((1 + W) + (W + 1)))) w ⟨1 + u.1, by omega⟩ = w u := by
  unfold injectInputs
  rw [finSum_congr (g := fun i : Fin W => if i = u then w u else zero)]
  · exact finSum_ite_eq W u (w u)
  · intro i
    by_cases hiu : i = u
    · subst hiu; simp
    · have hne : (⟨1 + i.1, by omega⟩ : Fin ((1 + W) + (W + 1))) ≠ ⟨1 + u.1, by omega⟩ :=
        fun h => hiu (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      simp [hiu, hne]

private theorem evalFwd_twoTermExtend {R : Type} [LawfulCommRing R] (W : Nat)
    (s₁ : Fin (1 + W)) (α₁ : R) (s₂ : Fin (1 + W)) (α₂ : R) (w : Vec R W) :
    evalFwd 1 (twoTermExtendHypergraph W s₁ α₁ s₂ α₂) w =
      snocVec w (add
        (mul α₁ (injectInputs (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).inPort w ⟨s₁.1, by omega⟩))
        (mul α₂ (injectInputs (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).inPort w ⟨s₂.1, by omega⟩))) := by
  funext j
  change stepHyperedges (twoTermExtendHypergraph W s₁ α₁ s₂ α₂)
    (injectInputs (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).inPort w)
    ((twoTermExtendHypergraph W s₁ α₁ s₂ α₂).outPort j) = _
  unfold stepHyperedges
  rw [finSum_succ_last (W + 1), finSum_succ_last W]
  have hNotWLt : ¬ (W < W) := by omega
  have hNotW1Lt : ¬ (W + 1 < W) := by omega
  have hW1NeW : W + 1 ≠ W := by omega
  by_cases hj : j.1 < W
  · have hLast1 : (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).t ⟨W, by omega⟩ ≠
        (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).outPort j := fun h => by
      have hv := congrArg Fin.val h
      simp only [twoTermExtendHypergraph, hNotWLt, ↓reduceDIte] at hv
      omega
    have hLast2 : (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).t ⟨W + 1, by omega⟩ ≠
        (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).outPort j := fun h => by
      have hv := congrArg Fin.val h
      simp only [twoTermExtendHypergraph, hNotW1Lt, ↓reduceDIte] at hv
      omega
    simp only [hLast1, hLast2, ↓reduceIte, add_zero]
    rw [finSum_congr (g := fun i : Fin W => if i = ⟨j.1, hj⟩ then w ⟨j.1, hj⟩ else zero)]
    · rw [finSum_ite_eq W ⟨j.1, hj⟩]
      simp [snocVec, appendVec, hj]
    · intro i
      have hiLt : i.1 < W := i.2
      by_cases hij : i = ⟨j.1, hj⟩
      · have hijVal : i.1 = j.1 := congrArg Fin.val hij
        have htEq : (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).t ⟨i.1, by omega⟩ =
            (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).outPort j := by
          apply Fin.ext
          dsimp [twoTermExtendHypergraph]
          rw [dite_eq_left hiLt]
          dsimp
          omega
        have hwEq : (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).weight ⟨i.1, by omega⟩ = one := by
          simp only [twoTermExtendHypergraph, hiLt, ↓reduceIte]
        have hsEq : (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).s ⟨i.1, by omega⟩ = ⟨1 + i.1, by omega⟩ := by
          apply Fin.ext
          dsimp [twoTermExtendHypergraph]
          rw [dite_eq_left hiLt]
        rw [ite_eq_left htEq, ite_eq_left hij, hwEq, hsEq, one_mul]
        have hPort := inject_twoTerm_port W w i
        simpa only [twoTermExtendHypergraph, hij] using hPort
      · have hijNe : i.1 ≠ j.1 := fun heq => hij (Fin.ext heq)
        have htNe : (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).t ⟨i.1, by omega⟩ ≠
            (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).outPort j := fun h => by
          have hv := congrArg Fin.val h
          dsimp [twoTermExtendHypergraph] at hv
          rw [dite_eq_left hiLt] at hv
          dsimp at hv
          omega
        simp only [htNe, hij, ↓reduceIte]
  · have hjEq : j.1 = W := by omega
    have hInitZero : (finSum W fun i : Fin W =>
        if (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).t ⟨i.1, by omega⟩ =
           (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).outPort j then
          mul ((twoTermExtendHypergraph W s₁ α₁ s₂ α₂).weight ⟨i.1, by omega⟩)
              (injectInputs (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).inPort w
                ((twoTermExtendHypergraph W s₁ α₁ s₂ α₂).s ⟨i.1, by omega⟩))
        else zero) = zero := by
      rw [finSum_congr (g := fun _ => zero)]
      · exact finSum_zero W
      · intro i
        have hiLt : i.1 < W := i.2
        have htNe : (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).t ⟨i.1, by omega⟩ ≠
            (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).outPort j := fun h => by
          have hv := congrArg Fin.val h
          dsimp [twoTermExtendHypergraph] at hv
          rw [dite_eq_left hiLt] at hv
          dsimp at hv
          omega
        simp only [htNe, ↓reduceIte]
    have htW : (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).t ⟨W, by omega⟩ =
        (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).outPort j := by
      apply Fin.ext
      dsimp [twoTermExtendHypergraph]
      rw [dite_eq_right hNotWLt]
      dsimp
      omega
    have htW1 : (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).t ⟨W + 1, by omega⟩ =
        (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).outPort j := by
      apply Fin.ext
      dsimp [twoTermExtendHypergraph]
      rw [dite_eq_right hNotW1Lt]
      dsimp
      omega
    have hwW : (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).weight ⟨W, by omega⟩ = α₁ := by
      simp only [twoTermExtendHypergraph, hNotWLt, ↓reduceIte]
    have hwW1 : (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).weight ⟨W + 1, by omega⟩ = α₂ := by
      simp only [twoTermExtendHypergraph, hNotW1Lt, hW1NeW, ↓reduceIte]
    have hsW : (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).s ⟨W, by omega⟩ = ⟨s₁.1, by omega⟩ := by
      apply Fin.ext
      dsimp [twoTermExtendHypergraph]
      rw [dite_eq_right hNotWLt]
      simp only [↓reduceIte]
    have hsW1 : (twoTermExtendHypergraph W s₁ α₁ s₂ α₂).s ⟨W + 1, by omega⟩ = ⟨s₂.1, by omega⟩ := by
      apply Fin.ext
      dsimp [twoTermExtendHypergraph]
      rw [dite_eq_right hNotW1Lt]
      simp only [hW1NeW, ↓reduceIte]
    rw [hInitZero, zero_add, ite_eq_left htW, ite_eq_left htW1, hwW, hwW1, hsW, hsW1]
    simp [snocVec, appendVec, hj]

/-- The layer of an operation copies the values and appends the result of the operation. -/
theorem linearOpToOpenHypergraph_fwd_eq {R : Type} [LawfulCommRing R] {W : Nat}
    (op : LinearRvsdgOp R W) (w : Vec R W) :
    evalFwd 1 (linearOpToOpenHypergraph op) w = snocVec w (evalLinearOp w op) := by
  cases op with
  | zeroConst =>
    simp only [linearOpToOpenHypergraph, evalFwd_twoTermExtend, evalLinearOp, zero_mul, add_zero]
  | scale c u =>
    simp only [linearOpToOpenHypergraph, evalFwd_twoTermExtend, evalLinearOp]
    rw [twoTermExtendHypergraph, inject_twoTerm_port W w u, zero_mul, add_zero]
  | add u v =>
    simp only [linearOpToOpenHypergraph, evalFwd_twoTermExtend, evalLinearOp]
    rw [twoTermExtendHypergraph, inject_twoTerm_port W w u, inject_twoTerm_port W w v, one_mul, one_mul]
  | sub u v =>
    simp only [linearOpToOpenHypergraph, evalFwd_twoTermExtend, evalLinearOp]
    rw [twoTermExtendHypergraph, inject_twoTerm_port W w u, inject_twoTerm_port W w v,
        one_mul, neg_mul, one_mul, ← sub_eq_add_neg]

/-- A sequence of linear operations taking `I` inputs to `W` values, one appended by each. -/
inductive LinearRvsdgSpine (R : Type) (I : Nat) : Nat → Type where
  | nil : LinearRvsdgSpine R I I
  | snoc {W : Nat} : LinearRvsdgSpine R I W → LinearRvsdgOp R W → LinearRvsdgSpine R I (W + 1)

/-- A straight-line linear region: a spine and the values it returns. -/
structure AcyclicLinearRvsdg (R : Type) (I O : Nat) where
  W : Nat
  spine : LinearRvsdgSpine R I W
  outPort : Fin O → Fin W

def evalLinearSpine {R : Type} [CommRingOps R] {I : Nat} :
    {W : Nat} → LinearRvsdgSpine R I W → Vec R I → Vec R W
  | _, .nil, x => x
  | _, .snoc sp op, x =>
    let w := evalLinearSpine sp x
    snocVec w (evalLinearOp w op)

def evalAcyclicLinearRvsdg {R : Type} [CommRingOps R] {I O : Nat}
    (reg : AcyclicLinearRvsdg R I O) (x : Vec R I) : Vec R O :=
  readOutputs reg.outPort (evalLinearSpine reg.spine x)

/-- The composed optic of a spine, one hypergraph layer per operation. -/
def compileLinearSpineOptic {R : Type} [CommRingOps R] {I : Nat} :
    {W : Nat} → LinearRvsdgSpine R I W → AdjointOptic R I W
  | _, .nil => idOptic R I
  | _, .snoc sp op =>
    composeOptic (compileLinearSpineOptic sp) (toAdjointOptic 1 (linearOpToOpenHypergraph op))

/-- The optic of a region: its spine, then the readout of its outputs. -/
def rvsdgRegionToOpenHypergraphOptic {R : Type} [CommRingOps R] {I O : Nat}
    (reg : AcyclicLinearRvsdg R I O) : AdjointOptic R I O :=
  composeOptic (compileLinearSpineOptic reg.spine) (readoutOptic reg.outPort)

private theorem compileLinearSpineOptic_fwd_eq {R : Type} [LawfulCommRing R] {I : Nat} :
    ∀ {W : Nat} (sp : LinearRvsdgSpine R I W) (x : Vec R I),
      ((compileLinearSpineOptic sp).fwd x).2 = evalLinearSpine sp x
  | _, .nil, _ => rfl
  | _, .snoc sp op, x => by
    simp only [compileLinearSpineOptic, composeOptic, evalLinearSpine,
      compileLinearSpineOptic_fwd_eq sp x]
    exact linearOpToOpenHypergraph_fwd_eq op (evalLinearSpine sp x)

private theorem compileLinearSpineOptic_adjoint {R : Type} [LawfulCommRing R] {I : Nat} :
    ∀ {W : Nat} (sp : LinearRvsdgSpine R I W),
      IsExactLinearAdjoint (compileLinearSpineOptic sp)
  | _, .nil => idOptic_isExactLinearAdjoint R I
  | _, .snoc sp op =>
    composeOptic_preserves_adjoint
      (compileLinearSpineOptic_adjoint sp)
      (fun w m q => toAdjointOptic_exact_pairing 1 (linearOpToOpenHypergraph op) w m q)

/-- The optic's forward pass is the region's evaluation, and its reverse pass is the transpose:
`⟨q, eval x⟩ = ⟨rev (m, q), x⟩` for every input `x`, tape `m` and cotangent `q`. -/
theorem rvsdgRegion_to_openHypergraph_sound {R : Type} [LawfulCommRing R] {I O : Nat}
    (reg : AcyclicLinearRvsdg R I O) (x : Vec R I)
    (m : (rvsdgRegionToOpenHypergraphOptic reg).Tape) (q : Vec R O) :
    let opt := rvsdgRegionToOpenHypergraphOptic reg
    (opt.fwd x).2 = evalAcyclicLinearRvsdg reg x ∧
    dot q (evalAcyclicLinearRvsdg reg x) = dot (opt.rev (m, q)) x := by
  intro opt
  have hFwd : (opt.fwd x).2 = evalAcyclicLinearRvsdg reg x := by
    simp only [opt, rvsdgRegionToOpenHypergraphOptic, composeOptic, readoutOptic,
      evalAcyclicLinearRvsdg, compileLinearSpineOptic_fwd_eq]
  have hAdj : IsExactLinearAdjoint opt :=
    composeOptic_preserves_adjoint
      (compileLinearSpineOptic_adjoint reg.spine)
      (fun w _ dq => readout_scatter_adjoint reg.outPort w dq)
  refine ⟨hFwd, ?_⟩
  rw [← hFwd]
  exact hAdj x m q

#assert_std_axioms theta_beforeBound_witness_terminates checkRegionLinearity_balanced
  predicatedGammaWriteBus_balanced_iff checkSpdzMac_shift_iff rvsdgRegion_to_openHypergraph_sound

end Dsig.Compiler
