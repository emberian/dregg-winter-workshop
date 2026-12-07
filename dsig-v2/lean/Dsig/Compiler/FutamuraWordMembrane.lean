import Dsig.Compiler.LcnfToRvsdg
import Dsig.Compiler.WRegion

/-! # `Dsig.Compiler.FutamuraWordMembrane` — Quantitative `LCNF → WRegion` & Two-Boundary `1st Futamura` Residual `Bushel` Membranes

Replaces 5-constructor `NExpr` `Vault.Form` toys with real 64-bit `BitVec 64` word partial
evaluation and privacy-preserving two-boundary residual membranes:

1. **Quantitative `WordLcnfCode → WRegion` Bridge**:
   - Supports `.zero`-quantity proof erasure (`0` physical nodes emitted, proved by
     `wordLcnf_zero_erased_zero_nodes`), `.one`-quantity linear state tokens (`stateRead` /
     `stateWrite` lowered to `WRegion`'s `ramLoad` / `ramStore`), exact 64-bit wrapping arithmetic
     (`add64`, `sub64`, `mul64`), bitwise ops (`and64`, `or64`, `xor64`, `shl64`, `lsr64`),
     unsigned comparisons (`ltu64`, `eq64`), predicated `γ`-conditionals, and guarded `SelfShout`
     LUT lookups (`shoutRead`).
   - Master lowering simulation `lowerWordLcnfToWRegion_sound` preserves both exact `Word64`
     outputs, linear RAM state, and `WRegion.StateInv` (`RamTraceConsistent` + `ShoutTraceConsistent`).

2. **Two-Boundary `1st Futamura` Residual `Bushel` Membrane (`captureBushelMembrane`)**:
   - **Three input tiers**:
     * `publicPolicyStatic : List Word64` — public parameters / caveat templates, partially
       evaluated via 1st Futamura specialization (constant folding, identity simplification,
       purity-guarded absorption, dead `γ`-arm pruning, and in-bounds static LUT folding);
     * `hiddenOwnerState : List Word64` — private vault balances / keys, **NEVER** folded into
       the public residual gate graph `vkResidual`, instead bound into a salted 50-byte `Digest50`
       commitment `C_membrane = H("MEMBRANE_V1" || hiddenOwnerState || membraneSalt)`;
     * `counterpartyHoles : List Word64` — dynamic fill arguments supplied at proving time.
   - **Main verified theorems (standard Lean axioms only)**:
     * `futamuraMembrane_eval_eq`: exact semantic agreement between the specialized residual
       circuit and full unspecialized evaluation;
     * `futamuraMembrane_lutSafe_preserved`: exact preservation of guarded `SelfShout` LUT safety
       (never dropping an active-path LUT check and cleanly pruning dead `γ`-arm LUTs);
     * `residualTopology_independent_of_hiddenState`: zero meta-leakage through public circuit
       topology (`vkResidual` is bit-for-bit identical across all `hiddenOwnerState` and salts);
     * `membraneCommitment_binding` & `membraneFill_verified_sound`: constructive binding
       (`Valid ∨ HasHashCollision H`, with zero injectivity assumptions on `H`).
-/

namespace Dsig.Compiler.FutamuraWordMembrane

open Dsig.Compiler
open Dsig.Compiler.WRegion

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-! ## 1. Quantitative 64-Bit Word LCNF (`WordLcnfCode`) & Lowering to `WRegion` -/

/-- Atomic argument in quantitative 64-bit word LCNF. -/
inductive WordLcnfArg where
  | bvar (idx : Nat)
  | const64 (val : Word64)
  | erased
  | stateTok (id : Nat)
  deriving DecidableEq, Repr

/-- Exact 64-bit binary word and unsigned-comparison operations. -/
inductive WordLcnfBinOp where
  | add64
  | sub64
  | mul64
  | and64
  | or64
  | xor64
  | ltu64
  | eq64
  deriving DecidableEq, Repr

/-- Exact 64-bit constant-amount shift operations (`amt % 64`). -/
inductive WordLcnfShiftOp where
  | shl64
  | lsr64
  deriving DecidableEq, Repr

/-- Evaluate a `WordLcnfBinOp` over exact wrapping `BitVec 64` (comparisons return `1#64` / `0#64`). -/
def WordLcnfBinOp.eval : WordLcnfBinOp → Word64 → Word64 → Word64
  | .add64, a, b => a + b
  | .sub64, a, b => a - b
  | .mul64, a, b => a * b
  | .and64, a, b => a &&& b
  | .or64, a, b => a ||| b
  | .xor64, a, b => a ^^^ b
  | .ltu64, a, b => if a.ult b then 1#64 else 0#64
  | .eq64, a, b => if a == b then 1#64 else 0#64

/-- Evaluate a `WordLcnfShiftOp` over exact `BitVec 64` with shift count `amt % 64`. -/
def WordLcnfShiftOp.eval : WordLcnfShiftOp → Word64 → Nat → Word64
  | .shl64, a, k => a <<< (k % 64)
  | .lsr64, a, k => a >>> (k % 64)

/-- ANF `let`-binding right-hand side in quantitative 64-bit word LCNF. -/
inductive WordLcnfLet where
  | arg (a : WordLcnfArg)
  | binOp (op : WordLcnfBinOp) (lhs rhs : WordLcnfArg)
  | shiftOp (op : WordLcnfShiftOp) (src : WordLcnfArg) (amt : Nat)
  | lutLookup (tableId : Nat) (idx : WordLcnfArg)
  | stateRead (tok addr : WordLcnfArg)
  | stateWrite (tok addr val : WordLcnfArg)
  deriving DecidableEq, Repr

/-- Quantitative 64-bit word LCNF code block with `.zero` proof erasure, `.one` linear state,
    and structured `γ`-conditionals. -/
inductive WordLcnfCode where
  | ret (a : WordLcnfArg)
  | letVal (qty : LcnfQty) (rhs : WordLcnfLet) (body : WordLcnfCode)
  | gamma (cond : WordLcnfArg) (whenTrue whenFalse : WordLcnfCode)
  deriving DecidableEq, Repr

/-- Check whether a `WordLcnfLet` is stateless (does not touch linear state tokens). -/
def WordLcnfLet.isStateless : WordLcnfLet → Bool
  | .stateRead _ _ | .stateWrite _ _ _ => false
  | _ => true

/-- Static `.one`-quantity linear state checker for `WordLcnfLet`. -/
def checkWordLcnfLetLinear (qty : LcnfQty) (tokId : Nat) (rhs : WordLcnfLet) : Option Nat :=
  match qty, rhs with
  | .zero, r => if r.isStateless then some tokId else none
  | .one, .stateRead (.stateTok id) _ => if id == tokId then some (tokId + 1) else none
  | .one, .stateWrite (.stateTok id) _ _ => if id == tokId then some (tokId + 1) else none
  | .one, .arg (.stateTok id) => if id == tokId then some tokId else none
  | .one, _ => none
  | .many, .stateRead _ _ => none
  | .many, .stateWrite _ _ _ => none
  | .many, _ => some tokId

/-- Static `.one`-quantity linear state checker for `WordLcnfCode` (rejects state token forks
    and requires `γ`-arms to agree on the outgoing token epoch). -/
def checkWordLcnfLinear (tokId : Nat) : WordLcnfCode → Option Nat
  | .ret (.stateTok id) => if id == tokId then some tokId else none
  | .ret _ => some tokId
  | .letVal qty rhs body => do
      let tokId' ← checkWordLcnfLetLinear qty tokId rhs
      checkWordLcnfLinear tokId' body
  | .gamma _ wt wf =>
      match checkWordLcnfLinear tokId wt, checkWordLcnfLinear tokId wf with
      | some t1, some t2 => if t1 == t2 then some t1 else none
      | _, _ => none

/-- Evaluate an atomic `WordLcnfArg` against `varVals` (`.erased` and `.stateTok` carry `0#64`). -/
def evalWordLcnfArg (varVals : List Word64) : WordLcnfArg → Word64
  | .bvar idx => varVals[idx]?.getD 0#64
  | .const64 v => v
  | .erased => 0#64
  | .stateTok _ => 0#64

/-- Check whether `(tableId, idx)` lies strictly within `tables[tableId]`. -/
def lutInBounds (tables : List (List Word64)) (tableId : Nat) (idx : Word64) : Bool :=
  match tables[tableId]? with
  | some tbl => decide (idx.toNat < tbl.length)
  | none => false

/-- Total table read returning `tables[tableId][idx]` when in bounds and `0#64` otherwise. -/
def lutRead (tables : List (List Word64)) (tableId : Nat) (idx : Word64) : Word64 :=
  match tables[tableId]? with
  | some tbl => tbl[idx.toNat]?.getD 0#64
  | none => 0#64

/-- Exact operational semantics of `WordLcnfLet` (returns `none` on an out-of-bounds `lutLookup`). -/
def evalWordLcnfLet (tables : List (List Word64)) (varVals : List Word64) (ram : Word64 → Word64) :
    WordLcnfLet → Option (Word64 × (Word64 → Word64))
  | .arg a => some (evalWordLcnfArg varVals a, ram)
  | .binOp op a b =>
      some (op.eval (evalWordLcnfArg varVals a) (evalWordLcnfArg varVals b), ram)
  | .shiftOp op a k =>
      some (op.eval (evalWordLcnfArg varVals a) k, ram)
  | .lutLookup tid i =>
      let idx := evalWordLcnfArg varVals i
      match tables[tid]? with
      | none => none
      | some tbl =>
          match tbl[idx.toNat]? with
          | none => none
          | some v => some (v, ram)
  | .stateRead _ addr =>
      let a := evalWordLcnfArg varVals addr
      some (ram a, ram)
  | .stateWrite _ addr val =>
      let a := evalWordLcnfArg varVals addr
      let v := evalWordLcnfArg varVals val
      some (v, fun x => if x = a then v else ram x)

/-- Exact operational semantics of quantitative `WordLcnfCode`:
    * `.letVal .zero _ body` erases its RHS completely (`0` runtime evaluation / `0` LUT effects);
    * `.gamma cond wt wf` evaluates ONLY the active branch (`cond != 0#64` → `wt`, else `wf`). -/
def evalWordLcnf (tables : List (List Word64)) (varVals : List Word64) (ram : Word64 → Word64) :
    WordLcnfCode → Option (Word64 × (Word64 → Word64))
  | .ret a => some (evalWordLcnfArg varVals a, ram)
  | .letVal .zero _ body => evalWordLcnf tables (0#64 :: varVals) ram body
  | .letVal .one rhs body | .letVal .many rhs body =>
      match evalWordLcnfLet tables varVals ram rhs with
      | none => none
      | some (v, ram') => evalWordLcnf tables (v :: varVals) ram' body
  | .gamma cond wt wf =>
      if evalWordLcnfArg varVals cond != 0#64 then
        evalWordLcnf tables varVals ram wt
      else
        evalWordLcnf tables varVals ram wf

/-- Port binding environment used during `WordLcnfCode → WRegion` lowering so `.zero`-quantity
    erased bindings emit **0 nodes** and **0 wires**. -/
inductive LowerBinding where
  | live (p : WPort)
  | const64 (v : Word64)
  | erased
  deriving DecidableEq, Repr

/-- Resolve a `WordLcnfArg` against the lowering environment without allocating nodes. -/
def resolveLowerArg (env : List LowerBinding) : WordLcnfArg → LowerBinding
  | .bvar idx => env[idx]?.getD .erased
  | .const64 v => .const64 v
  | .erased => .erased
  | .stateTok _ => .erased

/-- Materialize a `LowerBinding` into a concrete `WPort`, emitting `const64` only if needed. -/
def materializeBinding (nextIdx : Nat) : LowerBinding → List WNode × WPort × Nat
  | .live p => ([], p, nextIdx)
  | .const64 v => ([.const64 v], .out nextIdx 0, nextIdx + 1)
  | .erased => ([.const64 0#64], .out nextIdx 0, nextIdx + 1)

/-- Materialize a whole binding list into concrete `WPort`s for a `γ`-subregion argument list. -/
def materializeEnv (nextIdx : Nat) : List LowerBinding → List WNode × List WPort × Nat
  | [] => ([], [], nextIdx)
  | b :: bs =>
      let (ns1, p, idx1) := materializeBinding nextIdx b
      let (ns2, ps, idx2) := materializeEnv idx1 bs
      (ns1 ++ ns2, p :: ps, idx2)

/-- Lower a `WordLcnfBinOp` on two materialized `WPort`s into a single `WNode`. -/
def lowerBinOpNode (op : WordLcnfBinOp) (pa pb : WPort) : WNode :=
  match op with
  | .add64 => .binOp .add pa pb
  | .sub64 => .binOp .sub pa pb
  | .mul64 => .binOp .mul pa pb
  | .and64 => .binOp .and pa pb
  | .or64 => .binOp .or pa pb
  | .xor64 => .binOp .xor pa pb
  | .ltu64 => .cmpOp .ult pa pb
  | .eq64 => .cmpOp .eq pa pb

/-- Lower a `WordLcnfShiftOp` on a materialized `WPort` into a `WNode.shiftConst` (`amt % 64 < 64`). -/
def lowerShiftOpNode (op : WordLcnfShiftOp) (pa : WPort) (amt : Nat) : WNode :=
  match op with
  | .shl64 => .shiftConst .lsl pa (amt % 64)
  | .lsr64 => .shiftConst .lsr pa (amt % 64)

/-- Lower a non-erased `WordLcnfLet` into `WRegion` `WNode`s + result `LowerBinding`. -/
def lowerWordLcnfLet (env : List LowerBinding) (nextIdx : Nat) :
    WordLcnfLet → List WNode × LowerBinding × Nat
  | .arg a => ([], resolveLowerArg env a, nextIdx)
  | .binOp op a b =>
      let (ns1, pa, idx1) := materializeBinding nextIdx (resolveLowerArg env a)
      let (ns2, pb, idx2) := materializeBinding idx1 (resolveLowerArg env b)
      (ns1 ++ ns2 ++ [lowerBinOpNode op pa pb], .live (.out idx2 0), idx2 + 1)
  | .shiftOp op a k =>
      let (ns1, pa, idx1) := materializeBinding nextIdx (resolveLowerArg env a)
      (ns1 ++ [lowerShiftOpNode op pa k], .live (.out idx1 0), idx1 + 1)
  | .lutLookup tid idx =>
      let (ns1, pi, idx1) := materializeBinding nextIdx (resolveLowerArg env idx)
      let liveNode : WNode := .const64 1#64
      let livePort : WPort := .out idx1 0
      let readNode : WNode := .shoutRead tid livePort pi
      (ns1 ++ [liveNode, readNode], .live (.out (idx1 + 1) 0), idx1 + 2)
  | .stateRead _ addr =>
      let (ns1, pa, idx1) := materializeBinding nextIdx (resolveLowerArg env addr)
      let liveNode : WNode := .const64 1#64
      let livePort : WPort := .out idx1 0
      let loadNode : WNode := .ramLoad livePort pa
      (ns1 ++ [liveNode, loadNode], .live (.out (idx1 + 1) 0), idx1 + 2)
  | .stateWrite _ addr val =>
      let (ns1, pa, idx1) := materializeBinding nextIdx (resolveLowerArg env addr)
      let bVal := resolveLowerArg env val
      let (ns2, pv, idx2) := materializeBinding idx1 bVal
      let liveNode : WNode := .const64 1#64
      let livePort : WPort := .out idx2 0
      let storeNode : WNode := .ramStore livePort pa pv
      (ns1 ++ ns2 ++ [liveNode, storeNode], .live pv, idx2 + 2)

mutual
/-- Lower `WordLcnfCode` into SSA `WNode`s + output `WPort`.
    `.letVal .zero _ body` emits **`0` nodes** and binds `.erased`! -/
def lowerWordLcnfNodes (env : List LowerBinding) (nextIdx : Nat) :
    WordLcnfCode → List WNode × WPort
  | .ret a =>
      let (ns, p, _) := materializeBinding nextIdx (resolveLowerArg env a)
      (ns, p)
  | .letVal .zero _ body =>
      lowerWordLcnfNodes (.erased :: env) nextIdx body
  | .letVal .one rhs body | .letVal .many rhs body =>
      let (ns1, b, idx1) := lowerWordLcnfLet env nextIdx rhs
      let (ns2, outP) := lowerWordLcnfNodes (b :: env) idx1 body
      (ns1 ++ ns2, outP)
  | .gamma cond wt wf =>
      let (nsC, pCond, idx1) := materializeBinding nextIdx (resolveLowerArg env cond)
      let (nsA, argPorts, idx2) := materializeEnv idx1 env
      let regT := lowerWordLcnfSubregion env.length wt
      let regF := lowerWordLcnfSubregion env.length wf
      (nsC ++ nsA ++ [.gamma pCond argPorts regT regF], .out idx2 0)
termination_by c => (sizeOf c, 0)
decreasing_by
  all_goals simp_wf; omega

/-- Lower a `WordLcnfCode` block with `numVars` `word64` parameters into a `WRegion`. -/
def lowerWordLcnfSubregion (numVars : Nat) (c : WordLcnfCode) : WRegion :=
  let initEnv := (List.range numVars).map (fun i => LowerBinding.live (.inp i))
  let (ns, outP) := lowerWordLcnfNodes initEnv 0 c
  .mk (List.replicate numVars .word64) ns [outP]
termination_by (sizeOf c, 1)
decreasing_by simp_wf; omega
end

/-- Top-level quantitative `WordLcnfCode → WRegion` compiler. -/
def lowerWordLcnfToWRegion (numParams : Nat) (c : WordLcnfCode) : WRegion :=
  lowerWordLcnfSubregion numParams c

/-- **Quantitative `.zero` Erasure Theorem**:
    Any `.letVal .zero rhs body` emits **`0` nodes** in the lowered `WRegion`! -/
theorem wordLcnf_zero_erased_zero_nodes (numParams : Nat) (rhs : WordLcnfLet) (body : WordLcnfCode) :
    (lowerWordLcnfToWRegion numParams (.letVal .zero rhs body)).nodes.length =
      (lowerWordLcnfNodes (.erased :: (List.range numParams).map (fun i => LowerBinding.live (.inp i))) 0 body).1.length := by
  simp [lowerWordLcnfToWRegion, lowerWordLcnfSubregion, lowerWordLcnfNodes, WRegion.nodes]

/-! ### Simulation proof: `lowerWordLcnfToWRegion_sound` -/

private def WPortBounded (numIns numVals : Nat) : WPort → Prop
  | .inp i => i < numIns
  | .out n k => n < numVals ∧ k = 0

private def BindingBounded (numIns numVals : Nat) : LowerBinding → Prop
  | .live p => WPortBounded numIns numVals p
  | .const64 _ | .erased => True

private def evalBinding (ins : List WVal) (vals : List (List WVal)) : LowerBinding → Option Word64
  | .live p => (getWVal ins vals p).map WVal.asWord64
  | .const64 v => some v
  | .erased => some 0#64

private theorem wportBounded_mono {ni v1 v2 : Nat} (h : v1 ≤ v2) {p : WPort}
    (hp : WPortBounded ni v1 p) : WPortBounded ni v2 p := by
  cases p with
  | inp i => exact hp
  | out n k => exact ⟨Nat.lt_of_lt_of_le hp.1 h, hp.2⟩

private theorem bindingBounded_mono {ni v1 v2 : Nat} (h : v1 ≤ v2) {b : LowerBinding}
    (hb : BindingBounded ni v1 b) : BindingBounded ni v2 b := by
  cases b with
  | live p => exact wportBounded_mono h hb
  | const64 _ | erased => trivial

private theorem getWVal_append_right {ins : List WVal} {vals extra : List (List WVal)}
    {p : WPort} (hp : WPortBounded ins.length vals.length p) :
    getWVal ins (vals ++ extra) p = getWVal ins vals p := by
  cases p with
  | inp i => rfl
  | out n k =>
      dsimp only [WPortBounded] at hp
      simp [getWVal, List.getElem?_append_left hp.1]

private theorem evalBinding_append_right {ins : List WVal} {vals extra : List (List WVal)}
    {b : LowerBinding} (hb : BindingBounded ins.length vals.length b) :
    evalBinding ins (vals ++ extra) b = evalBinding ins vals b := by
  cases b with
  | live p => simp [evalBinding, getWVal_append_right hb]
  | const64 _ | erased => rfl

private theorem evalWNodes_append (ns1 ns2 : List WNode) (ins : List WVal)
    (vals : List (List WVal)) (st : WExecState) (act : Bool) :
    evalWNodes (ns1 ++ ns2) ins vals st act =
      match evalWNodes ns1 ins vals st act with
      | none => none
      | some (vals1, st1) => evalWNodes ns2 ins vals1 st1 act := by
  induction ns1 generalizing vals st with
  | nil => simp [evalWNodes]
  | cons n ns ih =>
      simp only [List.cons_append, evalWNodes]
      cases h1 : evalWNode n ins vals st act with
      | none => rfl
      | some p => exact ih (vals ++ [p.1]) p.2

private theorem evalWNodes_length_grow {ns : List WNode} {ins : List WVal}
    {vals vals' : List (List WVal)} {st st' : WExecState} {act : Bool}
    (h : evalWNodes ns ins vals st act = some (vals', st')) :
    ∃ extra, vals' = vals ++ extra ∧ extra.length = ns.length := by
  induction ns generalizing vals st with
  | nil =>
      simp only [evalWNodes, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨[], by simp [h.1], rfl⟩
  | cons n ns ih =>
      simp only [evalWNodes] at h
      cases h1 : evalWNode n ins vals st act with
      | none => rw [h1] at h; cases h
      | some p =>
          rw [h1] at h
          obtain ⟨extra, heq, hlen⟩ := ih h
          refine ⟨p.1 :: extra, ?_, by simp [hlen]⟩
          rw [heq, List.append_assoc]; rfl

private theorem resolveLowerArg_spec {ins : List WVal} {vals : List (List WVal)}
    {env : List LowerBinding} {varVals : List Word64}
    (hEnv : env.map (evalBinding ins vals) = varVals.map some)
    (hBnd : ∀ b ∈ env, BindingBounded ins.length vals.length b)
    (a : WordLcnfArg) :
    evalBinding ins vals (resolveLowerArg env a) = some (evalWordLcnfArg varVals a) ∧
    BindingBounded ins.length vals.length (resolveLowerArg env a) := by
  cases a with
  | const64 v => exact ⟨rfl, trivial⟩
  | erased => exact ⟨rfl, trivial⟩
  | stateTok _ => exact ⟨rfl, trivial⟩
  | bvar idx =>
      have hLen : env.length = varVals.length := by
        have := congrArg List.length hEnv
        simp at this
        exact this
      simp only [resolveLowerArg, evalWordLcnfArg]
      by_cases h : idx < env.length
      · have h2 : idx < varVals.length := hLen ▸ h
        rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem h2]
        simp only [Option.getD_some]
        have hGet := congrArg (fun l => l[idx]?) hEnv
        simp only [List.getElem?_map, List.getElem?_eq_getElem h, List.getElem?_eq_getElem h2,
          Option.map_some, Option.some.injEq] at hGet
        exact ⟨hGet, hBnd env[idx] (List.getElem_mem h)⟩
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        exact ⟨rfl, trivial⟩

private theorem materializeBinding_spec {ins : List WVal} {vals : List (List WVal)}
    {st : WExecState} {b : LowerBinding} {v : Word64}
    (hb : evalBinding ins vals b = some v)
    (hBnd : BindingBounded ins.length vals.length b) :
    let (ns, p, idx') := materializeBinding vals.length b
    ∃ vals',
      evalWNodes ns ins vals st true = some (vals', st) ∧
      vals'.length = idx' ∧
      (∃ extra, vals' = vals ++ extra) ∧
      ∃ wv, getWVal ins vals' p = some wv ∧ wv.asWord64 = v ∧ WPortBounded ins.length idx' p := by
  cases b with
  | live p =>
      simp only [materializeBinding]
      simp only [evalBinding] at hb
      cases hg : getWVal ins vals p with
      | none => rw [hg] at hb; cases hb
      | some wv =>
          rw [hg] at hb
          simp only [Option.map_some, Option.some.injEq] at hb
          exact ⟨vals, rfl, rfl, ⟨[], by simp⟩, wv, hg, hb, hBnd⟩
  | const64 c =>
      simp only [evalBinding, Option.some.injEq] at hb
      subst hb
      refine ⟨vals ++ [[.w64 c]], ?_, by simp, ⟨[[.w64 c]], rfl⟩, .w64 c, ?_, rfl, ⟨by omega, rfl⟩⟩
      · simp [evalWNodes, evalWNode]
      · simp [getWVal]
  | erased =>
      simp only [evalBinding, Option.some.injEq] at hb
      subst hb
      refine ⟨vals ++ [[.w64 0#64]], ?_, by simp, ⟨[[.w64 0#64]], rfl⟩, .w64 0#64, ?_, rfl, ⟨by omega, rfl⟩⟩
      · simp [evalWNodes, evalWNode]
      · simp [getWVal]

private theorem materializeEnv_spec {ins : List WVal} {st : WExecState} :
    ∀ (env : List LowerBinding) (varVals : List Word64) (vals : List (List WVal)),
      env.map (evalBinding ins vals) = varVals.map some →
      (∀ b ∈ env, BindingBounded ins.length vals.length b) →
      let (ns, ps, idx') := materializeEnv vals.length env
      ∃ vals',
        evalWNodes ns ins vals st true = some (vals', st) ∧
        vals'.length = idx' ∧
        (∃ extra, vals' = vals ++ extra) ∧
        ∃ wvs, ps.mapM (getWVal ins vals') = some wvs ∧ wvs.map WVal.asWord64 = varVals := by
  intro env
  induction env with
  | nil =>
      intro varVals vals hEnv _
      cases varVals with
      | nil => exact ⟨vals, rfl, rfl, ⟨[], by simp⟩, [], rfl, rfl⟩
      | cons _ _ => simp at hEnv
  | cons b bs ih =>
      intro varVals vals hEnv hBnd
      cases varVals with
      | nil => simp at hEnv
      | cons v vs =>
          simp only [List.map_cons, List.cons.injEq] at hEnv
          have hBndB : BindingBounded ins.length vals.length b := hBnd b List.mem_cons_self
          have hBndBs : ∀ x ∈ bs, BindingBounded ins.length vals.length x :=
            fun x hx => hBnd x (List.mem_cons_of_mem b hx)
          have hMat := materializeBinding_spec (st := st) hEnv.1 hBndB
          simp only [materializeEnv]
          rcases hM1 : materializeBinding vals.length b with ⟨ns1, p, idx1⟩
          rw [hM1] at hMat; dsimp only at hMat ⊢
          obtain ⟨vals1, hEv1, hLen1, ⟨ext1, hApp1⟩, wv, hGet1, hWv1, hPB1⟩ := hMat
          have hEnvBs : bs.map (evalBinding ins vals1) = vs.map some := by
            rw [← hEnv.2]
            exact List.map_congr_left fun x hx => by
              rw [hApp1]; exact evalBinding_append_right (hBndBs x hx)
          have hBndBs1 : ∀ x ∈ bs, BindingBounded ins.length vals1.length x := by
            intro x hx
            have hle : vals.length ≤ vals1.length := by rw [hApp1]; simp
            exact bindingBounded_mono hle (hBndBs x hx)
          have hRest := ih vs vals1 hEnvBs hBndBs1
          rw [← hLen1]
          rcases hM2 : materializeEnv vals1.length bs with ⟨ns2, ps, idx2⟩
          rw [hM2] at hRest; dsimp only at hRest ⊢
          obtain ⟨vals2, hEv2, hLen2, ⟨ext2, hApp2⟩, wvs, hMapM2, hWvs2⟩ := hRest
          refine ⟨vals2, ?_, hLen2, ⟨ext1 ++ ext2, by rw [hApp2, hApp1, List.append_assoc]⟩,
            wv :: wvs, ?_, by simp [hWv1, hWvs2]⟩
          · rw [evalWNodes_append, hEv1]; exact hEv2
          · have hGet2 : getWVal ins vals2 p = some wv := by
              rw [hApp2, getWVal_append_right (by rw [hLen1]; exact hPB1)]
              exact hGet1
            simp [List.mapM_cons, hGet2, hMapM2]

private theorem lowerWordLcnfLet_spec {ins : List WVal} {vals : List (List WVal)}
    {env : List LowerBinding} {varVals : List Word64} {st : WExecState}
    (hEnv : env.map (evalBinding ins vals) = varVals.map some)
    (hBnd : ∀ b ∈ env, BindingBounded ins.length vals.length b)
    (rhs : WordLcnfLet) {resV : Word64} {ram' : Word64 → Word64}
    (hEval : evalWordLcnfLet st.tables varVals st.ram rhs = some (resV, ram')) :
    let (ns, bRes, idx') := lowerWordLcnfLet env vals.length rhs
    ∃ vals' st',
      evalWNodes ns ins vals st true = some (vals', st') ∧
      vals'.length = idx' ∧
      st'.ram = ram' ∧
      st'.tables = st.tables ∧
      (∃ extra, vals' = vals ++ extra) ∧
      evalBinding ins vals' bRes = some resV ∧
      BindingBounded ins.length idx' bRes := by
  cases rhs with
  | arg a =>
      simp only [evalWordLcnfLet, Option.some.injEq, Prod.mk.injEq] at hEval
      rcases hEval with ⟨rfl, rfl⟩
      have ⟨he, hb⟩ := resolveLowerArg_spec hEnv hBnd a
      exact ⟨vals, st, rfl, rfl, rfl, rfl, ⟨[], by simp⟩, he, hb⟩
  | binOp op a b =>
      simp only [evalWordLcnfLet, Option.some.injEq, Prod.mk.injEq] at hEval
      rcases hEval with ⟨rfl, rfl⟩
      have ⟨hea, hba⟩ := resolveLowerArg_spec hEnv hBnd a
      have ⟨heb, hbb⟩ := resolveLowerArg_spec hEnv hBnd b
      have hMatA := materializeBinding_spec (st := st) hea hba
      simp only [lowerWordLcnfLet]
      rcases hMa : materializeBinding vals.length (resolveLowerArg env a) with ⟨ns1, pa, idx1⟩
      rw [hMa] at hMatA; dsimp only at hMatA ⊢
      obtain ⟨vals1, hEv1, hLen1, ⟨ext1, hApp1⟩, wva, hGeta, hWva, hPBa⟩ := hMatA
      have heb1 : evalBinding ins vals1 (resolveLowerArg env b) = some (evalWordLcnfArg varVals b) := by
        rw [hApp1, evalBinding_append_right hbb]; exact heb
      have hbb1 : BindingBounded ins.length vals1.length (resolveLowerArg env b) :=
        bindingBounded_mono (by rw [hApp1]; simp) hbb
      have hMatB := materializeBinding_spec (st := st) heb1 hbb1
      rw [← hLen1]
      rcases hMb : materializeBinding vals1.length (resolveLowerArg env b) with ⟨ns2, pb, idx2⟩
      rw [hMb] at hMatB; dsimp only at hMatB ⊢
      obtain ⟨vals2, hEv2, hLen2, ⟨ext2, hApp2⟩, wvb, hGetb, hWvb, hPBb⟩ := hMatB
      have hGeta2 : getWVal ins vals2 pa = some wva := by
        rw [hApp2, getWVal_append_right (by rw [hLen1]; exact hPBa)]; exact hGeta
      let outW := op.eval (evalWordLcnfArg varVals a) (evalWordLcnfArg varVals b)
      have hNode : evalWNode (lowerBinOpNode op pa pb) ins vals2 st true =
          some ([.w64 outW], st) := by
        cases op <;> simp [outW, lowerBinOpNode, evalWNode, hGeta2, hGetb, hWva, hWvb,
          WordLcnfBinOp.eval, WBinOp.eval, WCmpOp.eval]
      refine ⟨vals2 ++ [[.w64 outW]],
        st, ?_, by simp [hLen2], rfl, rfl,
        ⟨ext1 ++ ext2 ++ [[.w64 outW]], by rw [hApp2, hApp1]; simp [List.append_assoc]⟩, ?_,
        ⟨by omega, rfl⟩⟩
      · rw [List.append_assoc, evalWNodes_append, hEv1]; dsimp only
        rw [evalWNodes_append, hEv2]; dsimp only
        simp [evalWNodes, hNode]
      · simp [evalBinding, getWVal, hLen2, WVal.asWord64, outW]
  | shiftOp op a k =>
      simp only [evalWordLcnfLet, Option.some.injEq, Prod.mk.injEq] at hEval
      rcases hEval with ⟨rfl, rfl⟩
      have ⟨hea, hba⟩ := resolveLowerArg_spec hEnv hBnd a
      have hMatA := materializeBinding_spec (st := st) hea hba
      simp only [lowerWordLcnfLet]
      rcases hMa : materializeBinding vals.length (resolveLowerArg env a) with ⟨ns1, pa, idx1⟩
      rw [hMa] at hMatA; dsimp only at hMatA ⊢
      obtain ⟨vals1, hEv1, hLen1, ⟨ext1, hApp1⟩, wva, hGeta, hWva, _⟩ := hMatA
      have hk : k % 64 < 64 := Nat.mod_lt k (by decide)
      let outW := op.eval (evalWordLcnfArg varVals a) k
      have hNode : evalWNode (lowerShiftOpNode op pa k) ins vals1 st true =
          some ([.w64 outW], st) := by
        cases op <;> simp [outW, lowerShiftOpNode, evalWNode, hGeta, hWva, hk,
          WordLcnfShiftOp.eval, WShiftOp.eval]
      refine ⟨vals1 ++ [[.w64 outW]], st, ?_, by simp [hLen1],
        rfl, rfl, ⟨ext1 ++ [[.w64 outW]], by rw [hApp1, List.append_assoc]⟩, ?_, ⟨by omega, rfl⟩⟩
      · rw [evalWNodes_append, hEv1]; dsimp only
        simp [evalWNodes, hNode]
      · simp [evalBinding, getWVal, hLen1, WVal.asWord64, outW]
  | lutLookup tid idx =>
      simp only [evalWordLcnfLet] at hEval
      cases hTbl : st.tables[tid]? with
      | none => rw [hTbl] at hEval; cases hEval
      | some tbl =>
          rw [hTbl] at hEval; dsimp only at hEval
          cases hEnt : tbl[(evalWordLcnfArg varVals idx).toNat]? with
          | none => rw [hEnt] at hEval; cases hEval
          | some v =>
              rw [hEnt] at hEval
              simp only [Option.some.injEq, Prod.mk.injEq] at hEval
              rcases hEval with ⟨rfl, rfl⟩
              have ⟨hei, hbi⟩ := resolveLowerArg_spec hEnv hBnd idx
              have hMatI := materializeBinding_spec (st := st) hei hbi
              simp only [lowerWordLcnfLet]
              rcases hMi : materializeBinding vals.length (resolveLowerArg env idx) with ⟨ns1, pi, idx1⟩
              rw [hMi] at hMatI; dsimp only at hMatI ⊢
              obtain ⟨vals1, hEv1, hLen1, ⟨ext1, hApp1⟩, wvi, hGeti, hWvi, hPBi⟩ := hMatI
              have hGetLive : getWVal ins (vals1 ++ [[.w64 1#64]]) (.out idx1 0) = some (.w64 1#64) := by
                simp [getWVal, hLen1]
              have hGeti1 : getWVal ins (vals1 ++ [[.w64 1#64]]) pi = some wvi := by
                rw [getWVal_append_right (by rw [hLen1]; exact hPBi)]; exact hGeti
              let st' : WExecState :=
                { st with shoutTrace := st.shoutTrace ++ [⟨tid, true, evalWordLcnfArg varVals idx, v⟩] }
              have hRead : evalWNode (.shoutRead tid (.out idx1 0) pi) ins (vals1 ++ [[.w64 1#64]]) st true =
                  some ([.w64 v], st') := by
                simp [evalWNode, hGetLive, hGeti1, hWvi, WVal.asBool, hTbl, hEnt, st']
              refine ⟨vals1 ++ [[.w64 1#64]] ++ [[.w64 v]], st', ?_, by simp [hLen1],
                rfl, rfl, ⟨ext1 ++ [[.w64 1#64], [.w64 v]], by rw [hApp1]; simp [List.append_assoc]⟩,
                ?_, ⟨by omega, rfl⟩⟩
              · rw [evalWNodes_append, hEv1]; dsimp only
                rw [evalWNodes]; simp only [evalWNode]
                rw [evalWNodes, hRead]; rfl
              · simp only [evalBinding, getWVal, List.append_assoc]
                rw [List.getElem?_append_right (by omega), hLen1]
                simp [WVal.asWord64]
  | stateRead _ addr =>
      simp only [evalWordLcnfLet, Option.some.injEq, Prod.mk.injEq] at hEval
      rcases hEval with ⟨rfl, rfl⟩
      have ⟨hea, hba⟩ := resolveLowerArg_spec hEnv hBnd addr
      have hMatA := materializeBinding_spec (st := st) hea hba
      simp only [lowerWordLcnfLet]
      rcases hMa : materializeBinding vals.length (resolveLowerArg env addr) with ⟨ns1, pa, idx1⟩
      rw [hMa] at hMatA; dsimp only at hMatA ⊢
      obtain ⟨vals1, hEv1, hLen1, ⟨ext1, hApp1⟩, wva, hGeta, hWva, hPBa⟩ := hMatA
      have hGetLive : getWVal ins (vals1 ++ [[.w64 1#64]]) (.out idx1 0) = some (.w64 1#64) := by
        simp [getWVal, hLen1]
      have hGeta1 : getWVal ins (vals1 ++ [[.w64 1#64]]) pa = some wva := by
        rw [getWVal_append_right (by rw [hLen1]; exact hPBa)]; exact hGeta
      let outW := st.ram (evalWordLcnfArg varVals addr)
      let st' : WExecState :=
        { st with ramTrace := st.ramTrace ++ [⟨false, true, evalWordLcnfArg varVals addr, outW⟩] }
      have hLoad : evalWNode (.ramLoad (.out idx1 0) pa) ins (vals1 ++ [[.w64 1#64]]) st true =
          some ([.w64 outW], st') := by
        simp [evalWNode, hGetLive, hGeta1, hWva, WVal.asBool, st', outW]
      refine ⟨vals1 ++ [[.w64 1#64]] ++ [[.w64 outW]], st',
        ?_, by simp [hLen1], rfl, rfl,
        ⟨ext1 ++ [[.w64 1#64], [.w64 outW]], by rw [hApp1]; simp [List.append_assoc]⟩,
        ?_, ⟨by omega, rfl⟩⟩
      · rw [evalWNodes_append, hEv1]; dsimp only
        rw [evalWNodes]; simp only [evalWNode]
        rw [evalWNodes, hLoad]; rfl
      · simp only [evalBinding, getWVal, List.append_assoc]
        rw [List.getElem?_append_right (by omega), hLen1]
        simp [WVal.asWord64, outW]
  | stateWrite _ addr val =>
      simp only [evalWordLcnfLet, Option.some.injEq, Prod.mk.injEq] at hEval
      rcases hEval with ⟨rfl, rfl⟩
      have ⟨hea, hba⟩ := resolveLowerArg_spec hEnv hBnd addr
      have ⟨hev, hbv⟩ := resolveLowerArg_spec hEnv hBnd val
      have hMatA := materializeBinding_spec (st := st) hea hba
      simp only [lowerWordLcnfLet]
      rcases hMa : materializeBinding vals.length (resolveLowerArg env addr) with ⟨ns1, pa, idx1⟩
      rw [hMa] at hMatA; dsimp only at hMatA ⊢
      obtain ⟨vals1, hEv1, hLen1, ⟨ext1, hApp1⟩, wva, hGeta, hWva, hPBa⟩ := hMatA
      have hev1 : evalBinding ins vals1 (resolveLowerArg env val) = some (evalWordLcnfArg varVals val) := by
        rw [hApp1, evalBinding_append_right hbv]; exact hev
      have hbv1 : BindingBounded ins.length vals1.length (resolveLowerArg env val) :=
        bindingBounded_mono (by rw [hApp1]; simp) hbv
      have hMatV := materializeBinding_spec (st := st) hev1 hbv1
      rw [← hLen1]
      rcases hMv : materializeBinding vals1.length (resolveLowerArg env val) with ⟨ns2, pv, idx2⟩
      rw [hMv] at hMatV; dsimp only at hMatV ⊢
      obtain ⟨vals2, hEv2, hLen2, ⟨ext2, hApp2⟩, wvv, hGetv, hWvv, hPBv⟩ := hMatV
      have hGetLive : getWVal ins (vals2 ++ [[.w64 1#64]]) (.out idx2 0) = some (.w64 1#64) := by
        simp [getWVal, hLen2]
      have hGeta2 : getWVal ins (vals2 ++ [[.w64 1#64]]) pa = some wva := by
        have h1 : getWVal ins vals2 pa = some wva := by
          rw [hApp2, getWVal_append_right (by rw [hLen1]; exact hPBa)]; exact hGeta
        rw [getWVal_append_right (wportBounded_mono (by rw [hApp2]; simp [hLen1]) hPBa)]; exact h1
      have hGetv2 : getWVal ins (vals2 ++ [[.w64 1#64]]) pv = some wvv := by
        rw [getWVal_append_right (by rw [hLen2]; exact hPBv)]; exact hGetv
      let st' : WExecState :=
        { st with
          ram := fun x => if x = evalWordLcnfArg varVals addr then evalWordLcnfArg varVals val else st.ram x
          ramTrace := st.ramTrace ++ [⟨true, true, evalWordLcnfArg varVals addr, evalWordLcnfArg varVals val⟩] }
      have hStore : evalWNode (.ramStore (.out idx2 0) pa pv) ins (vals2 ++ [[.w64 1#64]]) st true =
          some ([], st') := by
        simp [evalWNode, hGetLive, hGeta2, hGetv2, hWva, hWvv, WVal.asBool, st']
      refine ⟨vals2 ++ [[.w64 1#64]] ++ [[]], st', ?_, by simp [hLen2], rfl, rfl,
        ⟨ext1 ++ ext2 ++ [[.w64 1#64], []], by rw [hApp2, hApp1]; simp [List.append_assoc]⟩,
        ?_, wportBounded_mono (by omega) hPBv⟩
      · rw [List.append_assoc, evalWNodes_append, hEv1]; dsimp only
        rw [evalWNodes_append, hEv2]; dsimp only
        rw [evalWNodes]; simp only [evalWNode]
        rw [evalWNodes, hStore]; rfl
      · have hGetv3 : getWVal ins (vals2 ++ [[.w64 1#64]] ++ [[]]) pv = some wvv := by
          rw [List.append_assoc, getWVal_append_right (by rw [hLen2]; exact hPBv)]; exact hGetv
        simp only [evalBinding, hGetv3, Option.map_some, hWvv]

mutual
private theorem lowerWordLcnfNodes_sim :
    ∀ (c : WordLcnfCode) (ins : List WVal) (vals : List (List WVal))
      (env : List LowerBinding) (varVals : List Word64) (st : WExecState)
      (resV : Word64) (ram' : Word64 → Word64),
      env.map (evalBinding ins vals) = varVals.map some →
      (∀ b ∈ env, BindingBounded ins.length vals.length b) →
      evalWordLcnf st.tables varVals st.ram c = some (resV, ram') →
      let (ns, outP) := lowerWordLcnfNodes env vals.length c
      ∃ vals' st' wv,
        evalWNodes ns ins vals st true = some (vals', st') ∧
        getWVal ins vals' outP = some wv ∧
        wv.asWord64 = resV ∧
        st'.ram = ram' ∧
        st'.tables = st.tables
  | .ret a, ins, vals, env, varVals, st, resV, ram', hEnv, hBnd, hEval => by
      simp only [evalWordLcnf, Option.some.injEq, Prod.mk.injEq] at hEval
      rcases hEval with ⟨rfl, rfl⟩
      have ⟨he, hb⟩ := resolveLowerArg_spec hEnv hBnd a
      have hMat := materializeBinding_spec (st := st) he hb
      simp only [lowerWordLcnfNodes]
      rcases hM : materializeBinding vals.length (resolveLowerArg env a) with ⟨ns, p, idx'⟩
      rw [hM] at hMat
      obtain ⟨vals', hEv, _, _, wv, hGet, hWv, _⟩ := hMat
      exact ⟨vals', st, wv, hEv, hGet, hWv, rfl, rfl⟩
  | .letVal .zero _ body, ins, vals, env, varVals, st, resV, ram', hEnv, hBnd, hEval => by
      simp only [evalWordLcnf] at hEval
      have hEnv' : (LowerBinding.erased :: env).map (evalBinding ins vals) = (0#64 :: varVals).map some := by
        simp [evalBinding, hEnv]
      have hBnd' : ∀ b ∈ LowerBinding.erased :: env, BindingBounded ins.length vals.length b := by
        intro b hb; rcases List.mem_cons.mp hb with rfl | hm
        · trivial
        · exact hBnd b hm
      simpa [lowerWordLcnfNodes] using
        lowerWordLcnfNodes_sim body ins vals (.erased :: env) (0#64 :: varVals) st resV ram' hEnv' hBnd' hEval
  | .letVal .one rhs body, ins, vals, env, varVals, st, resV, ram', hEnv, hBnd, hEval
  | .letVal .many rhs body, ins, vals, env, varVals, st, resV, ram', hEnv, hBnd, hEval => by
      simp only [evalWordLcnf] at hEval
      cases hLet : evalWordLcnfLet st.tables varVals st.ram rhs with
      | none => rw [hLet] at hEval; cases hEval
      | some p =>
          rw [hLet] at hEval
          rcases p with ⟨v1, ram1⟩
          have hLSpec := lowerWordLcnfLet_spec hEnv hBnd rhs hLet
          simp only [lowerWordLcnfNodes]
          rcases hLr : lowerWordLcnfLet env vals.length rhs with ⟨ns1, b1, idx1⟩
          rw [hLr] at hLSpec; dsimp only at hLSpec ⊢
          obtain ⟨vals1, st1, hEv1, hLen1, hRam1, hTbl1, ⟨ext1, hApp1⟩, hEb1, hBb1⟩ := hLSpec
          have hEnv1 : (b1 :: env).map (evalBinding ins vals1) = (v1 :: varVals).map some := by
            simp only [List.map_cons, hEb1, List.cons.injEq, true_and]
            rw [← hEnv]
            exact List.map_congr_left fun x hx => by
              rw [hApp1]; exact evalBinding_append_right (hBnd x hx)
          have hBnd1 : ∀ x ∈ b1 :: env, BindingBounded ins.length vals1.length x := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hm
            · rw [hLen1]; exact hBb1
            · exact bindingBounded_mono (by rw [hApp1]; simp) (hBnd x hm)
          have hEval1 : evalWordLcnf st1.tables (v1 :: varVals) st1.ram body = some (resV, ram') := by
            rw [hTbl1, hRam1]; exact hEval
          have hIh := lowerWordLcnfNodes_sim body ins vals1 (b1 :: env) (v1 :: varVals) st1 resV ram' hEnv1 hBnd1 hEval1
          rw [← hLen1]
          rcases hL2 : lowerWordLcnfNodes (b1 :: env) vals1.length body with ⟨ns2, outP⟩
          rw [hL2] at hIh; dsimp only at hIh ⊢
          obtain ⟨vals2, st2, wv, hEv2, hGet2, hWv2, hRam2, hTbl2⟩ := hIh
          refine ⟨vals2, st2, wv, ?_, hGet2, hWv2, hRam2, hTbl2.trans hTbl1⟩
          rw [evalWNodes_append, hEv1]; exact hEv2
  | .gamma cond wt wf, ins, vals, env, varVals, st, resV, ram', hEnv, hBnd, hEval => by
      have hEnvLen : env.length = varVals.length := by
        have := congrArg List.length hEnv; simp at this; exact this
      have ⟨heC, hbC⟩ := resolveLowerArg_spec hEnv hBnd cond
      have hMatC := materializeBinding_spec (st := st) heC hbC
      simp only [lowerWordLcnfNodes]
      rcases hMc : materializeBinding vals.length (resolveLowerArg env cond) with ⟨nsC, pCond, idx1⟩
      rw [hMc] at hMatC; dsimp only at hMatC ⊢
      obtain ⟨vals1, hEv1, hLen1, ⟨ext1, hApp1⟩, wvC, hGetC, hWvC, hPBC⟩ := hMatC
      have hEnv1 : env.map (evalBinding ins vals1) = varVals.map some := by
        rw [← hEnv]
        exact List.map_congr_left fun x hx => by
          rw [hApp1]; exact evalBinding_append_right (hBnd x hx)
      have hBnd1 : ∀ x ∈ env, BindingBounded ins.length vals1.length x :=
        fun x hx => bindingBounded_mono (by rw [hApp1]; simp) (hBnd x hx)
      have hMatA := materializeEnv_spec (st := st) env varVals vals1 hEnv1 hBnd1
      rw [← hLen1]
      rcases hMa : materializeEnv vals1.length env with ⟨nsA, argPorts, idx2⟩
      rw [hMa] at hMatA; dsimp only at hMatA ⊢
      obtain ⟨vals2, hEv2, hLen2, ⟨ext2, hApp2⟩, argWvs, hMapM, hArgWs⟩ := hMatA
      have hGetC2 : getWVal ins vals2 pCond = some wvC := by
        rw [hApp2, getWVal_append_right (by rw [hLen1]; exact hPBC)]; exact hGetC
      have hLenW : argWvs.length = varVals.length := by rw [← hArgWs, List.length_map]
      simp only [evalWordLcnf] at hEval
      by_cases hCond : evalWordLcnfArg varVals cond != 0#64
      · simp only [hCond, ↓reduceIte] at hEval
        have hSub := lowerWordLcnfSubregion_sim wt argWvs varVals st resV ram' hArgWs hEval
        obtain ⟨st', wv, hSubEv, hWv, hRam', hTbl'⟩ := hSub
        have hGammaEv : evalWNode (.gamma pCond argPorts (lowerWordLcnfSubregion env.length wt)
            (lowerWordLcnfSubregion env.length wf)) ins vals2 st true = some ([wv], st') := by
          simp only [evalWNode, hGetC2, hMapM, hWvC, hCond, ↓reduceIte, hEnvLen, ← hLenW]
          exact hSubEv
        refine ⟨vals2 ++ [[wv]], st', wv, ?_, ?_, hWv, hRam', hTbl'⟩
        · rw [List.append_assoc, evalWNodes_append, hEv1]; dsimp only
          rw [evalWNodes_append, hEv2]; dsimp only
          simp [evalWNodes, hGammaEv]
        · simp [getWVal, hLen2]
      · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hEval
        have hSub := lowerWordLcnfSubregion_sim wf argWvs varVals st resV ram' hArgWs hEval
        obtain ⟨st', wv, hSubEv, hWv, hRam', hTbl'⟩ := hSub
        have hGammaEv : evalWNode (.gamma pCond argPorts (lowerWordLcnfSubregion env.length wt)
            (lowerWordLcnfSubregion env.length wf)) ins vals2 st true = some ([wv], st') := by
          simp only [evalWNode, hGetC2, hMapM, hWvC, hCond, Bool.false_eq_true, ↓reduceIte, hEnvLen, ← hLenW]
          exact hSubEv
        refine ⟨vals2 ++ [[wv]], st', wv, ?_, ?_, hWv, hRam', hTbl'⟩
        · rw [List.append_assoc, evalWNodes_append, hEv1]; dsimp only
          rw [evalWNodes_append, hEv2]; dsimp only
          simp [evalWNodes, hGammaEv]
        · simp [getWVal, hLen2]
termination_by c _ _ _ _ _ _ _ _ _ _ => (sizeOf c, 0)
decreasing_by
  all_goals simp_wf; omega

private theorem lowerWordLcnfSubregion_sim (c : WordLcnfCode) (ins : List WVal)
    (varVals : List Word64) (st : WExecState) (resV : Word64) (ram' : Word64 → Word64)
    (hIns : ins.map WVal.asWord64 = varVals)
    (hEval : evalWordLcnf st.tables varVals st.ram c = some (resV, ram')) :
    ∃ st' wv,
      (lowerWordLcnfSubregion ins.length c).eval ins st true = some ([wv], st') ∧
      wv.asWord64 = resV ∧
      st'.ram = ram' ∧
      st'.tables = st.tables := by
  let initEnv := (List.range ins.length).map (fun i => LowerBinding.live (.inp i))
  have hInitEnv : initEnv.map (evalBinding ins []) = varVals.map some := by
    rw [← hIns]
    apply List.ext_getElem
    · simp [initEnv]
    · intro i hi1 hi2
      simp only [initEnv, List.getElem_map, List.getElem_range, evalBinding, getWVal]
      have hi : i < ins.length := by simp at hi2; exact hi2
      simp [hi]
  have hInitBnd : ∀ b ∈ initEnv, BindingBounded ins.length 0 b := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
    exact List.mem_range.mp hi
  have hSim := lowerWordLcnfNodes_sim c ins [] initEnv varVals st resV ram' hInitEnv hInitBnd hEval
  simp only [lowerWordLcnfSubregion]
  rcases hL : lowerWordLcnfNodes initEnv 0 c with ⟨ns, outP⟩
  dsimp only [List.length_nil] at hSim
  rw [hL] at hSim
  obtain ⟨vals', st', wv, hEv, hGet, hWv, hRam', hTbl'⟩ := hSim
  refine ⟨st', wv, ?_, hWv, hRam', hTbl'⟩
  simp [WRegion.eval, hEv, hGet]
termination_by (sizeOf c, 1)
decreasing_by simp_wf; omega
end

/-- **Master Quantitative `WordLcnfCode → WRegion` Soundness Theorem (`lowerWordLcnfToWRegion_sound`)**:
    For every `WordLcnfCode` block that evaluates cleanly to `(resV, ram')`, evaluating
    `lowerWordLcnfToWRegion` via `WRegion.eval` produces a word equal to `resV`, transitions RAM
    to `ram'`, and preserves `WRegion.StateInv` (`RamTraceConsistent` + `ShoutTraceConsistent`)! -/
theorem lowerWordLcnfToWRegion_sound (c : WordLcnfCode) (varVals : List Word64)
    (initRam : Word64 → Word64) (st : WExecState) (resV : Word64) (ram' : Word64 → Word64)
    (hInv : StateInv initRam st.tables st)
    (hEval : evalWordLcnf st.tables varVals st.ram c = some (resV, ram')) :
    ∃ st' wv,
      (lowerWordLcnfToWRegion varVals.length c).eval (varVals.map WVal.w64) st true = some ([wv], st') ∧
      wv.asWord64 = resV ∧
      st'.ram = ram' ∧
      StateInv initRam st.tables st' := by
  have hIns : (varVals.map WVal.w64).map WVal.asWord64 = varVals := by
    rw [List.map_map]
    have hId : WVal.asWord64 ∘ WVal.w64 = id := funext fun _ => rfl
    rw [hId, List.map_id]
  have hSub := lowerWordLcnfSubregion_sim c (varVals.map WVal.w64) varVals st resV ram' hIns hEval
  rw [List.length_map] at hSub
  obtain ⟨st', wv, hEv, hWv, hRam', _⟩ := hSub
  exact ⟨st', wv, hEv, hWv, hRam', wregion_eval_preserves_inv initRam st.tables _ _ _ true _ _ hEv hInv⟩

/-! ## 2. Three-Tier `1st Futamura` Residual `Bushel` Membrane (`MembraneExpr` & `captureBushelMembrane`) -/

/-- Three-tier 64-bit word expression IR for `Bushel` membranes (`Forms`):
    * `pubStatic i`: Tier 0 public static policy parameter (partially evaluated by 1st Futamura);
    * `hiddenState i`: Tier 1 secret owner state (NEVER folded into public circuit topology!);
    * `hole i`: Tier 2 dynamic counterparty fill input;
    * exact 64-bit bitwise/wrapping arithmetic/unsigned comparisons, `γ`-conditionals, and
      guarded `SelfShout` LUT lookups. -/
inductive MembraneExpr where
  | pubStatic (idx : Nat)
  | hiddenState (idx : Nat)
  | hole (idx : Nat)
  | const64 (val : Word64)
  | binOp (op : WordLcnfBinOp) (lhs rhs : MembraneExpr)
  | shiftOp (op : WordLcnfShiftOp) (src : MembraneExpr) (amt : Nat)
  | gamma (cond whenTrue whenFalse : MembraneExpr)
  | lutLookup (tableId : Nat) (idx : MembraneExpr)
  deriving DecidableEq, Repr

/-- Exact 64-bit evaluation of a `MembraneExpr` across the three input tiers. -/
def evalMembraneExpr (tables : List (List Word64))
    (pub hid holes : List Word64) : MembraneExpr → Word64
  | .pubStatic i => pub[i]?.getD 0#64
  | .hiddenState i => hid[i]?.getD 0#64
  | .hole i => holes[i]?.getD 0#64
  | .const64 v => v
  | .binOp op a b => op.eval (evalMembraneExpr tables pub hid holes a) (evalMembraneExpr tables pub hid holes b)
  | .shiftOp op a k => op.eval (evalMembraneExpr tables pub hid holes a) k
  | .gamma c t f =>
      if evalMembraneExpr tables pub hid holes c != 0#64 then
        evalMembraneExpr tables pub hid holes t
      else
        evalMembraneExpr tables pub hid holes f
  | .lutLookup tid i => lutRead tables tid (evalMembraneExpr tables pub hid holes i)

/-- Guarded `SelfShout` LUT domain safety predicate (`membraneLutSafe`):
    every `lutLookup` reached on the active `γ`-control path MUST lie in bounds of `tables[tid]`;
    dead `γ`-arms are NOT required to be in-bounds. -/
def membraneLutSafe (tables : List (List Word64))
    (pub hid holes : List Word64) : MembraneExpr → Bool
  | .pubStatic _ | .hiddenState _ | .hole _ | .const64 _ => true
  | .binOp _ a b =>
      membraneLutSafe tables pub hid holes a && membraneLutSafe tables pub hid holes b
  | .shiftOp _ a _ => membraneLutSafe tables pub hid holes a
  | .gamma c t f =>
      membraneLutSafe tables pub hid holes c &&
      (if evalMembraneExpr tables pub hid holes c != 0#64 then
        membraneLutSafe tables pub hid holes t
       else
        membraneLutSafe tables pub hid holes f)
  | .lutLookup tid i =>
      membraneLutSafe tables pub hid holes i &&
      lutInBounds tables tid (evalMembraneExpr tables pub hid holes i)

/-- Check whether a `MembraneExpr` contains zero `lutLookup` nodes (unconditionally `lutSafe`). -/
def isPureNoLut : MembraneExpr → Bool
  | .pubStatic _ | .hiddenState _ | .hole _ | .const64 _ => true
  | .binOp _ a b => isPureNoLut a && isPureNoLut b
  | .shiftOp _ a _ => isPureNoLut a
  | .gamma c t f => isPureNoLut c && isPureNoLut t && isPureNoLut f
  | .lutLookup _ _ => false

theorem isPureNoLut_implies_lutSafe (tables : List (List Word64))
    (pub hid holes : List Word64) :
    ∀ e : MembraneExpr, isPureNoLut e = true → membraneLutSafe tables pub hid holes e = true
  | .pubStatic _, _ | .hiddenState _, _ | .hole _, _ | .const64 _, _ => rfl
  | .binOp _ a b, h => by
      simp only [isPureNoLut, Bool.and_eq_true] at h
      simp [membraneLutSafe, isPureNoLut_implies_lutSafe tables pub hid holes a h.1,
        isPureNoLut_implies_lutSafe tables pub hid holes b h.2]
  | .shiftOp _ a _, h => isPureNoLut_implies_lutSafe tables pub hid holes a h
  | .gamma c t f, h => by
      simp only [isPureNoLut, Bool.and_eq_true] at h
      simp only [membraneLutSafe, isPureNoLut_implies_lutSafe tables pub hid holes c h.1.1, Bool.true_and]
      split
      · exact isPureNoLut_implies_lutSafe tables pub hid holes t h.1.2
      · exact isPureNoLut_implies_lutSafe tables pub hid holes f h.2
  | .lutLookup _ _, h => Bool.noConfusion h

/-- Gate count (non-leaf operations) of a `MembraneExpr`. -/
def MembraneExpr.gateCount : MembraneExpr → Nat
  | .pubStatic _ | .hiddenState _ | .hole _ | .const64 _ => 0
  | .binOp _ a b => 1 + a.gateCount + b.gateCount
  | .shiftOp _ a _ => 1 + a.gateCount
  | .gamma c t f => 1 + c.gateCount + t.gateCount + f.gateCount
  | .lutLookup _ i => 1 + i.gateCount

/-- Number of guarded `SelfShout` LUT nodes in a `MembraneExpr`. -/
def MembraneExpr.lutCount : MembraneExpr → Nat
  | .pubStatic _ | .hiddenState _ | .hole _ | .const64 _ => 0
  | .binOp _ a b => a.lutCount + b.lutCount
  | .shiftOp _ a _ => a.lutCount
  | .gamma c t f => c.lutCount + t.lutCount + f.lutCount
  | .lutLookup _ i => 1 + i.lutCount

/-- Resolve an atomic `WordLcnfArg` into a `MembraneExpr` under `env`. -/
def resolveMembraneArg (env : List MembraneExpr) : WordLcnfArg → MembraneExpr
  | .bvar idx => env[idx]?.getD (.const64 0#64)
  | .const64 v => .const64 v
  | .erased | .stateTok _ => .const64 0#64

/-- Lower a stateless quantitative `WordLcnfCode` block into `MembraneExpr`, partitioning its
    `numPub + numHidden + numHoles` parameters into the three input tiers and erasing `.zero`
    bindings to `.const64 0#64`. -/
def lowerLcnfToMembraneAux (env : List MembraneExpr) : WordLcnfCode → Option MembraneExpr
  | .ret a => some (resolveMembraneArg env a)
  | .letVal .zero _ body =>
      lowerLcnfToMembraneAux (.const64 0#64 :: env) body
  | .letVal .one _ _ => none
  | .letVal .many rhs body =>
      match rhs with
      | .arg a => lowerLcnfToMembraneAux (resolveMembraneArg env a :: env) body
      | .binOp op a b =>
          lowerLcnfToMembraneAux (.binOp op (resolveMembraneArg env a) (resolveMembraneArg env b) :: env) body
      | .shiftOp op a k =>
          lowerLcnfToMembraneAux (.shiftOp op (resolveMembraneArg env a) k :: env) body
      | .lutLookup tid i =>
          lowerLcnfToMembraneAux (.lutLookup tid (resolveMembraneArg env i) :: env) body
      | .stateRead _ _ | .stateWrite _ _ _ => none
  | .gamma cond wt wf => do
      let tExpr ← lowerLcnfToMembraneAux env wt
      let fExpr ← lowerLcnfToMembraneAux env wf
      return .gamma (resolveMembraneArg env cond) tExpr fExpr

/-- Top-level bridge from stateless quantitative `WordLcnfCode` to three-tier `MembraneExpr`. -/
def compileWordLcnfToMembrane (numPub numHidden numHoles : Nat) (c : WordLcnfCode) :
    Option MembraneExpr :=
  let initEnv :=
    (List.range numPub).map MembraneExpr.pubStatic ++
    (List.range numHidden).map MembraneExpr.hiddenState ++
    (List.range numHoles).map MembraneExpr.hole
  lowerLcnfToMembraneAux initEnv c

private theorem resolveMembraneArg_spec (tables : List (List Word64))
    (pub hid holes : List Word64) {env : List MembraneExpr} {varVals : List Word64}
    (hEnv : env.map (evalMembraneExpr tables pub hid holes) = varVals)
    (hSafe : ∀ e ∈ env, membraneLutSafe tables pub hid holes e = true)
    (a : WordLcnfArg) :
    evalMembraneExpr tables pub hid holes (resolveMembraneArg env a) = evalWordLcnfArg varVals a ∧
    membraneLutSafe tables pub hid holes (resolveMembraneArg env a) = true := by
  cases a with
  | const64 c | erased | stateTok _ => exact ⟨rfl, rfl⟩
  | bvar idx =>
      have hLen : env.length = varVals.length := by rw [← hEnv, List.length_map]
      simp only [resolveMembraneArg, evalWordLcnfArg]
      by_cases h : idx < env.length
      · have h2 : idx < varVals.length := hLen ▸ h
        have hGet := congrArg (fun l => l[idx]?) hEnv
        simp only [List.getElem?_map, List.getElem?_eq_getElem h, List.getElem?_eq_getElem h2,
          Option.map_some, Option.some.injEq] at hGet
        simp only [List.getElem?_eq_getElem h, Option.getD_some, List.getElem?_eq_getElem h2]
        exact ⟨hGet, hSafe env[idx] (List.getElem_mem h)⟩
      · have hNone1 : env[idx]? = none := List.getElem?_eq_none (by omega)
        have hNone2 : varVals[idx]? = none := List.getElem?_eq_none (by omega)
        rw [hNone1, hNone2]
        exact ⟨rfl, rfl⟩

private theorem eval_lowerLcnfToMembraneAux (tables : List (List Word64))
    (pub hid holes : List Word64) :
    ∀ (c : WordLcnfCode) (env : List MembraneExpr) (varVals : List Word64) (ram : Word64 → Word64)
      (m : MembraneExpr),
      env.map (evalMembraneExpr tables pub hid holes) = varVals →
      (∀ e ∈ env, membraneLutSafe tables pub hid holes e = true) →
      lowerLcnfToMembraneAux env c = some m →
      ∀ v ram', evalWordLcnf tables varVals ram c = some (v, ram') →
        evalMembraneExpr tables pub hid holes m = v ∧
        membraneLutSafe tables pub hid holes m = true ∧
        ram' = ram := by
  intro c
  induction c with
  | ret a =>
      intro env varVals ram m hEnv hSafe hLow v ram' hEv
      simp only [evalWordLcnf, Option.some.injEq, Prod.mk.injEq] at hEv
      rcases hEv with ⟨rfl, rfl⟩
      simp only [lowerLcnfToMembraneAux, Option.some.injEq] at hLow
      subst hLow
      obtain ⟨he, hs⟩ := resolveMembraneArg_spec tables pub hid holes hEnv hSafe a
      exact ⟨he, hs, rfl⟩
  | letVal qty rhs body ih =>
      intro env varVals ram m hEnv hSafe hLow v ram' hEv
      cases qty with
      | zero =>
          simp only [lowerLcnfToMembraneAux] at hLow
          simp only [evalWordLcnf] at hEv
          have hEnv' : (MembraneExpr.const64 0#64 :: env).map (evalMembraneExpr tables pub hid holes) =
              0#64 :: varVals := by simp [evalMembraneExpr, hEnv]
          have hSafe' : ∀ e ∈ MembraneExpr.const64 0#64 :: env, membraneLutSafe tables pub hid holes e = true := by
            intro e he; rcases List.mem_cons.mp he with rfl | hm
            · rfl
            · exact hSafe e hm
          exact ih (.const64 0#64 :: env) (0#64 :: varVals) ram m hEnv' hSafe' hLow v ram' hEv
      | one => simp [lowerLcnfToMembraneAux] at hLow
      | many =>
          cases rhs with
          | stateRead _ _ | stateWrite _ _ _ => simp [lowerLcnfToMembraneAux] at hLow
          | arg a =>
              simp only [lowerLcnfToMembraneAux] at hLow
              simp only [evalWordLcnf, evalWordLcnfLet] at hEv
              obtain ⟨heA, hsA⟩ := resolveMembraneArg_spec tables pub hid holes hEnv hSafe a
              have hEnv' : (resolveMembraneArg env a :: env).map (evalMembraneExpr tables pub hid holes) =
                  evalWordLcnfArg varVals a :: varVals := by simp [heA, hEnv]
              have hSafe' : ∀ e ∈ resolveMembraneArg env a :: env, membraneLutSafe tables pub hid holes e = true := by
                intro e he; rcases List.mem_cons.mp he with rfl | hm
                · exact hsA
                · exact hSafe e hm
              exact ih _ (evalWordLcnfArg varVals a :: varVals) ram m hEnv' hSafe' hLow v ram' hEv
          | binOp op a b =>
              simp only [lowerLcnfToMembraneAux] at hLow
              simp only [evalWordLcnf, evalWordLcnfLet] at hEv
              obtain ⟨heA, hsA⟩ := resolveMembraneArg_spec tables pub hid holes hEnv hSafe a
              obtain ⟨heB, hsB⟩ := resolveMembraneArg_spec tables pub hid holes hEnv hSafe b
              have hEnv' : (MembraneExpr.binOp op (resolveMembraneArg env a) (resolveMembraneArg env b) :: env).map
                  (evalMembraneExpr tables pub hid holes) =
                  op.eval (evalWordLcnfArg varVals a) (evalWordLcnfArg varVals b) :: varVals := by
                simp [evalMembraneExpr, heA, heB, hEnv]
              have hSafe' : ∀ e ∈ MembraneExpr.binOp op (resolveMembraneArg env a) (resolveMembraneArg env b) :: env,
                  membraneLutSafe tables pub hid holes e = true := by
                intro e he; rcases List.mem_cons.mp he with rfl | hm
                · simp [membraneLutSafe, hsA, hsB]
                · exact hSafe e hm
              exact ih _ _ ram m hEnv' hSafe' hLow v ram' hEv
          | shiftOp op a k =>
              simp only [lowerLcnfToMembraneAux] at hLow
              simp only [evalWordLcnf, evalWordLcnfLet] at hEv
              obtain ⟨heA, hsA⟩ := resolveMembraneArg_spec tables pub hid holes hEnv hSafe a
              have hEnv' : (MembraneExpr.shiftOp op (resolveMembraneArg env a) k :: env).map
                  (evalMembraneExpr tables pub hid holes) =
                  op.eval (evalWordLcnfArg varVals a) k :: varVals := by
                simp [evalMembraneExpr, heA, hEnv]
              have hSafe' : ∀ e ∈ MembraneExpr.shiftOp op (resolveMembraneArg env a) k :: env,
                  membraneLutSafe tables pub hid holes e = true := by
                intro e he; rcases List.mem_cons.mp he with rfl | hm
                · simp [membraneLutSafe, hsA]
                · exact hSafe e hm
              exact ih _ _ ram m hEnv' hSafe' hLow v ram' hEv
          | lutLookup tid i =>
              simp only [lowerLcnfToMembraneAux] at hLow
              simp only [evalWordLcnf, evalWordLcnfLet] at hEv
              obtain ⟨heI, hsI⟩ := resolveMembraneArg_spec tables pub hid holes hEnv hSafe i
              cases hTbl : tables[tid]? with
              | none => rw [hTbl] at hEv; cases hEv
              | some tbl =>
                  rw [hTbl] at hEv; dsimp only at hEv
                  cases hEnt : tbl[(evalWordLcnfArg varVals i).toNat]? with
                  | none => rw [hEnt] at hEv; cases hEv
                  | some lv =>
                      rw [hEnt] at hEv; dsimp only at hEv
                      have hLt : (evalWordLcnfArg varVals i).toNat < tbl.length :=
                        Decidable.byContradiction fun hge => by
                          rw [List.getElem?_eq_none (by omega)] at hEnt; cases hEnt
                      have hRead : lutRead tables tid (evalWordLcnfArg varVals i) = lv := by
                        simp [lutRead, hTbl, hEnt]
                      have hEnv' : (MembraneExpr.lutLookup tid (resolveMembraneArg env i) :: env).map
                          (evalMembraneExpr tables pub hid holes) = lv :: varVals := by
                        simp [evalMembraneExpr, heI, hRead, hEnv]
                      have hSafe' : ∀ e ∈ MembraneExpr.lutLookup tid (resolveMembraneArg env i) :: env,
                          membraneLutSafe tables pub hid holes e = true := by
                        intro e he; rcases List.mem_cons.mp he with rfl | hm
                        · simp [membraneLutSafe, hsI, heI, lutInBounds, hTbl, hLt]
                        · exact hSafe e hm
                      exact ih _ _ ram m hEnv' hSafe' hLow v ram' hEv
  | gamma cond wt wf ihT ihF =>
      intro env varVals ram m hEnv hSafe hLow v ram' hEv
      simp only [lowerLcnfToMembraneAux, bind, Option.bind] at hLow
      cases hT : lowerLcnfToMembraneAux env wt with
      | none => rw [hT] at hLow; cases hLow
      | some tExpr =>
          rw [hT] at hLow; dsimp only at hLow
          cases hF : lowerLcnfToMembraneAux env wf with
          | none => rw [hF] at hLow; cases hLow
          | some fExpr =>
              rw [hF] at hLow; simp only [pure, Option.some.injEq] at hLow
              subst hLow
              obtain ⟨heC, hsC⟩ := resolveMembraneArg_spec tables pub hid holes hEnv hSafe cond
              simp only [evalWordLcnf] at hEv
              by_cases hC : evalWordLcnfArg varVals cond != 0#64
              · simp only [hC, ↓reduceIte] at hEv
                obtain ⟨heT, hsT, hRam⟩ := ihT env varVals ram tExpr hEnv hSafe hT v ram' hEv
                exact ⟨by simp [evalMembraneExpr, heC, hC, heT],
                  by simp [membraneLutSafe, hsC, heC, hC, hsT], hRam⟩
              · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hEv
                obtain ⟨heF, hsF, hRam⟩ := ihF env varVals ram fExpr hEnv hSafe hF v ram' hEv
                exact ⟨by simp [evalMembraneExpr, heC, hC, heF],
                  by simp [membraneLutSafe, hsC, heC, hC, hsF], hRam⟩

/-- **Soundness of Quantitative `WordLcnfCode → MembraneExpr` Bridge**:
    Compiling stateless quantitative `WordLcnfCode` (with `.zero` proof erasure) into a three-tier
    `MembraneExpr` preserves exact 64-bit evaluation and guarded `SelfShout` LUT safety. -/
theorem compileWordLcnfToMembrane_sound (tables : List (List Word64))
    (pub hid holes : List Word64) (c : WordLcnfCode) (m : MembraneExpr)
    (hComp : compileWordLcnfToMembrane pub.length hid.length holes.length c = some m)
    (ram : Word64 → Word64) (v : Word64) (ram' : Word64 → Word64)
    (hEval : evalWordLcnf tables (pub ++ hid ++ holes) ram c = some (v, ram')) :
    evalMembraneExpr tables pub hid holes m = v ∧
    membraneLutSafe tables pub hid holes m = true ∧
    ram' = ram := by
  let initEnv :=
    (List.range pub.length).map MembraneExpr.pubStatic ++
    (List.range hid.length).map MembraneExpr.hiddenState ++
    (List.range holes.length).map MembraneExpr.hole
  have hMapPub : ((List.range pub.length).map MembraneExpr.pubStatic).map (evalMembraneExpr tables pub hid holes) = pub := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [evalMembraneExpr, List.getElem?_eq_getElem hi2]
  have hMapHid : ((List.range hid.length).map MembraneExpr.hiddenState).map (evalMembraneExpr tables pub hid holes) = hid := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [evalMembraneExpr, List.getElem?_eq_getElem hi2]
  have hMapHoles : ((List.range holes.length).map MembraneExpr.hole).map (evalMembraneExpr tables pub hid holes) = holes := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [evalMembraneExpr, List.getElem?_eq_getElem hi2]
  have hEnv : initEnv.map (evalMembraneExpr tables pub hid holes) = pub ++ hid ++ holes := by
    simp only [initEnv, List.map_append, hMapPub, hMapHid, hMapHoles]
  have hSafe : ∀ e ∈ initEnv, membraneLutSafe tables pub hid holes e = true := by
    intro e he
    simp only [initEnv, List.mem_append, List.mem_map] at he
    rcases he with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl
  exact eval_lowerLcnfToMembraneAux tables pub hid holes c initEnv (pub ++ hid ++ holes) ram m hEnv hSafe hComp v ram' hEval

/-! ## 3. First Futamura Partial Evaluator (`specializeMembraneExpr`) — Public Policy Only! -/

/-- Algebraic + constant-folding smart constructor for `binOp` during 1st Futamura specialization.
    Crucially, absorbing folds (`0 * e ↦ 0`, `0 & e ↦ 0`, `allOnes | e ↦ allOnes`) are ONLY fired
    when the dropped subexpression satisfies `isPureNoLut e = true`, preserving guarded `lutSafe`
    identically! -/
def foldMembraneBinOp (op : WordLcnfBinOp) (lhs rhs : MembraneExpr) : MembraneExpr :=
  match op, lhs, rhs with
  | op, .const64 a, .const64 b => .const64 (op.eval a b)
  | .add64, .const64 a, b => if a == 0#64 then b else .binOp .add64 (.const64 a) b
  | .add64, a, .const64 b => if b == 0#64 then a else .binOp .add64 a (.const64 b)
  | .sub64, a, .const64 b => if b == 0#64 then a else .binOp .sub64 a (.const64 b)
  | .mul64, .const64 a, b =>
      if a == 0#64 && isPureNoLut b then .const64 0#64
      else if a == 1#64 then b
      else .binOp .mul64 (.const64 a) b
  | .mul64, a, .const64 b =>
      if b == 0#64 && isPureNoLut a then .const64 0#64
      else if b == 1#64 then a
      else .binOp .mul64 a (.const64 b)
  | .and64, .const64 a, b =>
      if a == 0#64 && isPureNoLut b then .const64 0#64
      else if a == BitVec.allOnes 64 then b
      else .binOp .and64 (.const64 a) b
  | .and64, a, .const64 b =>
      if b == 0#64 && isPureNoLut a then .const64 0#64
      else if b == BitVec.allOnes 64 then a
      else .binOp .and64 a (.const64 b)
  | .or64, .const64 a, b =>
      if a == 0#64 then b
      else if a == BitVec.allOnes 64 && isPureNoLut b then .const64 (BitVec.allOnes 64)
      else .binOp .or64 (.const64 a) b
  | .or64, a, .const64 b =>
      if b == 0#64 then a
      else if b == BitVec.allOnes 64 && isPureNoLut a then .const64 (BitVec.allOnes 64)
      else .binOp .or64 a (.const64 b)
  | .xor64, .const64 a, b => if a == 0#64 then b else .binOp .xor64 (.const64 a) b
  | .xor64, a, .const64 b => if b == 0#64 then a else .binOp .xor64 a (.const64 b)
  | op, a, b => .binOp op a b

/-- Constant-folding smart constructor for `shiftOp` (`amt % 64 = 0` is identity). -/
def foldMembraneShiftOp (op : WordLcnfShiftOp) (src : MembraneExpr) (amt : Nat) : MembraneExpr :=
  match src with
  | .const64 a => .const64 (op.eval a amt)
  | e => if amt % 64 == 0 then e else .shiftOp op e amt

/-- **1st Futamura Specializer (`specializeMembraneExpr`)**:
    Partially evaluates a `MembraneExpr` with respect to `publicPolicyStatic` ONLY:
    * `pubStatic i` is substituted with `.const64 (pub[i]?.getD 0#64)`;
    * `hiddenState i` and `hole i` are NEVER substituted and stay opaque symbolic wires;
    * dead `γ`-arms are pruned whenever `cond` specializes to a constant;
    * static `lutLookup`s are folded ONLY when strictly in bounds (`lutInBounds = true`), preserving
      out-of-bounds rejections identically. -/
def specializeMembraneExpr (tables : List (List Word64)) (pub : List Word64) :
    MembraneExpr → MembraneExpr
  | .pubStatic i => .const64 (pub[i]?.getD 0#64)
  | .hiddenState i => .hiddenState i
  | .hole i => .hole i
  | .const64 v => .const64 v
  | .binOp op a b =>
      foldMembraneBinOp op (specializeMembraneExpr tables pub a) (specializeMembraneExpr tables pub b)
  | .shiftOp op a k =>
      foldMembraneShiftOp op (specializeMembraneExpr tables pub a) k
  | .gamma c t f =>
      let c' := specializeMembraneExpr tables pub c
      let t' := specializeMembraneExpr tables pub t
      let f' := specializeMembraneExpr tables pub f
      match c' with
      | .const64 cv => if cv != 0#64 then t' else f'
      | _ => .gamma c' t' f'
  | .lutLookup tid i =>
      let i' := specializeMembraneExpr tables pub i
      match i' with
      | .const64 kv =>
          if lutInBounds tables tid kv then .const64 (lutRead tables tid kv)
          else .lutLookup tid (.const64 kv)
      | _ => .lutLookup tid i'

private theorem bv64_zero_add (x : Word64) : 0#64 + x = x := by simp
private theorem bv64_add_zero (x : Word64) : x + 0#64 = x := by simp
private theorem bv64_sub_zero (x : Word64) : x - 0#64 = x := by simp
private theorem bv64_zero_mul (x : Word64) : 0#64 * x = 0#64 := BitVec.zero_mul
private theorem bv64_mul_zero (x : Word64) : x * 0#64 = 0#64 := BitVec.mul_zero
private theorem bv64_one_mul (x : Word64) : 1#64 * x = x := BitVec.one_mul x
private theorem bv64_mul_one (x : Word64) : x * 1#64 = x := BitVec.mul_one x
private theorem bv64_zero_and (x : Word64) : 0#64 &&& x = 0#64 := BitVec.zero_and
private theorem bv64_and_zero (x : Word64) : x &&& 0#64 = 0#64 := BitVec.and_zero
private theorem bv64_allOnes_and (x : Word64) : BitVec.allOnes 64 &&& x = x := BitVec.allOnes_and
private theorem bv64_and_allOnes (x : Word64) : x &&& BitVec.allOnes 64 = x := BitVec.and_allOnes
private theorem bv64_zero_or (x : Word64) : 0#64 ||| x = x := BitVec.zero_or
private theorem bv64_or_zero (x : Word64) : x ||| 0#64 = x := BitVec.or_zero
private theorem bv64_allOnes_or (x : Word64) : BitVec.allOnes 64 ||| x = BitVec.allOnes 64 := BitVec.allOnes_or
private theorem bv64_or_allOnes (x : Word64) : x ||| BitVec.allOnes 64 = BitVec.allOnes 64 := BitVec.or_allOnes
private theorem bv64_zero_xor (x : Word64) : 0#64 ^^^ x = x := BitVec.zero_xor
private theorem bv64_xor_zero (x : Word64) : x ^^^ 0#64 = x := BitVec.xor_zero
private theorem bv64_shl_zero (x : Word64) : x <<< 0 = x := BitVec.shiftLeft_zero x
private theorem bv64_lsr_zero (x : Word64) : x >>> 0 = x := BitVec.ushiftRight_zero x

private theorem foldMembraneBinOp_const_left (tables : List (List Word64))
    (pub hid holes : List Word64) (op : WordLcnfBinOp) (ca : Word64) (b : MembraneExpr)
    (hb : ∀ cb, b ≠ .const64 cb) :
    evalMembraneExpr tables pub hid holes (foldMembraneBinOp op (.const64 ca) b) =
      op.eval ca (evalMembraneExpr tables pub hid holes b) ∧
    membraneLutSafe tables pub hid holes (foldMembraneBinOp op (.const64 ca) b) =
      membraneLutSafe tables pub hid holes b := by
  have hUnfold : foldMembraneBinOp op (.const64 ca) b =
      match op with
      | .add64 => if ca == 0#64 then b else .binOp .add64 (.const64 ca) b
      | .mul64 =>
          if ca == 0#64 && isPureNoLut b then .const64 0#64
          else if ca == 1#64 then b
          else .binOp .mul64 (.const64 ca) b
      | .and64 =>
          if ca == 0#64 && isPureNoLut b then .const64 0#64
          else if ca == BitVec.allOnes 64 then b
          else .binOp .and64 (.const64 ca) b
      | .or64 =>
          if ca == 0#64 then b
          else if ca == BitVec.allOnes 64 && isPureNoLut b then .const64 (BitVec.allOnes 64)
          else .binOp .or64 (.const64 ca) b
      | .xor64 => if ca == 0#64 then b else .binOp .xor64 (.const64 ca) b
      | _ => .binOp op (.const64 ca) b := by
    cases b with
    | const64 cb => exact False.elim (hb cb rfl)
    | pubStatic _ | hiddenState _ | hole _ | binOp _ _ _ | shiftOp _ _ _ | gamma _ _ _ | lutLookup _ _ =>
        cases op <;> rfl
  rw [hUnfold]
  cases op with
  | add64 =>
      by_cases h0 : ca = 0#64
      · subst h0; simp [WordLcnfBinOp.eval]
      · simp [beq_eq_false_iff_ne.mpr h0, evalMembraneExpr, membraneLutSafe]
  | sub64 | ltu64 | eq64 => simp [evalMembraneExpr, membraneLutSafe]
  | mul64 =>
      by_cases h0 : ca = 0#64 ∧ isPureNoLut b = true
      · rcases h0 with ⟨rfl, hp⟩
        simp [hp, evalMembraneExpr, membraneLutSafe, WordLcnfBinOp.eval,
          isPureNoLut_implies_lutSafe tables pub hid holes b hp]
      · have h0b : ((ca == 0#64) && isPureNoLut b) = false := by
          cases hc : ca == 0#64 <;> cases hp : isPureNoLut b <;> simp_all
        simp only [h0b, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : ca = 1#64
        · subst h1; simp [WordLcnfBinOp.eval]
        · simp [beq_eq_false_iff_ne.mpr h1, evalMembraneExpr, membraneLutSafe]
  | and64 =>
      by_cases h0 : ca = 0#64 ∧ isPureNoLut b = true
      · rcases h0 with ⟨rfl, hp⟩
        simp only [beq_self_eq_true, hp, Bool.and_self, ↓reduceIte, evalMembraneExpr, membraneLutSafe,
          WordLcnfBinOp.eval, bv64_zero_and, isPureNoLut_implies_lutSafe tables pub hid holes b hp, and_self]
      · have h0b : ((ca == 0#64) && isPureNoLut b) = false := by
          cases hc : ca == 0#64 <;> cases hp : isPureNoLut b <;> simp_all
        simp only [h0b, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : ca = BitVec.allOnes 64
        · subst h1
          simp only [beq_self_eq_true, ↓reduceIte, WordLcnfBinOp.eval, bv64_allOnes_and, and_self]
        · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte, evalMembraneExpr,
            membraneLutSafe, Bool.true_and, and_self]
  | or64 =>
      by_cases h0 : ca = 0#64
      · subst h0; simp [WordLcnfBinOp.eval]
      · simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : ca = BitVec.allOnes 64 ∧ isPureNoLut b = true
        · rcases h1 with ⟨rfl, hp⟩
          simp only [beq_self_eq_true, hp, Bool.and_self, ↓reduceIte, evalMembraneExpr, membraneLutSafe,
            WordLcnfBinOp.eval, bv64_allOnes_or, isPureNoLut_implies_lutSafe tables pub hid holes b hp, and_self]
        · have h1b : ((ca == BitVec.allOnes 64) && isPureNoLut b) = false := by
            cases hc : ca == BitVec.allOnes 64 <;> cases hp : isPureNoLut b <;> simp_all
          simp only [h1b, Bool.false_eq_true, ↓reduceIte, evalMembraneExpr, membraneLutSafe,
            Bool.true_and, and_self]
  | xor64 =>
      by_cases h0 : ca = 0#64
      · subst h0; simp [WordLcnfBinOp.eval]
      · simp [beq_eq_false_iff_ne.mpr h0, evalMembraneExpr, membraneLutSafe]

private theorem foldMembraneBinOp_const_right (tables : List (List Word64))
    (pub hid holes : List Word64) (op : WordLcnfBinOp) (a : MembraneExpr) (cb : Word64)
    (ha : ∀ ca, a ≠ .const64 ca) :
    evalMembraneExpr tables pub hid holes (foldMembraneBinOp op a (.const64 cb)) =
      op.eval (evalMembraneExpr tables pub hid holes a) cb ∧
    membraneLutSafe tables pub hid holes (foldMembraneBinOp op a (.const64 cb)) =
      membraneLutSafe tables pub hid holes a := by
  have hUnfold : foldMembraneBinOp op a (.const64 cb) =
      match op with
      | .add64 => if cb == 0#64 then a else .binOp .add64 a (.const64 cb)
      | .sub64 => if cb == 0#64 then a else .binOp .sub64 a (.const64 cb)
      | .mul64 =>
          if cb == 0#64 && isPureNoLut a then .const64 0#64
          else if cb == 1#64 then a
          else .binOp .mul64 a (.const64 cb)
      | .and64 =>
          if cb == 0#64 && isPureNoLut a then .const64 0#64
          else if cb == BitVec.allOnes 64 then a
          else .binOp .and64 a (.const64 cb)
      | .or64 =>
          if cb == 0#64 then a
          else if cb == BitVec.allOnes 64 && isPureNoLut a then .const64 (BitVec.allOnes 64)
          else .binOp .or64 a (.const64 cb)
      | .xor64 => if cb == 0#64 then a else .binOp .xor64 a (.const64 cb)
      | _ => .binOp op a (.const64 cb) := by
    cases a with
    | const64 ca => exact False.elim (ha ca rfl)
    | pubStatic _ | hiddenState _ | hole _ | binOp _ _ _ | shiftOp _ _ _ | gamma _ _ _ | lutLookup _ _ =>
        cases op <;> rfl
  rw [hUnfold]
  cases op with
  | add64 =>
      by_cases h0 : cb = 0#64
      · subst h0; simp [WordLcnfBinOp.eval]
      · simp [beq_eq_false_iff_ne.mpr h0, evalMembraneExpr, membraneLutSafe]
  | sub64 =>
      by_cases h0 : cb = 0#64
      · subst h0; simp [WordLcnfBinOp.eval]
      · simp [beq_eq_false_iff_ne.mpr h0, evalMembraneExpr, membraneLutSafe]
  | ltu64 | eq64 => simp [evalMembraneExpr, membraneLutSafe]
  | mul64 =>
      by_cases h0 : cb = 0#64 ∧ isPureNoLut a = true
      · rcases h0 with ⟨rfl, hp⟩
        simp [hp, evalMembraneExpr, membraneLutSafe, WordLcnfBinOp.eval,
          isPureNoLut_implies_lutSafe tables pub hid holes a hp]
      · have h0b : ((cb == 0#64) && isPureNoLut a) = false := by
          cases hc : cb == 0#64 <;> cases hp : isPureNoLut a <;> simp_all
        simp only [h0b, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : cb = 1#64
        · subst h1; simp [WordLcnfBinOp.eval]
        · simp [beq_eq_false_iff_ne.mpr h1, evalMembraneExpr, membraneLutSafe]
  | and64 =>
      by_cases h0 : cb = 0#64 ∧ isPureNoLut a = true
      · rcases h0 with ⟨rfl, hp⟩
        simp only [beq_self_eq_true, hp, Bool.and_self, ↓reduceIte, evalMembraneExpr, membraneLutSafe,
          WordLcnfBinOp.eval, bv64_and_zero, isPureNoLut_implies_lutSafe tables pub hid holes a hp, and_self]
      · have h0b : ((cb == 0#64) && isPureNoLut a) = false := by
          cases hc : cb == 0#64 <;> cases hp : isPureNoLut a <;> simp_all
        simp only [h0b, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : cb = BitVec.allOnes 64
        · subst h1
          simp only [beq_self_eq_true, ↓reduceIte, WordLcnfBinOp.eval, bv64_and_allOnes, and_self]
        · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte, evalMembraneExpr,
            membraneLutSafe, Bool.and_true, and_self]
  | or64 =>
      by_cases h0 : cb = 0#64
      · subst h0; simp [WordLcnfBinOp.eval]
      · simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : cb = BitVec.allOnes 64 ∧ isPureNoLut a = true
        · rcases h1 with ⟨rfl, hp⟩
          simp only [beq_self_eq_true, hp, Bool.and_self, ↓reduceIte, evalMembraneExpr, membraneLutSafe,
            WordLcnfBinOp.eval, bv64_or_allOnes, isPureNoLut_implies_lutSafe tables pub hid holes a hp, and_self]
        · have h1b : ((cb == BitVec.allOnes 64) && isPureNoLut a) = false := by
            cases hc : cb == BitVec.allOnes 64 <;> cases hp : isPureNoLut a <;> simp_all
          simp only [h1b, Bool.false_eq_true, ↓reduceIte, evalMembraneExpr, membraneLutSafe,
            Bool.and_true, and_self]
  | xor64 =>
      by_cases h0 : cb = 0#64
      · subst h0; simp [WordLcnfBinOp.eval]
      · simp [beq_eq_false_iff_ne.mpr h0, evalMembraneExpr, membraneLutSafe]

private theorem foldMembraneBinOp_spec (tables : List (List Word64))
    (pub hid holes : List Word64) (op : WordLcnfBinOp) (a b : MembraneExpr) :
    evalMembraneExpr tables pub hid holes (foldMembraneBinOp op a b) =
      op.eval (evalMembraneExpr tables pub hid holes a) (evalMembraneExpr tables pub hid holes b) ∧
    membraneLutSafe tables pub hid holes (foldMembraneBinOp op a b) =
      (membraneLutSafe tables pub hid holes a && membraneLutSafe tables pub hid holes b) := by
  by_cases ha : ∃ ca, a = .const64 ca
  · obtain ⟨ca, rfl⟩ := ha
    by_cases hb : ∃ cb, b = .const64 cb
    · obtain ⟨cb, rfl⟩ := hb
      cases op <;> exact ⟨rfl, rfl⟩
    · have hbn : ∀ cb, b ≠ .const64 cb := fun cb h => hb ⟨cb, h⟩
      have h := foldMembraneBinOp_const_left tables pub hid holes op ca b hbn
      exact ⟨h.1, by simp only [membraneLutSafe, Bool.true_and]; exact h.2⟩
  · by_cases hb : ∃ cb, b = .const64 cb
    · obtain ⟨cb, rfl⟩ := hb
      have han : ∀ ca, a ≠ .const64 ca := fun ca h => ha ⟨ca, h⟩
      have h := foldMembraneBinOp_const_right tables pub hid holes op a cb han
      exact ⟨h.1, by simp only [membraneLutSafe, Bool.and_true]; exact h.2⟩
    · have hFold : foldMembraneBinOp op a b = .binOp op a b := by
        cases a with
        | const64 ca => exact False.elim (ha ⟨ca, rfl⟩)
        | pubStatic _ | hiddenState _ | hole _ | binOp _ _ _ | shiftOp _ _ _ | gamma _ _ _ | lutLookup _ _ =>
            cases b with
            | const64 cb => exact False.elim (hb ⟨cb, rfl⟩)
            | pubStatic _ | hiddenState _ | hole _ | binOp _ _ _ | shiftOp _ _ _ | gamma _ _ _ | lutLookup _ _ =>
                cases op <;> rfl
      rw [hFold]
      exact ⟨rfl, rfl⟩

private theorem foldMembraneShiftOp_spec (tables : List (List Word64))
    (pub hid holes : List Word64) (op : WordLcnfShiftOp) (a : MembraneExpr) (k : Nat) :
    evalMembraneExpr tables pub hid holes (foldMembraneShiftOp op a k) =
      op.eval (evalMembraneExpr tables pub hid holes a) k ∧
    membraneLutSafe tables pub hid holes (foldMembraneShiftOp op a k) =
      membraneLutSafe tables pub hid holes a := by
  cases a with
  | const64 v => exact ⟨rfl, rfl⟩
  | pubStatic _ | hiddenState _ | hole _ | binOp _ _ _ | shiftOp _ _ _ | gamma _ _ _ | lutLookup _ _ =>
      simp only [foldMembraneShiftOp]
      by_cases h0 : k % 64 = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte]
        cases op with
        | shl64 => simp [WordLcnfShiftOp.eval, h0]
        | lsr64 => simp [WordLcnfShiftOp.eval, h0]
      · have hne : (k % 64 == 0) = false := beq_eq_false_iff_ne.mpr h0
        simp [hne, evalMembraneExpr, membraneLutSafe]

/-- Simultaneous evaluation & guarded `SelfShout` LUT-safety preservation of `specializeMembraneExpr`. -/
theorem specializeMembraneExpr_spec (tables : List (List Word64))
    (pub hid holes : List Word64) :
    ∀ e : MembraneExpr,
      evalMembraneExpr tables [] hid holes (specializeMembraneExpr tables pub e) =
        evalMembraneExpr tables pub hid holes e ∧
      membraneLutSafe tables [] hid holes (specializeMembraneExpr tables pub e) =
        membraneLutSafe tables pub hid holes e
  | .pubStatic i => by simp [specializeMembraneExpr, evalMembraneExpr, membraneLutSafe]
  | .hiddenState i => by simp [specializeMembraneExpr, evalMembraneExpr, membraneLutSafe]
  | .hole i => by simp [specializeMembraneExpr, evalMembraneExpr, membraneLutSafe]
  | .const64 v => by simp [specializeMembraneExpr, evalMembraneExpr, membraneLutSafe]
  | .binOp op a b => by
      obtain ⟨heA, hsA⟩ := specializeMembraneExpr_spec tables pub hid holes a
      obtain ⟨heB, hsB⟩ := specializeMembraneExpr_spec tables pub hid holes b
      obtain ⟨hfE, hfS⟩ := foldMembraneBinOp_spec tables [] hid holes op
        (specializeMembraneExpr tables pub a) (specializeMembraneExpr tables pub b)
      simp only [specializeMembraneExpr, evalMembraneExpr, membraneLutSafe]
      exact ⟨by rw [hfE, heA, heB], by rw [hfS, hsA, hsB]⟩
  | .shiftOp op a k => by
      obtain ⟨heA, hsA⟩ := specializeMembraneExpr_spec tables pub hid holes a
      obtain ⟨hfE, hfS⟩ := foldMembraneShiftOp_spec tables [] hid holes op
        (specializeMembraneExpr tables pub a) k
      simp only [specializeMembraneExpr, evalMembraneExpr, membraneLutSafe]
      exact ⟨by rw [hfE, heA], by rw [hfS, hsA]⟩
  | .gamma c t f => by
      obtain ⟨heC, hsC⟩ := specializeMembraneExpr_spec tables pub hid holes c
      obtain ⟨heT, hsT⟩ := specializeMembraneExpr_spec tables pub hid holes t
      obtain ⟨heF, hsF⟩ := specializeMembraneExpr_spec tables pub hid holes f
      let c' := specializeMembraneExpr tables pub c
      let t' := specializeMembraneExpr tables pub t
      let f' := specializeMembraneExpr tables pub f
      by_cases hConst : ∃ cv, c' = .const64 cv
      · obtain ⟨cv, hEq⟩ := hConst
        have hSpec : specializeMembraneExpr tables pub (.gamma c t f) = if cv != 0#64 then t' else f' := by
          simp only [specializeMembraneExpr]
          change (match c' with | .const64 cv => if cv != 0#64 then t' else f' | _ => .gamma c' t' f') = _
          rw [hEq]
        rw [hSpec]
        have heC' : cv = evalMembraneExpr tables pub hid holes c := by
          simpa [c', hEq, evalMembraneExpr] using heC
        have hsC' : true = membraneLutSafe tables pub hid holes c := by
          simpa [c', hEq, membraneLutSafe] using hsC
        simp only [evalMembraneExpr, membraneLutSafe, ← heC', ← hsC', Bool.true_and]
        by_cases hnz : cv != 0#64 <;> simp [hnz, t', f', heT, hsT, heF, hsF]
      · have hSpec : specializeMembraneExpr tables pub (.gamma c t f) = .gamma c' t' f' := by
          simp only [specializeMembraneExpr]
          change (match c' with | .const64 cv => if cv != 0#64 then t' else f' | _ => .gamma c' t' f') = _
          cases hEq : c' with
          | const64 cv => exact False.elim (hConst ⟨cv, hEq⟩)
          | pubStatic _ | hiddenState _ | hole _ | binOp _ _ _ | shiftOp _ _ _ | gamma _ _ _ | lutLookup _ _ => rfl
        rw [hSpec]
        simp only [evalMembraneExpr, membraneLutSafe]
        rw [heC, hsC, heT, hsT, heF, hsF]
        exact ⟨rfl, rfl⟩
  | .lutLookup tid i => by
      obtain ⟨heI, hsI⟩ := specializeMembraneExpr_spec tables pub hid holes i
      let i' := specializeMembraneExpr tables pub i
      by_cases hConst : ∃ kv, i' = .const64 kv
      · obtain ⟨kv, hEq⟩ := hConst
        have hSpec : specializeMembraneExpr tables pub (.lutLookup tid i) =
            if lutInBounds tables tid kv then MembraneExpr.const64 (lutRead tables tid kv)
            else MembraneExpr.lutLookup tid (MembraneExpr.const64 kv) := by
          simp only [specializeMembraneExpr]
          change (match i' with
            | MembraneExpr.const64 kv =>
                if lutInBounds tables tid kv then MembraneExpr.const64 (lutRead tables tid kv)
                else MembraneExpr.lutLookup tid (MembraneExpr.const64 kv)
            | _ => MembraneExpr.lutLookup tid i') = _
          rw [hEq]
        rw [hSpec]
        have heI' : kv = evalMembraneExpr tables pub hid holes i := by
          simpa [i', hEq, evalMembraneExpr] using heI
        have hsI' : true = membraneLutSafe tables pub hid holes i := by
          simpa [i', hEq, membraneLutSafe] using hsI
        by_cases hIn : lutInBounds tables tid kv = true <;>
          simp [hIn, evalMembraneExpr, membraneLutSafe, ← heI', ← hsI']
      · have hSpec : specializeMembraneExpr tables pub (.lutLookup tid i) = .lutLookup tid i' := by
          simp only [specializeMembraneExpr]
          change (match i' with
            | MembraneExpr.const64 kv =>
                if lutInBounds tables tid kv then MembraneExpr.const64 (lutRead tables tid kv)
                else MembraneExpr.lutLookup tid (MembraneExpr.const64 kv)
            | _ => MembraneExpr.lutLookup tid i') = _
          cases hEq : i' with
          | const64 kv => exact False.elim (hConst ⟨kv, hEq⟩)
          | pubStatic _ | hiddenState _ | hole _ | binOp _ _ _ | shiftOp _ _ _ | gamma _ _ _ | lutLookup _ _ => rfl
        rw [hSpec]
        simp only [evalMembraneExpr, membraneLutSafe]
        rw [heI, hsI]
        exact ⟨rfl, rfl⟩

/-! ### 3-Point Binding-Time Analysis (`PubPolicy < PrivFrozen < DynHole`) -/

/-- Three-point binding-time lattice enforcing non-interference in partial evaluation & CSE:
    * `pubPolicy`: static public policy expression (folded at membrane capture time);
    * `privFrozen`: depends on `hiddenOwnerState` (committed into `C_membrane`, NEVER folded or
      value-aliased into public circuit topology!);
    * `dynHole`: depends on runtime `counterpartyHoles`. -/
inductive BtaTier where
  | pubPolicy
  | privFrozen
  | dynHole
  deriving DecidableEq, Repr

/-- Lattice join `max` on `PubPolicy < PrivFrozen < DynHole`. -/
def btaJoin : BtaTier → BtaTier → BtaTier
  | .dynHole, _ | _, .dynHole => .dynHole
  | .privFrozen, _ | _, .privFrozen => .privFrozen
  | .pubPolicy, .pubPolicy => .pubPolicy

/-- Static 3-point BTA classification of a `MembraneExpr`. -/
def btaOf : MembraneExpr → BtaTier
  | .pubStatic _ | .const64 _ => .pubPolicy
  | .hiddenState _ => .privFrozen
  | .hole _ => .dynHole
  | .binOp _ a b => btaJoin (btaOf a) (btaOf b)
  | .shiftOp _ a _ => btaOf a
  | .gamma c t f => btaJoin (btaOf c) (btaJoin (btaOf t) (btaOf f))
  | .lutLookup _ i => btaOf i

/-- Every pure `pubPolicy`-tier expression folds completely to a single `.const64` under
    `specializeMembraneExpr`! -/
theorem specializeMembraneExpr_pubPolicy_folds_const (tables : List (List Word64)) (pub : List Word64) :
    ∀ e : MembraneExpr, btaOf e = .pubPolicy → isPureNoLut e = true →
      ∃ v : Word64, specializeMembraneExpr tables pub e = .const64 v
  | .pubStatic i, _, _ => ⟨pub[i]?.getD 0#64, rfl⟩
  | .const64 v, _, _ => ⟨v, rfl⟩
  | .hiddenState _, h, _ => by cases h
  | .hole _, h, _ => by cases h
  | .lutLookup _ _, _, hp => by cases hp
  | .binOp op a b, h, hp => by
      simp only [btaOf] at h
      simp only [isPureNoLut, Bool.and_eq_true] at hp
      have ha : btaOf a = .pubPolicy := by cases ha' : btaOf a <;> cases hb' : btaOf b <;> simp_all [btaJoin]
      have hb : btaOf b = .pubPolicy := by cases ha' : btaOf a <;> cases hb' : btaOf b <;> simp_all [btaJoin]
      obtain ⟨va, hva⟩ := specializeMembraneExpr_pubPolicy_folds_const tables pub a ha hp.1
      obtain ⟨vb, hvb⟩ := specializeMembraneExpr_pubPolicy_folds_const tables pub b hb hp.2
      exact ⟨op.eval va vb, by simp [specializeMembraneExpr, hva, hvb, foldMembraneBinOp]⟩
  | .shiftOp op a k, h, hp => by
      obtain ⟨va, hva⟩ := specializeMembraneExpr_pubPolicy_folds_const tables pub a h hp
      exact ⟨op.eval va k, by simp [specializeMembraneExpr, hva, foldMembraneShiftOp]⟩
  | .gamma c t f, h, hp => by
      simp only [btaOf] at h
      simp only [isPureNoLut, Bool.and_eq_true] at hp
      have hc : btaOf c = .pubPolicy := by
        cases hc' : btaOf c <;> cases ht' : btaOf t <;> cases hf' : btaOf f <;> simp_all [btaJoin]
      have ht : btaOf t = .pubPolicy := by
        cases hc' : btaOf c <;> cases ht' : btaOf t <;> cases hf' : btaOf f <;> simp_all [btaJoin]
      have hf : btaOf f = .pubPolicy := by
        cases hc' : btaOf c <;> cases ht' : btaOf t <;> cases hf' : btaOf f <;> simp_all [btaJoin]
      obtain ⟨vc, hvc⟩ := specializeMembraneExpr_pubPolicy_folds_const tables pub c hc hp.1.1
      obtain ⟨vt, hvt⟩ := specializeMembraneExpr_pubPolicy_folds_const tables pub t ht hp.1.2
      obtain ⟨vf, hvf⟩ := specializeMembraneExpr_pubPolicy_folds_const tables pub f hf hp.2
      by_cases hnz : vc != 0#64
      · exact ⟨vt, by simp [specializeMembraneExpr, hvc, hvt, hnz]⟩
      · exact ⟨vf, by simp [specializeMembraneExpr, hvc, hvf, hnz]⟩

/-! ## 4. Salted `Digest50` Membrane Commitment, Constructive Collision Witness & `captureBushelMembrane` -/

/-- 400-bit (`50`-byte) `TurboShake12` commitment digest. -/
abbrev Digest50 := BitVec 400

/-- Constructive hash collision witness for any digest function `H : List UInt8 → Digest50`
    (no injectivity axioms on `H`). -/
structure HashCollisionWitness (H : List UInt8 → Digest50) where
  msg1 : List UInt8
  msg2 : List UInt8
  ne : msg1 ≠ msg2
  hash_eq : H msg1 = H msg2

/-- Existence of a hash collision for `H`. -/
def HasHashCollision (H : List UInt8 → Digest50) : Prop :=
  Nonempty (HashCollisionWitness H)

/-- Canonical ASCII domain tag `"MEMBRANE_V1"` (11 bytes). -/
def membraneTagBytes : List UInt8 :=
  "MEMBRANE_V1".toUTF8.toList

/-- Little-endian 8-byte serialization of a `Word64`. -/
def word64ToLeBytes (w : Word64) : List UInt8 :=
  [ UInt8.ofNat (w.toNat % 256),
    UInt8.ofNat ((w.toNat / 2 ^ 8) % 256),
    UInt8.ofNat ((w.toNat / 2 ^ 16) % 256),
    UInt8.ofNat ((w.toNat / 2 ^ 24) % 256),
    UInt8.ofNat ((w.toNat / 2 ^ 32) % 256),
    UInt8.ofNat ((w.toNat / 2 ^ 40) % 256),
    UInt8.ofNat ((w.toNat / 2 ^ 48) % 256),
    UInt8.ofNat ((w.toNat / 2 ^ 56) % 256) ]

private theorem word64ToLeBytes_len (w : Word64) : (word64ToLeBytes w).length = 8 := rfl

private theorem uint8_ofNat_mod256 (n : Nat) : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
  change (BitVec.ofNat 8 (n % 256)).toNat = n % 256
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.mod_lt n (by decide))

private theorem word64ToLeBytes_injective {w1 w2 : Word64}
    (h : word64ToLeBytes w1 = word64ToLeBytes w2) : w1 = w2 := by
  have hb : ∀ k < 8, ((w1.toNat / 2 ^ (8 * k)) % 256) = ((w2.toNat / 2 ^ (8 * k)) % 256) := by
    intro k hk
    have hElem := congrArg (fun l => (l[k]?.getD 0).toNat) h
    have h8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa [word64ToLeBytes, uint8_ofNat_mod256] using hElem
  apply BitVec.eq_of_toNat_eq
  have hlt1 : w1.toNat < 2 ^ 64 := w1.isLt
  have hlt2 : w2.toNat < 2 ^ 64 := w2.isLt
  have h0 := hb 0 (by decide)
  have h1 := hb 1 (by decide)
  have h2 := hb 2 (by decide)
  have h3 := hb 3 (by decide)
  have h4 := hb 4 (by decide)
  have h5 := hb 5 (by decide)
  have h6 := hb 6 (by decide)
  have h7 := hb 7 (by decide)
  omega

private theorem flatMap_word64ToLeBytes_len (ws : List Word64) :
    (ws.flatMap word64ToLeBytes).length = 8 * ws.length := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [word64ToLeBytes_len, ih]; omega

private theorem flatMap_word64ToLeBytes_injective :
    ∀ {ws1 ws2 : List Word64},
      ws1.flatMap word64ToLeBytes = ws2.flatMap word64ToLeBytes → ws1 = ws2
  | [], [], _ => rfl
  | [], w :: ws, h => by
      have hLen := congrArg List.length h
      rw [flatMap_word64ToLeBytes_len, flatMap_word64ToLeBytes_len] at hLen
      simp at hLen
  | w :: ws, [], h => by
      have hLen := congrArg List.length h
      rw [flatMap_word64ToLeBytes_len, flatMap_word64ToLeBytes_len] at hLen
      simp at hLen
  | w1 :: r1, w2 :: r2, h => by
      simp only [List.flatMap_cons] at h
      have hHead : word64ToLeBytes w1 = word64ToLeBytes w2 := by
        have ht := congrArg (List.take 8) h
        rw [List.take_append_of_le_length (by rw [word64ToLeBytes_len]; exact Nat.le_refl 8),
            List.take_append_of_le_length (by rw [word64ToLeBytes_len]; exact Nat.le_refl 8),
            List.take_of_length_le (by rw [word64ToLeBytes_len]; exact Nat.le_refl 8),
            List.take_of_length_le (by rw [word64ToLeBytes_len]; exact Nat.le_refl 8)] at ht
        exact ht
      have hTail : r1.flatMap word64ToLeBytes = r2.flatMap word64ToLeBytes := by
        have hd := congrArg (List.drop 8) h
        rw [List.drop_append_of_le_length (by rw [word64ToLeBytes_len]; exact Nat.le_refl 8),
            List.drop_append_of_le_length (by rw [word64ToLeBytes_len]; exact Nat.le_refl 8),
            List.drop_of_length_le (by rw [word64ToLeBytes_len]; exact Nat.le_refl 8),
            List.drop_of_length_le (by rw [word64ToLeBytes_len]; exact Nat.le_refl 8)] at hd
        simpa using hd
      rw [word64ToLeBytes_injective hHead, flatMap_word64ToLeBytes_injective hTail]

/-- Canonical byte preimage `"MEMBRANE_V1" || hiddenOwnerState || membraneSalt`
    (`11 + 8 * hiddenOwnerState.length + 32` bytes). -/
def encodeMembranePreimage (hiddenOwnerState : List Word64) (membraneSalt : Vector Word64 4) :
    List UInt8 :=
  membraneTagBytes ++
  hiddenOwnerState.flatMap word64ToLeBytes ++
  membraneSalt.toList.flatMap word64ToLeBytes

/-- **Unambiguous Prefix-Free Encoding**:
    Because `membraneTagBytes` has fixed length `11`, `membraneSalt` has fixed length `4 * 8 = 32`,
    and each `Word64` is `8` LE bytes, `encodeMembranePreimage` is strictly injective over ALL
    `hiddenOwnerState` lengths and salts! -/
theorem encodeMembranePreimage_injective
    {h1 h2 : List Word64} {s1 s2 : Vector Word64 4}
    (hEq : encodeMembranePreimage h1 s1 = encodeMembranePreimage h2 s2) :
    h1 = h2 ∧ s1 = s2 := by
  unfold encodeMembranePreimage at hEq
  rw [List.append_assoc, List.append_assoc] at hEq
  have hBody : h1.flatMap word64ToLeBytes ++ s1.toList.flatMap word64ToLeBytes =
      h2.flatMap word64ToLeBytes ++ s2.toList.flatMap word64ToLeBytes :=
    List.append_cancel_left hEq
  have hLenEq : h1.length = h2.length := by
    have hL := congrArg List.length hBody
    simp only [List.length_append, flatMap_word64ToLeBytes_len, Vector.length_toList] at hL
    omega
  have hHBytes : h1.flatMap word64ToLeBytes = h2.flatMap word64ToLeBytes := by
    have ht := congrArg (List.take (8 * h1.length)) hBody
    have hLen1 : (h1.flatMap word64ToLeBytes).length = 8 * h1.length := flatMap_word64ToLeBytes_len h1
    have hLen2 : (h2.flatMap word64ToLeBytes).length = 8 * h1.length := by
      rw [hLenEq]; exact flatMap_word64ToLeBytes_len h2
    rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at ht
    exact ht
  have hSBytes : s1.toList.flatMap word64ToLeBytes = s2.toList.flatMap word64ToLeBytes := by
    rw [hHBytes] at hBody
    exact List.append_cancel_left hBody
  have hH : h1 = h2 := flatMap_word64ToLeBytes_injective hHBytes
  have hSL : s1.toList = s2.toList := flatMap_word64ToLeBytes_injective hSBytes
  have hS : s1 = s2 := by
    apply Vector.ext
    intro i hi
    have hGet := congrArg (fun l => l[i]?) hSL
    simpa [hi] using hGet
  exact ⟨hH, hS⟩

/-- Salted 50-byte `Digest50` commitment to `hiddenOwnerState`:
    `C_membrane = H("MEMBRANE_V1" || hiddenOwnerState || membraneSalt)`. -/
def commitMembraneState (H : List UInt8 → Digest50)
    (hiddenOwnerState : List Word64) (membraneSalt : Vector Word64 4) : Digest50 :=
  H (encodeMembranePreimage hiddenOwnerState membraneSalt)

/-- **Constructive Commitment Binding (no injectivity assumptions on `H`)**:
    Any two openings matching the same `C_membrane` are either identical OR constructively exhibit
    an explicit `HashCollisionWitness H`! -/
theorem membraneCommitment_binding (H : List UInt8 → Digest50)
    {h1 h2 : List Word64} {s1 s2 : Vector Word64 4}
    (hEq : commitMembraneState H h1 s1 = commitMembraneState H h2 s2) :
    (h1 = h2 ∧ s1 = s2) ∨ HasHashCollision H := by
  by_cases hMsg : encodeMembranePreimage h1 s1 = encodeMembranePreimage h2 s2
  · exact Or.inl (encodeMembranePreimage_injective hMsg)
  · exact Or.inr ⟨⟨encodeMembranePreimage h1 s1, encodeMembranePreimage h2 s2, hMsg, hEq⟩⟩

/-- Multi-output `Bushel` membrane specification parameterized over the 3 input tiers. -/
structure BushelMembraneSpec where
  numPubStatic : Nat
  numHiddenState : Nat
  numHoles : Nat
  outputs : List MembraneExpr
  deriving DecidableEq, Repr

/-- Public residual circuit verifying key (`vk_residual`) emitted by `captureBushelMembrane`:
    contains ONLY the 1st-Futamura-specialized residual expressions and gate/LUT topology,
    100% independent of `hiddenOwnerState` and `membraneSalt`! -/
structure ResidualCircuitVk where
  numHiddenState : Nat
  numHoles : Nat
  residualOutputs : List MembraneExpr
  gateCount : Nat
  lutCount : Nat
  deriving DecidableEq, Repr

/-- Output of two-boundary `1st Futamura` membrane capture:
    public `vkResidual` + salted 50-byte commitment `membraneCommitment`. -/
structure CapturedBushelMembrane where
  vkResidual : ResidualCircuitVk
  membraneCommitment : Digest50
  deriving DecidableEq, Repr

/-- Evaluate all outputs of a `BushelMembraneSpec` on `(pub, hid, holes)`. -/
def evalMembraneOutputs (tables : List (List Word64))
    (pub hid holes : List Word64) (outs : List MembraneExpr) : List Word64 :=
  outs.map (evalMembraneExpr tables pub hid holes)

/-- Check guarded `SelfShout` LUT safety across all outputs of a membrane. -/
def membraneOutputsLutSafe (tables : List (List Word64))
    (pub hid holes : List Word64) (outs : List MembraneExpr) : Bool :=
  outs.all (membraneLutSafe tables pub hid holes)

/-- Build the public `ResidualCircuitVk` by 1st Futamura specialization on `publicPolicyStatic` ONLY. -/
def buildResidualVk (tables : List (List Word64)) (spec : BushelMembraneSpec)
    (publicPolicyStatic : List Word64) : ResidualCircuitVk :=
  let resOuts := spec.outputs.map (specializeMembraneExpr tables publicPolicyStatic)
  { numHiddenState := spec.numHiddenState
    numHoles := spec.numHoles
    residualOutputs := resOuts
    gateCount := (resOuts.map MembraneExpr.gateCount).sum
    lutCount := (resOuts.map MembraneExpr.lutCount).sum }

/-- **Two-Boundary `1st Futamura` Membrane Capture (`captureBushelMembrane`)**:
    1. Specializes `spec` ONLY on `publicPolicyStatic` to obtain the shrunk public `vkResidual`;
    2. Commits `hiddenOwnerState` with `membraneSalt` into `C_membrane = H("MEMBRANE_V1" || hiddenOwnerState || membraneSalt)`. -/
def captureBushelMembrane (H : List UInt8 → Digest50) (tables : List (List Word64))
    (spec : BushelMembraneSpec) (publicPolicyStatic : List Word64)
    (hiddenOwnerState : List Word64) (membraneSalt : Vector Word64 4) : CapturedBushelMembrane :=
  { vkResidual := buildResidualVk tables spec publicPolicyStatic
    membraneCommitment := commitMembraneState H hiddenOwnerState membraneSalt }

/-! ## 5. Master Theorems: Evaluation, Guarded `lutSafe`, Zero Meta-Leakage & Constructive Fill Soundness -/

/-- **Theorem 1 (`futamuraMembrane_eval_eq`)**:
    Evaluating the 1st-Futamura-specialized residual circuit `vkResidual` on `(hiddenOwnerState, counterpartyHoles)`
    yields the EXACT SAME `Word64` outputs as evaluating the full unspecialized `Bushel` specification
    on `(publicPolicyStatic, hiddenOwnerState, counterpartyHoles)`. -/
theorem futamuraMembrane_eval_eq (H : List UInt8 → Digest50) (tables : List (List Word64))
    (spec : BushelMembraneSpec)
    (publicPolicyStatic hiddenOwnerState counterpartyHoles : List Word64)
    (membraneSalt : Vector Word64 4) :
    let cap := captureBushelMembrane H tables spec publicPolicyStatic hiddenOwnerState membraneSalt
    evalMembraneOutputs tables [] hiddenOwnerState counterpartyHoles cap.vkResidual.residualOutputs =
      evalMembraneOutputs tables publicPolicyStatic hiddenOwnerState counterpartyHoles spec.outputs := by
  simp only [captureBushelMembrane, buildResidualVk, evalMembraneOutputs, List.map_map]
  exact List.map_congr_left fun e _ =>
    (specializeMembraneExpr_spec tables publicPolicyStatic hiddenOwnerState counterpartyHoles e).1

/-- **Theorem 2 (`futamuraMembrane_lutSafe_preserved`)**:
    1st Futamura specialization preserves guarded `SelfShout` LUT safety **identically**:
    an active-path out-of-bounds LUT is never silently dropped, and dead `γ`-arm LUTs are pruned cleanly. -/
theorem futamuraMembrane_lutSafe_preserved (H : List UInt8 → Digest50) (tables : List (List Word64))
    (spec : BushelMembraneSpec)
    (publicPolicyStatic hiddenOwnerState counterpartyHoles : List Word64)
    (membraneSalt : Vector Word64 4) :
    let cap := captureBushelMembrane H tables spec publicPolicyStatic hiddenOwnerState membraneSalt
    membraneOutputsLutSafe tables [] hiddenOwnerState counterpartyHoles cap.vkResidual.residualOutputs =
      membraneOutputsLutSafe tables publicPolicyStatic hiddenOwnerState counterpartyHoles spec.outputs := by
  simp only [captureBushelMembrane, buildResidualVk, membraneOutputsLutSafe]
  induction spec.outputs with
  | nil => rfl
  | cons e es ih =>
      simp only [List.map_cons, List.all_cons,
        (specializeMembraneExpr_spec tables publicPolicyStatic hiddenOwnerState counterpartyHoles e).2, ih]

/-- **Theorem 3 (`residualTopology_independent_of_hiddenState`)**:
    **Zero Meta-Leakage Through Circuit Shape**:
    For ANY two secret owner states `hidden1`, `hidden2` and ANY two salts `salt1`, `salt2`,
    the public residual circuit verifying key `vkResidual` (its AST/gate graph, gate count, and LUT
    count) is **100% identical**! -/
theorem residualTopology_independent_of_hiddenState (H : List UInt8 → Digest50)
    (tables : List (List Word64)) (spec : BushelMembraneSpec)
    (publicPolicyStatic hidden1 hidden2 : List Word64)
    (salt1 salt2 : Vector Word64 4) :
    (captureBushelMembrane H tables spec publicPolicyStatic hidden1 salt1).vkResidual =
      (captureBushelMembrane H tables spec publicPolicyStatic hidden2 salt2).vkResidual :=
  rfl

/-- **Theorem 4 (`membraneFill_verified_sound`)**:
    Constructive end-to-end soundness of a verified counterparty fill against a captured membrane
    `(vkResidual, C_membrane)`:
    if the prover opens `(hidFill, saltFill)` matching `C_membrane` and satisfying `vkResidual`
    with `lutSafe = true`, then **EITHER** the fill enforces the exact original joint law on the
    owner's genuine `(hiddenOwnerState, membraneSalt)` with `lutSafe = true`, **OR** we obtain an
    explicit `HashCollisionWitness H`! -/
theorem membraneFill_verified_sound (H : List UInt8 → Digest50)
    (tables : List (List Word64)) (spec : BushelMembraneSpec)
    (pub hidOwner hidFill holes outs : List Word64)
    (saltOwner saltFill : Vector Word64 4)
    (hCommit : commitMembraneState H hidFill saltFill =
      (captureBushelMembrane H tables spec pub hidOwner saltOwner).membraneCommitment)
    (hEval : evalMembraneOutputs tables [] hidFill holes
      (captureBushelMembrane H tables spec pub hidOwner saltOwner).vkResidual.residualOutputs = outs)
    (hSafe : membraneOutputsLutSafe tables [] hidFill holes
      (captureBushelMembrane H tables spec pub hidOwner saltOwner).vkResidual.residualOutputs = true) :
    (hidFill = hidOwner ∧
     saltFill = saltOwner ∧
     outs = evalMembraneOutputs tables pub hidOwner holes spec.outputs ∧
     membraneOutputsLutSafe tables pub hidOwner holes spec.outputs = true) ∨
    HasHashCollision H := by
  rcases membraneCommitment_binding H hCommit with ⟨rfl, rfl⟩ | hColl
  · refine Or.inl ⟨rfl, rfl, ?_, ?_⟩
    · rw [← hEval]
      exact futamuraMembrane_eval_eq H tables spec pub hidFill holes saltFill
    · rw [← hSafe]
      exact (futamuraMembrane_lutSafe_preserved H tables spec pub hidFill holes saltFill).symm
  · exact Or.inr hColl

/-! ## 6. Concrete Falsifiers & Circuit Shrinkage Witnesses -/

/-- Naive (INSECURE!) specializer that folds `hiddenOwnerState` directly into the public circuit,
    included purely as a formal falsifier witnessing why two-boundary commitment is mandatory! -/
def naiveInsecureFoldHidden (tables : List (List Word64)) (pub hid : List Word64) :
    MembraneExpr → MembraneExpr
  | .pubStatic i => .const64 (pub[i]?.getD 0#64)
  | .hiddenState i => .const64 (hid[i]?.getD 0#64)
  | .hole i => .hole i
  | .const64 v => .const64 v
  | .binOp op a b =>
      foldMembraneBinOp op (naiveInsecureFoldHidden tables pub hid a) (naiveInsecureFoldHidden tables pub hid b)
  | .shiftOp op a k =>
      foldMembraneShiftOp op (naiveInsecureFoldHidden tables pub hid a) k
  | .gamma c t f =>
      let c' := naiveInsecureFoldHidden tables pub hid c
      let t' := naiveInsecureFoldHidden tables pub hid t
      let f' := naiveInsecureFoldHidden tables pub hid f
      match c' with
      | .const64 cv => if cv != 0#64 then t' else f'
      | _ => .gamma c' t' f'
  | .lutLookup tid i =>
      let i' := naiveInsecureFoldHidden tables pub hid i
      match i' with
      | .const64 kv =>
          if lutInBounds tables tid kv then .const64 (lutRead tables tid kv)
          else .lutLookup tid (.const64 kv)
      | _ => .lutLookup tid i'

/-- **Privacy Falsifier (`naiveSecretFold_leaks_topology_falsifier`)**:
    On `hidden[0] * hole[0]`:
    1. Naively folding secret state yields `.const64 0#64` (0 gates!) for `hidden = [0]` versus
       `.hole 0` / `.binOp .mul64 (.const64 7) (.hole 0)` (1 gate!) for `hidden = [7]`, leaking
       whether the secret balance is zero through the public circuit topology!
    2. `captureBushelMembrane` produces the **exact same** `vkResidual` (`gateCount = 1`) for
       both `hidden = [0]` and `hidden = [7]`! -/
theorem naiveSecretFold_leaks_topology_falsifier (H : List UInt8 → Digest50)
    (salt1 salt2 : Vector Word64 4) :
    let expr : MembraneExpr := .binOp .mul64 (.hiddenState 0) (.hole 0)
    let spec : BushelMembraneSpec := ⟨0, 1, 1, [expr]⟩
    naiveInsecureFoldHidden [] [] [0#64] expr ≠ naiveInsecureFoldHidden [] [] [7#64] expr ∧
    (captureBushelMembrane H [] spec [] [0#64] salt1).vkResidual =
      (captureBushelMembrane H [] spec [] [7#64] salt2).vkResidual := by
  refine ⟨by decide, rfl⟩

/-- **1st Futamura Circuit Shrinkage Witness (`futamuraMembrane_shrinks_dead_gamma`)**:
    A `Bushel` caveat policy where `pubStatic[0] = 0` selects the fast transfer arm (checking
    `hole[0] < hidden[0] + (pubStatic[1] & 0xFF)`) and kills an expensive dead `γ`-arm containing
    an out-of-bounds `lutLookup`:
    1. Original unspecialized `spec` has `6` gates and `1` LUT;
    2. Specialized `vkResidual` shrinks to `2` gates and `0` LUTs (static `pubStatic[1] & 0xFF`
       folded, dead `γ`-arm and dead out-of-bounds LUT completely pruned!);
    3. Both `eval` and `lutSafe = true` are preserved! -/
theorem futamuraMembrane_shrinks_dead_gamma (H : List UInt8 → Digest50)
    (salt : Vector Word64 4) :
    let tables : List (List Word64) := [[10#64, 20#64]]
    let liveArm : MembraneExpr :=
      .binOp .ltu64 (.hole 0)
        (.binOp .add64 (.hiddenState 0) (.binOp .and64 (.pubStatic 1) (.const64 0xFF#64)))
    let deadArm : MembraneExpr :=
      .binOp .xor64 (.lutLookup 0 (.const64 99#64)) (.hiddenState 0)
    let policy : MembraneExpr := .gamma (.pubStatic 0) deadArm liveArm
    let spec : BushelMembraneSpec := ⟨2, 1, 1, [policy]⟩
    let cap := captureBushelMembrane H tables spec [0#64, 0x1234#64] [100#64] salt
    policy.gateCount = 6 ∧
    policy.lutCount = 1 ∧
    cap.vkResidual.gateCount = 2 ∧
    cap.vkResidual.lutCount = 0 ∧
    evalMembraneOutputs tables [] [100#64] [150#64] cap.vkResidual.residualOutputs = [1#64] ∧
    membraneOutputsLutSafe tables [] [100#64] [150#64] cap.vkResidual.residualOutputs = true := by
  dsimp only [captureBushelMembrane, buildResidualVk]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **3-Point BTA Anti-Aliasing Theorem (`bta_privFrozen_no_secret_aliasing`)**:
    Even when two `privFrozen` secret state slots hold equal values (`[42, 42]`) versus distinct
    values (`[42, 99]`), `captureBushelMembrane` produces bit-for-bit identical `vkResidual`
    (zero wire-reordering or secret-equality CSE leakage through circuit shape!), while naive
    secret folding leaks `s_priv_0 == s_priv_1` immediately! -/
theorem bta_privFrozen_no_secret_aliasing (H : List UInt8 → Digest50)
    (salt1 salt2 : Vector Word64 4) :
    let expr : MembraneExpr :=
      .binOp .add64 (.binOp .xor64 (.hiddenState 0) (.hiddenState 1)) (.hole 0)
    let spec : BushelMembraneSpec := ⟨0, 2, 1, [expr]⟩
    btaOf (.binOp .xor64 (.hiddenState 0) (.hiddenState 1)) = .privFrozen ∧
    btaOf expr = .dynHole ∧
    naiveInsecureFoldHidden [] [] [42#64, 42#64] expr ≠
      naiveInsecureFoldHidden [] [] [42#64, 99#64] expr ∧
    (captureBushelMembrane H [] spec [] [42#64, 42#64] salt1).vkResidual =
      (captureBushelMembrane H [] spec [] [42#64, 99#64] salt2).vkResidual := by
  refine ⟨rfl, rfl, by decide, rfl⟩

end Dsig.Compiler.FutamuraWordMembrane

