import Dsig.Ir.UnifiedSatAndDcbor
import Dsig.Ir.LogUpBridge
import Dsig.Emit.Pass
import Dsig.Tooth

/-! # `Dsig.Rewrite.InteractionNet` — Lafont Interaction-Net Active-Pair Multiset Rewriting & Descriptor Lowering

Formalizes Lafont Interaction Nets (1990 / 1997 Interaction Combinators) and compiles PC-free
active-pair multiset reductions into a `CanonicalDescriptor`:
1. **Lafont Interaction Nets & Strong Diamond Confluence**:
   - Agent signatures (`InetSig`), cells with 1 principal port + `auxArity` auxiliary ports (`InetCell`),
   - Lafont linearity & port-arity invariant (`LafontNetWF`: every cell matches `sig.auxArity` and every
     wire has at most `2` endpoints across cells + interface ports),
   - Disjoint active-pair commutation / one-step strong diamond confluence (`lafontStep_diamond`).
2. **PC-Free Active-Pair Multiset Lowering (`compileInetDescriptor`)**:
   - Compiles static Lafont rule tables (`FlatInetRule`) into a `CanonicalDescriptor` with **zero program counter**:
     - `LinMem` `"cell_bag"` enforces `initBag + producedCells = consumedPrincipalPairs + finalBag` where
       both consumed cells in each rewrite step share the SAME principal wire `.col "w_p"`,
     - `Shape B` `LogUp` `"sig_arity_init"` / `"sig_arity_final"` + `"inet_rule_lookup"` enforce exact
       symbol-to-arity discipline and deterministic Lafont rule firing!
   - Supporting lemmas: boundary/produced-cell well-formedness (`applyFlatRule_wf`), field-injective
     cell and table encodings (`cellFpTuple_inj`, `sigArityRows_nodup`, `flatRuleRows_nodup`,
     `flatRuleRow_bounds`), and port-mux evaluation (`portMuxExpr_eval_eq`).
   - One `#tooth` on a concrete `ε >< ε` instance: the descriptor validates, the honest witness
     satisfies it, and a non-active initial bag (distinct principal wires) is rejected.
   - Scope: a general `Sat`-to-`FlatInetValidReduction` soundness theorem for `compileInetDescriptor`
     is not proved in this file.
-/
namespace Dsig.Rewrite

open Dsig.Piop
open Dsig.Ir
open Dsig.Emit

set_option autoImplicit false

/-! ## 1. Lafont Interaction Nets, Port-Arity & Wire-Linearity Invariants, and Strong Diamond -/

/-- Lafont interaction-net signature assigning each symbol `< numSym` its auxiliary port count. -/
structure InetSig where
  numSym : Nat
  auxArity : Nat → Nat

/-- An interaction-net agent cell with 1 principal wire and `aux.length` ordered auxiliary wires. -/
structure InetCell where
  sym : Nat
  principal : Nat
  aux : List Nat
  deriving DecidableEq, Repr

def InetCell.ports (c : InetCell) : List Nat :=
  c.principal :: c.aux

def InetCell.wellArity (sig : InetSig) (c : InetCell) : Bool :=
  decide (c.sym < sig.numSym) && decide (c.aux.length = sig.auxArity c.sym)

def netAllPorts (cells : List InetCell) : List Nat :=
  cells.flatMap InetCell.ports

/-- **Lafont Wiring & Arity Invariant (`LafontNetWF`)**:
    1. Every cell `c ∈ cells` has `c.sym < sig.numSym` and `c.aux.length = sig.auxArity c.sym`,
    2. Interface `freeWires` are pairwise distinct (`Nodup`),
    3. Every wire `w` occurring anywhere in `cells` or `freeWires` has `≤ 2` endpoints total! -/
def LafontNetWF (sig : InetSig) (cells : List InetCell) (freeWires : List Nat) : Bool :=
  cells.all (InetCell.wellArity sig) &&
  decide freeWires.Nodup &&
  let allW := netAllPorts cells ++ freeWires
  allW.all (fun w => decide (allW.count w ≤ 2))

/-- Two cells form a Lafont active pair iff their principal ports share the same wire! -/
def isActivePair (c1 c2 : InetCell) : Bool :=
  c1.principal == c2.principal

/-- **Lafont Active-Pair Isolation Lemma (`activePair_isolated_wire`)**:
    Under `LafontNetWF sig (c1 :: c2 :: rest) freeWires = true`, if `c1.principal = w` and
    `c2.principal = w`, then NO auxiliary port of `c1`/`c2`, NO port of `rest`, and NO interface
    wire in `freeWires` touches `w`! -/
theorem activePair_isolated_wire {sig : InetSig} {c1 c2 : InetCell} {rest : List InetCell}
    {freeWires : List Nat} (hWF : LafontNetWF sig (c1 :: c2 :: rest) freeWires = true)
    (hAct : c1.principal = c2.principal) :
    c1.principal ∉ c1.aux ∧ c1.principal ∉ c2.aux ∧
    c1.principal ∉ netAllPorts rest ∧ c1.principal ∉ freeWires := by
  unfold LafontNetWF at hWF
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hWF
  let w := c1.principal
  have hMemW : w ∈ netAllPorts (c1 :: c2 :: rest) ++ freeWires := by
    simp [w, netAllPorts, InetCell.ports]
  have hCntLe := hWF.2 w hMemW
  have hExpand : (netAllPorts (c1 :: c2 :: rest) ++ freeWires).count w =
      1 + c1.aux.count w + (1 + c2.aux.count w) + (netAllPorts rest).count w + freeWires.count w := by
    simp [w, netAllPorts, InetCell.ports, hAct, List.count_append]
    omega
  rw [hExpand] at hCntLe
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hIn <;>
    have hPos : 0 < List.count w _ := List.count_pos_iff.mpr hIn <;> omega

/-- Abstract single-step active-pair rewrite `InetStep fn cells cells'`:
    consumes an active pair `(c1, c2)` (`c1.principal = c2.principal`) from `cells` (up to multiset
    permutation `Perm`) and replaces it with `fn c1 c2`. -/
def InetStep (fn : InetCell → InetCell → Option (List InetCell))
    (cells cells' : List InetCell) : Prop :=
  ∃ (c1 c2 : InetCell) (frame rhs : List InetCell),
    c1.principal = c2.principal ∧
    fn c1 c2 = some rhs ∧
    cells.Perm (c1 :: c2 :: frame) ∧
    cells'.Perm (rhs ++ frame)

/-- **Lafont Disjoint Active-Pair Strong Diamond (`lafontStep_diamond`)**:
    Under a Lafont net (`LafontNetWF`), any two active pairs on distinct principal wires `wA ≠ wB`
    are automatically disjoint occurrences and commute in ONE step to the exact same net (up to `Perm`)! -/
theorem lafontStep_diamond (fn : InetCell → InetCell → Option (List InetCell))
    {cA1 cA2 cB1 cB2 : InetCell} {frame rhsA rhsB : List InetCell}
    (hActA : cA1.principal = cA2.principal)
    (hActB : cB1.principal = cB2.principal)
    (hDisj : cA1.principal ≠ cB1.principal)
    (hFnA : fn cA1 cA2 = some rhsA)
    (hFnB : fn cB1 cB2 = some rhsB)
    {cells midA midB : List InetCell}
    (_hPerm0 : cells.Perm (cA1 :: cA2 :: cB1 :: cB2 :: frame))
    (hMidA : midA.Perm (rhsA ++ (cB1 :: cB2 :: frame)))
    (hMidB : midB.Perm (rhsB ++ (cA1 :: cA2 :: frame))) :
    cA1 ≠ cB1 ∧
    ∃ joinNet : List InetCell,
      InetStep fn midA joinNet ∧ InetStep fn midB joinNet := by
  refine ⟨fun hEq => hDisj (congrArg InetCell.principal hEq), rhsA ++ rhsB ++ frame, ?_, ?_⟩
  · refine ⟨cB1, cB2, rhsA ++ frame, rhsB, hActB, hFnB, ?_, ?_⟩
    · have hSwap : (rhsA ++ (cB1 :: cB2 :: frame)).Perm (cB1 :: cB2 :: (rhsA ++ frame)) := by
        simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := rhsA) (l₂ := [cB1, cB2])).append_right frame
      exact hMidA.trans hSwap
    · simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := rhsA) (l₂ := rhsB)).append_right frame
  · refine ⟨cA1, cA2, rhsB ++ frame, rhsA, hActA, hFnA, ?_, ?_⟩
    · have hSwap : (rhsB ++ (cA1 :: cA2 :: frame)).Perm (cA1 :: cA2 :: (rhsB ++ frame)) := by
        simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := rhsB) (l₂ := [cA1, cA2])).append_right frame
      exact hMidB.trans hSwap
    · simp [List.append_assoc]

/-! ## 2. PC-Free Active-Pair Multiset Lowering to a `CanonicalDescriptor` -/

/-- Bounded-arity cell tuple (`sym, pwire, aux0, aux1, arity`) covering Lafont's universal `(γ, δ, ε)`
    3-port interaction combinators plus unary/nullary constructors. -/
structure FlatCell where
  sym : Nat
  pwire : Nat
  aux0 : Nat := 0
  aux1 : Nat := 0
  arity : Nat
  deriving DecidableEq, Repr

def FlatCell.toInetCell (c : FlatCell) : InetCell :=
  { sym := c.sym
    principal := c.pwire
    aux := if c.arity == 0 then [] else if c.arity == 1 then [c.aux0] else [c.aux0, c.aux1] }

def FlatCell.wfBool (sig : InetSig) (c : FlatCell) : Bool :=
  decide (c.sym < sig.numSym) &&
  decide (sig.auxArity c.sym ≤ 2) &&
  decide (c.arity = sig.auxArity c.sym) &&
  decide (c.arity < 1 → c.aux0 = 0) &&
  decide (c.arity < 2 → c.aux1 = 0) &&
  decide (c.pwire < p61 ∧ c.aux0 < p61 ∧ c.aux1 < p61)

/-- Port source selector in a Lafont active-pair rule template. -/
inductive PortSrc where
  | zero
  | lAux0
  | lAux1
  | rAux0
  | rAux1
  | freshWire
  deriving DecidableEq, Repr

def PortSrc.evalNat (l0 l1 r0 r1 fw : Nat) : PortSrc → Nat
  | .zero => 0
  | .lAux0 => l0
  | .lAux1 => l1
  | .rAux0 => r0
  | .rAux1 => r1
  | .freshWire => fw

def PortSrc.flags : PortSrc → List Nat
  | .zero => [0, 0, 0, 0, 0]
  | .lAux0 => [1, 0, 0, 0, 0]
  | .lAux1 => [0, 1, 0, 0, 0]
  | .rAux0 => [0, 0, 1, 0, 0]
  | .rAux1 => [0, 0, 0, 1, 0]
  | .freshWire => [0, 0, 0, 0, 1]

/-- Deterministic Lafont rule firing on active pair `(symL, symR)` sharing principal wire `w_p`,
    producing up to 2 cells (`emit0`, `emit1`). -/
structure FlatInetRule where
  symL : Nat
  symR : Nat
  emit0 : Bool := false
  out0Sym : Nat := 0
  p0 : PortSrc := .zero
  a00 : PortSrc := .zero
  a01 : PortSrc := .zero
  emit1 : Bool := false
  out1Sym : Nat := 0
  p1 : PortSrc := .zero
  a10 : PortSrc := .zero
  a11 : PortSrc := .zero
  deriving DecidableEq, Repr

def FlatInetRule.wfBool (sig : InetSig) (rl : FlatInetRule) : Bool :=
  decide (rl.symL < sig.numSym ∧ sig.auxArity rl.symL ≤ 2) &&
  decide (rl.symR < sig.numSym ∧ sig.auxArity rl.symR ≤ 2) &&
  (!rl.emit0 || (decide (rl.out0Sym < sig.numSym ∧ sig.auxArity rl.out0Sym ≤ 2) &&
    decide (sig.auxArity rl.out0Sym < 1 → rl.a00 = .zero) &&
    decide (sig.auxArity rl.out0Sym < 2 → rl.a01 = .zero))) &&
  (!rl.emit1 || (decide (rl.out1Sym < sig.numSym ∧ sig.auxArity rl.out1Sym ≤ 2) &&
    decide (sig.auxArity rl.out1Sym < 1 → rl.a10 = .zero) &&
    decide (sig.auxArity rl.out1Sym < 2 → rl.a11 = .zero)))

def inetRulesDeterministic (rules : List FlatInetRule) : Bool :=
  decide ((rules.map fun rl => (rl.symL, rl.symR)).Nodup)

/-- Concrete active-pair firing witness step (unordered — zero PC!). -/
structure FlatInetStepWit where
  cellL : FlatCell
  cellR : FlatCell
  freshWire : Nat := 0
  deriving DecidableEq, Repr

def applyFlatRule (sig : InetSig) (rl : FlatInetRule) (st : FlatInetStepWit) : List FlatCell :=
  let evalP := PortSrc.evalNat st.cellL.aux0 st.cellL.aux1 st.cellR.aux0 st.cellR.aux1 st.freshWire
  let c0 := if rl.emit0 then
    [{ sym := rl.out0Sym, pwire := evalP rl.p0, aux0 := evalP rl.a00, aux1 := evalP rl.a01,
       arity := sig.auxArity rl.out0Sym }]
  else []
  let c1 := if rl.emit1 then
    [{ sym := rl.out1Sym, pwire := evalP rl.p1, aux0 := evalP rl.a10, aux1 := evalP rl.a11,
       arity := sig.auxArity rl.out1Sym }]
  else []
  c0 ++ c1

/-- Declarative unordered Lafont active-pair multiset reduction (`FlatInetValidReduction`):
    1. Every boundary cell in `initBag` and `finalBag` satisfies `FlatCell.wfBool sig` (port-arity discipline!),
    2. Every step `st ∈ steps` consumes an active pair (`st.cellL.pwire = st.cellR.pwire`) matching a
       rule `rl ∈ rules` with `st.cellL.wfBool sig`, `st.cellR.wfBool sig`, `st.freshWire < p61`,
    3. Multiset conservation holds with **0 program counter**:
       `Perm (initBag ++ steps.flatMap produced) (steps.flatMap consumed ++ finalBag)`! -/
def FlatInetValidReduction (sig : InetSig) (rules : List FlatInetRule)
    (initBag finalBag : List FlatCell) (steps : List FlatInetStepWit) : Prop :=
  (∀ c ∈ initBag, c.wfBool sig = true) ∧
  (∀ c ∈ finalBag, c.wfBool sig = true) ∧
  ∃ stepRules : List FlatInetRule,
    ∃ hLen : stepRules.length = steps.length,
    (∀ (i : Nat) (hi : i < steps.length),
      let st := steps[i]
      let rl := stepRules[i]'(by omega)
      rl ∈ rules ∧
      st.cellL.wfBool sig = true ∧
      st.cellR.wfBool sig = true ∧
      st.freshWire < p61 ∧
      st.cellL.pwire = st.cellR.pwire ∧
      st.cellL.sym = rl.symL ∧
      st.cellR.sym = rl.symR) ∧
    (initBag ++ ((List.range steps.length).flatMap fun i =>
      if h : i < steps.length then applyFlatRule sig (stepRules[i]'(by omega)) steps[i] else [])).Perm
    (((List.range steps.length).flatMap fun i =>
      if h : i < steps.length then [steps[i].cellL, steps[i].cellR] else []) ++ finalBag)

def portMuxCols (pfx : String) : List String :=
  [pfx ++ "_l0", pfx ++ "_l1", pfx ++ "_r0", pfx ++ "_r1", pfx ++ "_fw"]

def portMuxExpr (pfx : String) : EmitExpr :=
  .add [
    .mul [.col (pfx ++ "_l0"), .col "l_aux0"],
    .mul [.col (pfx ++ "_l1"), .col "l_aux1"],
    .mul [.col (pfx ++ "_r0"), .col "r_aux0"],
    .mul [.col (pfx ++ "_r1"), .col "r_aux1"],
    .mul [.col (pfx ++ "_fw"), .col "w_fresh"]
  ]

def flatRuleRow (sig : InetSig) (rl : FlatInetRule) : List Nat :=
  [rl.symL, sig.auxArity rl.symL, rl.symR, sig.auxArity rl.symR,
   if rl.emit0 then 1 else 0,
   if rl.emit0 then rl.out0Sym else 0,
   if rl.emit0 then sig.auxArity rl.out0Sym else 0] ++
  rl.p0.flags ++ rl.a00.flags ++ rl.a01.flags ++
  [if rl.emit1 then 1 else 0,
   if rl.emit1 then rl.out1Sym else 0,
   if rl.emit1 then sig.auxArity rl.out1Sym else 0] ++
  rl.p1.flags ++ rl.a10.flags ++ rl.a11.flags

def inetRuleColNames : List String :=
  ["sym_l", "ar_l", "sym_r", "ar_r", "emit0", "out0_sym", "out0_ar"] ++
  portMuxCols "p0" ++ portMuxCols "a00" ++ portMuxCols "a01" ++
  ["emit1", "out1_sym", "out1_ar"] ++
  portMuxCols "p1" ++ portMuxCols "a10" ++ portMuxCols "a11"

def sigArityRows (sig : InetSig) : List (List Nat) :=
  (List.range sig.numSym).map fun s =>
    [s, sig.auxArity s, if 1 ≤ sig.auxArity s then 1 else 0, if 2 ≤ sig.auxArity s then 1 else 0]

/-- **Static Lafont Interaction-Net Compiler (`compileInetDescriptor`)**:
    Depends ONLY on static `(sig, rules, logBoundary, logSteps, logSig, logRules)` — **0 program counter**!
    - `"sig_arity"` enforces exact symbol-to-arity discipline on `"init_bag"` and `"final_bag"`,
    - `"inet_rule"` enforces deterministic active-pair rule selection via `Shape B` `LogUp`,
    - `"cell_bag"` `LinMem` enforces `initBag + produced0 + produced1 = consumedL(w_p) + consumedR(w_p) + finalBag`,
      where both consumed cells share `.col "w_p"` in their principal-port slot! -/
def compileInetDescriptor (sig : InetSig) (rules : List FlatInetRule)
    (logBoundary logSteps logSig logRules : Nat) : CanonicalDescriptor :=
  let rawSig := sigArityRows sig
  let padSig := rawSig[0]?.getD [0, 0, 0, 0]
  let paddedSig := (List.range (1 <<< logSig)).map fun j => rawSig[j]?.getD padSig
  let sigCol (c : Nat) := paddedSig.map fun r => r[c]?.getD 0
  let rawRules := rules.map (flatRuleRow sig)
  let padRule := rawRules[0]?.getD (List.replicate 40 0)
  let paddedRules := (List.range (1 <<< logRules)).map fun j => rawRules[j]?.getD padRule
  let ruleCols := (List.range inetRuleColNames.length).map fun c =>
    EmitColumn.preprocessedValues (inetRuleColNames[c]?.getD "") (paddedRules.map fun r => r[c]?.getD 0)
  let ruleTupleExprs := inetRuleColNames.map EmitExpr.col
  { tables := [
      { name := "init_bag"
        logRows := logBoundary
        columns := [
          .pubCol "live", .pubCol "sym", .pubCol "pwire",
          .pubCol "aux0", .pubCol "aux1", .pubCol "arity",
          .committed "use0", .committed "use1"
        ] },
      { name := "final_bag"
        logRows := logBoundary
        columns := [
          .pubCol "live", .pubCol "sym", .pubCol "pwire",
          .pubCol "aux0", .pubCol "aux1", .pubCol "arity",
          .committed "use0", .committed "use1"
        ] },
      { name := "sig_arity"
        logRows := logSig
        columns := [
          .preprocessedValues "sym" (sigCol 0),
          .preprocessedValues "arity" (sigCol 1),
          .preprocessedValues "use0" (sigCol 2),
          .preprocessedValues "use1" (sigCol 3),
          .committed "m_init", .committed "m_final"
        ] },
      { name := "rewrite_step"
        logRows := logSteps
        columns := [
          .committed "live", .committed "w_p", .committed "w_fresh",
          .committed "l_aux0", .committed "l_aux1", .committed "r_aux0", .committed "r_aux1",
          .committed "out0_p", .committed "out0_a0", .committed "out0_a1",
          .committed "out1_p", .committed "out1_a0", .committed "out1_a1"
        ] ++ (inetRuleColNames.map EmitColumn.committed) },
      { name := "inet_rule"
        logRows := logRules
        columns := ruleCols ++ [.committed "m_rule"] }
    ]
    polyGates := [
      mkBoolGate "init_live_bool" "init_bag" "live",
      mkBoolGate "final_live_bool" "final_bag" "live",
      mkBoolGate "step_live_bool" "rewrite_step" "live",
      mkBoolGate "step_emit0_bool" "rewrite_step" "emit0",
      mkBoolGate "step_emit1_bool" "rewrite_step" "emit1",
      { name := "init_unused0_zero", table := "init_bag",
        expr := .mul [.col "live", .sub (.const 1) (.col "use0"), .col "aux0"] },
      { name := "init_unused1_zero", table := "init_bag",
        expr := .mul [.col "live", .sub (.const 1) (.col "use1"), .col "aux1"] },
      { name := "final_unused0_zero", table := "final_bag",
        expr := .mul [.col "live", .sub (.const 1) (.col "use0"), .col "aux0"] },
      { name := "final_unused1_zero", table := "final_bag",
        expr := .mul [.col "live", .sub (.const 1) (.col "use1"), .col "aux1"] },
      { name := "emit0_le_live", table := "rewrite_step",
        expr := .mul [.col "emit0", .sub (.const 1) (.col "live")] },
      { name := "emit1_le_live", table := "rewrite_step",
        expr := .mul [.col "emit1", .sub (.const 1) (.col "live")] },
      { name := "bind_out0_p", table := "rewrite_step", expr := .sub (.col "out0_p") (portMuxExpr "p0") },
      { name := "bind_out0_a0", table := "rewrite_step", expr := .sub (.col "out0_a0") (portMuxExpr "a00") },
      { name := "bind_out0_a1", table := "rewrite_step", expr := .sub (.col "out0_a1") (portMuxExpr "a01") },
      { name := "bind_out1_p", table := "rewrite_step", expr := .sub (.col "out1_p") (portMuxExpr "p1") },
      { name := "bind_out1_a0", table := "rewrite_step", expr := .sub (.col "out1_a0") (portMuxExpr "a10") },
      { name := "bind_out1_a1", table := "rewrite_step", expr := .sub (.col "out1_a1") (portMuxExpr "a11") }
    ]
    logupPulls := [
      { name := "init_arity_pull", source := "init_bag", target := "sig_arity",
        selector := .col "live", multiplicity := "m_init",
        sourceTuple := [.col "sym", .col "arity", .col "use0", .col "use1"],
        targetTuple := [.col "sym", .col "arity", .col "use0", .col "use1"] },
      { name := "final_arity_pull", source := "final_bag", target := "sig_arity",
        selector := .col "live", multiplicity := "m_final",
        sourceTuple := [.col "sym", .col "arity", .col "use0", .col "use1"],
        targetTuple := [.col "sym", .col "arity", .col "use0", .col "use1"] },
      { name := "inet_rule_pull", source := "rewrite_step", target := "inet_rule",
        selector := .col "live", multiplicity := "m_rule",
        sourceTuple := ruleTupleExprs,
        targetTuple := ruleTupleExprs }
    ]
    linmemBuses := [
      { name := "cell_bag"
        terms := [
          { op := "push", table := "init_bag", multiplicity := .col "live",
            tuple := [.col "sym", .col "pwire", .col "aux0", .col "aux1", .col "arity"] },
          { op := "push", table := "rewrite_step", multiplicity := .col "emit0",
            tuple := [.col "out0_sym", .col "out0_p", .col "out0_a0", .col "out0_a1", .col "out0_ar"] },
          { op := "push", table := "rewrite_step", multiplicity := .col "emit1",
            tuple := [.col "out1_sym", .col "out1_p", .col "out1_a0", .col "out1_a1", .col "out1_ar"] },
          { op := "pop", table := "rewrite_step", multiplicity := .col "live",
            tuple := [.col "sym_l", .col "w_p", .col "l_aux0", .col "l_aux1", .col "ar_l"] },
          { op := "pop", table := "rewrite_step", multiplicity := .col "live",
            tuple := [.col "sym_r", .col "w_p", .col "r_aux0", .col "r_aux1", .col "ar_r"] },
          { op := "pop", table := "final_bag", multiplicity := .col "live",
            tuple := [.col "sym", .col "pwire", .col "aux0", .col "aux1", .col "arity"] }
        ] }
    ]
    beforeBounds := []
    keccakCalls := [] }

/-- Public assignment encoding boundary bags `(initBag, finalBag)` onto `"init_bag"` & `"final_bag"`. -/
def inetPub (initBag finalBag : List FlatCell) : TableAssignment :=
  fun tbl col r =>
    let pick (bag : List FlatCell) : Fp61 :=
      if h : r < bag.length then
        let c := bag[r]
        if col == "live" then Fp61.ofNat 1
        else if col == "sym" then Fp61.ofNat c.sym
        else if col == "pwire" then Fp61.ofNat c.pwire
        else if col == "aux0" then Fp61.ofNat c.aux0
        else if col == "aux1" then Fp61.ofNat c.aux1
        else if col == "arity" then Fp61.ofNat c.arity
        else Fp61.ofNat 0
      else Fp61.ofNat 0
    if tbl == "init_bag" then pick initBag
    else if tbl == "final_bag" then pick finalBag
    else Fp61.ofNat 0

def cellFpTuple (c : FlatCell) : List Fp61 :=
  [Fp61.ofNat c.sym, Fp61.ofNat c.pwire, Fp61.ofNat c.aux0, Fp61.ofNat c.aux1, Fp61.ofNat c.arity]

/-- Honest witness builder for `compileInetDescriptor` (unordered active-pair steps — 0 PC!). -/
def honestInetWitness (sig : InetSig) (rules : List FlatInetRule)
    (logBoundary logSteps : Nat)
    (initBag finalBag : List FlatCell)
    (steps : List FlatInetStepWit) (stepRules : List FlatInetRule) : TableAssignment :=
  let rawSigFp := (sigArityRows sig).map fun rw => rw.map Fp61.ofNat
  let rawRulesFp := (rules.map (flatRuleRow sig)).map fun rw => rw.map Fp61.ofNat
  fun tbl col r =>
    if tbl == "init_bag" && r < initBag.length then
      let c := initBag[r]?.getD { sym := 0, pwire := 0, arity := 0 }
      if col == "use0" then Fp61.ofNat (if 1 ≤ c.arity then 1 else 0)
      else if col == "use1" then Fp61.ofNat (if 2 ≤ c.arity then 1 else 0)
      else Fp61.ofNat 0
    else if tbl == "final_bag" && r < finalBag.length then
      let c := finalBag[r]?.getD { sym := 0, pwire := 0, arity := 0 }
      if col == "use0" then Fp61.ofNat (if 1 ≤ c.arity then 1 else 0)
      else if col == "use1" then Fp61.ofNat (if 2 ≤ c.arity then 1 else 0)
      else Fp61.ofNat 0
    else if tbl == "sig_arity" then
      if hj : r < rawSigFp.length then
        if col == "m_init" then
          Fp61.ofNat (((List.range (1 <<< logBoundary)).filter fun i =>
            decide (i < initBag.length) &&
            let c := initBag[i]?.getD { sym := 0, pwire := 0, arity := 0 }
            [Fp61.ofNat c.sym, Fp61.ofNat c.arity,
             Fp61.ofNat (if 1 ≤ c.arity then 1 else 0),
             Fp61.ofNat (if 2 ≤ c.arity then 1 else 0)] == rawSigFp[r]).length)
        else if col == "m_final" then
          Fp61.ofNat (((List.range (1 <<< logBoundary)).filter fun i =>
            decide (i < finalBag.length) &&
            let c := finalBag[i]?.getD { sym := 0, pwire := 0, arity := 0 }
            [Fp61.ofNat c.sym, Fp61.ofNat c.arity,
             Fp61.ofNat (if 1 ≤ c.arity then 1 else 0),
             Fp61.ofNat (if 2 ≤ c.arity then 1 else 0)] == rawSigFp[r]).length)
        else Fp61.ofNat 0
      else Fp61.ofNat 0
    else if tbl == "rewrite_step" && r < steps.length then
      let st := steps[r]?.getD { cellL := { sym := 0, pwire := 0, arity := 0 }, cellR := { sym := 0, pwire := 0, arity := 0 } }
      let rl := stepRules[r]?.getD { symL := 0, symR := 0 }
      let evalP := PortSrc.evalNat st.cellL.aux0 st.cellL.aux1 st.cellR.aux0 st.cellR.aux1 st.freshWire
      let rRow := flatRuleRow sig rl
      if col == "live" then Fp61.ofNat 1
      else if col == "w_p" then Fp61.ofNat st.cellL.pwire
      else if col == "w_fresh" then Fp61.ofNat st.freshWire
      else if col == "l_aux0" then Fp61.ofNat st.cellL.aux0
      else if col == "l_aux1" then Fp61.ofNat st.cellL.aux1
      else if col == "r_aux0" then Fp61.ofNat st.cellR.aux0
      else if col == "r_aux1" then Fp61.ofNat st.cellR.aux1
      else if col == "out0_p" then Fp61.ofNat (evalP rl.p0)
      else if col == "out0_a0" then Fp61.ofNat (evalP rl.a00)
      else if col == "out0_a1" then Fp61.ofNat (evalP rl.a01)
      else if col == "out1_p" then Fp61.ofNat (evalP rl.p1)
      else if col == "out1_a0" then Fp61.ofNat (evalP rl.a10)
      else if col == "out1_a1" then Fp61.ofNat (evalP rl.a11)
      else
        match inetRuleColNames.idxOf? col with
        | some idx => Fp61.ofNat (rRow[idx]?.getD 0)
        | none => Fp61.ofNat 0
    else if tbl == "inet_rule" && col == "m_rule" then
      if hj : r < rawRulesFp.length then
        Fp61.ofNat (((List.range (1 <<< logSteps)).filter fun i =>
          decide (i < steps.length) &&
          ((flatRuleRow sig (stepRules[i]?.getD { symL := 0, symR := 0 })).map Fp61.ofNat) == rawRulesFp[r]).length)
      else Fp61.ofNat 0
    else Fp61.ofNat 0

theorem cellFpTuple_inj {c1 c2 : FlatCell}
    (h1 : c1.sym < p61 ∧ c1.pwire < p61 ∧ c1.aux0 < p61 ∧ c1.aux1 < p61 ∧ c1.arity < p61)
    (h2 : c2.sym < p61 ∧ c2.pwire < p61 ∧ c2.aux0 < p61 ∧ c2.aux1 < p61 ∧ c2.arity < p61)
    (hEq : cellFpTuple c1 = cellFpTuple c2) : c1 = c2 := by
  simp only [cellFpTuple, List.cons.injEq, and_true] at hEq
  cases c1; cases c2
  simp only [FlatCell.mk.injEq] at h1 h2 ⊢
  exact ⟨fp61_ofNat_inj_lt h1.1 h2.1 hEq.1,
         fp61_ofNat_inj_lt h1.2.1 h2.2.1 hEq.2.1,
         fp61_ofNat_inj_lt h1.2.2.1 h2.2.2.1 hEq.2.2.1,
         fp61_ofNat_inj_lt h1.2.2.2.1 h2.2.2.2.1 hEq.2.2.2.1,
         fp61_ofNat_inj_lt h1.2.2.2.2 h2.2.2.2.2 hEq.2.2.2.2⟩

theorem flatCell_wf_bounds {sig : InetSig} (hSigLt : sig.numSym < p61) {c : FlatCell}
    (hWF : c.wfBool sig = true) :
    c.sym < p61 ∧ c.pwire < p61 ∧ c.aux0 < p61 ∧ c.aux1 < p61 ∧ c.arity < p61 := by
  have hp61 : p61 = 2287828610704211969 := rfl
  unfold FlatCell.wfBool at hWF
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hWF
  refine ⟨Nat.lt_trans hWF.1.1.1.1.1 hSigLt, hWF.2.1, hWF.2.2.1, hWF.2.2.2, ?_⟩
  have hAr : c.arity ≤ 2 := hWF.1.1.1.2 ▸ hWF.1.1.1.1.2
  omega

theorem portSrc_evalNat_lt {l0 l1 r0 r1 fw : Nat}
    (hl0 : l0 < p61) (hl1 : l1 < p61) (hr0 : r0 < p61) (hr1 : r1 < p61) (hfw : fw < p61)
    (ps : PortSrc) : ps.evalNat l0 l1 r0 r1 fw < p61 := by
  cases ps <;> simp [PortSrc.evalNat] <;> omega

theorem applyFlatRule_wf {sig : InetSig} {rl : FlatInetRule} (hRl : rl.wfBool sig = true)
    (st : FlatInetStepWit)
    (hl0 : st.cellL.aux0 < p61) (hl1 : st.cellL.aux1 < p61)
    (hr0 : st.cellR.aux0 < p61) (hr1 : st.cellR.aux1 < p61) (hfw : st.freshWire < p61) :
    ∀ c ∈ applyFlatRule sig rl st, c.wfBool sig = true := by
  unfold FlatInetRule.wfBool at hRl
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hRl
  obtain ⟨⟨_, hOut0⟩, hOut1⟩ := hRl
  intro c hc
  unfold applyFlatRule at hc
  rcases List.mem_append.mp hc with hc0 | hc1
  · cases he0 : rl.emit0 <;> simp [he0] at hc0 hOut0
    subst hc0
    unfold FlatCell.wfBool
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨hOut0.1.1.1, hOut0.1.1.2⟩, trivial⟩, fun hLt => ?_⟩, fun hLt => ?_⟩,
      portSrc_evalNat_lt hl0 hl1 hr0 hr1 hfw _,
      portSrc_evalNat_lt hl0 hl1 hr0 hr1 hfw _,
      portSrc_evalNat_lt hl0 hl1 hr0 hr1 hfw _⟩
    · rcases hOut0.1.2 with h | h
      · omega
      · rw [h]; rfl
    · rcases hOut0.2 with h | h
      · omega
      · rw [h]; rfl
  · cases he1 : rl.emit1 <;> simp [he1] at hc1 hOut1
    subst hc1
    unfold FlatCell.wfBool
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨hOut1.1.1.1, hOut1.1.1.2⟩, trivial⟩, fun hLt => ?_⟩, fun hLt => ?_⟩,
      portSrc_evalNat_lt hl0 hl1 hr0 hr1 hfw _,
      portSrc_evalNat_lt hl0 hl1 hr0 hr1 hfw _,
      portSrc_evalNat_lt hl0 hl1 hr0 hr1 hfw _⟩
    · rcases hOut1.1.2 with h | h
      · omega
      · rw [h]; rfl
    · rcases hOut1.2 with h | h
      · omega
      · rw [h]; rfl

theorem portMuxExpr_eval_eq (env : String → Fp61) (pfx : String)
    (l0 l1 r0 r1 fw : Nat)
    (hEnvW : env "l_aux0" = Fp61.ofNat l0 ∧ env "l_aux1" = Fp61.ofNat l1 ∧
             env "r_aux0" = Fp61.ofNat r0 ∧ env "r_aux1" = Fp61.ofNat r1 ∧
             env "w_fresh" = Fp61.ofNat fw)
    (ps : PortSrc)
    (hFlags : (portMuxCols pfx).map env = ps.flags.map Fp61.ofNat) :
    evalEmitExpr env (portMuxExpr pfx) = Fp61.ofNat (ps.evalNat l0 l1 r0 r1 fw) := by
  dsimp only [portMuxCols, List.map] at hFlags
  cases ps <;> simp only [PortSrc.flags, List.map, List.cons.injEq, and_true] at hFlags <;>
    rcases hFlags with ⟨f0, f1, f2, f3, f4⟩ <;>
    simp only [portMuxExpr, evalEmitExpr, evalEmitAdd, evalEmitMul,
      f0, f1, f2, f3, f4, hEnvW.1, hEnvW.2.1, hEnvW.2.2.1, hEnvW.2.2.2.1, hEnvW.2.2.2.2,
      PortSrc.evalNat, show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) by decide,
      show Fp61.ofNat 1 = (CommRingOps.one : Fp61) by decide,
      LawfulCommRing.zero_mul, LawfulCommRing.one_mul, LawfulCommRing.mul_one,
      LawfulCommRing.zero_add, LawfulCommRing.add_zero]

theorem sigArityRows_nodup (sig : InetSig) (hSigLt : sig.numSym < p61) :
    ((sigArityRows sig).map fun rw => rw.map Fp61.ofNat).Nodup := by
  unfold sigArityRows
  rw [List.map_map]
  refine nodup_map_inj_on _ List.nodup_range fun a ha b hb hEq => ?_
  simp only [Function.comp_apply, List.map_cons, List.cons.injEq] at hEq
  exact fp61_ofNat_inj_lt (Nat.lt_trans (List.mem_range.mp ha) hSigLt)
    (Nat.lt_trans (List.mem_range.mp hb) hSigLt) hEq.1

theorem flatRuleRows_nodup (sig : InetSig) (hSigLt : sig.numSym < p61)
    (rules : List FlatInetRule) (hRulesWF : ∀ rl ∈ rules, rl.wfBool sig = true)
    (hDet : inetRulesDeterministic rules = true) :
    ((rules.map (flatRuleRow sig)).map fun rw => rw.map Fp61.ofNat).Nodup := by
  unfold inetRulesDeterministic at hDet
  rw [decide_eq_true_eq] at hDet
  rw [List.map_map]
  induction rules with
  | nil => exact .nil
  | cons r1 rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, Function.comp_def] at hDet ⊢
    refine ⟨?_, ih (fun r hr => hRulesWF r (List.mem_cons_of_mem r1 hr)) hDet.2⟩
    rintro ⟨r2, hr2, hEq⟩
    have wf1 := hRulesWF r1 List.mem_cons_self
    have wf2 := hRulesWF r2 (List.mem_cons_of_mem r1 hr2)
    unfold FlatInetRule.wfBool at wf1 wf2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at wf1 wf2
    rcases wf1 with ⟨⟨⟨⟨h1L, _⟩, ⟨h1R, _⟩⟩, _⟩, _⟩
    rcases wf2 with ⟨⟨⟨⟨h2L, _⟩, ⟨h2R, _⟩⟩, _⟩, _⟩
    unfold flatRuleRow at hEq
    simp only [List.cons_append, List.map_cons, List.cons.injEq] at hEq
    have eL := fp61_ofNat_inj_lt (Nat.lt_trans h2L hSigLt) (Nat.lt_trans h1L hSigLt) hEq.1
    have eR := fp61_ofNat_inj_lt (Nat.lt_trans h2R hSigLt) (Nat.lt_trans h1R hSigLt) hEq.2.2.1
    exact hDet.1 ⟨r2, hr2, Prod.ext eL eR⟩

private def stepPrefixCols : List String :=
  ["live", "w_p", "w_fresh", "l_aux0", "l_aux1", "r_aux0", "r_aux1",
   "out0_p", "out0_a0", "out0_a1", "out1_p", "out1_a0", "out1_a1"]

theorem inetRuleColNames_props :
    inetRuleColNames.length = 40 ∧
    inetRuleColNames.Nodup ∧
    (∀ nm ∈ inetRuleColNames, nm ∉ stepPrefixCols ∧ nm ≠ "m_rule") := by
  refine ⟨by decide, by decide, ?_⟩
  have hAll : (inetRuleColNames.all fun nm => !stepPrefixCols.contains nm && !(nm == "m_rule")) = true := by decide
  intro nm hMem
  have h := List.all_eq_true.mp hAll nm hMem
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, beq_eq_false_iff_ne] at h
  exact h

theorem flatRuleRow_bounds {sig : InetSig} (hSigLt : sig.numSym < p61)
    {rl : FlatInetRule} (hWF : rl.wfBool sig = true) :
    (flatRuleRow sig rl).length = 40 ∧ ∀ x ∈ flatRuleRow sig rl, x < p61 := by
  have hp61 : p61 = 2287828610704211969 := rfl
  unfold FlatInetRule.wfBool at hWF
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hWF
  rcases hWF with ⟨⟨⟨⟨hSL1, hSL2⟩, ⟨hSR1, hSR2⟩⟩, hOut0⟩, hOut1⟩
  have hFl : ∀ ps : PortSrc, (ps.flags).length = 5 ∧ ∀ x ∈ ps.flags, x < p61 := by
    intro ps; cases ps <;> refine ⟨rfl, ?_⟩ <;> simp [PortSrc.flags] <;> omega
  refine ⟨?_, ?_⟩
  · simp [flatRuleRow, (hFl _).1]
  · intro x hx
    unfold flatRuleRow at hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    have h01 : ∀ b : Bool, (if b then 1 else 0) < p61 := fun b => by cases b <;> decide
    rcases hx with ((((((((hHead | hp0) | ha00) | ha01) | hMid) | hp1) | ha10) | ha11))
    · rcases hHead with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Nat.lt_trans hSL1 hSigLt
      · omega
      · exact Nat.lt_trans hSR1 hSigLt
      · omega
      · exact h01 _
      · cases he : rl.emit0
        · simp only [Bool.false_eq_true, ↓reduceIte]; decide
        · rcases hOut0 with hF | hT
          · rw [he] at hF; cases hF
          · simp only [↓reduceIte]; exact Nat.lt_trans hT.1.1.1 hSigLt
      · cases he : rl.emit0
        · simp only [Bool.false_eq_true, ↓reduceIte]; decide
        · rcases hOut0 with hF | hT
          · rw [he] at hF; cases hF
          · have := hT.1.1.2; simp only [↓reduceIte]; omega
    · exact (hFl _).2 x hp0
    · exact (hFl _).2 x ha00
    · exact (hFl _).2 x ha01
    · rcases hMid with rfl | rfl | rfl
      · exact h01 _
      · cases he : rl.emit1
        · simp only [Bool.false_eq_true, ↓reduceIte]; decide
        · rcases hOut1 with hF | hT
          · rw [he] at hF; cases hF
          · simp only [↓reduceIte]; exact Nat.lt_trans hT.1.1.1 hSigLt
      · cases he : rl.emit1
        · simp only [Bool.false_eq_true, ↓reduceIte]; decide
        · rcases hOut1 with hF | hT
          · rw [he] at hF; cases hF
          · have := hT.1.1.2; simp only [↓reduceIte]; omega
    · exact (hFl _).2 x hp1
    · exact (hFl _).2 x ha10
    · exact (hFl _).2 x ha11

/-- Sample Lafont interaction-combinator signature (`0 = ε` arity `0`, `1 = γ` arity `2`). -/
def sampleCombinatorSig : InetSig where
  numSym := 2
  auxArity s := if s == 1 then 2 else 0

/-- Erasure rule `ε >< ε ↦ ∅` on shared principal wire `w_p`. -/
def sampleErasureRules : List FlatInetRule :=
  [{ symL := 0, symR := 0 }]

#tooth tooth_inet_active_pair_accepts_honest_and_rejects_mismatch :
    let d := compileInetDescriptor sampleCombinatorSig sampleErasureRules 1 1 1 1
    let honestInit : List FlatCell := [
      { sym := 0, pwire := 7, arity := 0 },
      { sym := 0, pwire := 7, arity := 0 }
    ]
    let nonActiveInit : List FlatCell := [
      { sym := 0, pwire := 7, arity := 0 },
      { sym := 0, pwire := 8, arity := 0 }
    ]
    let step : FlatInetStepWit := {
      cellL := { sym := 0, pwire := 7, arity := 0 },
      cellR := { sym := 0, pwire := 7, arity := 0 }
    }
    let w := honestInetWitness sampleCombinatorSig sampleErasureRules 1 1
      honestInit [] [step] [{ symL := 0, symR := 0 }]
    (validateDescriptor d).isOk = true ∧
    checkSatBool d (inetPub honestInit []) w = true ∧
    checkSatBool d (inetPub nonActiveInit []) w = false := by
  decide

end Dsig.Rewrite
