import Dsig.Automata.Compositional
import Dsig.Kripke.ModalFixpoint
import Dsig.Ir.UnifiedSatAndDcbor
import Dsig.Ir.LogUpBridge
import Dsig.Emit.DcborEmit
import Dsig.Emit.Pass

/-! # `Dsig.Emit.Generators` — Parametric `CanonicalDescriptor` Constraint Generators

Defines the parametric Lean constraint-generator functions producing all emitted `.dsig.cbor`
descriptors (`FinDfa` routing, `Kripke` `□/◇`, least-fixpoint `μ` rank descent, `DetVpa`
call-epoch stack confinement, domain-tagged `UMem` read/write memory, bottom-up hedge `TreeAut`,
and `Keccak` GKR coprocessor boundaries), plus the `FinDfa` soundness/completeness pass.
-/
namespace Dsig.Emit

open Dsig.Piop
open Dsig.Ir
open Dsig.Automata
open Dsig.Kripke

set_option autoImplicit false

/-! ## Shared `Fp61` Gate Zero-Factor Lemmas -/

theorem fp61_bool_of_mul_sub_one {x : Fp61}
    (h : CommRingOps.mul x (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) x) CommRingOps.one) = Fp61.ofNat 0) :
    x = Fp61.ofNat 0 ∨ x = Fp61.ofNat 1 := by
  rw [LawfulCommRing.mul_one] at h
  rcases LawfulIntegralDomain.mul_eq_zero x (CommRingOps.sub (Fp61.ofNat 1) x) h with hx | h1x
  · exact .inl hx
  · exact .inr (LawfulCommRing.eq_of_sub_eq_zero h1x).symm

theorem fp61_mul2_eq_zero {a b : Fp61}
    (h : CommRingOps.mul a (CommRingOps.mul b CommRingOps.one) = Fp61.ofNat 0) :
    a = Fp61.ofNat 0 ∨ b = Fp61.ofNat 0 := by
  rw [LawfulCommRing.mul_one] at h
  exact LawfulIntegralDomain.mul_eq_zero a b h

theorem fp61_mul3_eq_zero {a b c : Fp61}
    (h : CommRingOps.mul a (CommRingOps.mul b (CommRingOps.mul c CommRingOps.one)) = Fp61.ofNat 0) :
    a = Fp61.ofNat 0 ∨ b = Fp61.ofNat 0 ∨ c = Fp61.ofNat 0 := by
  rw [LawfulCommRing.mul_one] at h
  rcases LawfulIntegralDomain.mul_eq_zero a _ h with ha | hbc
  · exact .inl ha
  · exact .inr (LawfulIntegralDomain.mul_eq_zero b c hbc)

/-! ## 1. `dfa_routing.dsig.cbor` — Parametric `FinDfa` Generator -/

/-- Canonical 2-state, 4-symbol routing `FinDfa`: transitions to state `1` on header token `1`,
    remains in `1` on payload tokens `0, 1, 2`, and resets to `0` on delimiter `3`. -/
def routingDfaModel : FinDfa where
  numStates := 2
  alphabetSize := 4
  init := 0
  acc := (· == 1)
  step := fun q a =>
    if a == 3 then 0
    else if q == 0 then (if a == 1 then 1 else 0)
    else 1

theorem routingDfaModel_wf : routingDfaModel.WF := by
  refine ⟨by decide, fun q hq a ha => ?_⟩
  dsimp [routingDfaModel] at hq ha ⊢
  match q, a with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 => decide
  | q + 2, _ => omega
  | _, a + 4 => omega

-- Keep the indexed list definition used by the delta-table proofs in Relations.
-- Compiled emitters build the array once so each lookup takes constant time.
private def padDfaRows (rows : List (List Nat)) (n : Nat) (pad : List Nat) : List (List Nat) :=
  (List.range n).map fun i => rows[i]?.getD pad

private def padDfaRowsArray (rows : List (List Nat)) (n : Nat) (pad : List Nat) : List (List Nat) :=
  let a := rows.toArray
  (List.range n).map fun i => a[i]?.getD pad

@[csimp] private theorem padDfaRows_eq_array : padDfaRows = padDfaRowsArray := by
  funext rows n pad
  simp only [padDfaRows, padDfaRowsArray, List.getElem?_toArray]

def compileDfaRoutingDescriptor (A : FinDfa) (logTraceRows logDeltaRows : Nat) : CanonicalDescriptor :=
  let rawRows := dfaTransitionRows A
  let targetLen := 1 <<< logDeltaRows
  let padRow := [0, 0, A.step 0 0]
  let padded := padDfaRows rawRows targetLen padRow
  let stVals := padded.map (fun r => r[0]?.getD 0)
  let symVals := padded.map (fun r => r[1]?.getD 0)
  let nxtVals := padded.map (fun r => r[2]?.getD 0)
  let accVals := padded.map (fun r => if A.acc (r[2]?.getD 0) then 1 else 0)
  let traceLen := 1 <<< logTraceRows
  let isLastVals := (List.range (traceLen - 1)).map (fun _ => 0) ++ [1]
  { tables := [
      { name := "step"
        logRows := logTraceRows
        columns := [
          .preprocessedIndex "i",
          .pubCol "sym",
          .preprocessedValues "is_last" isLastVals,
          .committed "st",
          .committed "nxt",
          .committed "nxt_acc"
        ] },
      { name := "delta"
        logRows := logDeltaRows
        columns := [
          .preprocessedValues "st" stVals,
          .preprocessedValues "sym" symVals,
          .preprocessedValues "nxt" nxtVals,
          .preprocessedValues "acc" accVals,
          .committed "m"
        ] },
      { name := "bnd"
        logRows := 1
        columns := [
          .preprocessedValues "pos" [0, traceLen],
          .preprocessedValues "init_st" [A.init, 0],
          .preprocessedValues "push" [1, 0],
          .preprocessedValues "pop" [0, 1],
          .committed "end_st"
        ] }
    ]
    polyGates := [
      { name := "final_accepts"
        table := "step"
        expr := .mul [.col "is_last", .sub (.const 1) (.col "nxt_acc")] }
    ]
    logupPulls := [
      { name := "dfa_delta"
        source := "step"
        target := "delta"
        selector := .const 1
        multiplicity := "m"
        sourceTuple := [.col "st", .col "sym", .col "nxt", .col "nxt_acc"]
        targetTuple := [.col "st", .col "sym", .col "nxt", .col "acc"] }
    ]
    linmemBuses := [
      { name := "dfa_run"
        terms := [
          { op := "push", table := "step", multiplicity := .const 1,
            tuple := [.add [.col "i", .const 1], .col "nxt"] },
          { op := "pop", table := "step", multiplicity := .const 1,
            tuple := [.col "i", .col "st"] },
          { op := "push", table := "bnd", multiplicity := .col "push",
            tuple := [.col "pos", .col "init_st"] },
          { op := "pop", table := "bnd", multiplicity := .col "pop",
            tuple := [.col "pos", .col "end_st"] }
        ] }
    ]
    beforeBounds := []
    keccakCalls := [] }

def dfaRoutingDescriptor : CanonicalDescriptor :=
  compileDfaRoutingDescriptor routingDfaModel 4 3

/-! ## 2. `kripke_box.dsig.cbor` — Parametric Non-Omission `□_a p` + Witness `◇_a q` Generator -/

/-- Parametric Kripke modal `□_a p` (degree-pinned non-omission) and `◇_a q` (live-edge witness)
    constraint generator over `2^logWorlds` worlds, `2^logRels` frame rows, and `2^logEdges` edge witnesses. -/
def compileKripkeBoxDiamondDescriptor (logWorlds logRels logEdges : Nat) : CanonicalDescriptor :=
  { tables := [
      { name := "world"
        logRows := logWorlds
        columns := [
          .preprocessedIndex "id",
          .pubCol "p",
          .pubCol "q",
          .pubCol "out_deg",
          .pubCol "claim_box",
          .pubCol "claim_dia",
          .committed "box",
          .committed "dia",
          .committed "wit_dst",
          .committed "m_val_p",
          .committed "m_val_q"
        ] },
      { name := "rel"
        logRows := logRels
        columns := [
          .pubCol "src",
          .pubCol "dst",
          .pubCol "live",
          .committed "use_box",
          .committed "m_dia"
        ] },
      { name := "edge"
        logRows := logEdges
        columns := [
          .committed "active",
          .committed "src",
          .committed "dst",
          .committed "src_box",
          .committed "dst_p"
        ] }
    ]
    polyGates := [
      mkBoolGate "box_bool" "world" "box",
      mkBoolGate "dia_bool" "world" "dia",
      mkBoolGate "active_bool" "edge" "active",
      mkBoolGate "use_box_bool" "rel" "use_box",
      { name := "claim_box_holds"
        table := "world"
        expr := .mul [.col "claim_box", .sub (.const 1) (.col "box")] },
      { name := "claim_dia_holds"
        table := "world"
        expr := .mul [.col "claim_dia", .sub (.const 1) (.col "dia")] },
      { name := "box_successor"
        table := "edge"
        expr := .mul [.col "active", .col "src_box", .sub (.const 1) (.col "dst_p")] },
      { name := "use_box_live"
        table := "rel"
        expr := .mul [.sub (.const 1) (.col "live"), .col "use_box"] },
      { name := "dia_rel_live"
        table := "rel"
        expr := .mul [.sub (.const 1) (.col "live"), .col "m_dia"] }
    ]
    logupPulls := [
      { name := "box_degree"
        source := "edge"
        target := "world"
        selector := .col "active"
        multiplicity := "out_deg"
        sourceTuple := [.col "src", .col "src_box"]
        targetTuple := [.col "id", .col "box"] },
      { name := "dst_val_p"
        source := "edge"
        target := "world"
        selector := .col "active"
        multiplicity := "m_val_p"
        sourceTuple := [.col "dst", .col "dst_p"]
        targetTuple := [.col "id", .col "p"] },
      { name := "edge_in_rel"
        source := "edge"
        target := "rel"
        selector := .col "active"
        multiplicity := "use_box"
        sourceTuple := [.col "src", .col "dst"]
        targetTuple := [.col "src", .col "dst"] },
      { name := "dia_witness_edge"
        source := "world"
        target := "rel"
        selector := .col "dia"
        multiplicity := "m_dia"
        sourceTuple := [.col "id", .col "wit_dst"]
        targetTuple := [.col "src", .col "dst"] },
      { name := "dia_witness_val_q"
        source := "world"
        target := "world"
        selector := .col "dia"
        multiplicity := "m_val_q"
        sourceTuple := [.col "wit_dst", .const 1]
        targetTuple := [.col "id", .col "q"] }
    ]
    linmemBuses := []
    beforeBounds := []
    keccakCalls := [] }

def kripkeBoxDescriptor : CanonicalDescriptor :=
  compileKripkeBoxDiamondDescriptor 4 4 4

/-! ## 3. `kripke_mu.dsig.cbor` — Parametric Least Fixpoint `μ X. (p ∨ ◇ X)` Generator -/

/-- Parametric least-fixpoint `μ X. (p ∨ ◇ X)` constraint generator enforcing strict `Before`
    rank descent `sup_tau < tau` across `2^logWorlds` worlds, `2^logRels` edges, and `2^logRange` rank gaps. -/
def compileMuRankDescentDescriptor (logWorlds logRels logRange : Nat) : CanonicalDescriptor :=
  { tables := [
      { name := "world"
        logRows := logWorlds
        columns := [
          .preprocessedIndex "id",
          .pubCol "p",
          .pubCol "claim",
          .committed "x",
          .committed "isup",
          .committed "sup",
          .committed "sup_tau",
          .committed "tau",
          .committed "m_w"
        ] },
      { name := "rel"
        logRows := logRels
        columns := [
          .pubCol "src",
          .pubCol "dst",
          .pubCol "live",
          .committed "m"
        ] },
      { name := "range"
        logRows := logRange
        columns := [
          .preprocessedIndex "v",
          .committed "m"
        ] }
    ]
    polyGates := [
      mkBoolGate "x_bool" "world" "x",
      mkBoolGate "isup_bool" "world" "isup",
      { name := "needs_support"
        table := "world"
        expr := .mul [.col "x", .sub (.const 1) (.col "p"), .sub (.const 1) (.col "isup")] },
      { name := "claim_holds"
        table := "world"
        expr := .mul [.col "claim", .sub (.const 1) (.col "x")] },
      { name := "rel_live"
        table := "rel"
        expr := .mul [.sub (.const 1) (.col "live"), .col "m"] }
    ]
    logupPulls := [
      { name := "support_edge"
        source := "world"
        target := "rel"
        selector := .col "isup"
        multiplicity := "m"
        sourceTuple := [.col "id", .col "sup"]
        targetTuple := [.col "src", .col "dst"] },
      { name := "support_member"
        source := "world"
        target := "world"
        selector := .col "isup"
        multiplicity := "m_w"
        sourceTuple := [.col "sup", .const 1, .col "sup_tau"]
        targetTuple := [.col "id", .col "x", .col "tau"] }
    ]
    linmemBuses := []
    beforeBounds := [
      { name := "descent"
        table := "world"
        selector := .col "isup"
        lower := .col "sup_tau"
        upper := .col "tau"
        rangeTable := "range"
        rangeColumn := "v"
        multiplicity := "m" }
    ]
    keccakCalls := [] }

def kripkeMuDescriptor : CanonicalDescriptor :=
  compileMuRankDescentDescriptor 4 4 4

/-! ## 4. `detvpa_json.dsig.cbor` — Parametric Call-Epoch `DetVpa` Confinement Generator -/

/-- Transition row `[st, ch, red, nxt, call, ret, ssym]` for a redaction-confined `DetVpa`. -/
structure VpaConfinementTrans where
  st : Nat
  ch : Nat
  red : Nat
  nxt : Nat
  call : Nat
  ret : Nat
  ssym : Nat
  deriving DecidableEq, Repr

def VpaConfinementTrans.toRow (t : VpaConfinementTrans) : List Nat :=
  [t.st, t.ch, t.red, t.nxt, t.call, t.ret, t.ssym]

structure DetVpaConfinementSpec where
  initState : Nat
  acceptState : Nat
  transitions : List VpaConfinementTrans
  padTrans : VpaConfinementTrans

def DetVpaConfinementSpec.WF (S : DetVpaConfinementSpec) : Prop :=
  S.initState < p61 ∧ S.acceptState < p61 ∧
  (S.padTrans ∈ S.transitions) ∧
  (∀ t ∈ S.transitions,
    t.st < p61 ∧ t.ch < p61 ∧ (t.red = 0 ∨ t.red = 1) ∧ t.nxt < p61 ∧
    (t.call = 0 ∨ t.call = 1) ∧ (t.ret = 0 ∨ t.ret = 1) ∧
    t.call + t.ret ≤ 1 ∧ t.ssym < p61)

def jsonRedactionVpaSpec : DetVpaConfinementSpec where
  initState := 0
  acceptState := 0
  padTrans := ⟨0, 1, 0, 0, 1, 0, 1⟩
  transitions := [
    -- Outside string (st = 0), unredacted (red = 0):
    ⟨0, 1, 0, 0, 1, 0, 1⟩, ⟨0, 3, 0, 0, 1, 0, 2⟩,
    ⟨0, 2, 0, 0, 0, 1, 1⟩, ⟨0, 4, 0, 0, 0, 1, 2⟩,
    ⟨0, 5, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 7, 0, 0, 0, 0, 0⟩, ⟨0, 8, 0, 0, 0, 0, 0⟩,
    ⟨0, 9, 0, 0, 0, 0, 0⟩, ⟨0, 10, 0, 0, 0, 0, 0⟩,
    -- Inside string (st = 1) & escape (st = 2), unredacted (red = 0):
    ⟨1, 1, 0, 1, 0, 0, 0⟩, ⟨1, 2, 0, 1, 0, 0, 0⟩,
    ⟨1, 3, 0, 1, 0, 0, 0⟩, ⟨1, 4, 0, 1, 0, 0, 0⟩,
    ⟨1, 7, 0, 1, 0, 0, 0⟩, ⟨1, 8, 0, 1, 0, 0, 0⟩,
    ⟨1, 9, 0, 1, 0, 0, 0⟩, ⟨1, 10, 0, 1, 0, 0, 0⟩,
    ⟨1, 6, 0, 2, 0, 0, 0⟩,
    ⟨2, 5, 0, 1, 0, 0, 0⟩, ⟨2, 6, 0, 1, 0, 0, 0⟩, ⟨2, 7, 0, 1, 0, 0, 0⟩,
    -- Inside string (st = 1) & escape (st = 2), redacted (red = 1, closing quote forbidden):
    ⟨1, 1, 1, 1, 0, 0, 0⟩, ⟨1, 2, 1, 1, 0, 0, 0⟩,
    ⟨1, 3, 1, 1, 0, 0, 0⟩, ⟨1, 4, 1, 1, 0, 0, 0⟩,
    ⟨1, 7, 1, 1, 0, 0, 0⟩, ⟨1, 8, 1, 1, 0, 0, 0⟩,
    ⟨1, 9, 1, 1, 0, 0, 0⟩, ⟨1, 10, 1, 1, 0, 0, 0⟩,
    ⟨1, 6, 1, 2, 0, 0, 0⟩,
    ⟨2, 5, 1, 1, 0, 0, 0⟩, ⟨2, 6, 1, 1, 0, 0, 0⟩, ⟨2, 7, 1, 1, 0, 0, 0⟩,
    -- Unredacted string close:
    ⟨1, 5, 0, 0, 0, 0, 0⟩
  ]

theorem jsonRedactionVpaSpec_wf : jsonRedactionVpaSpec.WF := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro t ht
  have hCheck : jsonRedactionVpaSpec.transitions.all (fun tr =>
      decide (tr.st < p61 ∧ tr.ch < p61 ∧ (tr.red = 0 ∨ tr.red = 1) ∧ tr.nxt < p61 ∧
        (tr.call = 0 ∨ tr.call = 1) ∧ (tr.ret = 0 ∨ tr.ret = 1) ∧
        tr.call + tr.ret ≤ 1 ∧ tr.ssym < p61)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hCheck t ht)

/-- Parametric `DetVpa` constraint generator compiling `S : DetVpaConfinementSpec` into a
    `CanonicalDescriptor` with `LinMem` run/stack buses and `Before` call-epoch mate ordering. -/
def compileDetVpaDescriptor (S : DetVpaConfinementSpec) (logTok logDelta logRange : Nat) :
    CanonicalDescriptor :=
  let tokLen := 1 <<< logTok
  let deltaLen := 1 <<< logDelta
  let padded := (List.range deltaLen).map fun idx =>
    (S.transitions[idx]?.getD S.padTrans).toRow
  let colAt (c : Nat) := padded.map (fun r => r[c]?.getD 0)
  { tables := [
      { name := "tok"
        logRows := logTok
        columns := [
          .preprocessedIndex "i",
          .committed "ch",
          .pubCol "red",
          .pubCol "pub_ch",
          .committed "st",
          .committed "nxt",
          .committed "depth",
          .committed "call",
          .committed "ret",
          .committed "ssym",
          .committed "mate"
        ] },
      { name := "delta"
        logRows := logDelta
        columns := [
          .preprocessedValues "st" (colAt 0),
          .preprocessedValues "ch" (colAt 1),
          .preprocessedValues "red" (colAt 2),
          .preprocessedValues "nxt" (colAt 3),
          .preprocessedValues "call" (colAt 4),
          .preprocessedValues "ret" (colAt 5),
          .preprocessedValues "ssym" (colAt 6),
          .committed "m"
        ] },
      { name := "bnd"
        logRows := 1
        columns := [
          .preprocessedValues "pos" [0, tokLen],
          .preprocessedValues "state" [S.initState, S.acceptState],
          .preprocessedValues "push" [1, 0],
          .preprocessedValues "pop" [0, 1]
        ] },
      { name := "range"
        logRows := logRange
        columns := [
          .preprocessedIndex "v",
          .committed "m"
        ] }
    ]
    polyGates := [
      { name := "public_text"
        table := "tok"
        expr := .mul [.sub (.const 1) (.col "red"), .sub (.col "ch") (.col "pub_ch")] },
      mkBoolGate "call_bool" "tok" "call",
      mkBoolGate "ret_bool" "tok" "ret"
    ]
    logupPulls := [
      { name := "delta"
        source := "tok"
        target := "delta"
        selector := .const 1
        multiplicity := "m"
        sourceTuple := [.col "st", .col "ch", .col "red", .col "nxt", .col "call", .col "ret", .col "ssym"]
        targetTuple := [.col "st", .col "ch", .col "red", .col "nxt", .col "call", .col "ret", .col "ssym"] }
    ]
    linmemBuses := [
      { name := "run"
        terms := [
          { op := "push", table := "tok", multiplicity := .const 1,
            tuple := [.add [.col "i", .const 1], .col "nxt", .sub (.add [.col "depth", .col "call"]) (.col "ret")] },
          { op := "pop", table := "tok", multiplicity := .const 1,
            tuple := [.col "i", .col "st", .col "depth"] },
          { op := "push", table := "bnd", multiplicity := .col "push",
            tuple := [.col "pos", .col "state", .const 0] },
          { op := "pop", table := "bnd", multiplicity := .col "pop",
            tuple := [.col "pos", .col "state", .const 0] }
        ] },
      { name := "stack"
        terms := [
          { op := "push", table := "tok", multiplicity := .col "call",
            tuple := [.col "depth", .col "ssym", .col "i"] },
          { op := "pop", table := "tok", multiplicity := .col "ret",
            tuple := [.sub (.col "depth") (.const 1), .col "ssym", .col "mate"] }
        ] }
    ]
    beforeBounds := [
      { name := "mate_order"
        table := "tok"
        selector := .col "ret"
        lower := .col "mate"
        upper := .col "i"
        rangeTable := "range"
        rangeColumn := "v"
        multiplicity := "m" }
    ]
    keccakCalls := [] }

def detvpaJsonDescriptor : CanonicalDescriptor :=
  compileDetVpaDescriptor jsonRedactionVpaSpec 5 6 5

/-! ## 5. `umem_rw.dsig.cbor` — Parametric Domain-Tagged Offline Read/Write Memory Generator -/

/-- Parametric offline read/write memory (`UMem`) constraint generator with public `live` op mask,
    `clk_step_bind` causal clock pinning (`clk = step + 1`), `LinMem` state conservation, and
    `Before` strict clock monotonicity `prev_clk < clk`. -/
def compileUmemRwDescriptor (logOps logAddrs logRange : Nat) : CanonicalDescriptor :=
  { tables := [
      { name := "mem_op"
        logRows := logOps
        columns := [
          .preprocessedIndex "step",
          .pubCol "dom",
          .pubCol "addr",
          .pubCol "is_write",
          .pubCol "write_val",
          .pubCol "live",
          .committed "prev_clk",
          .committed "clk",
          .committed "read_val",
          .committed "new_val"
        ] },
      { name := "init_final"
        logRows := logAddrs
        columns := [
          .preprocessedIndex "addr",
          .pubCol "dom",
          .pubCol "init_val",
          .committed "final_clk",
          .committed "final_val"
        ] },
      { name := "range"
        logRows := logRange
        columns := [
          .preprocessedIndex "v",
          .committed "m"
        ] }
    ]
    polyGates := [
      mkBoolGate "live_bool" "mem_op" "live",
      mkBoolGate "is_write_bool" "mem_op" "is_write",
      { name := "clk_step_bind"
        table := "mem_op"
        expr := .mul [.col "live", .sub (.col "clk") (.add [.col "step", .const 1])] },
      { name := "write_val_select"
        table := "mem_op"
        expr := .mul [.col "live", .col "is_write", .sub (.col "new_val") (.col "write_val")] },
      { name := "read_val_preserve"
        table := "mem_op"
        expr := .mul [.col "live", .sub (.const 1) (.col "is_write"), .sub (.col "new_val") (.col "read_val")] }
    ]
    logupPulls := []
    linmemBuses := [
      { name := "umem_bus"
        terms := [
          { op := "push", table := "init_final", multiplicity := .const 1,
            tuple := [.col "dom", .col "addr", .const 0, .col "init_val"] },
          { op := "pop", table := "mem_op", multiplicity := .col "live",
            tuple := [.col "dom", .col "addr", .col "prev_clk", .col "read_val"] },
          { op := "push", table := "mem_op", multiplicity := .col "live",
            tuple := [.col "dom", .col "addr", .col "clk", .col "new_val"] },
          { op := "pop", table := "init_final", multiplicity := .const 1,
            tuple := [.col "dom", .col "addr", .col "final_clk", .col "final_val"] }
        ] }
    ]
    beforeBounds := [
      { name := "clk_monotone"
        table := "mem_op"
        selector := .col "live"
        lower := .col "prev_clk"
        upper := .col "clk"
        rangeTable := "range"
        rangeColumn := "v"
        multiplicity := "m" }
    ]
    keccakCalls := [] }

def umemRwDescriptor : CanonicalDescriptor :=
  compileUmemRwDescriptor 5 4 5

/-! ## 6. `treeaut_bool.dsig.cbor` — Parametric Bottom-Up Hedge `TreeAut` Generator -/

structure HedgeTreeAutSpec where
  numH : Nat
  numQ : Nat
  symbols : List Nat
  hstep : Nat → Nat → Nat
  vstep : Nat → Nat → Nat
  padSym : Nat

def HedgeTreeAutSpec.htabRows (A : HedgeTreeAutSpec) : List (List Nat) :=
  (List.range A.numH).flatMap fun hb =>
    (List.range A.numQ).map fun lab => [hb, lab, A.hstep hb lab]

def HedgeTreeAutSpec.vtabRows (A : HedgeTreeAutSpec) : List (List Nat) :=
  A.symbols.flatMap fun sym =>
    -- Arity-0 leaves only consult `hfin = 0` when `sym ∈ {3, 4}`, or full `numH` table:
    if sym == 3 || sym == 4 then [[sym, 0, A.vstep sym 0]]
    else (List.range A.numH).map fun hf => [sym, hf, A.vstep sym hf]

def boolHedgeTreeAutSpec : HedgeTreeAutSpec where
  numH := 4
  numQ := 2
  symbols := [1, 2, 3, 4]
  hstep hb lab :=
    match hb, lab with
    | 0, 0 => 2 | 0, 1 => 1
    | 1, 0 => 3 | 1, 1 => 1
    | 2, 0 => 2 | 2, 1 => 3
    | _, _ => 3
  vstep sym hf :=
    match sym, hf with
    | 1, 0 => 1 | 1, 1 => 1 | 1, _ => 0
    | 2, 1 => 1 | 2, 3 => 1 | 2, _ => 0
    | 3, _ => 1
    | _, _ => 0
  padSym := 1

/-- Parametric bottom-up hedge `TreeAut` constraint generator compiling `A : HedgeTreeAutSpec`
    into static `htab` / `vtab` `LogUp` tables and `child_label` / `hrun` `LinMem` buses. -/
def compileHedgeTreeAutDescriptor (A : HedgeTreeAutSpec)
    (logNodes logSteps logHtab logVtab : Nat) : CanonicalDescriptor :=
  let hRaw := A.htabRows
  let hPad := [0, 0, A.hstep 0 0]
  let hPadded := (List.range (1 <<< logHtab)).map fun i => hRaw[i]?.getD hPad
  let vRaw := A.vtabRows
  let vPad := [A.padSym, 0, A.vstep A.padSym 0]
  let vPadded := (List.range (1 <<< logVtab)).map fun i => vRaw[i]?.getD vPad
  { tables := [
      { name := "node"
        logRows := logNodes
        columns := [
          .preprocessedIndex "id",
          .pubCol "label",
          .pubCol "nch",
          .pubCol "is_child",
          .pubCol "live",
          .pubCol "is_root",
          .committed "q",
          .committed "hfin"
        ] },
      { name := "hstep"
        logRows := logSteps
        columns := [
          .pubCol "live",
          .pubCol "parent",
          .pubCol "pos",
          .pubCol "child",
          .committed "hb",
          .committed "lab",
          .committed "ha"
        ] },
      { name := "htab"
        logRows := logHtab
        columns := [
          .preprocessedValues "hb" (hPadded.map fun r => r[0]?.getD 0),
          .preprocessedValues "lab" (hPadded.map fun r => r[1]?.getD 0),
          .preprocessedValues "ha" (hPadded.map fun r => r[2]?.getD 0),
          .committed "m"
        ] },
      { name := "vtab"
        logRows := logVtab
        columns := [
          .preprocessedValues "sym" (vPadded.map fun r => r[0]?.getD 0),
          .preprocessedValues "hfin" (vPadded.map fun r => r[1]?.getD 0),
          .preprocessedValues "q" (vPadded.map fun r => r[2]?.getD 0),
          .committed "m"
        ] }
    ]
    polyGates := [
      { name := "root_accepts"
        table := "node"
        expr := .mul [.col "is_root", .sub (.col "q") (.const 1)] },
      mkBoolGate "node_live_bool" "node" "live",
      mkBoolGate "is_child_bool" "node" "is_child",
      mkBoolGate "step_live_bool" "hstep" "live"
    ]
    logupPulls := [
      { name := "hstep_delta"
        source := "hstep"
        target := "htab"
        selector := .col "live"
        multiplicity := "m"
        sourceTuple := [.col "hb", .col "lab", .col "ha"]
        targetTuple := [.col "hb", .col "lab", .col "ha"] },
      { name := "vertical"
        source := "node"
        target := "vtab"
        selector := .col "live"
        multiplicity := "m"
        sourceTuple := [.col "label", .col "hfin", .col "q"]
        targetTuple := [.col "sym", .col "hfin", .col "q"] }
    ]
    linmemBuses := [
      { name := "child_label"
        terms := [
          { op := "push", table := "node", multiplicity := .col "is_child", tuple := [.col "id", .col "q"] },
          { op := "pop", table := "hstep", multiplicity := .col "live", tuple := [.col "child", .col "lab"] }
        ] },
      { name := "hrun"
        terms := [
          { op := "push", table := "node", multiplicity := .col "live", tuple := [.col "id", .const 0, .const 0] },
          { op := "pop", table := "node", multiplicity := .col "live", tuple := [.col "id", .col "nch", .col "hfin"] },
          { op := "push", table := "hstep", multiplicity := .col "live",
            tuple := [.col "parent", .add [.col "pos", .const 1], .col "ha"] },
          { op := "pop", table := "hstep", multiplicity := .col "live",
            tuple := [.col "parent", .col "pos", .col "hb"] }
        ] }
    ]
    beforeBounds := []
    keccakCalls := [] }

def treeAutBoolDescriptor : CanonicalDescriptor :=
  compileHedgeTreeAutDescriptor boolHedgeTreeAutSpec 4 4 3 4

/-! ## 7. `keccak_calls.dsig.cbor` — Parametric `Keccak` / `TurboSHAKE` GKR Boundary Generator -/

def defaultKeccakTableNames : List String := ["kin", "kmid", "kout", "tin", "tout"]

def defaultKeccakCalls : List EmitKeccakCall := [
  { name := "permute24"
    variant := "keccak24"
    input := ("kin", "bit")
    midpoint := some ("kmid", "bit")
    output := ("kout", "bit") },
  { name := "permute12"
    variant := "turboshake12"
    input := ("tin", "bit")
    midpoint := none
    output := ("tout", "bit") }
]

/-- Parametric Keccak GKR boundary generator creating `2^logRows` bit tables (`logRows ≥ 11`),
    booleanity gates on every bit table, and `calls : List EmitKeccakCall`. -/
def compileKeccakCallsDescriptor (logRows : Nat) (tableNames : List String)
    (calls : List EmitKeccakCall) : CanonicalDescriptor :=
  { tables := tableNames.map fun nm =>
      { name := nm, logRows := logRows, columns := [.committed "bit"] }
    polyGates := tableNames.map fun nm =>
      mkBoolGate s!"{nm}_bool" nm "bit"
    logupPulls := []
    linmemBuses := []
    beforeBounds := []
    keccakCalls := calls }

def keccakCallsDescriptor : CanonicalDescriptor :=
  compileKeccakCallsDescriptor 11 defaultKeccakTableNames defaultKeccakCalls

end Dsig.Emit
