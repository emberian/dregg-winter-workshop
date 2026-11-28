import Dsig.Automata.Compositional
import Dsig.Kripke.ModalFixpoint
import Dsig.Ir.UnifiedSatAndDcbor
import Dsig.Emit.DcborEmit
import Dsig.Emit.Pass

/-! # `Dsig.Emit.Relations` — Proved `Dsig` Relation Lowerings to Validated Version-1 Canonical Descriptors

Compiles proved `Dsig` models (`FinDfa`, `KripkeFrame`, least-fixpoint `μ` rank descent,
`DetVpa` call-epoch stack confinement, Blum-style domain-tagged `UMem`, bottom-up hedge `TreeAut`,
and `Keccak` GKR coprocessor boundaries) directly into schema-validated `CanonicalDescriptor`
`.dsig.cbor` artifacts on the unified `Dsig.Ir.Sat` + `Dcbor` spine.
-/
namespace Dsig.Emit

open Dsig.Piop
open Dsig.Ir
open Dsig.Automata
open Dsig.Kripke

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-! ## 1. `dfa_routing.dsig.cbor` — Compiled from a Proved `FinDfa` -/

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

def compileDfaRoutingDescriptor (A : FinDfa) (logTraceRows logDeltaRows : Nat) : CanonicalDescriptor :=
  let rawRows := dfaTransitionRows A
  let targetLen := 1 <<< logDeltaRows
  let padRow := [0, 0, A.step 0 0]
  let padded := (List.range targetLen).map fun idx => rawRows[idx]?.getD padRow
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

/-! ## 2. `kripke_box_diamond.dsig.cbor` — Non-Omission `□_a p` + Witness `◇_a q` -/

def kripkeBoxDiamondDescriptor : CanonicalDescriptor :=
  { tables := [
      { name := "world"
        logRows := 4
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
        logRows := 4
        columns := [
          .pubCol "src",
          .pubCol "dst",
          .pubCol "live",
          .committed "use_box",
          .committed "m_dia"
        ] },
      { name := "edge"
        logRows := 4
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

/-! ## 3. `mu_rank_descent.dsig.cbor` — Least Fixpoint `μ X. (p ∨ ◇ X)` via `Before` Rank Descent -/

def muRankDescentDescriptor : CanonicalDescriptor :=
  { tables := [
      { name := "world"
        logRows := 4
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
        logRows := 4
        columns := [
          .pubCol "src",
          .pubCol "dst",
          .pubCol "live",
          .committed "m"
        ] },
      { name := "range"
        logRows := 4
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

/-! ## 4. `det_vpa_stack.dsig.cbor` — Call-Epoch `DetVpa` Confinement with `LinMem` + `Before` -/

private def vpaRedactionDeltaRows : List (List Nat) :=
  let base : List (List Nat) := [
    -- Outside string (st = 0), unredacted (red = 0):
    [0, 1, 0, 0, 1, 0, 1], [0, 3, 0, 0, 1, 0, 2],
    [0, 2, 0, 0, 0, 1, 1], [0, 4, 0, 0, 0, 1, 2],
    [0, 5, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0],
    [0, 7, 0, 0, 0, 0, 0], [0, 8, 0, 0, 0, 0, 0],
    [0, 9, 0, 0, 0, 0, 0], [0, 10, 0, 0, 0, 0, 0],
    -- Inside string (st = 1) & escape (st = 2), unredacted (red = 0):
    [1, 1, 0, 1, 0, 0, 0], [1, 2, 0, 1, 0, 0, 0],
    [1, 3, 0, 1, 0, 0, 0], [1, 4, 0, 1, 0, 0, 0],
    [1, 7, 0, 1, 0, 0, 0], [1, 8, 0, 1, 0, 0, 0],
    [1, 9, 0, 1, 0, 0, 0], [1, 10, 0, 1, 0, 0, 0],
    [1, 6, 0, 2, 0, 0, 0],
    [2, 5, 0, 1, 0, 0, 0], [2, 6, 0, 1, 0, 0, 0], [2, 7, 0, 1, 0, 0, 0],
    -- Inside string (st = 1) & escape (st = 2), redacted (red = 1, closing quote forbidden):
    [1, 1, 1, 1, 0, 0, 0], [1, 2, 1, 1, 0, 0, 0],
    [1, 3, 1, 1, 0, 0, 0], [1, 4, 1, 1, 0, 0, 0],
    [1, 7, 1, 1, 0, 0, 0], [1, 8, 1, 1, 0, 0, 0],
    [1, 9, 1, 1, 0, 0, 0], [1, 10, 1, 1, 0, 0, 0],
    [1, 6, 1, 2, 0, 0, 0],
    [2, 5, 1, 1, 0, 0, 0], [2, 6, 1, 1, 0, 0, 0], [2, 7, 1, 1, 0, 0, 0],
    -- Unredacted string close:
    [1, 5, 0, 0, 0, 0, 0]
  ]
  let pad := [0, 1, 0, 0, 1, 0, 1]
  (List.range 64).map fun idx => base[idx]?.getD pad

def detVpaStackDescriptor : CanonicalDescriptor :=
  let colAt (c : Nat) := vpaRedactionDeltaRows.map (fun r => r[c]?.getD 0)
  { tables := [
      { name := "tok"
        logRows := 5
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
        logRows := 6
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
          .preprocessedValues "pos" [0, 32],
          .preprocessedValues "state" [0, 0],
          .preprocessedValues "push" [1, 0],
          .preprocessedValues "pop" [0, 1]
        ] },
      { name := "range"
        logRows := 5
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

/-! ## 5. `umem_rw.dsig.cbor` — Domain-Tagged Offline Read/Write Memory (`LinMem` + `Before`) -/

def umemRwDescriptor : CanonicalDescriptor :=
  { tables := [
      { name := "mem_op"
        logRows := 5
        columns := [
          .preprocessedIndex "step",
          .pubCol "dom",
          .pubCol "addr",
          .pubCol "is_write",
          .pubCol "write_val",
          .committed "live",
          .committed "prev_clk",
          .committed "clk",
          .committed "read_val",
          .committed "new_val"
        ] },
      { name := "init_final"
        logRows := 4
        columns := [
          .preprocessedIndex "addr",
          .pubCol "dom",
          .pubCol "init_val",
          .committed "final_clk",
          .committed "final_val"
        ] },
      { name := "range"
        logRows := 5
        columns := [
          .preprocessedIndex "v",
          .committed "m"
        ] }
    ]
    polyGates := [
      mkBoolGate "live_bool" "mem_op" "live",
      mkBoolGate "is_write_bool" "mem_op" "is_write",
      { name := "clk_ties_step"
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

/-! ## 6. `treeaut_bool.dsig.cbor` — Ordered Bottom-Up Hedge `TreeAut` over Boolean Trees -/

def treeAutBoolDescriptor : CanonicalDescriptor :=
  { tables := [
      { name := "node"
        logRows := 4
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
        logRows := 4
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
        logRows := 3
        columns := [
          .preprocessedValues "hb" [0, 0, 1, 1, 2, 2, 3, 3],
          .preprocessedValues "lab" [0, 1, 0, 1, 0, 1, 0, 1],
          .preprocessedValues "ha" [2, 1, 3, 1, 2, 3, 3, 3],
          .committed "m"
        ] },
      { name := "vtab"
        logRows := 4
        columns := [
          .preprocessedValues "sym" [1, 1, 1, 1, 2, 2, 2, 2, 3, 4, 1, 1, 1, 1, 1, 1],
          .preprocessedValues "hfin" [0, 1, 2, 3, 0, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0],
          .preprocessedValues "q" [1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1],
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

/-! ## 7. `keccak_calls.dsig.cbor` — 24-Round Checkpointed `Keccak` + 12-Round `TurboSHAKE` GKR Boundary -/

def keccakCallsDescriptor : CanonicalDescriptor :=
  { tables := [
      { name := "kin", logRows := 11, columns := [.committed "bit"] },
      { name := "kmid", logRows := 11, columns := [.committed "bit"] },
      { name := "kout", logRows := 11, columns := [.committed "bit"] },
      { name := "tin", logRows := 11, columns := [.committed "bit"] },
      { name := "tout", logRows := 11, columns := [.committed "bit"] }
    ]
    polyGates := [
      mkBoolGate "kin_bool" "kin" "bit",
      mkBoolGate "kmid_bool" "kmid" "bit",
      mkBoolGate "kout_bool" "kout" "bit",
      mkBoolGate "tin_bool" "tin" "bit",
      mkBoolGate "tout_bool" "tout" "bit"
    ]
    logupPulls := []
    linmemBuses := []
    beforeBounds := []
    keccakCalls := [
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
    ] }

/-! ## 8. Master Registry & Kernel-Checked Canonicality / Schema / Pin Proofs -/

def allEmittedDescriptors : List (String × CanonicalDescriptor) := [
  ("dfa_routing", dfaRoutingDescriptor),
  ("kripke_box_diamond", kripkeBoxDiamondDescriptor),
  ("mu_rank_descent", muRankDescentDescriptor),
  ("det_vpa_stack", detVpaStackDescriptor),
  ("umem_rw", umemRwDescriptor),
  ("treeaut_bool", treeAutBoolDescriptor),
  ("keccak_calls", keccakCallsDescriptor)
]

/-- **Law `#1` Emission Soundness (`allEmittedDescriptors_valid`)**:
    Every emitted relation descriptor passes full schema, gate-degree, and unit-numerator
    booleanity validation AND RFC 8949 §4.2 Deterministic CBOR well-formedness verification. -/
theorem allEmittedDescriptors_valid :
    allEmittedDescriptors.all
      (fun (_, d) =>
        (validateDescriptor d).isOk &&
        Dcbor.WF (encodeDescriptor d)) = true := by
  decide

/-- Every emitted descriptor's Deterministic CBOR wire encoding round-trips uniquely through
    `decodeDescriptorBytes` (`Dcbor.decode` composed with `decodeDescriptor`). -/
theorem allEmittedDescriptors_dcbor_roundtrip :
    ∀ pair ∈ allEmittedDescriptors,
      decodeDescriptorBytes (encodeDescriptorBytes pair.2) = some pair.2 := by
  intro pair hMem
  have hAll := List.all_eq_true.mp allEmittedDescriptors_valid pair hMem
  simp only [Bool.and_eq_true] at hAll
  exact decodeDescriptorBytes_encodeDescriptorBytes pair.2 hAll.2

/-! ## 9. End-to-End `CanonicalDescriptor` Witness Semantics (`Dsig.Ir.Sat` / `checkSatBool`) & `FinDfa` Equivalence Bridge -/

/-- Alias `descriptorSat` directly to `Dsig.Ir.checkSatBool` on the single semantic spine. -/
abbrev descriptorSat := checkSatBool

/-- Public assignment placing `syms[r]` in `"step"."sym"` at row `r`. -/
def dfaPubAssignment (syms : List Nat) : TableAssignment :=
  fun tbl col r =>
    if tbl == "step" && col == "sym" then Fp61.ofNat (syms[r]?.getD 0) else Fp61.ofNat 0

/-- State reached from `q` after consuming the first `r` symbols of `syms`. -/
def dfaPrefixStateFrom (A : FinDfa) (q : Nat) (syms : List Nat) : Nat → Nat
  | 0 => q
  | r + 1 => A.step (dfaPrefixStateFrom A q syms r) (syms[r]?.getD 0)

private theorem dfaPrefixStateFrom_cons (A : FinDfa) (q a : Nat) (ws : List Nat) :
    ∀ r : Nat, dfaPrefixStateFrom A q (a :: ws) (r + 1) = dfaPrefixStateFrom A (A.step q a) ws r
  | 0 => rfl
  | r + 1 => by
    simp only [dfaPrefixStateFrom, List.getElem?_cons_succ]
    rw [dfaPrefixStateFrom_cons A q a ws r]

theorem dfaPrefixStateFrom_full (A : FinDfa) :
    ∀ (syms : List Nat) (q : Nat), dfaPrefixStateFrom A q syms syms.length = finDfaRunFrom A q syms
  | [], _ => rfl
  | a :: ws, q => by
    simp only [List.length_cons, dfaPrefixStateFrom_cons, finDfaRunFrom]
    exact dfaPrefixStateFrom_full A ws (A.step q a)

private theorem dfaPrefixStateFrom_lt {A : FinDfa} (hWF : A.WF) {syms : List Nat}
    (hSyms : ∀ a ∈ syms, a < A.alphabetSize) :
    ∀ r, r ≤ syms.length → dfaPrefixStateFrom A A.init syms r < A.numStates
  | 0, _ => hWF.1
  | r + 1, hr => by
    simp only [dfaPrefixStateFrom]
    have hPrev := dfaPrefixStateFrom_lt hWF hSyms r (by omega)
    have hSymLt : syms[r]?.getD 0 < A.alphabetSize := by
      have hrLt : r < syms.length := by omega
      rw [List.getElem?_eq_getElem hrLt, Option.getD_some]
      exact hSyms syms[r] (List.getElem_mem hrLt)
    exact hWF.2 _ hPrev _ hSymLt

/-- Honest witness builder for `compileDfaRoutingDescriptor`. -/
def honestDfaWitness (A : FinDfa) (logTraceRows : Nat) (syms : List Nat) : TableAssignment :=
  let traceLen := 1 <<< logTraceRows
  let rawRows := dfaTransitionRows A
  let stepTuple (r : Nat) : List Nat :=
    let st := dfaPrefixStateFrom A A.init syms r
    let a := syms[r]?.getD 0
    [st, a, A.step st a]
  fun tbl col r =>
    if tbl == "step" then
      let st := dfaPrefixStateFrom A A.init syms r
      let nxt := dfaPrefixStateFrom A A.init syms (r + 1)
      if col == "st" then Fp61.ofNat st
      else if col == "nxt" then Fp61.ofNat nxt
      else if col == "nxt_acc" then Fp61.ofNat (if A.acc nxt then 1 else 0)
      else Fp61.ofNat 0
    else if tbl == "bnd" && col == "end_st" then
      if r == 1 then Fp61.ofNat (dfaPrefixStateFrom A A.init syms traceLen) else Fp61.ofNat 0
    else if tbl == "delta" && col == "m" then
      match rawRows[r]? with
      | some row =>
        Fp61.ofNat (((List.range traceLen).filter (fun i => stepTuple i == row)).length)
      | none => Fp61.ofNat 0
    else
      Fp61.ofNat 0

private theorem shiftLeft_one_pos : ∀ k : Nat, 1 ≤ 1 <<< k
  | 0 => by decide
  | k + 1 => by
    have ih := shiftLeft_one_pos k
    have hEq : (1 <<< (k + 1)) = (1 <<< k) * 2 := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ]
    omega

private theorem tupleWeightSum_zero_of_no_match :
    ∀ (entries : List (Fp61 × List Fp61)) (tup : List Fp61),
      (∀ e ∈ entries, e.2 = tup → e.1 = Fp61.ofNat 0) →
      tupleWeightSum entries tup = Fp61.ofNat 0
  | [], _, _ => rfl
  | (w, t) :: rest, tup, hNo => by
    have ih := tupleWeightSum_zero_of_no_match rest tup (fun e he => hNo e (List.mem_cons_of_mem _ he))
    simp only [tupleWeightSum, ih, LawfulCommRing.add_zero]
    by_cases ht : t = tup
    · subst ht; simp [hNo (w, t) List.mem_cons_self rfl]
    · simp [ht]

private theorem tupleWeightSum_unit_map {α : Type} (f : α → List Fp61) :
    ∀ (xs : List α) (tup : List Fp61),
      tupleWeightSum (xs.map fun x => (Fp61.ofNat 1, f x)) tup =
        Fp61.ofNat ((xs.filter fun x => f x == tup).length)
  | [], _ => rfl
  | x :: xs, tup => by
    simp only [List.map_cons, tupleWeightSum, tupleWeightSum_unit_map f xs tup, List.filter]
    by_cases hx : f x = tup
    · simp only [hx, beq_self_eq_true, ↓reduceIte, List.length_cons]
      rw [Nat.add_comm _ 1, Fp61.ofNat_add_ring]
    · simp [beq_eq_false_iff_ne.mpr hx, LawfulCommRing.zero_add]

private theorem fp61_ofNat_inj_lt {a b : Nat} (ha : a < p61) (hb : b < p61)
    (h : Fp61.ofNat a = Fp61.ofNat b) : a = b := by
  have hv := congrArg Fp61.val h
  simp only [Fp61.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hv

private theorem range_succ_eq_cons_map :
    ∀ n : Nat, List.range (n + 1) = 0 :: (List.range n).map (· + 1)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, range_succ_eq_cons_map n, List.range_succ, List.map_append]
    rfl

private theorem count_append_singleton_head {α : Type} [DecidableEq α] (x : α) (xs : List α) (z : α) :
    (xs ++ [x]).count z = (x :: xs).count z := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, List.count_cons, ih]
    omega

/-- **Constructive Soundness & Honest-Witness Completeness (`compileDfaRoutingDescriptor_sound_and_complete`)**. -/
theorem compileDfaRoutingDescriptor_sound_and_complete (A : FinDfa) (hWF : A.WF)
    (hAlphaPos : 0 < A.alphabetSize)
    (hStatesLt : A.numStates < p61) (hAlphaLt : A.alphabetSize < p61)
    (logTraceRows logDeltaRows : Nat)
    (hTraceLt : (1 <<< logTraceRows) < p61)
    (hDeltaFit : (dfaTransitionRows A).length ≤ (1 <<< logDeltaRows))
    (syms : List Nat) (hSymsLen : syms.length = (1 <<< logTraceRows))
    (hSymsAlpha : ∀ a ∈ syms, a < A.alphabetSize) :
    (∀ witVal : TableAssignment,
      Sat (compileDfaRoutingDescriptor A logTraceRows logDeltaRows) (dfaPubAssignment syms) witVal →
      finDfaAccepts A syms = true) ∧
    (finDfaAccepts A syms = true →
      Sat (compileDfaRoutingDescriptor A logTraceRows logDeltaRows)
        (dfaPubAssignment syms) (honestDfaWitness A logTraceRows syms)) := by
  let traceLen := 1 <<< logTraceRows
  have hTracePos : 1 ≤ traceLen := shiftLeft_one_pos logTraceRows
  let targetLen := 1 <<< logDeltaRows
  let rawRows := dfaTransitionRows A
  let padRow := [0, 0, A.step 0 0]
  let padded := (List.range targetLen).map fun idx => rawRows[idx]?.getD padRow
  let d := compileDfaRoutingDescriptor A logTraceRows logDeltaRows
  constructor
  · -- Soundness: `Sat d (dfaPubAssignment syms) witVal → finDfaAccepts A syms = true`
    intro witVal hSatProp
    have hSat := (checkSatBool_iff_sat d (dfaPubAssignment syms) witVal).mpr hSatProp
    unfold checkSatBool at hSat
    simp only [Bool.and_eq_true, List.all_eq_true] at hSat
    rcases hSat with ⟨⟨⟨hGates, hLogup⟩, hLinmem⟩, _⟩
    -- Extract step transition validity from `dfa_delta` LogUp:
    have hPull := hLogup (d.logupPulls[0]'(by decide)) (List.getElem_mem (by decide))
    unfold logupPullSat at hPull
    dsimp only [d, compileDfaRoutingDescriptor] at hPull
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hPull
    have hStepTrans : ∀ r, r < traceLen →
        ∃ q < A.numStates,
          witVal "step" "st" r = Fp61.ofNat q ∧
          witVal "step" "nxt" r = Fp61.ofNat (A.step q (syms[r]?.getD 0)) ∧
          witVal "step" "nxt_acc" r = Fp61.ofNat (if A.acc (A.step q (syms[r]?.getD 0)) then 1 else 0) := by
      intro r hr
      let srcEntries := (List.range traceLen).map fun i =>
        (Fp61.ofNat 1,
          [witVal "step" "st" i, Fp61.ofNat (syms[i]?.getD 0),
           witVal "step" "nxt" i, witVal "step" "nxt_acc" i])
      let tgtRow (j : Nat) : List Fp61 :=
        let row := rawRows[j]?.getD padRow
        [Fp61.ofNat (row[0]?.getD 0), Fp61.ofNat (row[1]?.getD 0),
         Fp61.ofNat (row[2]?.getD 0), Fp61.ofNat (if A.acc (row[2]?.getD 0) then 1 else 0)]
      let tgtEntries := (List.range targetLen).map fun j => (witVal "delta" "m" j, tgtRow j)
      let tupR := [witVal "step" "st" r, Fp61.ofNat (syms[r]?.getD 0),
                   witVal "step" "nxt" r, witVal "step" "nxt_acc" r]
      have hMemSrc : (Fp61.ofNat 1, tupR) ∈ srcEntries ++ tgtEntries :=
        List.mem_append.mpr (.inl (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩))
      have hWeightEq : tupleWeightSum srcEntries tupR = tupleWeightSum tgtEntries tupR := by
        have hEq := hPull.2 (Fp61.ofNat 1, tupR) (by
          -- Align `evalEmitColAt` on `"step"` and `"delta"` with `srcEntries` and `tgtEntries`:
          have hSrcEq : ((List.range traceLen).map fun i =>
              let env := evalEmitColAt (dfaPubAssignment syms) witVal
                { name := "step", logRows := logTraceRows,
                  columns := [.preprocessedIndex "i", .pubCol "sym",
                    .preprocessedValues "is_last" ((List.range (traceLen - 1)).map (fun _ => 0) ++ [1]),
                    .committed "st", .committed "nxt", .committed "nxt_acc"] } i
              (evalEmitExpr env (.const 1),
               evalEmitTuple env [.col "st", .col "sym", .col "nxt", .col "nxt_acc"])) = srcEntries := by
            apply List.map_congr_left; intro i _
            rfl
          have hTgtEq : ((List.range targetLen).map fun j =>
              let env := evalEmitColAt (dfaPubAssignment syms) witVal
                { name := "delta", logRows := logDeltaRows,
                  columns := [
                    .preprocessedValues "st" (padded.map fun r => r[0]?.getD 0),
                    .preprocessedValues "sym" (padded.map fun r => r[1]?.getD 0),
                    .preprocessedValues "nxt" (padded.map fun r => r[2]?.getD 0),
                    .preprocessedValues "acc" (padded.map fun r => if A.acc (r[2]?.getD 0) then 1 else 0),
                    .committed "m"] } j
              (evalEmitExpr env (.col "m"),
               evalEmitTuple env [.col "st", .col "sym", .col "nxt", .col "acc"])) = tgtEntries := by
            apply List.map_congr_left; intro j hj
            rw [List.mem_range] at hj
            dsimp only [evalEmitColAt, evalEmitExpr, evalEmitTuple, List.find?, List.map, tgtRow, padded]
            simp [hj]
          simpa only [hSrcEq, hTgtEq] using hMemSrc)
        -- Same congruence on `tupleWeightSum`:
        have hSrcEq : ((List.range traceLen).map fun i =>
            let env := evalEmitColAt (dfaPubAssignment syms) witVal
              { name := "step", logRows := logTraceRows,
                columns := [.preprocessedIndex "i", .pubCol "sym",
                  .preprocessedValues "is_last" ((List.range (traceLen - 1)).map (fun _ => 0) ++ [1]),
                  .committed "st", .committed "nxt", .committed "nxt_acc"] } i
            (evalEmitExpr env (.const 1),
             evalEmitTuple env [.col "st", .col "sym", .col "nxt", .col "nxt_acc"])) = srcEntries := rfl
        have hTgtEq : ((List.range targetLen).map fun j =>
            let env := evalEmitColAt (dfaPubAssignment syms) witVal
              { name := "delta", logRows := logDeltaRows,
                columns := [
                  .preprocessedValues "st" (padded.map fun r => r[0]?.getD 0),
                  .preprocessedValues "sym" (padded.map fun r => r[1]?.getD 0),
                  .preprocessedValues "nxt" (padded.map fun r => r[2]?.getD 0),
                  .preprocessedValues "acc" (padded.map fun r => if A.acc (r[2]?.getD 0) then 1 else 0),
                  .committed "m"] } j
            (evalEmitExpr env (.col "m"),
             evalEmitTuple env [.col "st", .col "sym", .col "nxt", .col "acc"])) = tgtEntries := by
          apply List.map_congr_left; intro j hj
          rw [List.mem_range] at hj
          dsimp only [evalEmitColAt, evalEmitExpr, evalEmitTuple, List.find?, List.map, tgtRow, padded]
          simp [hj]
        simpa only [hSrcEq, hTgtEq] using hEq
      -- `tupleWeightSum srcEntries tupR ≠ 0` since `r ∈ filter` and `length ≤ traceLen < p61`:
      have hSrcSum := tupleWeightSum_unit_map
        (fun i => [witVal "step" "st" i, Fp61.ofNat (syms[i]?.getD 0),
                   witVal "step" "nxt" i, witVal "step" "nxt_acc" i])
        (List.range traceLen) tupR
      let cnt := ((List.range traceLen).filter fun i =>
        [witVal "step" "st" i, Fp61.ofNat (syms[i]?.getD 0),
         witVal "step" "nxt" i, witVal "step" "nxt_acc" i] == tupR).length
      have hCntPos : 1 ≤ cnt := by
        have hm : r ∈ (List.range traceLen).filter (fun i =>
            [witVal "step" "st" i, Fp61.ofNat (syms[i]?.getD 0),
             witVal "step" "nxt" i, witVal "step" "nxt_acc" i] == tupR) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr hr, beq_self_eq_true _⟩
        cases hf : (List.range traceLen).filter (fun i =>
            [witVal "step" "st" i, Fp61.ofNat (syms[i]?.getD 0),
             witVal "step" "nxt" i, witVal "step" "nxt_acc" i] == tupR) with
        | nil => rw [hf] at hm; cases hm
        | cons _ _ => dsimp only [cnt]; rw [hf]; simp
      have hCntLe : cnt ≤ traceLen := by
        have hl := List.length_filter_le
          (fun i => [witVal "step" "st" i, Fp61.ofNat (syms[i]?.getD 0),
                     witVal "step" "nxt" i, witVal "step" "nxt_acc" i] == tupR)
          (List.range traceLen)
        rw [List.length_range] at hl; exact hl
      have hSrcNz : tupleWeightSum srcEntries tupR ≠ Fp61.ofNat 0 := by
        rw [hSrcSum]
        intro hZero
        have := fp61_ofNat_inj_lt (by omega : cnt < p61) (by decide : 0 < p61) hZero
        omega
      have hTgtNz : tupleWeightSum tgtEntries tupR ≠ Fp61.ofNat 0 := hWeightEq ▸ hSrcNz
      -- Therefore `tupR = tgtRow j` for some `j < targetLen`:
      have hExJ : ∃ j < targetLen, tgtRow j = tupR := by
        cases hFind : (List.range targetLen).find? (fun j => tgtRow j == tupR) with
        | some j =>
          have hMem := List.mem_of_find?_eq_some hFind
          have hBeq := List.find?_some hFind
          exact ⟨j, List.mem_range.mp hMem, beq_iff_eq.mp hBeq⟩
        | none =>
          exfalso
          apply hTgtNz
          apply tupleWeightSum_zero_of_no_match
          intro e he hEqT
          rcases List.mem_map.mp he with ⟨j, hj, rfl⟩
          have hNo := List.find?_eq_none.mp hFind j hj
          exact absurd (beq_iff_eq.mpr hEqT) hNo
      obtain ⟨j, _, hjEq⟩ := hExJ
      have hRowValid : ∃ q a, q < A.numStates ∧ a < A.alphabetSize ∧
          rawRows[j]?.getD padRow = [q, a, A.step q a] := by
        cases hRawJ : rawRows[j]? with
        | none =>
          exact ⟨0, 0, hWF.1, hAlphaPos, rfl⟩
        | some row =>
          have hMemRaw : row ∈ rawRows := List.mem_of_getElem? hRawJ
          unfold rawRows dfaTransitionRows at hMemRaw
          simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hMemRaw
          rcases hMemRaw with ⟨q, hq, a, ha, rfl⟩
          exact ⟨q, a, hq, ha, rfl⟩
      obtain ⟨q, a, hqLt, haLt, hRowForm⟩ := hRowValid
      dsimp only [tgtRow, tupR] at hjEq
      rw [hRowForm] at hjEq
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        List.cons.injEq, and_true] at hjEq
      rcases hjEq with ⟨hStEq, hSymEq, hNxtEq, hAccEq⟩
      have hSymAtLt : syms[r]?.getD 0 < A.alphabetSize := by
        have hrSym : r < syms.length := by omega
        rw [List.getElem?_eq_getElem hrSym, Option.getD_some]
        exact hSymsAlpha syms[r] (List.getElem_mem hrSym)
      have haEqSym : a = syms[r]?.getD 0 :=
        fp61_ofNat_inj_lt (Nat.lt_trans haLt hAlphaLt) (Nat.lt_trans hSymAtLt hAlphaLt) hSymEq
      subst haEqSym
      exact ⟨q, hqLt, hStEq.symm, hNxtEq.symm, hAccEq.symm⟩
    -- Extract run-chaining from `dfa_run` LinMem:
    have hBus := hLinmem (d.linmemBuses[0]'(by decide)) (List.getElem_mem (by decide))
    unfold linmemBusSat at hBus
    dsimp only [d, compileDfaRoutingDescriptor, collectLinMemOp, linmemTermCollect] at hBus
    have hAllOneStep : ((List.range traceLen).all fun r =>
        Fp61.ofNat 1 == Fp61.ofNat 0 || Fp61.ofNat 1 == Fp61.ofNat 1) = true := by
      rw [List.all_eq_true]; intros; decide
    have hFiltOneStep : (List.range traceLen).filter (fun _ => Fp61.ofNat 1 == Fp61.ofNat 1) =
        List.range traceLen := by
      rw [List.filter_eq_self]; intros; decide
    simp only [hAllOneStep, hFiltOneStep, ↓reduceIte] at hBus
    let pushes : List (List Fp61) :=
      ((List.range traceLen).map fun r =>
        [CommRingOps.add (Fp61.ofNat r) (Fp61.ofNat 1), witVal "step" "nxt" r]) ++
      [[Fp61.ofNat 0, Fp61.ofNat A.init]]
    let pops : List (List Fp61) :=
      ((List.range traceLen).map fun r => [Fp61.ofNat r, witVal "step" "st" r]) ++
      [[Fp61.ofNat traceLen, witVal "bnd" "end_st" 1]]
    have hCountEq : ∀ tup ∈ pops, pushes.count tup = pops.count tup := by
      -- Reduce `bnd` push/pop rows `[0, 1]` explicitly:
      have hRange2 : List.range (1 <<< 1) = [0, 1] := rfl
      simp only [hRange2, List.all_cons, List.all_nil, List.filter, List.map, List.append_nil,
        evalEmitColAt, evalEmitExpr, evalEmitTuple, List.find?, Bool.true_and, Bool.and_true] at hBus
      dsimp only at hBus
      simp only [beq_self_eq_true, Bool.or_true, Bool.true_or, ↓reduceIte,
        show (Fp61.ofNat 0 == Fp61.ofNat 1) = false by decide,
        List.all_eq_true, decide_eq_true_eq] at hBus
      intro tup htup
      exact hBus tup (List.mem_append.mpr (.inr htup))
    have hPopInPush : ∀ tup ∈ pops, tup ∈ pushes := by
      intro tup htup
      have hPos : 0 < pops.count tup := List.count_pos_iff.mpr htup
      rw [← hCountEq tup htup] at hPos
      exact List.count_pos_iff.mp hPos
    -- Inductively pin `st[r]` and `nxt[r]` to `dfaPrefixStateFrom`:
    have hChain : ∀ r, r < traceLen →
        witVal "step" "st" r = Fp61.ofNat (dfaPrefixStateFrom A A.init syms r) ∧
        witVal "step" "nxt" r = Fp61.ofNat (dfaPrefixStateFrom A A.init syms (r + 1)) := by
      intro r
      induction r with
      | zero =>
        intro hr0
        have hPop0 : [Fp61.ofNat 0, witVal "step" "st" 0] ∈ pops :=
          List.mem_append.mpr (.inl (List.mem_map.mpr ⟨0, List.mem_range.mpr hr0, rfl⟩))
        have hInPush0 := hPopInPush _ hPop0
        have hSt0 : witVal "step" "st" 0 = Fp61.ofNat A.init := by
          rcases List.mem_append.mp hInPush0 with hStepM | hBndM
          · exfalso
            rcases List.mem_map.mp hStepM with ⟨k, hk, hkEq⟩
            rw [List.mem_range] at hk
            simp only [List.cons.injEq] at hkEq
            rw [← Fp61.ofNat_add_ring k 1] at hkEq
            have := fp61_ofNat_inj_lt (by omega : k + 1 < p61) (by decide : 0 < p61) hkEq.1
            omega
          · simp only [List.mem_singleton, List.cons.injEq, and_true] at hBndM
            exact hBndM.2
        obtain ⟨q, hqLt, hStQ, hNxtQ, _⟩ := hStepTrans 0 hr0
        have hqInit : q = A.init :=
          fp61_ofNat_inj_lt (Nat.lt_trans hqLt hStatesLt) (Nat.lt_trans hWF.1 hStatesLt)
            (hStQ.symm.trans hSt0)
        subst hqInit
        exact ⟨hSt0, hNxtQ⟩
      | succ m ih =>
        intro hm1
        obtain ⟨_, hNxtM⟩ := ih (by omega)
        have hPopM1 : [Fp61.ofNat (m + 1), witVal "step" "st" (m + 1)] ∈ pops :=
          List.mem_append.mpr (.inl (List.mem_map.mpr ⟨m + 1, List.mem_range.mpr hm1, rfl⟩))
        have hInPushM1 := hPopInPush _ hPopM1
        have hStM1 : witVal "step" "st" (m + 1) = witVal "step" "nxt" m := by
          rcases List.mem_append.mp hInPushM1 with hStepM | hBndM
          · rcases List.mem_map.mp hStepM with ⟨k, hk, hkEq⟩
            rw [List.mem_range] at hk
            simp only [List.cons.injEq, and_true] at hkEq
            rw [← Fp61.ofNat_add_ring k 1] at hkEq
            have hkEqM : k + 1 = m + 1 :=
              fp61_ofNat_inj_lt (by omega : k + 1 < p61) (by omega : m + 1 < p61) hkEq.1
            have : k = m := by omega
            subst this
            exact hkEq.2.symm
          · exfalso
            simp only [List.mem_singleton, List.cons.injEq] at hBndM
            have := fp61_ofNat_inj_lt (by omega : m + 1 < p61) (by decide : 0 < p61) hBndM.1
            omega
        rw [hNxtM] at hStM1
        obtain ⟨q, hqLt, hStQ, hNxtQ, _⟩ := hStepTrans (m + 1) hm1
        have hPrefLt := dfaPrefixStateFrom_lt hWF hSymsAlpha (m + 1) (by omega)
        have hqEq : q = dfaPrefixStateFrom A A.init syms (m + 1) :=
          fp61_ofNat_inj_lt (Nat.lt_trans hqLt hStatesLt) (Nat.lt_trans hPrefLt hStatesLt)
            (hStQ.symm.trans hStM1)
        subst hqEq
        exact ⟨hStM1, hNxtQ⟩
    -- Final row `traceLen - 1` enforces `A.acc (finDfaRunFrom A A.init syms) = true`:
    have hGate := hGates (d.polyGates[0]'(by decide)) (List.getElem_mem (by decide))
    unfold polyGateSat at hGate
    dsimp only [d, compileDfaRoutingDescriptor] at hGate
    rw [List.all_eq_true] at hGate
    have hLastLt : traceLen - 1 < traceLen := by omega
    have hLastGate := hGate (traceLen - 1) (List.mem_range.mpr hLastLt)
    dsimp only [evalEmitColAt, evalEmitExpr, evalEmitMul, List.find?] at hLastGate
    rw [beq_iff_eq] at hLastGate
    have hIsLastOne : (((List.range (traceLen - 1)).map (fun _ => 0) ++ [1])[traceLen - 1]?).getD 0 = 1 := by
      have hLenL : ((List.range (traceLen - 1)).map (fun _ => 0)).length = traceLen - 1 := by simp
      rw [List.getElem?_append_right (by omega), hLenL, Nat.sub_self]
      rfl
    rw [hIsLastOne, LawfulCommRing.mul_one, LawfulCommRing.one_mul] at hLastGate
    have hNxtAccLast : witVal "step" "nxt_acc" (traceLen - 1) = Fp61.ofNat 1 :=
      (LawfulCommRing.eq_of_sub_eq_zero hLastGate).symm
    obtain ⟨qL, hqLLt, hStL, _, hAccL⟩ := hStepTrans (traceLen - 1) hLastLt
    obtain ⟨hChainStL, _⟩ := hChain (traceLen - 1) hLastLt
    have hPrefLLt := dfaPrefixStateFrom_lt hWF hSymsAlpha (traceLen - 1) (by omega)
    have hqLEq : qL = dfaPrefixStateFrom A A.init syms (traceLen - 1) :=
      fp61_ofNat_inj_lt (Nat.lt_trans hqLLt hStatesLt) (Nat.lt_trans hPrefLLt hStatesLt)
        (hStL.symm.trans hChainStL)
    subst hqLEq
    rw [hNxtAccLast] at hAccL
    have hStepEqFull : A.step (dfaPrefixStateFrom A A.init syms (traceLen - 1)) (syms[traceLen - 1]?.getD 0) =
        finDfaRunFrom A A.init syms := by
      have h1 : dfaPrefixStateFrom A A.init syms ((traceLen - 1) + 1) =
          A.step (dfaPrefixStateFrom A A.init syms (traceLen - 1)) (syms[traceLen - 1]?.getD 0) := rfl
      rw [← h1, show (traceLen - 1) + 1 = syms.length by omega, dfaPrefixStateFrom_full]
    rw [hStepEqFull] at hAccL
    unfold finDfaAccepts
    cases hAccVal : A.acc (finDfaRunFrom A A.init syms)
    · rw [hAccVal] at hAccL
      exfalso
      have := fp61_ofNat_inj_lt (by decide : 1 < p61) (by decide : 0 < p61) hAccL
      omega
    · rfl
  · -- Completeness: `finDfaAccepts A syms = true → Sat d (dfaPubAssignment syms) (honestDfaWitness ...)`
    intro hAcc
    apply (checkSatBool_iff_sat d (dfaPubAssignment syms) (honestDfaWitness A logTraceRows syms)).mp
    unfold checkSatBool
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun bb hbb => nomatch hbb⟩
    · -- 1. `final_accepts` polynomial gate:
      intro g hg
      dsimp only [d, compileDfaRoutingDescriptor] at hg
      simp only [List.mem_singleton] at hg; subst hg
      unfold polyGateSat
      dsimp only [d, compileDfaRoutingDescriptor]
      rw [List.all_eq_true]
      intro r hr
      rw [List.mem_range] at hr
      dsimp only [evalEmitColAt, evalEmitExpr, evalEmitMul, List.find?, honestDfaWitness]
      rw [beq_iff_eq, LawfulCommRing.mul_one]
      by_cases hLast : r = traceLen - 1
      · subst hLast
        have hStepEqFull : dfaPrefixStateFrom A A.init syms ((traceLen - 1) + 1) =
            finDfaRunFrom A A.init syms := by
          rw [show (traceLen - 1) + 1 = syms.length by omega, dfaPrefixStateFrom_full]
        rw [hStepEqFull]
        unfold finDfaAccepts at hAcc
        simp [hAcc, LawfulCommRing.sub_self, LawfulCommRing.mul_zero]
      · have hrLtLast : r < traceLen - 1 := by omega
        have hIsLastZero : (((List.range (traceLen - 1)).map (fun _ => 0) ++ [1])[r]?).getD 0 = 0 := by
          have hLenL : ((List.range (traceLen - 1)).map (fun _ => 0)).length = traceLen - 1 := by simp
          rw [List.getElem?_append_left (by omega),
              List.getElem?_eq_getElem (by omega), List.getElem_map]
          rfl
        rw [hIsLastZero]
        exact LawfulCommRing.zero_mul _
    · -- 2. `dfa_delta` LogUp pull:
      intro p hp
      dsimp only [d, compileDfaRoutingDescriptor] at hp
      simp only [List.mem_singleton] at hp; subst hp
      unfold logupPullSat
      dsimp only [d, compileDfaRoutingDescriptor]
      rw [Bool.and_eq_true]
      let stepTupFp (i : Nat) : List Fp61 :=
        let st := dfaPrefixStateFrom A A.init syms i
        let nxt := dfaPrefixStateFrom A A.init syms (i + 1)
        [Fp61.ofNat st, Fp61.ofNat (syms[i]?.getD 0),
         Fp61.ofNat nxt, Fp61.ofNat (if A.acc nxt then 1 else 0)]
      let tgtRowFp (j : Nat) : List Fp61 :=
        let row := rawRows[j]?.getD padRow
        [Fp61.ofNat (row[0]?.getD 0), Fp61.ofNat (row[1]?.getD 0),
         Fp61.ofNat (row[2]?.getD 0), Fp61.ofNat (if A.acc (row[2]?.getD 0) then 1 else 0)]
      have hSrcCongr : ((List.range traceLen).map fun i =>
          let env := evalEmitColAt (dfaPubAssignment syms) (honestDfaWitness A logTraceRows syms)
            { name := "step", logRows := logTraceRows,
              columns := [.preprocessedIndex "i", .pubCol "sym",
                .preprocessedValues "is_last" ((List.range (traceLen - 1)).map (fun _ => 0) ++ [1]),
                .committed "st", .committed "nxt", .committed "nxt_acc"] } i
          (evalEmitExpr env (.const 1),
           evalEmitTuple env [.col "st", .col "sym", .col "nxt", .col "nxt_acc"])) =
          (List.range traceLen).map (fun i => (Fp61.ofNat 1, stepTupFp i)) := by
        apply List.map_congr_left; intros; rfl
      have hTgtCongr : ((List.range targetLen).map fun j =>
          let env := evalEmitColAt (dfaPubAssignment syms) (honestDfaWitness A logTraceRows syms)
            { name := "delta", logRows := logDeltaRows,
              columns := [
                .preprocessedValues "st" (padded.map fun r => r[0]?.getD 0),
                .preprocessedValues "sym" (padded.map fun r => r[1]?.getD 0),
                .preprocessedValues "nxt" (padded.map fun r => r[2]?.getD 0),
                .preprocessedValues "acc" (padded.map fun r => if A.acc (r[2]?.getD 0) then 1 else 0),
                .committed "m"] } j
          (evalEmitExpr env (.col "m"),
           evalEmitTuple env [.col "st", .col "sym", .col "nxt", .col "acc"])) =
          (List.range targetLen).map (fun j =>
            (honestDfaWitness A logTraceRows syms "delta" "m" j, tgtRowFp j)) := by
        apply List.map_congr_left; intro j hj
        rw [List.mem_range] at hj
        dsimp only [evalEmitColAt, evalEmitExpr, evalEmitTuple, List.find?, List.map, tgtRowFp, padded]
        simp [hj]
      rw [hSrcCongr, hTgtCongr]
      refine ⟨by rw [List.all_eq_true]; intros e he; rcases List.mem_map.mp he with ⟨_, _, rfl⟩; decide, ?_⟩
      rw [List.all_eq_true]
      rintro ⟨_, tup⟩ _
      rw [beq_iff_eq, tupleWeightSum_unit_map]
      -- Key uniqueness on `rawRows`: distinct `j₁ ≠ j₂ < rawRows.length` have `tgtRowFp j₁ ≠ tgtRowFp j₂`!
      have hRawInj : ∀ j₁ j₂, j₁ < rawRows.length → j₂ < rawRows.length →
          tgtRowFp j₁ = tgtRowFp j₂ → j₁ = j₂ := by
        intro j₁ j₂ hj1 hj2 hEqT
        have hNd := dfaTransitionRows_nodup A
        have hm1 : rawRows[j₁] ∈ rawRows := List.getElem_mem hj1
        have hm2 : rawRows[j₂] ∈ rawRows := List.getElem_mem hj2
        unfold rawRows dfaTransitionRows at hm1 hm2
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hm1 hm2
        rcases hm1 with ⟨q1, hq1, a1, ha1, hR1⟩
        rcases hm2 with ⟨q2, hq2, a2, ha2, hR2⟩
        dsimp only [tgtRowFp] at hEqT
        rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2, Option.getD_some, Option.getD_some,
            ← hR1, ← hR2] at hEqT
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.cons.injEq] at hEqT
        have hqEq := fp61_ofNat_inj_lt (Nat.lt_trans hq1 hStatesLt) (Nat.lt_trans hq2 hStatesLt) hEqT.1
        have haEq := fp61_ofNat_inj_lt (Nat.lt_trans ha1 hAlphaLt) (Nat.lt_trans ha2 hAlphaLt) hEqT.2.1
        subst hqEq haEq
        have hRowEq : rawRows[j₁] = rawRows[j₂] := hR1.symm.trans hR2
        exact (List.Nodup.getElem_inj_iff hNd).mp hRowEq
      -- And for any `j < rawRows.length`, `stepTupFp i == tgtRowFp j` iff `[st_i, sym_i, nxt_i] == rawRows[j]`:
      have hMatchIff : ∀ (j : Nat) (hj : j < rawRows.length) (i : Nat), i < traceLen →
          (stepTupFp i == tgtRowFp j) =
            ([dfaPrefixStateFrom A A.init syms i, syms[i]?.getD 0,
              A.step (dfaPrefixStateFrom A A.init syms i) (syms[i]?.getD 0)] == rawRows[j]) := by
        intro j hj i hi
        have hm : rawRows[j] ∈ rawRows := List.getElem_mem hj
        unfold rawRows dfaTransitionRows at hm
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hm
        rcases hm with ⟨q, hq, a, ha, hR⟩
        have hStLt := dfaPrefixStateFrom_lt hWF hSymsAlpha i (by omega)
        have hSymLt : syms[i]?.getD 0 < A.alphabetSize := by
          have hiS : i < syms.length := by omega
          rw [List.getElem?_eq_getElem hiS, Option.getD_some]
          exact hSymsAlpha syms[i] (List.getElem_mem hiS)
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, stepTupFp, tgtRowFp, dfaPrefixStateFrom,
          List.getElem?_eq_getElem hj, Option.getD_some, ← hR,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.cons.injEq, and_true]
        constructor
        · rintro ⟨h1, h2, _⟩
          have e1 := fp61_ofNat_inj_lt (Nat.lt_trans hStLt hStatesLt) (Nat.lt_trans hq hStatesLt) h1
          have e2 := fp61_ofNat_inj_lt (Nat.lt_trans hSymLt hAlphaLt) (Nat.lt_trans ha hAlphaLt) h2
          subst e1 e2; exact ⟨rfl, rfl, rfl⟩
        · rintro ⟨rfl, rfl, _⟩
          exact ⟨rfl, rfl, rfl, rfl⟩
      cases hFindJ : (List.range rawRows.length).find? (fun j => tgtRowFp j == tup) with
      | some j₀ =>
        have hj₀Lt : j₀ < rawRows.length := List.mem_range.mp (List.mem_of_find?_eq_some hFindJ)
        have hj₀Tup : tgtRowFp j₀ = tup := beq_iff_eq.mp (List.find?_some hFindJ)
        subst hj₀Tup
        -- In `tgtEntries`, ONLY index `j₀` contributes nonzero weight!
        have hSingleSum : ∀ (ks : List Nat), ks.Nodup →
            (∀ k ∈ ks, k < targetLen) →
            tupleWeightSum (ks.map fun j => (honestDfaWitness A logTraceRows syms "delta" "m" j, tgtRowFp j)) (tgtRowFp j₀) =
              if j₀ ∈ ks then honestDfaWitness A logTraceRows syms "delta" "m" j₀ else Fp61.ofNat 0 := by
          intro ks; induction ks with
          | nil => intros; rfl
          | cons k rest ihK =>
            intro hNdK hBndK
            rw [List.nodup_cons] at hNdK
            simp only [List.map_cons, tupleWeightSum,
              ihK hNdK.2 (fun x hx => hBndK x (List.mem_cons_of_mem k hx)), List.mem_cons]
            by_cases hkj : k = j₀
            · subst hkj
              simp [hNdK.1, LawfulCommRing.add_zero]
            · simp only [hkj, false_or]
              by_cases hRowEq : tgtRowFp k = tgtRowFp j₀
              · have hkGe : rawRows.length ≤ k := by
                  exact Decidable.byContradiction fun hNot =>
                    hkj (hRawInj k j₀ (by omega) hj₀Lt hRowEq)
                have hZeroW : honestDfaWitness A logTraceRows syms "delta" "m" k = Fp61.ofNat 0 := by
                  unfold honestDfaWitness
                  simp [List.getElem?_eq_none hkGe]
                simp [hRowEq, hZeroW, LawfulCommRing.zero_add]
              · simp [beq_eq_false_iff_ne.mpr hRowEq, LawfulCommRing.zero_add]
        rw [hSingleSum (List.range targetLen) List.nodup_range (fun k hk => List.mem_range.mp hk)]
        have hj₀InTgt : j₀ ∈ List.range targetLen := List.mem_range.mpr (by omega)
        simp only [hj₀InTgt, ↓reduceIte, honestDfaWitness]
        simp only [show ("delta" == "step") = false by decide,
          show ("delta" == "bnd" && "m" == "end_st") = false by decide,
          show ("delta" == "delta" && "m" == "m") = true by decide,
          Bool.false_eq_true, ↓reduceIte]
        change Fp61.ofNat (((List.range traceLen).filter fun x => stepTupFp x == tgtRowFp j₀).length) =
          Fp61.ofNat (match rawRows[j₀]? with
            | some row => ((List.range traceLen).filter fun i =>
                [dfaPrefixStateFrom A A.init syms i, syms[i]?.getD 0,
                 A.step (dfaPrefixStateFrom A A.init syms i) (syms[i]?.getD 0)] == row).length
            | none => 0)
        rw [List.getElem?_eq_getElem hj₀Lt]
        dsimp only
        congr 2
        apply List.filter_congr
        intro i hi
        exact hMatchIff j₀ hj₀Lt i (List.mem_range.mp hi)
      | none =>
        -- `tup` matches NO valid `rawRows[j]`, so BOTH sides equal `0`!
        have hSrcFilterEmpty : ((List.range traceLen).filter fun x => stepTupFp x == tup) = [] := by
          rw [List.filter_eq_nil_iff]
          intro i hi hEqTup
          rw [List.mem_range] at hi
          rw [beq_iff_eq] at hEqTup
          have hStLt := dfaPrefixStateFrom_lt hWF hSymsAlpha i (by omega)
          have hSymLt : syms[i]?.getD 0 < A.alphabetSize := by
            have hiS : i < syms.length := by omega
            rw [List.getElem?_eq_getElem hiS, Option.getD_some]
            exact hSymsAlpha syms[i] (List.getElem_mem hiS)
          have hMemRaw : [dfaPrefixStateFrom A A.init syms i, syms[i]?.getD 0,
              A.step (dfaPrefixStateFrom A A.init syms i) (syms[i]?.getD 0)] ∈ rawRows :=
            (mem_dfaTransitionRows_iff A _ _ _).mpr ⟨hStLt, hSymLt, rfl⟩
          obtain ⟨j, hj, hGetJ⟩ := List.mem_iff_getElem.mp hMemRaw
          have hTgtEqStep : tgtRowFp j = stepTupFp i := by
            dsimp only [tgtRowFp, stepTupFp, dfaPrefixStateFrom]
            rw [List.getElem?_eq_getElem hj, Option.getD_some, hGetJ]
            rfl
          have hNo := List.find?_eq_none.mp hFindJ j (List.mem_range.mpr hj)
          exact hNo (beq_iff_eq.mpr (hTgtEqStep.trans hEqTup))
        rw [hSrcFilterEmpty, List.length_nil]
        symm
        apply tupleWeightSum_zero_of_no_match
        intro e he hEqT
        rcases List.mem_map.mp he with ⟨j, hj, rfl⟩
        by_cases hjRaw : j < rawRows.length
        · have hNo := List.find?_eq_none.mp hFindJ j (List.mem_range.mpr hjRaw)
          exact absurd (beq_iff_eq.mpr hEqT) hNo
        · unfold honestDfaWitness
          simp [List.getElem?_eq_none (Nat.le_of_not_lt hjRaw)]
    · -- 3. `dfa_run` LinMem bus:
      intro b hb
      dsimp only [d, compileDfaRoutingDescriptor] at hb
      simp only [List.mem_singleton] at hb; subst hb
      unfold linmemBusSat
      dsimp only [d, compileDfaRoutingDescriptor, collectLinMemOp, linmemTermCollect]
      have hAllOneStep : ((List.range traceLen).all fun r =>
          Fp61.ofNat 1 == Fp61.ofNat 0 || Fp61.ofNat 1 == Fp61.ofNat 1) = true := by
        rw [List.all_eq_true]; intros; decide
      have hFiltOneStep : (List.range traceLen).filter (fun _ => Fp61.ofNat 1 == Fp61.ofNat 1) =
          List.range traceLen := by
        rw [List.filter_eq_self]; intros; decide
      have hRange2 : List.range (1 <<< 1) = [0, 1] := rfl
      simp only [hAllOneStep, hFiltOneStep, hRange2, List.all_cons, List.all_nil, List.filter, List.map,
        List.append_nil, evalEmitColAt, evalEmitExpr, evalEmitTuple, List.find?,
        Bool.true_and, Bool.and_true, beq_self_eq_true, Bool.or_true, Bool.true_or, ↓reduceIte,
        show (Fp61.ofNat 0 == Fp61.ofNat 1) = false by decide]
      dsimp only [honestDfaWitness, evalEmitAdd]
      simp only [show ("step" == "step") = true by decide,
        show ("nxt" == "st") = false by decide, show ("nxt" == "nxt") = true by decide,
        show ("st" == "st") = true by decide,
        show ("bnd" == "step") = false by decide,
        show ("bnd" == "bnd" && "end_st" == "end_st") = true by decide,
        show ((1 : Nat) == 1) = true by decide,
        Bool.false_eq_true, ↓reduceIte, LawfulCommRing.add_zero]
      rw [List.all_eq_true]
      intro tup _
      rw [decide_eq_true_eq]
      let fPos (k : Nat) : List Fp61 :=
        [Fp61.ofNat k, Fp61.ofNat (dfaPrefixStateFrom A A.init syms k)]
      have hPushEq : (((List.range traceLen).map fun r =>
            [CommRingOps.add (Fp61.ofNat r) (Fp61.ofNat 1),
             Fp61.ofNat (dfaPrefixStateFrom A A.init syms (r + 1))]) ++
          [[Fp61.ofNat 0, Fp61.ofNat A.init]]) =
          ((List.range traceLen).map (fun r => fPos (r + 1))) ++ [fPos 0] := by
        congr 1
        apply List.map_congr_left; intro r _
        simp [fPos, Fp61.ofNat_add_ring]
      have hPopEq : (((List.range traceLen).map fun r =>
            [Fp61.ofNat r, Fp61.ofNat (dfaPrefixStateFrom A A.init syms r)]) ++
          [[Fp61.ofNat traceLen, Fp61.ofNat (dfaPrefixStateFrom A A.init syms traceLen)]]) =
          (List.range (traceLen + 1)).map fPos := by
        rw [List.range_succ, List.map_append]; rfl
      rw [hPushEq, hPopEq, count_append_singleton_head, range_succ_eq_cons_map]
      simp [List.map_cons, List.map_map, Function.comp_def]

/-- **End-to-End Semantic Equivalence Theorem (`compileDfaRoutingDescriptor_sat_iff`)**:
    `compileDfaRoutingDescriptor A logTraceRows logDeltaRows` is satisfiable (`∃ witVal, Sat ...`)
    **if and only if** `finDfaAccepts A syms = true`. -/
theorem compileDfaRoutingDescriptor_sat_iff (A : FinDfa) (hWF : A.WF)
    (hAlphaPos : 0 < A.alphabetSize)
    (hStatesLt : A.numStates < p61) (hAlphaLt : A.alphabetSize < p61)
    (logTraceRows logDeltaRows : Nat)
    (hTraceLt : (1 <<< logTraceRows) < p61)
    (hDeltaFit : (dfaTransitionRows A).length ≤ (1 <<< logDeltaRows))
    (syms : List Nat) (hSymsLen : syms.length = (1 <<< logTraceRows))
    (hSymsAlpha : ∀ a ∈ syms, a < A.alphabetSize) :
    (∃ witVal : TableAssignment,
      Sat (compileDfaRoutingDescriptor A logTraceRows logDeltaRows) (dfaPubAssignment syms) witVal) ↔
    finDfaAccepts A syms = true := by
  have h := compileDfaRoutingDescriptor_sound_and_complete A hWF hAlphaPos hStatesLt hAlphaLt
    logTraceRows logDeltaRows hTraceLt hDeltaFit syms hSymsLen hSymsAlpha
  exact ⟨fun ⟨w, hw⟩ => h.1 w hw, fun hAcc => ⟨honestDfaWitness A logTraceRows syms, h.2 hAcc⟩⟩

/-! ### `#tooth` Falsifiers Against Unpinned `is_last` (`dfa_routing`) and Untied `clk` (`umem_rw`) -/

/-- Mutant `dfa_routing` descriptor where `is_last` is an unpinned committed boolean column (`S6` bug):
    setting `is_last := 0` everywhere lets a cheating prover bypass `final_accepts` on a rejected word! -/
def mutantUnpinnedIsLastDfaDescriptor : CanonicalDescriptor :=
  let base := compileDfaRoutingDescriptor routingDfaModel 2 3
  { base with
    tables := base.tables.map fun t =>
      if t.name == "step" then
        { t with columns := [
            .preprocessedIndex "i", .pubCol "sym", .committed "is_last",
            .committed "st", .committed "nxt", .committed "nxt_acc"] }
      else t
    polyGates := mkBoolGate "is_last_bool" "step" "is_last" :: base.polyGates }

/-- `#tooth` (`tooth_unpinned_is_last_accepts_rejected_word`):
    On the rejected word `syms = [0, 0, 0, 0]` (`finDfaAccepts routingDfaModel [0, 0, 0, 0] = false`),
    `mutantUnpinnedIsLastDfaDescriptor` **ACCEPTS** the forged witness with `is_last := 0`, whereas our
    fixed `compileDfaRoutingDescriptor` (with preprocessed `is_last`) **REJECTS EVERY WITNESS**! -/
#tooth tooth_unpinned_is_last_accepts_rejected_word :
    let rejectedWord : List Nat := [0, 0, 0, 0]
    let forgedWit : TableAssignment := fun tbl col r =>
      if tbl == "step" && col == "is_last" then Fp61.ofNat 0
      else honestDfaWitness routingDfaModel 2 rejectedWord tbl col r
    finDfaAccepts routingDfaModel rejectedWord = false ∧
    descriptorSat mutantUnpinnedIsLastDfaDescriptor (dfaPubAssignment rejectedWord) forgedWit = true ∧
    (∀ anyWit : TableAssignment,
      descriptorSat (compileDfaRoutingDescriptor routingDfaModel 2 3) (dfaPubAssignment rejectedWord) anyWit = false) := by
  have hRej : finDfaAccepts routingDfaModel [0, 0, 0, 0] = false := by decide
  refine ⟨hRej, by decide, fun anyWit => ?_⟩
  cases hS : descriptorSat (compileDfaRoutingDescriptor routingDfaModel 2 3) (dfaPubAssignment [0, 0, 0, 0]) anyWit
  · rfl
  · exfalso
    have hSatAny : Sat (compileDfaRoutingDescriptor routingDfaModel 2 3) (dfaPubAssignment [0, 0, 0, 0]) anyWit :=
      (checkSatBool_iff_sat _ _ _).mp hS
    have hAcc := (compileDfaRoutingDescriptor_sat_iff routingDfaModel routingDfaModel_wf
      (by decide) (by decide) (by decide) 2 3 (by decide) (by decide) [0, 0, 0, 0] (by decide) (by decide)).mp
      ⟨anyWit, hSatAny⟩
    rw [hRej] at hAcc; cases hAcc

/-- Mutant `umem_rw` descriptor omitting the `"clk_ties_step"` gate (`S6` time-travel bug). -/
def mutantUntiedClkUmemDescriptor : CanonicalDescriptor :=
  { umemRwDescriptor with
    polyGates := umemRwDescriptor.polyGates.filter (fun g => g.name != "clk_ties_step") }

/-- Time-travel scenario: initial memory at `(dom=0, addr=0)` is `0`; step `0` READS `(0, 0)` and
    step `1` WRITES `42` to `(0, 0)`, yet step `0` claims `read_val = 42` by picking `clk(0) = 2 > clk(1) = 1`! -/
def timeTravelUmemPub : TableAssignment :=
  fun tbl col r =>
    if tbl == "mem_op" then
      if r == 1 && col == "is_write" then Fp61.ofNat 1
      else if r == 1 && col == "write_val" then Fp61.ofNat 42
      else Fp61.ofNat 0
    else Fp61.ofNat 0

def timeTravelUmemWit : TableAssignment :=
  fun tbl col r =>
    if tbl == "mem_op" then
      if r == 0 then
        -- Step 0 (READ) time-travels to `clk = 2, prev_clk = 1`, reading step 1's write `42`!
        if col == "live" then Fp61.ofNat 1
        else if col == "prev_clk" then Fp61.ofNat 1
        else if col == "clk" then Fp61.ofNat 2
        else if col == "read_val" || col == "new_val" then Fp61.ofNat 42
        else Fp61.ofNat 0
      else if r == 1 then
        -- Step 1 (WRITE 42) runs at earlier clock `clk = 1, prev_clk = 0`!
        if col == "live" then Fp61.ofNat 1
        else if col == "prev_clk" then Fp61.ofNat 0
        else if col == "clk" then Fp61.ofNat 1
        else if col == "read_val" then Fp61.ofNat 0
        else if col == "new_val" then Fp61.ofNat 42
        else Fp61.ofNat 0
      else Fp61.ofNat 0
    else if tbl == "init_final" && r == 0 then
      if col == "final_clk" then Fp61.ofNat 2
      else if col == "final_val" then Fp61.ofNat 42
      else Fp61.ofNat 0
    else if tbl == "range" && col == "m" then
      if r == 0 then Fp61.ofNat 2 else Fp61.ofNat 0
    else Fp61.ofNat 0

/-- `#tooth` (`tooth_untied_umem_clk_allows_timetravel`):
    Without `"clk_ties_step"`, step `0` (a READ) successfully reads `42` from step `1`'s future WRITE
    (`descriptorSat mutantUntiedClkUmemDescriptor ... = true`), whereas our fixed `umemRwDescriptor`
    **REJECTS** the time-travel witness (`descriptorSat umemRwDescriptor ... = false`)! -/
#tooth tooth_untied_umem_clk_allows_timetravel :
    descriptorSat mutantUntiedClkUmemDescriptor timeTravelUmemPub timeTravelUmemWit = true ∧
    descriptorSat umemRwDescriptor timeTravelUmemPub timeTravelUmemWit = false := by
  decide

/-! ### Verified `Pass` Instance Lowering `FinDfa` Acceptance to `CanonicalDescriptor` `Sat` -/

/-- Source `FinDfa` word-acceptance language for fixed-length `1 <<< logTraceRows` traces. -/
def dfaWordLang (A : FinDfa) (logTraceRows : Nat) : Lang where
  Stmt := { syms : List Nat // syms.length = (1 <<< logTraceRows) ∧ ∀ a ∈ syms, a < A.alphabetSize }
  Wit := Unit
  Rel := fun s _ => finDfaAccepts A s.1 = true

/-- **Constructive Bidirectional Compiler `Pass` (`dfaToDescriptorPass`)**:
    Lowers `dfaWordLang A logTraceRows` into `descriptorSatLang` with zero RBR error (`grade = {}`),
    bundled with both witness generation (`honestDfaWitness`) and witness extraction (`sound`). -/
def dfaToDescriptorPass (A : FinDfa) (hWF : A.WF)
    (hAlphaPos : 0 < A.alphabetSize)
    (hStatesLt : A.numStates < p61) (hAlphaLt : A.alphabetSize < p61)
    (logTraceRows logDeltaRows : Nat)
    (hTraceLt : (1 <<< logTraceRows) < p61)
    (hDeltaFit : (dfaTransitionRows A).length ≤ (1 <<< logDeltaRows)) :
    Pass (dfaWordLang A logTraceRows) descriptorSatLang where
  fwd s := (compileDfaRoutingDescriptor A logTraceRows logDeltaRows, dfaPubAssignment s.1)
  wit s _ := honestDfaWitness A logTraceRows s.1
  back _ _ := ()
  grade := {}
  complete s _ hAcc :=
    (compileDfaRoutingDescriptor_sound_and_complete A hWF hAlphaPos hStatesLt hAlphaLt
      logTraceRows logDeltaRows hTraceLt hDeltaFit s.1 s.2.1 s.2.2).2 hAcc
  sound s w' hSat :=
    (compileDfaRoutingDescriptor_sound_and_complete A hWF hAlphaPos hStatesLt hAlphaLt
      logTraceRows logDeltaRows hTraceLt hDeltaFit s.1 s.2.1 s.2.2).1 w' hSat

end Dsig.Emit
