import Aikwua.StateChain
import Dsig.Emit.GuardrailDescriptor

/-! # `Aikwua.StateChainDescriptor`: Hiding Cumulative Telemetry State-Chain PIOP Descriptor

Defines `stateChainDescriptor : CanonicalDescriptor` — a single hiding-ready `dsig-piop`
descriptor proving a cumulative state transition `S_{e-1} -> S_e` over 128 private telemetry
samples (`256` bytes) without exposing any sample byte, batch subtotal, blinding salt, or
post-quantum key preimage in public inputs.

Soundness (`stateChainDescriptor_sound`) with the explicit witness extractor
(`extractStateChainWitness`) is proved in `Aikwua.StateChainSound`.
-/

namespace Aikwua.StateChain

open Aikwua.Envelope
open Aikwua.AntiKleptoPq
open Dsig.Piop
open Dsig.Ir
open Dsig.Automata (FinDfa)
open Dsig.Emit.Guardrail (permColumns sboxGates outputExprs ioPop ioPush poseidonRate digestLimbs
  names cols zeros eqGate permuteNat sboxWitness outputOfWitness)

set_option autoImplicit false

/-! ## 1. Tables, Gates, Pulls, and Buses of `stateChainDescriptor` -/

def epochPublicColumns : List String :=
  ["meter_id", "epoch", "max_energy", "max_high"] ++
  names "pk_leaf" 4 ++ names "hnonce" 4 ++
  names "prev_st" 4 ++ names "next_st" 4 ++
  names "nul" 4 ++ names "attest" 4

def epochCommittedColumns : List String :=
  ["prev_epoch", "prev_energy", "prev_high", "batch_energy", "batch_high",
   "next_energy", "next_high", "energy_slack", "high_slack",
   "prev_salt_0", "prev_salt_1", "next_salt_0", "next_salt_1",
   "tr_0", "tr_1", "com_a_0", "com_a_1", "t1_0", "t1_1", "sk_0", "sk_1"] ++
  names "bcommit" 4 ++
  names "pe" 3 ++ names "es" 3 ++ names "ph" 2 ++ names "hs" 2 ++ names "ep" 3

def epochTable : EmitTable :=
  { name := "epoch"
    logRows := 1
    columns :=
      [.preprocessedValues "on" [1, 0]] ++
      epochPublicColumns.map EmitColumn.pubCol ++
      epochCommittedColumns.map EmitColumn.committed }

def stepsPreprocessedCols : List EmitColumn :=
  let N := 256
  [ .preprocessedIndex "row_idx",
    .preprocessedValues "is_first" ((List.range N).map fun r => if r = 0 then 1 else 0),
    .preprocessedValues "is_last" ((List.range N).map fun r => if r = 255 then 1 else 0),
    .preprocessedValues "not_first" ((List.range N).map fun r => if r = 0 then 0 else 1),
    .preprocessedValues "not_last" ((List.range N).map fun r => if r = 255 then 0 else 1),
    .preprocessedValues "is_power" ((List.range N).map fun r => if r % 2 = 0 then 1 else 0),
    .preprocessedValues "is_link" ((List.range N).map fun r => if r % 2 = 1 then 1 else 0),
    .preprocessedValues "is_chunk_start" ((List.range N).map fun r => if r % 4 = 0 then 1 else 0),
    .preprocessedValues "is_chunk_end" ((List.range N).map fun r => if r % 4 = 3 then 1 else 0),
    .preprocessedValues "chunk_id" ((List.range N).map fun r => r / 4),
    .preprocessedValues "pack_scale" ((List.range N).map fun r =>
      match r % 4 with
      | 0 => 1
      | 1 => 256
      | 2 => 65536
      | _ => 16777216) ]

def stepsCommittedColumns : List String :=
  ["sym", "state", "next_state", "is_acc_dst", "is_high", "high_slack",
   "cum_energy", "next_energy", "cum_high", "next_high", "pack_acc", "next_pack"]

def stepsTable : EmitTable :=
  { name := "steps"
    logRows := 8
    columns := stepsPreprocessedCols ++ stepsCommittedColumns.map EmitColumn.committed }

/-- Preprocessed `envDfa demoParams` transition table (`4096` rows). Rows `0..2815` enumerate all
`(s, b)` pairs with `s < 11, b < 256`; rows `2816..4095` repeat valid `(0, 0)` transitions so
every row `j < 4096` represents a genuine `envDfa demoParams` transition. -/
def deltaEntry (j : Nat) : Nat × Nat × Nat × Nat :=
  let A := envDfa demoParams
  let s := if j < A.numStates * 256 then j / 256 else 0
  let b := if j < A.numStates * 256 then j % 256 else 0
  let dst := A.step s b
  let acc := if A.acc dst then 1 else 0
  (s, b, dst, acc)

def deltaTable : EmitTable :=
  let rows := (List.range 4096).map deltaEntry
  { name := "delta"
    logRows := 12
    columns :=
      [ .preprocessedValues "src" (rows.map fun r => r.1),
        .preprocessedValues "sym" (rows.map fun r => r.2.1),
        .preprocessedValues "dst" (rows.map fun r => r.2.2.1),
        .preprocessedValues "acc" (rows.map fun r => r.2.2.2),
        .committed "mult" ] }

def byteRangeTable : EmitTable :=
  { name := "byte_range"
    logRows := 8
    columns := [.preprocessedIndex "val", .committed "mult"] }

def spongeCommittedColumns : List String :=
  names "h_in" 4 ++ names "h_out" 4 ++ names "limb" 8

def spongeTable : EmitTable :=
  { name := "sponge"
    logRows := 3
    columns :=
      [ .preprocessedIndex "k_idx",
        .preprocessedValues "is_s0" ((List.range 8).map fun k => if k = 0 then 1 else 0),
        .preprocessedValues "is_s7" ((List.range 8).map fun k => if k = 7 then 1 else 0),
        .preprocessedValues "not_s0" ((List.range 8).map fun k => if k = 0 then 0 else 1),
        .preprocessedValues "not_s7" ((List.range 8).map fun k => if k = 7 then 0 else 1),
        .preprocessedValues "perm_row" ((List.range 8).map fun k => k + 4) ] ++
      spongeCommittedColumns.map EmitColumn.committed }

def permTable : EmitTable :=
  { name := "perm"
    logRows := 4
    columns := permColumns 4 13 0 }

def byteSum3 (pfx : String) : EmitExpr :=
  .add [.col s!"{pfx}_0", .mul [.const 256, .col s!"{pfx}_1"],
        .mul [.const 65536, .col s!"{pfx}_2"]]

def byteSum2 (pfx : String) : EmitExpr :=
  .add [.col s!"{pfx}_0", .mul [.const 256, .col s!"{pfx}_1"]]

def epochGates : List EmitPolyGate :=
  let onGate (name : String) (e : EmitExpr) : EmitPolyGate :=
    { name := name, table := "epoch", expr := .mul [.col "on", e] }
  [ onGate "epoch_step" (.sub (.col "epoch") (.add [.col "prev_epoch", .const 1])),
    onGate "energy_step" (.sub (.col "next_energy") (.add [.col "prev_energy", .col "batch_energy"])),
    onGate "energy_cap" (.sub (.col "max_energy") (.add [.col "next_energy", .col "energy_slack"])),
    onGate "high_step" (.sub (.col "next_high") (.add [.col "prev_high", .col "batch_high"])),
    onGate "high_cap" (.sub (.col "max_high") (.add [.col "next_high", .col "high_slack"])),
    onGate "pe_bytes" (.sub (.col "prev_energy") (byteSum3 "pe")),
    onGate "es_bytes" (.sub (.col "energy_slack") (byteSum3 "es")),
    onGate "ph_bytes" (.sub (.col "prev_high") (byteSum2 "ph")),
    onGate "hs_bytes" (.sub (.col "high_slack") (byteSum2 "hs")),
    onGate "ep_bytes" (.sub (.col "prev_epoch") (byteSum3 "ep")) ]

def stepsGates : List EmitPolyGate :=
  [ { name := "steps_init_state", table := "steps", expr := .mul [.col "is_first", .col "state"] },
    { name := "steps_init_energy", table := "steps", expr := .mul [.col "is_first", .col "cum_energy"] },
    { name := "steps_init_high", table := "steps", expr := .mul [.col "is_first", .col "cum_high"] },
    { name := "steps_accept_last", table := "steps",
      expr := .mul [.col "is_last", .sub (.const 1) (.col "is_acc_dst")] },
    mkBoolGate "steps_bool_high" "steps" "is_high",
    { name := "steps_high_only_link", table := "steps",
      expr := .mul [.sub (.const 1) (.col "is_link"), .col "is_high"] },
    { name := "steps_high_slack", table := "steps",
      expr := .sub (.col "high_slack")
        (.mul [.col "is_link",
          .add [.mul [.col "is_high", .sub (.col "sym") (.const 65)],
                .mul [.sub (.const 1) (.col "is_high"), .sub (.const 64) (.col "sym")]]]) },
    { name := "steps_energy_upd", table := "steps",
      expr := .sub (.col "next_energy") (.add [.col "cum_energy", .mul [.col "is_power", .col "sym"]]) },
    { name := "steps_high_upd", table := "steps",
      expr := .sub (.col "next_high") (.add [.col "cum_high", .col "is_high"]) },
    { name := "steps_pack_upd", table := "steps",
      expr := .sub (.col "next_pack")
        (.add [.mul [.sub (.const 1) (.col "is_chunk_start"), .col "pack_acc"],
               .mul [.col "pack_scale", .col "sym"]]) } ]

def dfaPull : EmitLogUpPull :=
  { name := "dfa_pull"
    source := "steps"
    target := "delta"
    selector := .const 1
    multiplicity := "mult"
    sourceTuple := [.col "state", .col "sym", .col "next_state", .col "is_acc_dst"]
    targetTuple := [.col "src", .col "sym", .col "dst", .col "acc"] }

def epochByteCols : List String :=
  names "pe" 3 ++ names "es" 3 ++ names "ph" 2 ++ names "hs" 2 ++ names "ep" 3

def byteRangePull : EmitLogUpPull :=
  { name := "byte_range_pull"
    source := "steps"
    target := "byte_range"
    selector := .const 1
    multiplicity := "mult"
    sourceTuple := [.col "high_slack"]
    targetTuple := [.col "val"]
    extraSources := epochByteCols.map fun c =>
      { table := "epoch", selector := .col "on", tuple := [.col c] } }

def stepChainBus : EmitLinMemBus :=
  { name := "step_chain"
    terms :=
      [ { op := "push", table := "steps", multiplicity := .col "not_last",
          tuple := [.add [.col "row_idx", .const 1], .col "next_state",
                    .col "next_energy", .col "next_high", .col "next_pack"] },
        { op := "pop", table := "steps", multiplicity := .col "not_first",
          tuple := [.col "row_idx", .col "state",
                    .col "cum_energy", .col "cum_high", .col "pack_acc"] } ] }

def batchSummaryBus : EmitLinMemBus :=
  { name := "batch_summary"
    terms :=
      [ { op := "push", table := "steps", multiplicity := .col "is_last",
          tuple := [.col "next_energy", .col "next_high"] },
        { op := "pop", table := "epoch", multiplicity := .col "on",
          tuple := [.col "batch_energy", .col "batch_high"] } ] }

def batchLimbsBus : EmitLinMemBus :=
  { name := "batch_limbs"
    terms :=
      { op := "push", table := "steps", multiplicity := .col "is_chunk_end",
        tuple := [.col "chunk_id", .col "next_pack"] } ::
      (List.range 8).map fun j =>
        { op := "pop", table := "sponge", multiplicity := .const 1,
          tuple := [.add [.mul [.const 8, .col "k_idx"], .const j], .col s!"limb_{j}"] } }

def spongeChainBus : EmitLinMemBus :=
  { name := "sponge_chain"
    terms :=
      [ { op := "push", table := "sponge", multiplicity := .col "not_s7",
          tuple := [.add [.col "k_idx", .const 1]] ++ cols "h_out" 4 },
        { op := "pop", table := "sponge", multiplicity := .col "not_s0",
          tuple := [.col "k_idx"] ++ cols "h_in" 4 } ] }

def spongeIoBus : EmitLinMemBus :=
  { name := "sponge_io"
    terms :=
      [ { op := "push", table := "epoch", multiplicity := .col "on",
          tuple := [.const 0, .const domBatch, .col "meter_id", .col "epoch", .const 0] },
        { op := "pop", table := "sponge", multiplicity := .col "is_s0",
          tuple := [.const 0] ++ cols "h_in" 4 },
        { op := "push", table := "sponge", multiplicity := .col "is_s7",
          tuple := [.const 1] ++ cols "h_out" 4 },
        { op := "pop", table := "epoch", multiplicity := .col "on",
          tuple := [.const 1] ++ cols "bcommit" 4 } ] }

def prevStateHashInputs : List EmitExpr :=
  [.const domState, .col "meter_id", .col "prev_epoch", .col "prev_energy", .col "prev_high"] ++
  cols "pk_leaf" 4 ++ [.col "prev_salt_0", .col "prev_salt_1", .const 0]

def nextStateHashInputs : List EmitExpr :=
  [.const domState, .col "meter_id", .col "epoch", .col "next_energy", .col "next_high"] ++
  cols "pk_leaf" 4 ++ [.col "next_salt_0", .col "next_salt_1", .const 0]

def nullifierHashInputs : List EmitExpr :=
  [.const domNullifier, .col "meter_id", .col "epoch", .col "sk_0", .col "sk_1",
   .col "prev_salt_0", .col "prev_salt_1"] ++ zeros 5

def enrolledPkHashInputs : List EmitExpr :=
  [.const domEnrolledPk, .col "meter_id", .col "tr_0", .col "tr_1", .col "com_a_0", .col "com_a_1",
   .col "t1_0", .col "t1_1", .col "sk_0", .col "sk_1", .const 0, .const 0]

def attestHashInputs : List EmitExpr :=
  [.const domAttest, .col "sk_0", .col "sk_1"] ++
  cols "hnonce" 4 ++ cols "bcommit" 4 ++
  [.add [.col "epoch", .mul [.const 16777216, .col "meter_id"]]]

def hashIoBus : EmitLinMemBus :=
  { name := "hash_io"
    terms :=
      [ ioPush "epoch" "on" 0 prevStateHashInputs (cols "prev_st" 4),
        ioPush "epoch" "on" 1 nextStateHashInputs (cols "next_st" 4),
        ioPush "epoch" "on" 2 nullifierHashInputs (cols "nul" 4),
        ioPush "epoch" "on" 3 enrolledPkHashInputs (cols "pk_leaf" 4),
        { op := "push", table := "sponge", multiplicity := .const 1,
          tuple := [.col "perm_row"] ++ cols "h_in" 4 ++ cols "limb" 8 ++ cols "h_out" 4 },
        ioPush "epoch" "on" 12 attestHashInputs (cols "attest" 4),
        ioPop "perm" ] }

/-- Complete hiding cumulative telemetry state-chain `CanonicalDescriptor`. -/
def stateChainDescriptor : CanonicalDescriptor :=
  { tables := [epochTable, stepsTable, deltaTable, byteRangeTable, spongeTable, permTable]
    polyGates := epochGates ++ stepsGates ++ sboxGates "perm"
    logupPulls := [dfaPull, byteRangePull]
    linmemBuses := [stepChainBus, batchSummaryBus, batchLimbsBus, spongeChainBus, spongeIoBus, hashIoBus]
    beforeBounds := []
    keccakCalls := [] }

-- `validateDescriptor stateChainDescriptor = .ok ()` is enforced by `aikwua-emit` before emitting
-- `state_chain.dsig.cbor`, and checked on every load by `dsig-piop::PiopDescriptor::from_canonical_dcbor`.


end Aikwua.StateChain
