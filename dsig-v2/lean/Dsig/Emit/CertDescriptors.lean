import Dsig.Ir.UnifiedSatAndDcbor

/-! # Certificate descriptors

Descriptor generators for the angelic certificate checkers, emitted to
`crates/dsig-certs/descriptors/`.

## `buchi_progress`: packed-word Büchi / 2-player parity progress-measure liveness

`compileBuchiProgressDescriptor logV logE logR` compiles a finite 2-player Büchi game over
`V = 2^logV` vertices and `E = 2^logE` public edges (accepting vertices have max-parity priority `2`,
non-accepting vertices have priority `1`, vertices are owned by `even` (`0`) or `odd` (`1`), and
initial vertex `v0` is public) into a `CanonicalDescriptor` checking a Jurdziński progress measure
`rank(v) < 2^logR` (`Dsig.Kripke.ParityProgress`):

* Initial vertex `v0` lies in the winning region (`win(v0) = 1`).
* For every winning `even` vertex `v`, the witnessed strategy `nxt(v)` uses a legal public edge
  `(v, nxt(v))`, stays in the winning region (`win(nxt(v)) = 1`), and strictly decreases `rank`
  (`rank(nxt(v)) < rank(v)` via `beforeBounds`) whenever `v` is non-accepting.
* For every winning `odd` vertex `v`, every outgoing edge `(v, u)` stays in the winning region and
  strictly decreases `rank` (`rank(u) < rank(v)` via `beforeBounds`) whenever `v` is non-accepting.
* Accepting vertices reset `rank` freely within `[0, 2^logR)`.
-/
namespace Dsig.Emit.Certs

open Dsig.Ir
open Dsig.Piop

set_option autoImplicit false

/-- `Σ xs`, using the IR's arity rules (`add` needs two or more terms). -/
def sumE : List EmitExpr → EmitExpr
  | [] => .const 0
  | [x] => x
  | xs => .add xs

/-! ### Büchi progress-measure liveness descriptor -/

/-- Packed-word 2-player Büchi / max-parity (`d = 3`: accepting priority `2`, non-accepting `1`)
    progress-measure descriptor over `2^logV` vertices, `2^logE` public edges, and rank bound
    `2^logR`. -/
def compileBuchiProgressDescriptor (logV logE logR : Nat) : CanonicalDescriptor :=
  { tables := [
      { name := "node"
        logRows := logV
        columns := [
          .preprocessedIndex "v",
          .pubCol "acc",
          .pubCol "owner",
          .committed "win",
          .committed "rank",
          .committed "nxt",
          .committed "nxt_rank",
          .committed "even_win",
          .committed "even_dec",
          .committed "m_start",
          .committed "m_nxt",
          .committed "m_esrc",
          .committed "m_edst"
        ] },
      { name := "edge"
        logRows := logE
        columns := [
          .pubCol "src",
          .pubCol "dst",
          .committed "s_win",
          .committed "s_acc",
          .committed "s_owner",
          .committed "s_rank",
          .committed "d_win",
          .committed "d_rank",
          .committed "odd_act",
          .committed "odd_dec",
          .committed "m_eve"
        ] },
      { name := "start"
        logRows := 1
        columns := [
          .preprocessedValues "on" [1, 0],
          .pubCol "v0",
          .committed "r0"
        ] },
      { name := "rng"
        logRows := logR
        columns := [
          .preprocessedIndex "val",
          .committed "m_rank",
          .committed "m_edec",
          .committed "m_odec"
        ] }
    ]
    polyGates := [
      mkBoolGate "bool_win" "node" "win",
      mkBoolGate "bool_acc" "node" "acc",
      mkBoolGate "bool_owner" "node" "owner",
      mkBoolGate "bool_even_win" "node" "even_win",
      mkBoolGate "bool_even_dec" "node" "even_dec",
      { name := "def_even_win", table := "node",
        expr := .sub (.col "even_win") (.mul [.col "win", .sub (.const 1) (.col "owner")]) },
      { name := "def_even_dec", table := "node",
        expr := .sub (.col "even_dec") (.mul [.col "even_win", .sub (.const 1) (.col "acc")]) },
      mkBoolGate "bool_odd_act" "edge" "odd_act",
      mkBoolGate "bool_odd_dec" "edge" "odd_dec",
      { name := "def_odd_act", table := "edge",
        expr := .sub (.col "odd_act") (.mul [.col "s_win", .col "s_owner"]) },
      { name := "def_odd_dec", table := "edge",
        expr := .sub (.col "odd_dec") (.mul [.col "odd_act", .sub (.const 1) (.col "s_acc")]) },
      { name := "odd_closed", table := "edge",
        expr := .mul [.col "odd_act", .sub (.const 1) (.col "d_win")] }
    ]
    logupPulls := [
      { name := "pull_start", source := "start", target := "node",
        selector := .col "on", multiplicity := "m_start",
        sourceTuple := [.col "v0", .const 1, .col "r0"],
        targetTuple := [.col "v", .col "win", .col "rank"] },
      { name := "pull_eve_edge", source := "node", target := "edge",
        selector := .col "even_win", multiplicity := "m_eve",
        sourceTuple := [.col "v", .col "nxt"],
        targetTuple := [.col "src", .col "dst"] },
      { name := "pull_eve_nxt", source := "node", target := "node",
        selector := .col "even_win", multiplicity := "m_nxt",
        sourceTuple := [.col "nxt", .const 1, .col "nxt_rank"],
        targetTuple := [.col "v", .col "win", .col "rank"] },
      { name := "pull_edge_src", source := "edge", target := "node",
        selector := .const 1, multiplicity := "m_esrc",
        sourceTuple := [.col "src", .col "s_win", .col "s_acc", .col "s_owner", .col "s_rank"],
        targetTuple := [.col "v", .col "win", .col "acc", .col "owner", .col "rank"] },
      { name := "pull_edge_dst", source := "edge", target := "node",
        selector := .const 1, multiplicity := "m_edst",
        sourceTuple := [.col "dst", .col "d_win", .col "d_rank"],
        targetTuple := [.col "v", .col "win", .col "rank"] },
      { name := "pull_rank_rng", source := "node", target := "rng",
        selector := .const 1, multiplicity := "m_rank",
        sourceTuple := [.col "rank"],
        targetTuple := [.col "val"] }
    ]
    linmemBuses := []
    beforeBounds := [
      { name := "bb_even_dec", table := "node", selector := .col "even_dec",
        lower := .col "nxt_rank", upper := .col "rank",
        rangeTable := "rng", rangeColumn := "val", multiplicity := "m_edec" },
      { name := "bb_odd_dec", table := "edge", selector := .col "odd_dec",
        lower := .col "d_rank", upper := .col "s_rank",
        rangeTable := "rng", rangeColumn := "val", multiplicity := "m_odec" }
    ]
    keccakCalls := [] }

/-! ### Emitted instances -/

def buchiProgressDescriptor : CanonicalDescriptor := compileBuchiProgressDescriptor 4 5 6

def certEmittedDescriptors : List (String × CanonicalDescriptor) := [
  ("buchi_progress", buchiProgressDescriptor)
]

#guard certEmittedDescriptors.all (fun (_, d) => (validateDescriptor d).isOk)

end Dsig.Emit.Certs
