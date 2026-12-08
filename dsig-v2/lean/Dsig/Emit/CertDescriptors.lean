import Dsig.Ir.UnifiedSatAndDcbor
import Dsig.Automata.SemiringNfa
import Dsig.Emit.GuardrailDescriptor

/-! # Certificate descriptors

Descriptor generators for the angelic certificate checkers, emitted to
`crates/dsig-certs/descriptors/`.

## 1. `nfa_absence`: `w ∉ L(A)` bound to a hiding Poseidon2 commitment

`compileNfaAbsenceDescriptor A logRows` compiles the certificate of
`Dsig.Automata.checkNfaUpperSubset` for a fixed NFA `A : Nfa (Fin σ) n` into one trace table
`"step"` with `T = 2^logRows` rows, anchored by `"bnd"`, and bound to a 4-limb hiding
`Poseidon2` commitment in `"perm"` (`Dsig.Emit.Guardrail` width-16 `Poseidon2` over `p61`):

* One-hot symbol vector `s0 .. s{σ}` (`σ` is the identity padding letter), with trailing-padding
  monotonicity `prev_pad * (1 - s_σ) = 0` chained through `nfa_run`, so every real letter precedes
  all padding rows and `sym(r) = Σ_{x<σ} (x + 1) * s_x` (`0` on padding, `1..σ` on letters)
  injectively encodes `nfaWord σ logRows w` (including its exact length).
* `init`, `close_r`, `final`, and `nfa_run` certify upper-closed subset non-acceptance without
  determinising `A` (`O(T · (n + σ + |E|))` field operations).
* Linear Horner packing on `"step"` packs chunks of `K = nfaChunkSize σ logRows` symbols into
  `M = T / K` field limbs `< (σ + 1)^K < p61`, pushed on chunk boundaries over `"word_limbs"` into
  `"perm"`.
* `"perm"` absorbs the `M` limbs in 8-limb blocks together with 4 blinding `salt` limbs (`244` bits
  of zero-knowledge blinding) via width-16 `Poseidon2` (1 active permutation row for `M ≤ 8`;
  multi-block chained sponge via `"perm_chain"` for `M > 8`) and equates the final 4 output limbs
  to public columns `h0 .. h3`.

## 2. `buchi_progress`: packed-word Büchi / 2-player parity progress-measure liveness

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
open Dsig.Automata
open Dsig.Piop

set_option autoImplicit false

/-- `Σ xs`, using the IR's arity rules (`add` needs two or more terms). -/
def sumE : List EmitExpr → EmitExpr
  | [] => .const 0
  | [x] => x
  | xs => .add xs

def limbBits : Nat := 30

def curCol (q : Nat) : String := s!"c{q}"
def nxtCol (q : Nat) : String := s!"n{q}"
def selCol (x : Nat) : String := s!"s{x}"

/-- Number of 30-bit limbs needed for `n` state bits (at least one). -/
def limbCount (n : Nat) : Nat := max 1 ((n + limbBits - 1) / limbBits)

/-- The `k`-th packed limb `Σ_j 2^j bit_(30k+j)` of a state-bit vector. -/
def packLimb (col : Nat → String) (n k : Nat) : EmitExpr :=
  sumE ((List.range limbBits).filterMap fun j =>
    let q := limbBits * k + j
    if q < n then some (if j = 0 then .col (col q) else .mul [.const (2 ^ j), .col (col q)]) else none)

def packed (col : Nat → String) (n : Nat) : List EmitExpr :=
  (List.range (limbCount n)).map (packLimb col n)

/-- Predecessors of `r` on letter `x` (the padding letter `σ` is the identity). -/
def preds {σ n : Nat} (A : Nfa (Fin σ) n) (r : Fin n) (x : Nat) : List Nat :=
  if h : x < σ then
    ((List.finRange n).filter fun q => A.edge q ⟨x, h⟩ r).map Fin.val
  else [r.val]

def closeGate {σ n : Nat} (A : Nfa (Fin σ) n) (r : Fin n) : EmitPolyGate :=
  let terms := (List.range (σ + 1)).filterMap fun x =>
    match preds A r x with
    | [] => none
    | ps => some (EmitExpr.mul [.col (selCol x), sumE (ps.map fun q => .col (curCol q))])
  { name := s!"close_{r.val}"
    table := "step"
    expr := .mul [.sub (.const 1) (.col (nxtCol r.val)), sumE terms] }

/-! ### Word packing and hiding Poseidon2 commitment parameters -/

/-- Largest power of two `K ∈ {1, 2, 4, 8, 16}` with `(σ + 1)^K < p61`. -/
def nfaChunkWidth (σ : Nat) : Nat :=
  if (σ + 1) ^ 16 < p61 then 16
  else if (σ + 1) ^ 8 < p61 then 8
  else if (σ + 1) ^ 4 < p61 then 4
  else if (σ + 1) ^ 2 < p61 then 2
  else 1

/-- Symbols packed per field limb: always a power of two dividing `2^logRows`. -/
def nfaChunkSize (σ logRows : Nat) : Nat :=
  min (1 <<< logRows) (nfaChunkWidth σ)

/-- Number of packed word limbs (`(1 <<< logRows) / nfaChunkSize σ logRows`). -/
def nfaNumLimbs (σ logRows : Nat) : Nat :=
  (1 <<< logRows) / nfaChunkSize σ logRows

/-- Number of 8-limb Poseidon2 absorption blocks (`≥ 1`). -/
def nfaNumBlocks (σ logRows : Nat) : Nat :=
  (nfaNumLimbs σ logRows + 7) / 8

/-- `⌈log₂ k⌉` for `k ≥ 1`, `0` for `k ≤ 1`. -/
def natLog2Ceil (k : Nat) : Nat :=
  if k ≤ 1 then 0 else Nat.log2 (k - 1) + 1

/-- Log row count of the `"perm"` table (`≥ 1` so `validateTable` holds). -/
def nfaPermLogRows (σ logRows : Nat) : Nat :=
  max 1 (natLog2Ceil (nfaNumBlocks σ logRows))

/-- Row symbol value `Σ_{x < σ} (x + 1) * s_x` (`0` on padding, `1..σ` on real letters). -/
def symExpr (σ : Nat) : EmitExpr :=
  sumE ((List.range σ).map fun x =>
    if x = 0 then .col (selCol 0) else .mul [.const (x + 1), .col (selCol x)])

/-- Padded symbol code of `w` at position `r`: `x.val + 1` for real letters, `0` for trailing padding. -/
def nfaPaddedSym {σ : Nat} (w : List (Fin σ)) (r : Nat) : Nat :=
  match w[r]? with
  | some x => x.val + 1
  | none => 0

/-- Horner base-`(σ + 1)` packing of chunk `j` of `w` (`K = nfaChunkSize σ logRows` symbols). -/
def packWordChunk {σ : Nat} (logRows : Nat) (w : List (Fin σ)) (j : Nat) : Nat :=
  let K := nfaChunkSize σ logRows
  (List.range K).foldl (fun acc o => acc * (σ + 1) + nfaPaddedSym w (j * K + o)) 0

/-- All `nfaNumLimbs σ logRows` packed limbs of `w`. -/
def packWordLimbs {σ : Nat} (logRows : Nat) (w : List (Fin σ)) : List Nat :=
  (List.range (nfaNumLimbs σ logRows)).map (packWordChunk logRows w)

/-- Width-16 `Poseidon2` 12-to-4 compression on canonical `p61` residues (`4` capacity zeros). -/
def poseidon2Compress (ins : List Nat) : List Nat :=
  (Guardrail.permuteNat ((List.range 16).map fun i => if i < 12 then ins.getD i 0 % p61 else 0)).take 4

/-- Hiding + binding width-16 `Poseidon2` commitment to `w` with 4 blinding `salt` limbs (`244` bits).
    Absorbs `packWordLimbs logRows w` in 8-limb blocks, initialized with `salt` on block `0` and
    chained via the 4-limb output on subsequent blocks (`1` permutation for `numLimbs ≤ 8`). -/
def nfaWordCommit {σ : Nat} (logRows : Nat) (w : List (Fin σ)) (salt : List Nat) : List Nat :=
  let limbs := packWordLimbs logRows w
  let numBlocks := nfaNumBlocks σ logRows
  let initChain := (List.range 4).map fun k => salt.getD k 0 % p61
  (List.range numBlocks).foldl (fun chain b =>
    let data := (List.range 8).map fun lane => limbs.getD (8 * b + lane) 0
    poseidon2Compress (data ++ chain)) initChain

def compileNfaAbsenceDescriptor {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) : CanonicalDescriptor :=
  let T := 1 <<< logRows
  let K := nfaChunkSize σ logRows
  let M := nfaNumLimbs σ logRows
  let B := nfaNumBlocks σ logRows
  let pLog := nfaPermLogRows σ logRows
  let P := 1 <<< pLog
  let states := List.finRange n
  let inits := (states.filter A.init).map Fin.val
  let accs := (states.filter A.accept).map Fin.val
  let limbs := limbCount n
  let firstVals := 1 :: (List.range (T - 1)).map fun _ => 0
  let lastVals := (List.range (T - 1)).map (fun _ => 0) ++ [1]
  let cstartVals := (List.range T).map fun r => if r % K == 0 then 1 else 0
  let cendVals := (List.range T).map fun r => if r % K == K - 1 then 1 else 0
  let blkVals := (List.range T).map fun r => (r / K) / 8
  let laneVals := (List.range T).map fun r => (r / K) % 8
  let lastBlkVals := (List.range P).map fun b => if b == B - 1 then 1 else 0
  let chainSrcVals := (List.range P).map fun b => if b + 1 < B then 1 else 0
  let chainDstVals := (List.range P).map fun b => if 1 ≤ b ∧ b < B then 1 else 0
  let boolGates :=
    (List.range (σ + 1)).map (fun x => mkBoolGate s!"bool_s{x}" "step" (selCol x)) ++
    states.map (fun q => mkBoolGate s!"bool_c{q.val}" "step" (curCol q.val)) ++
    states.map (fun q => mkBoolGate s!"bool_n{q.val}" "step" (nxtCol q.val))
  let onehot : EmitPolyGate :=
    { name := "onehot", table := "step",
      expr := .sub (sumE ((List.range (σ + 1)).map fun x => .col (selCol x))) (.const 1) }
  let initGate : List EmitPolyGate :=
    if inits.isEmpty then [] else
      [{ name := "init", table := "step",
         expr := .mul [.col "is_first", sumE (inits.map fun q => .sub (.const 1) (.col (curCol q)))] }]
  let finalGate : List EmitPolyGate :=
    if accs.isEmpty then [] else
      [{ name := "final", table := "step",
         expr := .mul [.col "is_last", sumE (accs.map fun q => .col (nxtCol q))] }]
  let closeGates := (states.filter fun r => !(List.range (σ + 1)).all fun x => (preds A r x).isEmpty).map
    (closeGate A)
  let monoPadGate : EmitPolyGate :=
    { name := "mono_pad", table := "step",
      expr := .mul [.col "prev_pad", .sub (.const 1) (.col (selCol σ))] }
  let accStepGate : EmitPolyGate :=
    { name := "acc_step", table := "step",
      expr := .sub (.col "acc_out")
        (.add [.mul [.sub (.const 1) (.col "is_cstart"), .mul [.const (σ + 1), .col "acc_in"]],
               symExpr σ]) }
  let padInGates : List EmitPolyGate :=
    (List.range 8).map fun lane =>
      { name := s!"pad_in_{lane}", table := "perm",
        expr := .mul [.col s!"pad_in_{lane}", .col s!"in_{lane}"] }
  let commitGates : List EmitPolyGate :=
    (List.range 4).map fun k =>
      { name := s!"commit_{k}", table := "perm",
        expr := .mul [.col "is_last_blk",
          .sub (Guardrail.outputExprs.getD k (.const 0)) (.col s!"h{k}")] }
  let permChainBuses : List EmitLinMemBus :=
    if 1 < B then
      [{ name := "perm_chain"
         terms := [
           { op := "push", table := "perm", multiplicity := .col "is_chain_src",
             tuple := .add [.col "idx", .const 1] :: Guardrail.outputExprs },
           { op := "pop", table := "perm", multiplicity := .col "is_chain_dst",
             tuple := .col "idx" :: (List.range 4).map fun k => .col s!"in_{8 + k}" }
         ] }]
    else []
  { tables := [
      { name := "step"
        logRows := logRows
        columns :=
          [.preprocessedIndex "i", .preprocessedValues "is_first" firstVals,
           .preprocessedValues "is_last" lastVals,
           .preprocessedValues "is_cstart" cstartVals,
           .preprocessedValues "is_cend" cendVals,
           .preprocessedValues "blk" blkVals,
           .preprocessedValues "lane" laneVals] ++
          (List.range (σ + 1)).map (fun x => .committed (selCol x)) ++
          states.map (fun q => .committed (curCol q.val)) ++
          states.map (fun q => .committed (nxtCol q.val)) ++
          [.committed "prev_pad", .committed "acc_in", .committed "acc_out"] },
      { name := "bnd"
        logRows := 1
        columns :=
          [.preprocessedValues "pos" [0, T], .preprocessedValues "push" [1, 0],
           .preprocessedValues "pop" [0, 1]] ++
          (List.range limbs).map (fun k => .committed s!"limb{k}") ++
          [.committed "bnd_pad", .committed "bnd_acc"] },
      { name := "perm"
        logRows := pLog
        columns :=
          [.preprocessedIndex "idx",
           .preprocessedValues "is_last_blk" lastBlkVals,
           .preprocessedValues "is_chain_src" chainSrcVals,
           .preprocessedValues "is_chain_dst" chainDstVals] ++
          (List.range 8).map (fun lane =>
            .preprocessedValues s!"pop_in_{lane}" ((List.range P).map fun b =>
              if 8 * b + lane < M then 1 else 0)) ++
          (List.range 8).map (fun lane =>
            .preprocessedValues s!"pad_in_{lane}" ((List.range P).map fun b =>
              if b < B ∧ !(8 * b + lane < M) then 1 else 0)) ++
          (List.range 4).map (fun k => .pubCol s!"h{k}") ++
          (Guardrail.names "in" Guardrail.poseidonRate).map EmitColumn.committed ++
          Guardrail.sboxSchedule.map fun nx => EmitColumn.committed nx.1 }
    ]
    polyGates :=
      boolGates ++ [onehot] ++ initGate ++ closeGates ++ finalGate ++
      [monoPadGate, accStepGate] ++ Guardrail.sboxGates "perm" ++ padInGates ++ commitGates
    logupPulls := []
    linmemBuses := [
      { name := "nfa_run"
        terms := [
          { op := "push", table := "step", multiplicity := .const 1,
            tuple := .add [.col "i", .const 1] :: packed nxtCol n ++ [.col (selCol σ), .col "acc_out"] },
          { op := "pop", table := "step", multiplicity := .const 1,
            tuple := .col "i" :: packed curCol n ++ [.col "prev_pad", .col "acc_in"] },
          { op := "push", table := "bnd", multiplicity := .col "push",
            tuple := .col "pos" :: (List.range limbs).map (fun k => .col s!"limb{k}") ++
              [.col "bnd_pad", .col "bnd_acc"] },
          { op := "pop", table := "bnd", multiplicity := .col "pop",
            tuple := .col "pos" :: (List.range limbs).map (fun k => .col s!"limb{k}") ++
              [.col "bnd_pad", .col "bnd_acc"] }
        ] },
      { name := "word_limbs"
        terms :=
          { op := "push", table := "step", multiplicity := .col "is_cend",
            tuple := [.col "blk", .col "lane", .col "acc_out"] } ::
          (List.range 8).map fun lane =>
            { op := "pop", table := "perm", multiplicity := .col s!"pop_in_{lane}",
              tuple := [.col "idx", .const lane, .col s!"in_{lane}"] } }
    ] ++ permChainBuses
    beforeBounds := []
    keccakCalls := [] }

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

/-- `(a|b)* a (a|b)^k`: the `k`-th letter from the end is `a` (`0`). `k + 2` states; its minimal
DFA has `2^(k+1)` states. -/
def kthFromEndNfa (k : Nat) : Nfa (Fin 2) (k + 2) where
  init q := q.val == 0
  accept q := q.val == k + 1
  edge q x r :=
    (q.val == 0 && r.val == 0) ||
    (q.val == 0 && x.val == 0 && r.val == 1) ||
    (1 ≤ q.val && q.val ≤ k && r.val == q.val + 1)

/-- A secret-scanner blocklist over a 5-class alphabet: any occurrence of `A K I A` followed
by at least four key characters. Classes: `0 = 'A'`, `1 = 'K'`, `2 = 'I'`, `3` = other
`[A-Z0-9]`, `4` = anything else. States: `0` scanning, `1..4` matched `A`, `AK`, `AKI`,
`AKIA`, `5..8` key characters, `8` sticky accept. -/
def akiaNfa : Nfa (Fin 5) 9 where
  init q := q.val == 0
  accept q := q.val == 8
  edge q x r :=
    let keyChar := x.val ≤ 3
    (q.val == 0 && r.val == 0) ||
    (q.val == 0 && x.val == 0 && r.val == 1) ||
    (q.val == 1 && x.val == 1 && r.val == 2) ||
    (q.val == 2 && x.val == 2 && r.val == 3) ||
    (q.val == 3 && x.val == 0 && r.val == 4) ||
    (4 ≤ q.val && q.val ≤ 7 && keyChar && r.val == q.val + 1) ||
    (q.val == 8 && r.val == 8)

def nfaKthFromEndDescriptor : CanonicalDescriptor := compileNfaAbsenceDescriptor (kthFromEndNfa 20) 6
def nfaAkiaDescriptor : CanonicalDescriptor := compileNfaAbsenceDescriptor akiaNfa 7
def buchiProgressDescriptor : CanonicalDescriptor := compileBuchiProgressDescriptor 4 5 6

def certEmittedDescriptors : List (String × CanonicalDescriptor) := [
  ("nfa_absence_kth20", nfaKthFromEndDescriptor),
  ("nfa_absence_akia", nfaAkiaDescriptor),
  ("buchi_progress", buchiProgressDescriptor)
]

#guard certEmittedDescriptors.all (fun (_, d) => (validateDescriptor d).isOk)

end Dsig.Emit.Certs
