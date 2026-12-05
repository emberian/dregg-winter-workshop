import Dsig.Ir.UnifiedSatAndDcbor
import Dsig.CertCheckers.LratAndFarkas
import Dsig.Kripke.AtlAndTropical

/-! # Linear-programming certificate descriptors

Descriptor generators for `Dsig.Kripke.checkTropicalDualCert` and
`Dsig.CertCheckers.checkFarkasUnsat`, emitted to `crates/dsig-certs/descriptors/`.

## Integer encoding

Integers are field elements of `p61` read in the symmetric window: a value `x` is encoded as
`x mod p61`. Every committed or public integer column is range-checked by a `beforeBound`
against a preprocessed index column of `2^R` rows (`R = logRange`): `lower < upper` holds iff
`upper - lower - 1 mod p61 < 2^R`. A column `x` with `0 ≤ x + 2^(R-1) < 2^R` therefore has a
unique integer reading in `[-2^(R-1), 2^(R-1))`; sums and products of such readings stay far
below `p61 / 2`, so field identities between them are integer identities. -/
namespace Dsig.Emit.Certs

open Dsig.Ir
open Dsig.Piop

set_option autoImplicit false

/-- Half of the range window: integer columns read in `[-half, half)`. -/
def rangeHalf (logRange : Nat) : Nat := 2 ^ (logRange - 1)

/-- `lower < upper` on every row of `table` selected by `sel`, through the range table `rng`. -/
def rangeBound (name table : String) (sel lower upper : EmitExpr) (mult : String) : EmitBeforeBound :=
  { name := name, table := table, selector := sel, lower := lower, upper := upper,
    rangeTable := "rng", rangeColumn := "v", multiplicity := mult }

/-- `-half ≤ col < half`, as `0 < col + half + 1`. -/
def windowBound (name table col : String) (half : Nat) (mult : String) : EmitBeforeBound :=
  rangeBound name table (.const 1) (.const 0) (.add [.col col, .const (half + 1)]) mult

/-! ## `tropical_dual`: exact shortest-path cost from a potential certificate

`compileTropicalDualDescriptor logEdges logNodes logRange` compiles
`checkTropicalDualCert g src goal ⟨potential, path⟩` for a public graph of `2^logEdges` edge
rows over nodes `0 .. 2^logNodes - 1`, public endpoints `src`, `goal` and a public claimed cost.

Public: `edge.src`, `edge.dst`, `edge.w` (every row is an edge; a prover pads with zero-weight
self-loops, which change no walk cost), `bnd.node = [src, goal]`, `bnd.val = [0, cost]`.
Committed: `node.pot` (the potential), `edge.on` (the path's edge set), `edge.ps`/`edge.pd`
(the potentials of each edge's endpoints), and the bus multiplicities.

Checks, matching the four conjuncts of `checkTropicalDualCert`:
* `potential src = 0` and `potential goal = cost`: the LogUp pull `pot_end` reads
  `(node, val)` from `bnd` into `(id, pot)`; the gate `src_zero` forces `val[0] = 0`.
* every edge satisfies `pot dst ≤ pot src + w`: the pulls `pot_src`/`pot_dst` bind `ps`, `pd`
  to the node table and the bound `edge_feasible` is `pd < ps + w + 1`.
* a path of at most `|E|` edges from `src` to `goal` of cost `potential goal`: the selected edges
  balance the LinMem bus `path` (`+dst`, `-src` per selected edge, `+src`, `-goal` from `bnd`),
  so they contain a walk from `src` to `goal` using each edge row at most once; the gate
  `path_tight` makes every selected edge tight (`ps + w = pd`), so that walk costs
  `pot goal - pot src = cost`.
* integer readings: `pot_range` and `w_range` place `pot` and `w` in `[-half, half)`.

Side conditions: `1 ≤ logRange ≤ 24`, `logEdges, logNodes ∈ 1..=24` (so every sum read above
is below `4 · 2^logRange ≪ p61`). Completeness needs the honest potentials and weights in
`[-half, half)` and every slack `pot src + w - pot dst < 2^logRange`. -/
def compileTropicalDualDescriptor (logEdges logNodes logRange : Nat) : CanonicalDescriptor :=
  let half := rangeHalf logRange
  { tables := [
      { name := "edge"
        logRows := logEdges
        columns := [.pubCol "src", .pubCol "dst", .pubCol "w",
          .committed "ps", .committed "pd", .committed "on"] },
      { name := "node"
        logRows := logNodes
        columns := [.preprocessedIndex "id", .committed "pot",
          .committed "m_src", .committed "m_dst", .committed "m_end"] },
      { name := "bnd"
        logRows := 1
        columns := [.pubCol "node", .pubCol "val",
          .preprocessedValues "push" [1, 0], .preprocessedValues "pop" [0, 1]] },
      { name := "rng"
        logRows := logRange
        columns := [.preprocessedIndex "v", .committed "m_pot", .committed "m_w", .committed "m_edge"] }
    ]
    polyGates := [
      mkBoolGate "on_bool" "edge" "on",
      { name := "path_tight", table := "edge",
        expr := .mul [.col "on", .sub (.add [.col "ps", .col "w"]) (.col "pd")] },
      { name := "src_zero", table := "bnd", expr := .mul [.col "push", .col "val"] }
    ]
    logupPulls := [
      { name := "pot_src", source := "edge", target := "node", selector := .const 1,
        multiplicity := "m_src", sourceTuple := [.col "src", .col "ps"],
        targetTuple := [.col "id", .col "pot"] },
      { name := "pot_dst", source := "edge", target := "node", selector := .const 1,
        multiplicity := "m_dst", sourceTuple := [.col "dst", .col "pd"],
        targetTuple := [.col "id", .col "pot"] },
      { name := "pot_end", source := "bnd", target := "node", selector := .const 1,
        multiplicity := "m_end", sourceTuple := [.col "node", .col "val"],
        targetTuple := [.col "id", .col "pot"] }
    ]
    linmemBuses := [
      { name := "path"
        terms := [
          { op := "push", table := "edge", multiplicity := .col "on", tuple := [.col "dst"] },
          { op := "pop", table := "edge", multiplicity := .col "on", tuple := [.col "src"] },
          { op := "push", table := "bnd", multiplicity := .col "push", tuple := [.col "node"] },
          { op := "pop", table := "bnd", multiplicity := .col "pop", tuple := [.col "node"] }
        ] }
    ]
    beforeBounds := [
      windowBound "pot_range" "node" "pot" half "m_pot",
      windowBound "w_range" "edge" "w" half "m_w",
      rangeBound "edge_feasible" "edge" (.const 1) (.col "pd")
        (.add [.col "ps", .col "w", .const 1]) "m_edge"
    ]
    keccakCalls := [] }

/-! ## `farkas`: infeasibility of a public integer system `A x ≤ b`

`compileFarkasDescriptor logRows vars logRange` compiles `checkFarkasUnsat rows y` for a public
system of `2^logRows` rows over `vars` variables: row `i` is `Σ_j a_j[i] x_j ≤ b[i]`. Padding rows
are `0 ≤ 0`, which change no feasibility. The multipliers `y` are committed.

Choice of statement: `A` and `b` are public and `y` is private. Infeasibility is a property of
the public system, so a public-system statement is meaningful to any verifier on its own and the
proof buys succinct verification; keeping `y` private costs nothing. The converse (private
system, public `y`) proves nothing about a system the verifier cannot see unless another
descriptor binds it, and then that descriptor should carry the system as committed columns.

Checks:
* `y ≥ 0` and `y < 2^logRange`: bound `y_range`.
* integer readings of `a_j`, `b` in `[-half, half)`: bounds `a{j}_range`, `b_range`.
* running sums: row `i` commits the prefix sums `s_j, sb` before it and `t_j, tb` after it, with
  gates `t_j = s_j + y · a_j`, `tb = sb + y · b`. The LinMem bus `farkas_sum` pushes
  `(i + 1, t)`, pops `(i, s)`, pushes `(0, 0, …, 0)` and pops `(2^logRows, 0, …, 0, fb)`, so
  `Σ_i y_i a_j[i] = 0` for every `j` and `Σ_i y_i b[i] = fb` in the field.
* `fb < 0`: bound `fb_negative` is `fb < 0` read as `-fb - 1 < 2^logRange`.

Side conditions: `1 ≤ vars ≤ 62` (tuple arity), `logRows + 2 · logRange ≤ 60` (every column sum
is below `p61 / 2`, so the field sums are the integer sums). Completeness needs the honest
multipliers below `2^logRange` and `-Σ y b ≤ 2^logRange`. -/
def compileFarkasDescriptor (logRows vars logRange : Nat) : CanonicalDescriptor :=
  let T := 1 <<< logRows
  let half := rangeHalf logRange
  let js := List.range vars
  let zeros : List EmitExpr := js.map fun _ => .const 0
  { tables := [
      { name := "row"
        logRows := logRows
        columns := [.preprocessedIndex "i"] ++ js.map (fun j => .pubCol s!"a{j}") ++
          [.pubCol "b", .committed "y"] ++ js.map (fun j => .committed s!"s{j}") ++
          js.map (fun j => .committed s!"t{j}") ++ [.committed "sb", .committed "tb"] },
      { name := "bnd"
        logRows := 1
        columns := [.preprocessedValues "pos" [0, T], .preprocessedValues "push" [1, 0],
          .preprocessedValues "pop" [0, 1], .committed "fb"] },
      { name := "rng"
        logRows := logRange
        columns := [.preprocessedIndex "v", .committed "m_y", .committed "m_b", .committed "m_fb"] ++
          js.map (fun j => .committed s!"m_a{j}") }
    ]
    polyGates :=
      js.map (fun j =>
        { name := s!"acc{j}", table := "row",
          expr := .sub (.col s!"t{j}") (.add [.col s!"s{j}", .mul [.col "y", .col s!"a{j}"]]) }) ++
      [{ name := "acc_b", table := "row",
         expr := .sub (.col "tb") (.add [.col "sb", .mul [.col "y", .col "b"]]) }]
    logupPulls := []
    linmemBuses := [
      { name := "farkas_sum"
        terms := [
          { op := "push", table := "row", multiplicity := .const 1,
            tuple := .add [.col "i", .const 1] :: js.map (fun j => .col s!"t{j}") ++ [.col "tb"] },
          { op := "pop", table := "row", multiplicity := .const 1,
            tuple := .col "i" :: js.map (fun j => .col s!"s{j}") ++ [.col "sb"] },
          { op := "push", table := "bnd", multiplicity := .col "push",
            tuple := .col "pos" :: zeros ++ [.const 0] },
          { op := "pop", table := "bnd", multiplicity := .col "pop",
            tuple := .col "pos" :: zeros ++ [.col "fb"] }
        ] }
    ]
    beforeBounds :=
      [rangeBound "y_range" "row" (.const 1) (.const 0) (.add [.col "y", .const 1]) "m_y",
       windowBound "b_range" "row" "b" half "m_b",
       rangeBound "fb_negative" "bnd" (.col "pop") (.col "fb") (.const 0) "m_fb"] ++
      js.map (fun j => windowBound s!"a{j}_range" "row" s!"a{j}" half s!"m_a{j}")
    keccakCalls := [] }

/-! ## `lp_bound`: a lower bound on a linear objective over a public right-hand side

`compileLpBoundDescriptor logRows vars logRange` proves `L ≤ c · x` for every rational `x` with
`A x ≤ b`, where the constraint matrix `A` (`2^logRows` rows over `vars` variables), the
objective `c` and the claimed bound `L` are public and the right-hand side `b` is public.
The certificate is a scaled dual solution: committed multipliers `y ≥ 0` for the rows and
`y0 ≥ 1` for the objective, with `yᵀA + y0 c = 0` and `yᵀb + y0 L ≤ 0`, so that `-(y / y0)` is a
dual feasible point of value at least `L`. An optimal dual point certifies the optimum itself.
`y0 ≥ 1` is necessary: with `y0 = 0` the multipliers `y = 0` pass for every claim
(`LpBoundSound.lpBound_rejects_zero_objective_multiplier`). The proof does not show that
`A x ≤ b` has a solution. Padding rows are `0 ≤ b` with `y = 0`.

Use: in a dispatch problem the network (`A`) and the cost (`c`) are public, the loads and limits
(`b`) are private, and the claim is that every dispatch meeting them costs at least `L`.

Layout:
* table `row` (`2^logRows` rows): public `a{j}` and `b`, committed `y`, and the running sums
  `s{j}, sb` (before the row) and `t{j}, tb` (after it), gates `t_j = s_j + y · a_j`,
  `tb = sb + y · b` as in `farkas`.
* table `bnd` (two rows): row `0` holds the public objective `c{j}`, the claim `L` (column
  `claim`) and the committed objective multiplier `y0`, with gates `o_j = y0 · c_j`,
  `ob = y0 · L`; row `1` holds the final bound sum `fb`. The public columns of row `1` are
  padding.
* bus `lp_sum` pushes `(0, o, ob)` from `bnd` row `0`, `(i + 1, t, tb)` from each row, pops
  `(i, s, sb)` from each row and `(2^logRows, 0, …, 0, fb)` from `bnd` row `1`; so
  `Σ_i y_i a_j[i] + y0 c_j = 0` for every `j` and `Σ_i y_i b[i] + y0 L = fb` in the field.

Checks: `y_range` (`0 ≤ y < 2^logRange`), `y0_range` (`1 ≤ y0 ≤ 2^logRange`, row `0` of `bnd`),
windows `[-half, half)` on `a{j}`, `b`, `c{j}`, `claim`, and `fb_nonpositive` (`fb ≤ 0` read as
`-fb < 2^logRange`).

Side conditions as for `farkas`: `1 ≤ vars ≤ 62`, `logRows + 2 · logRange ≤ 60`. -/
def compileLpBoundDescriptor (logRows vars logRange : Nat) : CanonicalDescriptor :=
  let T := 1 <<< logRows
  let half := rangeHalf logRange
  let js := List.range vars
  let zeros : List EmitExpr := js.map fun _ => .const 0
  { tables := [
      { name := "row"
        logRows := logRows
        columns := [.preprocessedIndex "i", .pubCol "b", .committed "y", .committed "sb",
          .committed "tb"] ++ js.map (fun j => .pubCol s!"a{j}") ++
          js.map (fun j => .committed s!"s{j}") ++ js.map (fun j => .committed s!"t{j}") },
      { name := "bnd"
        logRows := 1
        columns := [.preprocessedValues "pos" [0, T], .preprocessedValues "push" [1, 0],
          .preprocessedValues "pop" [0, 1], .pubCol "claim", .committed "y0", .committed "ob",
          .committed "fb"] ++ js.map (fun j => .pubCol s!"c{j}") ++
          js.map (fun j => .committed s!"o{j}") },
      { name := "rng"
        logRows := logRange
        columns := [.preprocessedIndex "v", .committed "m_y", .committed "m_b", .committed "m_fb",
          .committed "m_y0", .committed "m_claim"] ++ js.map (fun j => .committed s!"m_a{j}") ++
          js.map (fun j => .committed s!"m_c{j}") }
    ]
    polyGates :=
      js.map (fun j =>
        { name := s!"acc{j}", table := "row",
          expr := .sub (.col s!"t{j}") (.add [.col s!"s{j}", .mul [.col "y", .col s!"a{j}"]]) }) ++
      [{ name := "acc_b", table := "row",
         expr := .sub (.col "tb") (.add [.col "sb", .mul [.col "y", .col "b"]]) }] ++
      js.map (fun j =>
        { name := s!"obj{j}", table := "bnd",
          expr := .sub (.col s!"o{j}") (.mul [.col "y0", .col s!"c{j}"]) }) ++
      [{ name := "obj_b", table := "bnd", expr := .sub (.col "ob") (.mul [.col "y0", .col "claim"]) }]
    logupPulls := []
    linmemBuses := [
      { name := "lp_sum"
        terms := [
          { op := "push", table := "row", multiplicity := .const 1,
            tuple := .add [.col "i", .const 1] :: js.map (fun j => .col s!"t{j}") ++ [.col "tb"] },
          { op := "pop", table := "row", multiplicity := .const 1,
            tuple := .col "i" :: js.map (fun j => .col s!"s{j}") ++ [.col "sb"] },
          { op := "push", table := "bnd", multiplicity := .col "push",
            tuple := .col "pos" :: js.map (fun j => .col s!"o{j}") ++ [.col "ob"] },
          { op := "pop", table := "bnd", multiplicity := .col "pop",
            tuple := .col "pos" :: zeros ++ [.col "fb"] }
        ] }
    ]
    beforeBounds :=
      [rangeBound "y_range" "row" (.const 1) (.const 0) (.add [.col "y", .const 1]) "m_y",
       windowBound "b_range" "row" "b" half "m_b",
       rangeBound "fb_nonpositive" "bnd" (.col "pop") (.col "fb") (.const 1) "m_fb",
       rangeBound "y0_range" "bnd" (.col "push") (.const 0) (.col "y0") "m_y0",
       windowBound "claim_range" "bnd" "claim" half "m_claim"] ++
      js.map (fun j => windowBound s!"a{j}_range" "row" s!"a{j}" half s!"m_a{j}") ++
      js.map (fun j => windowBound s!"c{j}_range" "bnd" s!"c{j}" half s!"m_c{j}")
    keccakCalls := [] }

/-! ### Emitted instances -/

/-- 16 edge rows, 8 nodes, integers in `[-512, 512)`. -/
def tropicalDualE16V8Descriptor : CanonicalDescriptor := compileTropicalDualDescriptor 4 3 10

/-- 8 rows, 3 variables, multipliers below `2^10`, entries in `[-512, 512)`. -/
def farkasR8V3Descriptor : CanonicalDescriptor := compileFarkasDescriptor 3 3 10

/-- 16 constraint rows, 3 variables, multipliers below `2^10` (`y0` in `[1, 2^10]`), entries in
`[-512, 512)`. -/
def lpBoundR16V3Descriptor : CanonicalDescriptor := compileLpBoundDescriptor 4 3 10

def lpEmittedDescriptors : List (String × CanonicalDescriptor) := [
  ("tropical_dual_e16_v8", tropicalDualE16V8Descriptor),
  ("farkas_r8_v3", farkasR8V3Descriptor),
  ("lp_bound_r16_v3", lpBoundR16V3Descriptor)
]

#guard lpEmittedDescriptors.all (fun (_, d) => (validateDescriptor d).isOk)

/-! ### Executable cross-checks against `checkSatBool`

Small instances of both generators, evaluated with `checkSatBool` (equivalent to `Sat` by
`checkSatBool_iff_sat`): the honest assignment satisfies the descriptor and each forgery does
not. The assignments use the same integer encoding and multiplicity counts as the Rust witness
builders in `crates/dsig-certs/src/{tropical,farkas}_circuit.rs`. -/

/-- `x mod p61`. -/
def intFp (x : Int) : Fp61 :=
  if 0 ≤ x then Fp61.ofNat x.toNat else CommRingOps.neg (Fp61.ofNat (-x).toNat)

/-- Multiplicity column of an index table with `n` rows: how often each index occurs in `xs`. -/
def countsOf (n : Nat) (xs : List Int) : List Fp61 :=
  (List.range n).map fun (v : Nat) => Fp61.ofNat (xs.count (Int.ofNat v))

/-- Public and committed columns for `compileTropicalDualDescriptor`; edges are padded with
zero-weight self-loops at node 0. -/
def tropicalAssign (logEdges logNodes logRange : Nat) (edges : List (Nat × Nat × Int))
    (pot : List Int) (on : List Bool) (src goal : Nat) (cost : Int) : FinAssign :=
  let E := 1 <<< logEdges
  let N := 1 <<< logNodes
  let R := 1 <<< logRange
  let half : Int := rangeHalf logRange
  let es := edges ++ (List.range (E - edges.length)).map fun _ => ((0 : Nat), (0 : Nat), (0 : Int))
  let p (v : Nat) : Int := pot.getD v 0
  ⟨[("edge", "src", es.map fun e => Fp61.ofNat e.1),
    ("edge", "dst", es.map fun e => Fp61.ofNat e.2.1),
    ("edge", "w", es.map fun e => intFp e.2.2),
    ("edge", "ps", es.map fun e => intFp (p e.1)),
    ("edge", "pd", es.map fun e => intFp (p e.2.1)),
    ("edge", "on", (List.range E).map fun i => Fp61.ofNat (if on.getD i false then 1 else 0)),
    ("node", "pot", (List.range N).map fun v => intFp (p v)),
    ("node", "m_src", countsOf N (es.map fun e => (e.1 : Int))),
    ("node", "m_dst", countsOf N (es.map fun e => (e.2.1 : Int))),
    ("node", "m_end", countsOf N [(src : Int), (goal : Int)]),
    ("bnd", "node", [Fp61.ofNat src, Fp61.ofNat goal]),
    ("bnd", "val", [intFp 0, intFp cost]),
    ("rng", "m_pot", countsOf R ((List.range N).map fun v => p v + half)),
    ("rng", "m_w", countsOf R (es.map fun e => e.2.2 + half)),
    ("rng", "m_edge", countsOf R (es.map fun e => p e.1 + e.2.2 - p e.2.1))]⟩

def tropicalSmallSat (edges : List (Nat × Nat × Int)) (pot : List Int) (on : List Bool)
    (src goal : Nat) (cost : Int) : Bool :=
  let a := (tropicalAssign 2 2 4 edges pot on src goal cost).toAssign
  checkSatBool (compileTropicalDualDescriptor 2 2 4) a a

/-- The graph of `Dsig.Kripke.falsifier_suboptimal_path_rejected`. -/
def lpTriangle : List (Nat × Nat × Int) := [(0, 1, 2), (1, 2, 3), (0, 2, 4)]

#guard tropicalSmallSat lpTriangle [0, 2, 4] [false, false, true] 0 2 4
#guard tropicalSmallSat lpTriangle [0, 2, 4] [] 0 0 0
-- A claimed cost below the shortest path, with honest potentials.
#guard !tropicalSmallSat lpTriangle [0, 2, 4] [false, false, true] 0 2 3
-- The same claim with the goal potential lowered to match: the path is no longer tight.
#guard !tropicalSmallSat lpTriangle [0, 2, 3] [false, false, true] 0 2 3
-- The detour priced at 5: the direct edge violates its potential inequality.
#guard !tropicalSmallSat lpTriangle [0, 2, 5] [true, true, false] 0 2 5
-- A potential off by one on one edge.
#guard !tropicalSmallSat lpTriangle [0, 3, 4] [false, false, true] 0 2 4
-- No path selected.
#guard !tropicalSmallSat lpTriangle [0, 2, 4] [] 0 2 4
-- Negative weights: `0 → 1 → 2` costs `-1`, below the direct edge.
#guard tropicalSmallSat [(0, 1, 2), (1, 2, -3), (0, 2, 4)] [0, 2, -1] [true, true, false] 0 2 (-1)
#guard !tropicalSmallSat [(0, 1, 2), (1, 2, -3), (0, 2, 4)] [0, 2, 4] [false, false, true] 0 2 4

/-- Public and committed columns for `compileFarkasDescriptor`; rows are padded with `0 ≤ 0`. -/
def farkasAssign (logRows vars logRange : Nat) (rows : List (List Int × Int)) (y : List Int) : FinAssign :=
  let T := 1 <<< logRows
  let R := 1 <<< logRange
  let half : Int := rangeHalf logRange
  let js := List.range vars
  let is := List.range T
  let a (i j : Nat) : Int := ((rows.getD i ([], 0)).1).getD j 0
  let b (i : Nat) : Int := (rows.getD i ([], 0)).2
  let yv (i : Nat) : Int := y.getD i 0
  let pre (f : Nat → Int) (k : Nat) : Int := ((List.range k).map fun i => yv i * f i).sum
  ⟨js.map (fun j => ("row", s!"a{j}", is.map fun i => intFp (a i j))) ++
   [("row", "b", is.map fun i => intFp (b i)), ("row", "y", is.map fun i => intFp (yv i))] ++
   js.map (fun j => ("row", s!"s{j}", is.map fun i => intFp (pre (fun r => a r j) i))) ++
   js.map (fun j => ("row", s!"t{j}", is.map fun i => intFp (pre (fun r => a r j) (i + 1)))) ++
   [("row", "sb", is.map fun i => intFp (pre b i)), ("row", "tb", is.map fun i => intFp (pre b (i + 1))),
    ("bnd", "fb", [intFp 0, intFp (pre b T)]),
    ("rng", "m_y", countsOf R (is.map yv)),
    ("rng", "m_b", countsOf R (is.map fun i => b i + half)),
    ("rng", "m_fb", countsOf R [-(pre b T) - 1])] ++
   js.map (fun j => ("rng", s!"m_a{j}", countsOf R (is.map fun i => a i j + half)))⟩

def farkasSmallSat (rows : List (List Int × Int)) (y : List Int) : Bool :=
  let a := (farkasAssign 2 2 4 rows y).toAssign
  checkSatBool (compileFarkasDescriptor 2 2 4) a a

/-- The system of the `checkFarkasUnsat` `#guard` in `Dsig.CertCheckers`. -/
def lpGuardSystem : List (List Int × Int) := [([2, -1], 0), ([-1, 1], -1), ([-1], 0)]

#guard farkasSmallSat lpGuardSystem [1, 1, 1]
-- A wrong combination: the coefficients do not cancel.
#guard !farkasSmallSat lpGuardSystem [1, 1, 0]
-- `falsifier_negative_farkas_multiplier_unsound` lifted to the circuit: `x ≤ 1`, `-x ≤ 0` is
-- feasible, and the multipliers `-1, -1` would combine it into `0 ≤ -1`.
#guard !farkasSmallSat [([1], 1), ([-1], 0)] [-1, -1]
-- Cancelling coefficients with a non-negative combined bound.
#guard !farkasSmallSat [([1], 1), ([-1], 1)] [1, 1]

/-- Public and committed columns for `compileLpBoundDescriptor`: constraint rows `a` (padded
with zero rows), public right-hand side `b` (padded with `0`), objective `c`, claim `L`, row
multipliers `y` (padded with `0`) and objective multiplier `y0`. -/
def lpBoundAssign (logRows vars logRange : Nat) (a : List (List Int)) (b c : List Int) (L : Int)
    (y : List Int) (y0 : Int) : FinAssign :=
  let T := 1 <<< logRows
  let R := 1 <<< logRange
  let half : Int := rangeHalf logRange
  let js := List.range vars
  let is := List.range T
  let av (i j : Nat) : Int := (a.getD i []).getD j 0
  let bv (i : Nat) : Int := b.getD i 0
  let cv (j : Nat) : Int := c.getD j 0
  let yv (i : Nat) : Int := y.getD i 0
  -- the running sums start at the objective row's contribution
  let pre (start : Int) (f : Nat → Int) (k : Nat) : Int := start + ((List.range k).map fun i => yv i * f i).sum
  let preA (j k : Nat) : Int := pre (y0 * cv j) (fun r => av r j) k
  let preB (k : Nat) : Int := pre (y0 * L) bv k
  ⟨js.map (fun j => ("row", s!"a{j}", is.map fun i => intFp (av i j))) ++
   [("row", "b", is.map fun i => intFp (bv i)), ("row", "y", is.map fun i => intFp (yv i))] ++
   js.map (fun j => ("row", s!"s{j}", is.map fun i => intFp (preA j i))) ++
   js.map (fun j => ("row", s!"t{j}", is.map fun i => intFp (preA j (i + 1)))) ++
   [("row", "sb", is.map fun i => intFp (preB i)), ("row", "tb", is.map fun i => intFp (preB (i + 1))),
    ("bnd", "claim", [intFp L, intFp 0]), ("bnd", "y0", [intFp y0, intFp 0]),
    ("bnd", "ob", [intFp (y0 * L), intFp 0]), ("bnd", "fb", [intFp 0, intFp (preB T)])] ++
   js.map (fun j => ("bnd", s!"c{j}", [intFp (cv j), intFp 0])) ++
   js.map (fun j => ("bnd", s!"o{j}", [intFp (y0 * cv j), intFp 0])) ++
   [("rng", "m_y", countsOf R (is.map yv)),
    ("rng", "m_b", countsOf R (is.map fun i => bv i + half)),
    ("rng", "m_fb", countsOf R [-(preB T)]),
    ("rng", "m_y0", countsOf R [y0 - 1]),
    ("rng", "m_claim", countsOf R [L + half, half])] ++
   js.map (fun j => ("rng", s!"m_a{j}", countsOf R (is.map fun i => av i j + half))) ++
   js.map (fun j => ("rng", s!"m_c{j}", countsOf R [cv j + half, half]))⟩

#guard (validateDescriptor (compileLpBoundDescriptor 2 2 4)).isOk

def lpBoundSmallSat (a : List (List Int)) (b c : List Int) (L : Int) (y : List Int) (y0 : Int) : Bool :=
  let x := (lpBoundAssign 2 2 4 a b c L y y0).toAssign
  checkSatBool (compileLpBoundDescriptor 2 2 4) x x

/-- `x₀ ≥ 1`, `x₁ ≥ 2` as `A x ≤ b`; the objective `x₀ + x₁` has minimum `3`. -/
def lpBoundGuardA : List (List Int) := [[-1, 0], [0, -1]]
def lpBoundGuardB : List Int := [-1, -2]

-- `y = (1, 1)`, `y0 = 1`: `yᵀA + c = 0` and `yᵀb + 3 = 0`, the optimum itself.
#guard lpBoundSmallSat lpBoundGuardA lpBoundGuardB [1, 1] 3 [1, 1] 1
-- A lower claim, and the certificate scaled by two.
#guard lpBoundSmallSat lpBoundGuardA lpBoundGuardB [1, 1] 2 [1, 1] 1
#guard lpBoundSmallSat lpBoundGuardA lpBoundGuardB [1, 1] 3 [2, 2] 2
-- A claim above the optimum: `yᵀb + 4 = 1 > 0`.
#guard !lpBoundSmallSat lpBoundGuardA lpBoundGuardB [1, 1] 4 [1, 1] 1
-- One row multiplier with its sign flipped: the coefficients no longer cancel.
#guard !lpBoundSmallSat lpBoundGuardA lpBoundGuardB [1, 1] 3 [-1, 1] 1
-- Every multiplier negated cancels too, but `y ≥ 0` and `y0 ≥ 1` fail.
#guard !lpBoundSmallSat lpBoundGuardA lpBoundGuardB [1, 1] (-3) [-1, -1] (-1)
-- No multipliers at all: `y = 0`, `y0 = 0` satisfies every other check for any claim.
#guard !lpBoundSmallSat lpBoundGuardA lpBoundGuardB [1, 1] 100 [0, 0] 0
-- A different public right-hand side: with `b = (-1, -1)` the minimum is `2`, so the claim `3`
-- needs `yᵀb + 3 ≤ 0` and the honest multipliers give `1`.
#guard !lpBoundSmallSat lpBoundGuardA [-1, -1] [1, 1] 3 [1, 1] 1
-- Against that `b`, the claim `2` with the same multipliers passes: the proof is about the
-- committed `b`, whatever it is.
#guard lpBoundSmallSat lpBoundGuardA [-1, -1] [1, 1] 2 [1, 1] 1

/-! ### Witness KAT for `lp_bound_r16_v3`

A two-bus dispatch: generators `g₀` (bus 0, cost 1) and `g₁` (bus 1, cost 3), a line carrying `f`
from bus 0 to bus 1, and a load of `10` at bus 1. Variables `(g₀, g₁, f)`; rows: the two bus
balances `-g₀ + f ≤ 0` and `-g₁ - f ≤ -10`, generator limits `0 ≤ g₀, g₁ ≤ 8` and the line limit
`-4 ≤ f ≤ 4`. The line is congested at the optimum `g = (4, 6)`, cost `22`. The multipliers are
the bus prices `1, 3` and the line's congestion rent `2`; `yᵀb + 22 = 0`, so the claim is the
optimum.

`crates/dsig-certs/tests/kat/lp_bound_r16_v3.kat.txt`: `row <a…> <b>` lines, `objective <c…>`,
`claim <L>`, `y <y…>`, `y0 <y0>` (integers), then every column of `lpBoundAssign`
(`pub|wit <table> <column> <canonical values>`). -/

def lpBoundKatA : List (List Int) :=
  [[-1, 0, 1], [0, -1, -1], [1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]]
def lpBoundKatB : List Int := [0, -10, 8, 0, 8, 0, 4, 4]
def lpBoundKatC : List Int := [1, 3, 0]
def lpBoundKatClaim : Int := 22
def lpBoundKatY : List Int := [1, 3, 0, 0, 0, 0, 2, 0]
def lpBoundKatY0 : Int := 1

def lpBoundKatLines : List String :=
  let fa := lpBoundAssign 4 3 10 lpBoundKatA lpBoundKatB lpBoundKatC lpBoundKatClaim lpBoundKatY lpBoundKatY0
  let isPub (t c : String) : Bool := (t == "row" && (c == "b" || c.startsWith "a")) || (t == "bnd" && c.startsWith "c")
  let ints (tag : String) (xs : List Int) : String := " ".intercalate (tag :: xs.map toString)
  (lpBoundKatA.zip lpBoundKatB).map (fun (a, b) => ints "row" (a ++ [b])) ++
    [ints "objective" lpBoundKatC, ints "claim" [lpBoundKatClaim], ints "y" lpBoundKatY,
     ints "y0" [lpBoundKatY0]] ++
    fa.entries.map fun (t, c, vs) =>
      " ".intercalate ((if isPub t c then "pub" else "wit") :: t :: c :: vs.map fun v => toString v.val)

#guard let x := (lpBoundAssign 4 3 10 lpBoundKatA lpBoundKatB lpBoundKatC lpBoundKatClaim lpBoundKatY
    lpBoundKatY0).toAssign
  checkSatBool lpBoundR16V3Descriptor x x
-- One above the optimum.
#guard let x := (lpBoundAssign 4 3 10 lpBoundKatA lpBoundKatB lpBoundKatC (lpBoundKatClaim + 1) lpBoundKatY
    lpBoundKatY0).toAssign
  !checkSatBool lpBoundR16V3Descriptor x x

end Dsig.Emit.Certs
