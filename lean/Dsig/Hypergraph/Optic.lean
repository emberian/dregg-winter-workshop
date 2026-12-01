import Dsig.Hypergraph.Adjoint

/-! # `Dsig.Hypergraph.Optic`: the reverse leg of the optic functor as a hypergraph

`toOptic net` lays the reverse pass `revEdges` out as a netlist over the same operations, with
the residual table of Rust `optic_adjoint.rs`:

| operation | residuals | reverse edges |
|---|---|---|
| `Const`, `Lookup` | none | none |
| `Add` | none | the cotangent goes to both sources |
| `Scale c` | none | `Scale c` (nothing for `c = 0`) |
| `Mul [x, y]` | `x, y` | `Mul(y, g)`, `Mul(x, g)` |
| `MatVec M` | none | `MatVec Mᵀ` |
| `VarMatVec [M, v]` | `M, v` | `Outer`, `VarMatVec` with the other transpose |
| `Outer [a, b]` | `a, b` | `VarMatVec(G, b)`, `VarMatVec(Gᵀ, a)` |
| `RankOneUpdate [S, u, k]` | `u, k` | `alpha G` (nothing for `alpha = 0`), `G k`, `Gᵀ u` |

Edges are visited last first (`revEdges`); the cotangent of a wire is the sum (an `Add`
chain) of what its consumers sent it; a target with no consumer gets a shared zero wire, and an
edge none of whose targets has a consumer is skipped.

The reverse leg's inputs are the residual ports, then one cotangent per output (wires
`0 .. outputs.length - 1`); its outputs are one cotangent per input of `net`, zero for `Index`
inputs. The forward leg is `net` with the residual wires appended to its outputs.

* `toOptic_rev_eval`: on residual values `v` and output cotangent `q`, the reverse leg evaluates,
  and its outputs are `revEdges net.edges v (scatter net.outputs q)` on the `Field` inputs and
  `0` on the `Index` inputs;
* `toOptic_vjp`: so `Σ_k q_k (J dx)[out_k] = Σ_i rev(v, q)_i dx_i` (with `rev_is_transposed_jacobian`):
  the reverse leg computes `Jᵀ q`.
-/
namespace Dsig.Hypergraph

open Dsig.Piop

set_option autoImplicit false

/-! ## Construction -/

/-- The state of the reverse-leg builder. `contrib[w]` lists the reverse wires whose sum is the
cotangent of source wire `w`; `res` the pairs `(source wire, residual port)`, newest first. -/
structure OSt where
  nw : Nat
  redges : List Edge
  contrib : Array (List Nat)
  resOf : Array (Option Nat)
  res : List (Nat × Nat)
  zero : Option Nat

def cget (c : Array (List Nat)) (w : Nat) : List Nat := c.getD w []

def cpush (c : Array (List Nat)) (w x : Nat) : Array (List Nat) := c.setIfInBounds w (x :: cget c w)

def cclear (c : Array (List Nat)) (w : Nat) : Array (List Nat) := c.setIfInBounds w []

namespace OSt

/-- A new edge with `m` fresh targets. -/
def edge (st : OSt) (op : Op) (pl : List Fp61) (srcs : List Nat) (m : Nat) : OSt × List Nat :=
  ({ st with nw := st.nw + m, redges := ⟨op, pl, srcs, List.range' st.nw m⟩ :: st.redges },
   List.range' st.nw m)

def edge1 (st : OSt) (op : Op) (pl : List Fp61) (srcs : List Nat) : OSt × Nat :=
  ((st.edge op pl srcs 1).1, st.nw)

def zeroW (st : OSt) : OSt × Nat :=
  match st.zero with
  | some z => (st, z)
  | none => let st1 := (st.edge1 (.const Fp61.zero) [] []).1; ({ st1 with zero := some st.nw }, st.nw)

/-- The residual port of source wire `w`, allocated on first use. -/
def resW (st : OSt) (w : Nat) : OSt × Nat :=
  match st.resOf.getD w none with
  | some p => (st, p)
  | none =>
    let st1 : OSt := { st with nw := st.nw + 1, resOf := st.resOf.setIfInBounds w (some st.nw),
                                res := (w, st.nw) :: st.res }
    (st1, st.nw)

def resWs (st : OSt) : List Nat → OSt × List Nat
  | [] => (st, [])
  | w :: ws =>
    let (st1, p) := st.resW w
    let (st2, ps) := st1.resWs ws
    (st2, p :: ps)

/-- `acc + c₀ + c₁ + ...` as a left `Add` chain. -/
def addChain (st : OSt) (acc : Nat) : List Nat → OSt × Nat
  | [] => (st, acc)
  | c :: cs => (st.edge1 .add [] [acc, c]).1.addChain st.nw cs

def sumW (st : OSt) : List Nat → OSt × Option Nat
  | [] => (st, none)
  | c :: cs => let (st1, s) := st.addChain c cs; (st1, some s)

/-- The cotangent wire of each target, `none` for a target nobody consumed. -/
def sumWs (st : OSt) : List Nat → OSt × List (Option Nat)
  | [] => (st, [])
  | t :: ts =>
    let (st1, g) := st.sumW (cget st.contrib t)
    let (st2, gs) := st1.sumWs ts
    (st2, g :: gs)

def orZero (st : OSt) : Option Nat → OSt × Nat
  | some w => (st, w)
  | none => st.zeroW

/-- `none` becomes the zero wire. -/
def fillZero (st : OSt) : List (Option Nat) → OSt × List Nat
  | [] => (st, [])
  | g :: gs =>
    let (st1, w) := st.orZero g
    let (st2, ws) := st1.fillZero gs
    (st2, w :: ws)

/-- `Scale alpha` (the identity for `alpha = 1`). -/
def scale1 (st : OSt) (alpha : Fp61) (w : Nat) : OSt × Nat :=
  if alpha = Fp61.one then (st, w) else st.edge1 (.scale alpha) [] [w]

def scaleWs (st : OSt) (alpha : Fp61) : List Nat → OSt × List Nat
  | [] => (st, [])
  | w :: ws =>
    let (st1, d) := st.scale1 alpha w
    let (st2, ds) := st1.scaleWs alpha ws
    (st2, d :: ds)

/-- The cotangent of an input of `net`: the sum of its contributions on a `Field` input, the
zero wire otherwise. -/
def inputCot (st : OSt) (field : Bool) (w : Nat) : OSt × Nat :=
  if field then
    let (s, o) := st.sumW (cget st.contrib w)
    s.orZero o
  else st.zeroW

end OSt

/-- `Mᵀ` of a row-major `r × c` payload, row-major `c × r`. -/
def transposePl (r c : Nat) (pl : List Fp61) : List Fp61 :=
  (List.range c).flatMap fun j => (List.range r).map fun i => pl.getD (i * c + j) Fp61.zero

/-- `transposePl` reading the payload from an array (constant-time entries), for emission. -/
def transposePlArr (r c : Nat) (pl : List Fp61) : List Fp61 :=
  let a := pl.toArray
  (List.range c).flatMap fun j => (List.range r).map fun i => a.getD (i * c + j) Fp61.zero

@[csimp] theorem transposePl_eq_arr : @transposePl = @transposePlArr := by
  funext r c pl
  simp [transposePl, transposePlArr, Array.getD_eq_getD_getElem?, List.getD]

/-- The reverse edges of one operation: the cotangent wire of each source port, `none` where it
is identically zero. `srcs` are the edge's sources, `g` its target cotangent wires. -/
def revOp (st : OSt) (op : Op) (pl : List Fp61) (srcs g : List Nat) : OSt × List (Option Nat) :=
  match op with
  | .const _ => (st, [])
  | .lookup _ _ => (st, [none])
  | .add => (st, [some (g.getD 0 0), some (g.getD 0 0)])
  | .scale c =>
    if c = Fp61.zero then (st, [none])
    else let (st1, d) := st.edge1 (.scale c) [] [g.getD 0 0]; (st1, [some d])
  | .mul | .gateIndex =>
    let (st1, x) := st.resW (srcs.getD 0 0)
    let (st2, y) := st1.resW (srcs.getD 1 0)
    let (st3, dx) := st2.edge1 .mul [] [y, g.getD 0 0]
    let (st4, dy) := st3.edge1 .mul [] [x, g.getD 0 0]
    (st4, [some dx, some dy])
  | .matVec r c _ =>
    let (st1, ds) := st.edge (.matVec c r 0) (transposePl r c pl) g c
    (st1, ds.map some)
  | .varMatVec r c t =>
    let (st1, m) := st.resWs (srcs.take (r * c))
    let (st2, v) := st1.resWs (srcs.drop (r * c))
    let (st3, dm) := if t then st2.edge (.outer r c) [] (v ++ g) (r * c)
      else st2.edge (.outer r c) [] (g ++ v) (r * c)
    let (st4, dv) := if t then st3.edge (.varMatVec r c false) [] (m ++ g) r
      else st3.edge (.varMatVec r c true) [] (m ++ g) c
    (st4, (dm ++ dv).map some)
  | .outer r c =>
    let (st1, a) := st.resWs (srcs.take r)
    let (st2, b) := st1.resWs (srcs.drop r)
    let (st3, da) := st2.edge (.varMatVec r c false) [] (g ++ b) r
    let (st4, db) := st3.edge (.varMatVec r c true) [] (g ++ a) c
    (st4, (da ++ db).map some)
  | .rankOneUpdate d alpha =>
    let (st1, u) := st.resWs ((srcs.drop (d * d)).take d)
    let (st2, k) := st1.resWs (srcs.drop (d * d + d))
    let (st3, ds) := if alpha = Fp61.zero then (st2, (List.range (d * d)).map fun _ => none)
      else let (s, l) := st2.scaleWs alpha g; (s, l.map some)
    let (st4, du) := st3.edge (.varMatVec d d false) [] (g ++ k) d
    let (st5, dk) := st4.edge (.varMatVec d d true) [] (g ++ u) d
    (st5, ds ++ (du ++ dk).map some)

def clearAll (c : Array (List Nat)) : List Nat → Array (List Nat)
  | [] => c
  | w :: ws => clearAll (cclear c w) ws

/-- Send source port `s`'s cotangent wire to `contrib[srcs[s]]`. -/
def pushAll (c : Array (List Nat)) : List Nat → List (Option Nat) → Array (List Nat)
  | w :: ws, some d :: ds => pushAll (cpush c w d) ws ds
  | _ :: ws, none :: ds => pushAll c ws ds
  | _, _ => c

/-- The reverse step of one edge. -/
def revStep (ed : Edge) (st : OSt) : OSt :=
  if ed.op.lookupLen?.isSome || ed.srcs.isEmpty then { st with contrib := clearAll st.contrib ed.tgts }
  else
    let (st1, gs) := st.sumWs ed.tgts
    if gs.all Option.isNone then { st1 with contrib := clearAll st1.contrib ed.tgts }
    else
      let (st2, g) := st1.fillZero gs
      let (st3, ds) := revOp st2 ed.op ed.pl ed.srcs g
      { st3 with contrib := pushAll (clearAll st3.contrib ed.tgts) ed.srcs ds }

/-- All edges, last first (the recursion of `revEdges`). -/
def revSteps : List Edge → OSt → OSt
  | [], st => st
  | ed :: es, st => revStep ed (revSteps es st)

/-- The cotangent of each input of `net`. -/
def inputCots (wires : List WSort) (st : OSt) : List Nat → OSt × List Nat
  | [] => (st, [])
  | w :: ws =>
    let (st1, o) := st.inputCot (wires.getD w .index = .field) w
    let (st2, os) := inputCots wires st1 ws
    (st2, o :: os)

def initContrib (n : Nat) (outs : List Nat) : Array (List Nat) :=
  outs.zipIdx.foldl (fun c p => cpush c p.1 p.2) (Array.replicate n [])

def initSt (net : Net) : OSt :=
  { nw := net.outputs.length, redges := [],
    contrib := initContrib net.wires.length net.outputs,
    resOf := Array.replicate net.wires.length none, res := [], zero := none }

/-- The image of a netlist under the optic functor. -/
structure Optic where
  fwd : Net
  rev : Net
  residuals : List Nat
  deriving Repr

def toOptic (net : Net) : Optic :=
  let st1 := revSteps net.edges (initSt net)
  let (st2, outs) := inputCots net.wires st1 net.inputs
  let residuals := st2.res.reverse.map (·.1)
  { fwd := { net with outputs := net.outputs ++ residuals },
    rev := { wires := List.replicate st2.nw .field, edges := st2.redges.reverse,
             inputs := st2.res.reverse.map (·.2) ++ List.range net.outputs.length, outputs := outs },
    residuals }

end Dsig.Hypergraph
