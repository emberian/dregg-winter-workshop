-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3OrdinaryTape
import Dreggference.Evm.P3ExitGraph
import Dreggference.Evm.P3ExitRegular

/-!
# The ExitP wiring tapes

The EVM exit verifier evaluates ExitP's wiring weights in three parts.
`P3ExitRegular` evaluates the rectangular blocks of Keccak round gates from
the structure of the rounds, `P3NativeOrdinary.progLayout` runs the ordinary
tape over the 724 ordinary rows, and `P3ExitRegular.privateProfile` ends with
the extra kernel, a straight-line program over the round gates of ports 22
and 23, the two blocks of the dummy note, which sit in the spare words 25 to
28 of other ports' cells (`P3ExitGraph.sparse`). This file compiles the
second and third from `P3ExitGraph`.

* `exitp` is the `P3OrdinaryTape.Shape` of the ordinary rows: `u` (20
  coordinates: 6 bit, 10 row, 4 top) at inputs 2 to 21, `v` (20: 6 bit, 14
  word) at 22 to 41, `gamma` at 42 and the 20 statement projections, each on
  the bit weights of `u[0:6]`, at 43 to 62, as `progLayout _ _ 984 1144`
  places them. The rows are those of the zero statement; the c constant
  that `P3ExitGraph.projSlots` names projection `s` for is read from input
  `43 + s` (`projForm`), and every other constant is a literal
  (`P3ExitGraph.ordinary_proj`).
* The kernel's 119 input registers (`P3ExitRegular.extra`) hold zero, one,
  `u`, `v`, `gamma`, the offset weights 25 to 28 of `u[6:11]` and of
  `v[6:11]`, the 64 rotation correlations `rot s = Σ_i U[i + s mod 64] V[i]`
  of the bit points, and four round contractions over the dummy rows
  `r + 3` (`r < 24`) of `u[15:20]` and `v[15:20]`: `Σ_r U_{r+3} V_{r+3}`,
  `Σ_r U_{r+3} V_{r+4}`, `Σ_r U_{r+3}` and `Σ_r U_{r+3}` times the bit
  weights of round constant `r`. The kernel builds the two equality tables of
  the lane group bits `u[11:14]` and `v[11:14]` (`kernelPoints`) itself; the
  port bits are inputs 16 and 36. `kernelNaive` reads the kernel's two
  results off the graph's round rows of ports 22 and 23 as sums of products
  of those registers; it relies on every round of those ports having the
  shape of round 0 with its row moved, which `P3ExitDummy.regular_spec`
  proves from the dummy ports' rows. `kernelProposal` is the shorter
  expression the kernel evaluates, with each lane's weight formed once per
  side, accepted through `Form.checked` like the ordinary tape's proposals.

`scheduleJson` is the EVM schedule `ExitP.json` carries after the graph.
-/
namespace Dreggference.Evm.P3ExitTape
set_option autoImplicit false
open Dsig.Compiler.SlabCircuit Dreggference.Evm.P3OrdinaryTape Dreggference.Evm.P3ExitGraph

/-! ## The ordinary rows -/

def uIn : List Nat := (List.range 20).map (· + 2)
def vIn : List Nat := (List.range 20).map (· + 22)
def gammaIn := 42
def projAt := 43

/-- The ordinary rows of the zero statement: the projections' c constants
are zero. -/
def rows : List SlabAndRow := ordinary fun _ => 0#64

def termEntries : List (Nat × SlabShiftOp × Nat × Nat) :=
  rows.zipIdx.flatMap fun (row, i) =>
    (sides row).zipIdx.flatMap fun (l, side) => l.terms.map fun (w, op) => (side, op, i, w)

/-- The nonzero literal side constants: side, constant and row. -/
def litEntries : List (Nat × BitVec 64 × Nat) :=
  rows.zipIdx.flatMap fun (row, i) =>
    (sides row).zipIdx.filterMap fun (l, side) =>
      if l.constWord = 0#64 then none else some (side, l.constWord, i)

/-- The projection constants: side (always c), projection and row. -/
def projEntries : List (Nat × Nat × Nat) :=
  projSlots.zipIdx.filterMap fun (s, i) => s.map fun s => (2, s, i)

def projKeys : List (Nat × Nat) := (projEntries.map fun e => (e.1, e.2.1)).eraseDups

/-- The projection constants: on each side, the projected statement word
times the rows that carry it, the sides joined by powers of `gamma`. -/
def projForm : Form :=
  let side (k : Nat) : Form := Form.sum ((projKeys.filter (·.1 = k)).map fun key =>
    .mul (rowsForm ((projEntries.filter fun e => (e.1, e.2.1) = key).map (·.2.2)))
      (inp (projAt + key.2)))
  .add (side 0) (.mul (inp gammaIn) (.add (side 1) (.mul (inp gammaIn) (side 2))))

def exitp : Shape where
  inputCount := 63
  uNodes := uIn
  vNodes := vIn
  gammaNode := gammaIn
  rowBits := 10
  wordBits := 14
  entries := termEntries
  constEntries := litEntries
  fixed := projForm

/-! ## The extra kernel -/

def kernelInputs := 119
def uxAt := 43
def vxAt := 47
def rotAt := 51
def sameAt := 115
def nextAt := 116
def activeAt := 117
def iotaAt := 118

/-- Lane weight `x` (word `25 + x` of a cell) of `u[6:11]` and of `v[6:11]`,
the weights of the lane group `y` on `u[11:14]` and `v[11:14]`, the port bit
`u[14]` and `v[14]`, and the rotation correlation `s`. -/
def ux (x : Nat) : Form := inp (uxAt + x)
def vx (x : Nat) : Form := inp (vxAt + x)
def uy (y : Nat) : Form := .atom 1 y
def vy (y : Nat) : Form := .atom 2 y
def uPort : Form := inp 16
def vPort : Form := inp 36
def rot (s : Nat) : Form := inp (rotAt + s % 64)
def kGamma : Form := inp 42
def gPow (side : Nat) : Form :=
  if side = 0 then .one else if side = 1 then kGamma else .mul kGamma kGamma

/-- The points of the kernel's two tables: the lane group bits. -/
def kernelPoints : List (List Nat) := [[13, 14, 15], [33, 34, 35]]

/-- A word of the dummy ports' cells: its offset `25 + x`, its lane group
`y`, its port bit and its row. -/
structure Place where
  x : Nat
  port : Nat
  y : Nat
  round : Nat
  deriving DecidableEq, Repr

def place (w : Nat) : Option Place :=
  if 25 ≤ w % 32 ∧ w % 32 < 29 then
    some ⟨w % 32 - 25, (w >>> 8) % 2, (w >>> 5) % 8, w >>> 9⟩
  else none

/-- The rotation of a shift that moves every bit `b` to `b - s`. -/
def rotation (op : SlabShiftOp) : Option Nat :=
  let p := opMap op
  let s := (64 - (p.headD (0, 0)).2) % 64
  if p = (List.range 64).map (fun b => (b, (b + 64 - s) % 64)) then some s else none

/-- A term of a round row: the read word's place, whether it is in the next
round, and its rotation. -/
structure Read where
  x : Nat
  port : Nat
  y : Nat
  later : Bool
  rot : Nat
  deriving DecidableEq, Repr

/-- A read of round `r`'s row: state `r` of a dummy port is row `r + 3`, the
next state row `r + 4`. -/
def readOf (r : Nat) (t : Nat × SlabShiftOp) : Option Read := do
  let q ← place t.1
  let s ← rotation t.2
  if q.round = r + 3 then some ⟨q.x, q.port, q.y, false, s⟩
  else if q.round = r + 4 then some ⟨q.x, q.port, q.y, true, s⟩ else none

/-- What a side constant contributes once summed over the rounds: nothing,
the all-ones word (`Σ_r U_r`), or the round constant (`Σ_r U_r RC_r`). -/
inductive Lit where
  | zero
  | ones
  | rc
  deriving DecidableEq, Repr

def litOf (p r : Nat) (c : BitVec 64) : Option Lit :=
  if c = 0#64 then some .zero else if c = BitVec.allOnes 64 then some .ones
  else if c = rcAt p r then some .rc else none

/-- Lane `j` of round `r` of port `p`, with round `r` factored out. -/
def decode (p r j : Nat) : Option (Place × List (Lit × List Read)) := do
  let g ← place (lane p r j)
  if g.round ≠ r + 3 then none
  let row := roundRow p r j
  let sides ← (sides row).mapM fun l => do pure (← litOf p r l.constWord, ← l.terms.mapM (readOf r))
  pure ({ g with round := 0 }, sides)

def dummyPorts : List Nat := [22, 23]

/-- The two results of the kernel read off round 0 of each lane of the dummy
ports: the constant and the matrix of their round gates summed over the 24
rounds. -/
def kernelNaive : Form × Form :=
  let parts := dummyPorts.flatMap fun p => (List.range 25).filterMap fun j => decode p 0 j
  let gate (g : Place) : Form := .mul (.mul (ux g.x) (lit uPort (g.port = 1))) (uy g.y)
  let word (t : Read) : Form :=
    .mul (.mul (.mul (.mul (vx t.x) (lit vPort (t.port = 1))) (vy t.y))
      (inp (if t.later then nextAt else sameAt))) (rot t.rot)
  let byRound (l : Lit) : Form := match l with
    | .zero => .zero
    | .ones => inp activeAt
    | .rc => inp iotaAt
  (Form.sum (parts.map fun (g, ss) => .mul (gate g)
      (Form.sum (ss.zipIdx.map fun ((l, _), side) => .mul (gPow side) (byRound l)))),
    Form.sum (parts.map fun (g, ss) => .mul (gate g)
      (Form.sum (ss.zipIdx.map fun ((_, ts), side) => .mul (gPow side) (Form.sum (ts.map word))))))

/-- The kernel's expression. Keccak lane `(x, y)` of a dummy state has the
weight `ux x · uy y` on a gate (`x < 4`) or `ux (y % 4) · uy (5 + y / 4)`
(`x = 4`, `P3ExitGraph.laneOff`), and likewise on a read word. The chi row of
lane `(x, y)` reads `B[x + 1, y]`, `B[x + 2, y]` and `B[x, y]` on its three
sides, so each `B` lane is weighted once by the three gates reading it: a
factor of `uy y` from the lanes with `x < 4` and one `x = 4` lane. The theta
columns of the read state are `vx x · Σ_y vy y` (`x < 4`) and
`vy 5 · Σ_{x<4} vx x + vx 0 · vy 6`. -/
def kernelProposal : Form × Form :=
  let u4 (y : Nat) : Form := .mul (ux (y % 4)) (uy (5 + y / 4))
  let v4 (y : Nat) : Form := .mul (vx (y % 4)) (vy (5 + y / 4))
  let vL (x y : Nat) : Form := if x < 4 then .mul (vx x) (vy y) else v4 y
  let sum (n : Nat) (f : Nat → Form) : Form := Form.sum ((List.range n).map f)
  let uxOr (x : Nat) : Form := if x < 4 then ux x else .zero
  let four (x : Nat) : Nat := if (x + 4) % 5 = 4 then 0 else if (x + 3) % 5 = 4 then 1 else 2
  let coeff (x y : Nat) : Form :=
    let k : Form := .add (uxOr ((x + 4) % 5))
      (.mul kGamma (.add (uxOr ((x + 3) % 5)) (.mul kGamma (uxOr x))))
    if x = 2 ∨ x = 3 then .mul k (uy y) else .add (.mul k (uy y)) (.mul (gPow (four x)) (u4 y))
  let vySum := sum 5 vy
  let cols (x : Nat) : Form :=
    if x % 5 < 4 then .mul (vx (x % 5)) vySum
    else .add (.mul (vy 5) (sum 4 vx)) (.mul (vx 0) (vy 6))
  let mixed := sum 25 fun i =>
    let y := i / 5
    let x := i % 5
    let s := Dsig.Compiler.SlabKeccak.rhoOff i
    .mul (coeff y ((2 * x + 3 * y) % 5))
      (.add (.mul (.add (vL x y) (cols (x + 4))) (rot s)) (.mul (cols (x + 1)) (rot (s + 1))))
  let uSum : Form := .add (.mul (sum 4 ux) (sum 5 uy)) (sum 5 u4)
  let uvSum : Form := .add (.mul (sum 4 fun x => .mul (ux x) (vx x)) (sum 5 fun y => .mul (uy y) (vy y)))
    (sum 5 fun y => .mul (u4 y) (v4 y))
  let port := .add (.add .one uPort) vPort
  (.add (.mul uSum (inp activeAt)) (.mul (.mul (.mul kGamma kGamma) (.mul (ux 0) (uy 0))) (inp iotaAt)),
    .mul port (.add (.mul (inp sameAt) mixed)
      (.mul (.mul (.mul (inp nextAt) (.mul kGamma kGamma)) (rot 0)) uvSum)))

def offsetForm : Form := Form.checked kernelProposal.1 kernelNaive.1
def linearForm : Form := Form.checked kernelProposal.2 kernelNaive.2

/-- The kernel's tables and its two results. -/
def kernelCompile : B (Nat × Nat) := do
  let tables ← kernelPoints.mapM (eqT kernelInputs)
  let c ← offsetForm.run kernelInputs (lookup kernelInputs tables)
  let m ← linearForm.run kernelInputs (lookup kernelInputs tables)
  pure (c, m)

/-- The kernel as `P3ExitRegular.extra` runs it: operation `k` writes
register `119 + k`. -/
def kernel : P3ExitRegular.Sparse :=
  let ((c, m), dag) := kernelCompile.run {}
  ⟨dag.ops.toList.map fun (k, a, b) => (if k then 1 else 0, a, b), c, m⟩

/-- Both proposals were accepted and the kernel fits the 512 registers
`ExitP.lean`'s reader allows. -/
def kernelTight : Bool :=
  kernelProposal.1.norm = kernelNaive.1.norm &&
    kernelProposal.2.norm = kernelNaive.2.norm && kernelInputs + kernel.ops.length ≤ 512

def kernelJson : String :=
  let k := kernel
  "{\"ops\":[" ++ ",".intercalate (k.ops.map fun (o, a, b) =>
      "[" ++ toString o ++ "," ++ toString a ++ "," ++ toString b ++ "]") ++
    "],\"offset\":" ++ toString k.offset ++ ",\"linear\":" ++ toString k.linearAt ++ "}"

/-- The EVM schedule `ExitP.json` carries after the graph. -/
def scheduleJson : String :=
  "{" ++ entriesJson exitp ++ ",\"extraKernel\":" ++ kernelJson ++ "}\n"

/-- `ExitP.json`. -/
def exitJson : String := P3ExitGraph.json scheduleJson

open Lean Elab Command in
/-- Compare `exitJson` with the file `dreggference-p3` pins, and require the
graph's `fits`, the ordinary tape's `tight` and `kernelTight`. -/
elab "#assert_pinned_exit " path:str : command => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let pinned ← IO.FS.readFile (dir / path.getString)
  let (fit, ok, kernelOk, got) ← liftTermElabM <| unsafe do
    let fit ← Meta.evalExpr Bool (mkConst ``Bool) (mkConst ``P3ExitGraph.fits)
    let ok ← Meta.evalExpr Bool (mkConst ``Bool) (mkApp (mkConst ``tight) (mkConst ``exitp))
    let kernelOk ← Meta.evalExpr Bool (mkConst ``Bool) (mkConst ``kernelTight)
    let got ← Meta.evalExpr String (mkConst ``String) (mkConst ``exitJson)
    pure (fit, ok, kernelOk, got)
  unless fit do throwError "the ExitP graph does not fit its layout"
  unless ok do throwError "the ExitP ordinary tape fell back to an unoptimized expression or does not fit"
  unless kernelOk do throwError "the ExitP extra kernel is not accepted or too large"
  unless got == pinned do
    throwError "the ExitP graph is {got.length} characters and differs from the pinned {pinned.length}"

end Dreggference.Evm.P3ExitTape
