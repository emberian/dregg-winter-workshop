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
and 23, the two blocks of the dummy note, which sit in the spare lanes 25 to
29 of other ports' cells. This file compiles the second and third from
`P3ExitGraph`.

* `exitp` is the `P3OrdinaryTape.Shape` of the ordinary rows: `u` (20
  coordinates: 6 bit, 10 row, 4 top) at inputs 2 to 21, `v` (20: 6 bit, 14
  word) at 22 to 41, `gamma` at 42 and the 20 statement projections, each on
  the bit weights of `u[0:6]`, at 43 to 62, as `progLayout _ _ 984 1144`
  places them. A side constant that is the marker of projection `s`
  (`P3ExitGraph.emitted`) is read from input `43 + s` (`projForm`); every
  other constant is a literal (`P3ExitGraph.fits` keeps literals off the
  markers).
* The kernel's 121 registers (`P3ExitRegular.extra`) hold zero, one, `u`,
  `v`, `gamma`, the lane weights 25 to 29 of `u[6:11]` and of `v[6:11]`, the
  64 rotation correlations `rot s = Σ_i U[i + s mod 64] V[i]` of the bit
  points, and four round contractions over the round coordinates `u[13:18]`
  and `v[13:18]`: `Σ_r U_r V_r`, `Σ_r U_r V_next(r)` (the successor of round
  23 is row 31), `Σ_r U_r` and `Σ_r U_r` times the bit weights of round
  constant `r`, all over rounds 0 to 23. `kernelNaive` reads the kernel's two
  results off the graph's round rows of ports 22 and 23 as sums of products
  of those registers; it relies on every round of those ports having the
  shape of round 0 with its round coordinates moved, which `regular` checks.
  `kernelProposal` is the shorter expression the kernel evaluates, accepted
  through `Form.checked` like the ordinary tape's proposals.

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

/-- The ordinary rows as `ExitP.json` carries them: projection `s` is the
constant `marker + s`. -/
def rows : List SlabAndRow := ordinary emitted

/-- The projection a side constant stands for. -/
def slot (c : BitVec 64) : Option Nat :=
  if marker ≤ c.toNat ∧ c.toNat < marker + 20 then some (c.toNat - marker) else none

def termEntries : List (Nat × SlabShiftOp × Nat × Nat) :=
  rows.zipIdx.flatMap fun (row, i) =>
    (sides row).zipIdx.flatMap fun (l, side) => l.terms.map fun (w, op) => (side, op, i, w)

/-- The nonzero literal side constants: side, constant and row. -/
def litEntries : List (Nat × BitVec 64 × Nat) :=
  rows.zipIdx.flatMap fun (row, i) =>
    (sides row).zipIdx.filterMap fun (l, side) =>
      if l.constWord = 0#64 ∨ (slot l.constWord).isSome then none else some (side, l.constWord, i)

/-- The projection constants: side, projection and row. -/
def projEntries : List (Nat × Nat × Nat) :=
  rows.zipIdx.flatMap fun (row, i) =>
    (sides row).zipIdx.filterMap fun (l, side) => (slot l.constWord).map fun s => (side, s, i)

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

def kernelInputs := 121
def uxAt := 43
def vxAt := 48
def rotAt := 53
def sameAt := 117
def nextAt := 118
def activeAt := 119
def iotaAt := 120

/-- Lane weight `x` (lane `25 + x`) of `u[6:11]` and of `v[6:11]`, the
weights of `(u[12], u[18], u[19])` and `(v[12], v[18], v[19])` at `y + 2`,
and the rotation correlation `s`. -/
def ux (x : Nat) : Form := inp (uxAt + x)
def vx (x : Nat) : Form := inp (vxAt + x)
def uy (y : Nat) : Form := .atom 1 (y + 2)
def vy (y : Nat) : Form := .atom 2 (y + 2)
def rot (s : Nat) : Form := inp (rotAt + s % 64)
def kGamma : Form := inp 42
def gPow (side : Nat) : Form :=
  if side = 0 then .one else if side = 1 then kGamma else .mul kGamma kGamma

/-- The points of the kernel's two tables. -/
def kernelPoints : List (List Nat) := [[14, 20, 21], [34, 40, 41]]

/-- A word of the dummy ports' cells: its lane `25 + x`, its port bit, the
index `y + 2` of its bits 6, 12 and 13, and its round row. -/
structure Place where
  x : Nat
  port : Nat
  y : Nat
  round : Nat
  deriving DecidableEq, Repr

def place (w : Nat) : Option Place :=
  if 25 ≤ w % 32 ∧ w % 32 < 30 ∧ 2 ≤ (w >>> 6) % 2 + 2 * (w >>> 12) then
    some ⟨w % 32 - 25, (w >>> 5) % 2, (w >>> 6) % 2 + 2 * (w >>> 12) - 2, (w >>> 7) % 32⟩
  else none

/-- The rotation of a shift that moves every bit `b` to `b - s`. -/
def rotation (op : SlabShiftOp) : Option Nat :=
  let p := opMap op
  let s := (64 - (p.headD (0, 0)).2) % 64
  if p = (List.range 64).map (fun b => (b, (b + 64 - s) % 64)) then some s else none

/-- The round after `r` in the dummy ports: row 31 holds the output. -/
def next (r : Nat) : Nat := if r + 1 = 24 then 31 else r + 1

/-- A term of a round row: the read word's place, whether it is in the next
round, and its rotation. -/
structure Read where
  x : Nat
  port : Nat
  y : Nat
  later : Bool
  rot : Nat
  deriving DecidableEq, Repr

def readOf (r : Nat) (t : Nat × SlabShiftOp) : Option Read := do
  let q ← place t.1
  let s ← rotation t.2
  if q.round = r then some ⟨q.x, q.port, q.y, false, s⟩
  else if q.round = next r then some ⟨q.x, q.port, q.y, true, s⟩ else none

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
  if g.round ≠ r then none
  let row := roundRow p r j
  let sides ← (sides row).mapM fun l => do pure (← litOf p r l.constWord, ← l.terms.mapM (readOf r))
  pure ({ g with round := 0 }, sides)

def dummyPorts : List Nat := [22, 23]

/-- Every round of ports 22 and 23 is round 0 with its round coordinates
moved, and every lane decodes. -/
def regular : Bool :=
  dummyPorts.all fun p => (List.range 25).all fun j =>
    (decode p 0 j).isSome && (List.range (roundsOf p)).all fun r => decode p r j == decode p 0 j

/-- The two results of the kernel read off round 0 of each lane of the dummy
ports: the constant and the matrix of their round gates summed over the 24
rounds. -/
def kernelNaive : Form × Form :=
  let parts := dummyPorts.flatMap fun p => (List.range 25).filterMap fun j => decode p 0 j
  let gate (g : Place) : Form := .mul (.mul (ux g.x) (lit (inp 13) (g.port = 1))) (uy g.y)
  let word (t : Read) : Form :=
    .mul (.mul (.mul (.mul (vx t.x) (lit (inp 33) (t.port = 1))) (vy t.y))
      (inp (if t.later then nextAt else sameAt))) (rot t.rot)
  let byRound (l : Lit) : Form := match l with
    | .zero => .zero
    | .ones => inp activeAt
    | .rc => inp iotaAt
  (Form.sum (parts.map fun (g, ss) => .mul (gate g)
      (Form.sum (ss.zipIdx.map fun ((l, _), side) => .mul (gPow side) (byRound l)))),
    Form.sum (parts.map fun (g, ss) => .mul (gate g)
      (Form.sum (ss.zipIdx.map fun ((_, ts), side) => .mul (gPow side) (Form.sum (ts.map word))))))

/-- The kernel's expression. Lane weights are outer products, so each chi
input is projected once per column and reused across the five rows; the
theta columns of the read state are `vx x · Σ vy`. -/
def kernelProposal : Form × Form :=
  let coeff (x : Nat) : Form :=
    .add (ux ((x + 4) % 5)) (.mul kGamma (.add (ux ((x + 3) % 5)) (.mul kGamma (ux x))))
  let vySum := Form.sum ((List.range 5).map vy)
  let cols (x : Nat) : Form := .mul (vx (x % 5)) vySum
  let mixed := Form.sum ((List.range 25).map fun i =>
    let y := i / 5
    let x := i % 5
    let s := Dsig.Compiler.SlabKeccak.rhoOff i
    .mul (.mul (coeff y) (uy ((2 * x + 3 * y) % 5)))
      (.add (.mul (.add (.mul (vx x) (vy y)) (cols (x + 4))) (rot s))
        (.mul (cols (x + 1)) (rot (s + 1)))))
  let total (f : Nat → Form) : Form := Form.sum ((List.range 5).map f)
  let port := .add (.add .one (inp 13)) (inp 33)
  (.add (.mul (.mul (total ux) (total uy)) (inp activeAt))
      (.mul (.mul (.mul (.mul kGamma kGamma) (ux 0)) (uy 0)) (inp iotaAt)),
    .mul port (.add (.mul (inp sameAt) mixed)
      (.mul (.mul (.mul (.mul (inp nextAt) (.mul kGamma kGamma)) (rot 0))
        (total fun x => .mul (ux x) (vx x))) (total fun y => .mul (uy y) (vy y)))))

def offsetForm : Form := Form.checked kernelProposal.1 kernelNaive.1
def linearForm : Form := Form.checked kernelProposal.2 kernelNaive.2

/-- The kernel's tables and its two results. -/
def kernelCompile : B (Nat × Nat) := do
  let tables ← kernelPoints.mapM (eqT kernelInputs)
  let c ← offsetForm.run kernelInputs (lookup kernelInputs tables)
  let m ← linearForm.run kernelInputs (lookup kernelInputs tables)
  pure (c, m)

/-- The kernel as `P3ExitRegular.extra` runs it: operation `k` writes
register `121 + k`. -/
def kernel : P3ExitRegular.Sparse :=
  let ((c, m), dag) := kernelCompile.run {}
  ⟨dag.ops.toList.map fun (k, a, b) => (if k then 1 else 0, a, b), c, m⟩

/-- Both proposals were accepted, the round rows are regular, and the kernel
fits the 512 registers `ExitP.lean`'s reader allows. -/
def kernelTight : Bool :=
  regular && kernelProposal.1.norm = kernelNaive.1.norm &&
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
  unless kernelOk do throwError "the ExitP extra kernel is not regular, not accepted or too large"
  unless got == pinned do
    throwError "the ExitP graph is {got.length} characters and differs from the pinned {pinned.length}"

end Dreggference.Evm.P3ExitTape
