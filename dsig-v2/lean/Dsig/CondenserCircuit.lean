import Dsig.Hypergraph.Net
import Dsig.Hypergraph.Encode

/-!
# Lean compiler for optimistic condenser fraud-transition circuits

The happy-path table is an ordinary six-bit `Lookup`. For a masked quadratic fraud proof this
module emits the equivalent one-hot constraints: every selector is boolean, its sum is one, its
index-weighted sum is the exact rescaled address, and its table-weighted sum is the output (or the
RMSNorm gain). Rust obtains this graph through `dsigc condenser-step`; it does not maintain a
second Rust circuit generator.
-/

namespace Dsig.CondenserCircuit

open Dsig.Piop
open Dsig.Hypergraph

set_option autoImplicit false

structure BuildState where
  wires : Array WSort := #[]
  edges : Array Edge := #[]
  inputs : Array Nat := #[]
  outputs : Array Nat := #[]

abbrev Build := StateM BuildState

def wire : Build Nat :=
  modifyGet fun st => (st.wires.size, { st with wires := st.wires.push .field })

def input : Build Nat := do
  let w ← wire
  modify fun st => { st with inputs := st.inputs.push w }
  pure w

def output (w : Nat) : Build Unit :=
  modify fun st => { st with outputs := st.outputs.push w }

def edge (op : Op) (payload : List Fp61) (sources : List Nat) : Build Nat := do
  let target ← wire
  modify fun st => { st with edges := st.edges.push ⟨op, payload, sources, [target]⟩ }
  pure target

def constant (c : Fp61) : Build Nat := edge (.const c) [] []
def add (a b : Nat) : Build Nat := edge .add [] [a, b]
def scale (a : Nat) (c : Fp61) : Build Nat := edge (.scale c) [] [a]
def mul (a b : Nat) : Build Nat := edge .mul [] [a, b]

def innerProduct (coefficients : List Fp61) (values : List Nat) : Build Nat :=
  edge (.matVec 1 coefficients.length 0) coefficients values

def residual (actual expected : Nat) : Build Unit := do
  let negative ← scale expected (Fp61.neg Fp61.one)
  let r ← add actual negative
  output r

def inputs (n : Nat) : Build (List Nat) := (List.range n).mapM fun _ => input

def sumWires : List Nat → Build Nat
  | [] => pure 0
  | x :: xs => xs.foldlM (fun acc y => add acc y) x

def selectorCount (kind width : Nat) : Nat := if kind = 0 then 64 * width else 64

def constrainOneHot (selectors : List Nat) (address one : Nat) : Build Unit := do
  for selector in selectors do
    let square ← mul selector selector
    residual square selector
  let total ← innerProduct (List.replicate 64 Fp61.one) selectors
  residual total one
  let encoded ← innerProduct ((List.range 64).map Fp61.ofNat) selectors
  residual encoded address

def buildSiLU (width : Nat) (table : List Fp61) (rescale : Fp61)
    (peeled outputs selectors : List Nat) (biasWire : Nat) : Build Unit := do
  for i in [0:width] do
    let scaled ← scale (peeled.getD i 0) rescale
    let address ← add scaled biasWire
    let selected := (selectors.drop (64 * i)).take 64
    constrainOneHot selected address (← constant Fp61.one)
    let value ← innerProduct table selected
    residual value (outputs.getD i 0)

def buildRmsNorm (width : Nat) (table : List Fp61) (rescale outputScale : Fp61)
    (peeled outputs selectors : List Nat) (biasWire : Nat) : Build Unit := do
  let squares ← peeled.mapM fun x => mul x x
  let total ← sumWires squares
  let mean ← scale total (Fp61.inv (Fp61.ofNat width))
  let scaled ← scale mean rescale
  let address ← add scaled biasWire
  constrainOneHot selectors address (← constant Fp61.one)
  let gain ← innerProduct table selectors
  for i in [0:width] do
    let product ← mul (peeled.getD i 0) gain
    let value ← scale product outputScale
    residual value (outputs.getD i 0)

def buildNet (kind width : Nat) (table : List Fp61) (rescale bias outputScale : Fp61) : Build Unit := do
  let xs ← inputs width
  let ys ← inputs width
  let ds ← inputs width
  let selectors ← inputs (selectorCount kind width)
  let biasWire ← constant bias
  let peeled ← (List.range width).mapM fun i => do
    let negative ← scale (ds.getD i 0) (Fp61.neg Fp61.one)
    add (xs.getD i 0) negative
  if kind = 0 then
    buildSiLU width table rescale peeled ys selectors biasWire
  else
    buildRmsNorm width table rescale outputScale peeled ys selectors biasWire

def runBuild (b : Build Unit) : Net :=
  let (_, st) := b.run {}
  { wires := st.wires.toList, edges := st.edges.toList,
    inputs := st.inputs.toList, outputs := st.outputs.toList }

/-- The parameterized source-of-truth netlist. `kind = 0` is SiLU and `kind = 1` is RMSNorm. -/
def condenserNet (kind width : Nat) (table : List Fp61) (rescale bias outputScale : Fp61) :
    Except String Net := do
  if kind > 1 then throw "condenser-step: activation kind must be 0 (SiLU) or 1 (RMSNorm)"
  if width = 0 then throw "condenser-step: width must be positive"
  if table.length ≠ 64 then throw "condenser-step: expected exactly 64 table entries"
  if rescale = Fp61.zero then throw "condenser-step: rescale must be nonzero"
  if outputScale = Fp61.zero then throw "condenser-step: output scale must be nonzero"
  pure (runBuild (buildNet kind width table rescale bias outputScale))

/-- The checked canonical CSR artifact emitted to Rust. -/
def condenserHg (kind width : Nat) (table : List Fp61) (rescale bias outputScale : Fp61) :
    Except String Hg := do
  let net ← condenserNet kind width table rescale bias outputScale
  let hg := net.toHg
  unless net.payloadsOk do throw "condenser-step: internal payload length mismatch"
  unless net.ordered do throw "condenser-step: generated graph is not ordered"
  unless hg.wf do throw "condenser-step: generated graph is not well formed"
  pure hg

end Dsig.CondenserCircuit
