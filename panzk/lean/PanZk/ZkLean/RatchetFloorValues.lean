-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.RatchetFloorEnv
import PanZk.ZkLean.VaultFloorValues

/-!
# PanZk.ZkLean.RatchetFloorValues — what the constants of `Ratchets`' environment stand for in a set model

Wires, gates and circuits are the sets of numbers that they are for a floor (`PanZk.ZkLean.VaultFloorValues`), under the names of this environment. `Step` is the pairs of two circuits. A
constructor denotes Lean's, a definition denotes the Lean definition it was exported from, and a recursor is its description's.
-/

namespace PanZk.ZkLean.RatchetFloorModel

open PanZk.ZkLean PanZk.ZkLean.KernelPrelude PanZk.ZkLean.RatchetFloorEnv PanZk.ZkLean.KernelData PanZk.ZkLean.KernelPreludeModel
open PanZk.ZkLean.KernelModel hiding val entries constVal
open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc mul wireVal gateSat gatesSat rowsSat CircuitSat)
open PanZk.ZkLean.ParetoRatchetFloor (Step wireReads gateReads gateRows gateSteps perRow total cost steps reads Le Lt Within Same Ratchets)
open PanZk.ZkLean.VaultFloorModel (Pair wireCode wireAt wireAt_code gateCode gateAt gateAt_code gatesCode gatesAt gatesAt_code circuitDescCode circuitDescAt circuitDescAt_code circuitDesc_surj)
open Rep

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N}

/-! ## The types -/

def wireData : Data := ⟨iWire, iWireRec, 2, [(iWireInp, []), (iWireOut, []), (iWireWit, [.of iNat]), (iWireLit, [.of iNat])]⟩
def gateData : Data := ⟨iGate, iGateRec, 0, [(iGateMul, [.of iWire, .of iWire, .of iWire]), (iGateAdd, [.of iWire, .of iWire, .of iWire])]⟩
def gatesData : Data := ⟨iGates, iGatesRec, 1, [(iGatesNil, []), (iGatesCons, [.of iGate, .self])]⟩
def circuitDescData : Data := ⟨iCircuitDesc, iCircuitDescRec, 0, [(iCircuitDescMk, [.of iNat, .of iGates])]⟩
def stepData : Data := ⟨iStep, iStepRec, 0, [(iStepMk, [.of iCircuitDesc, .of iCircuitDesc])]⟩

def stepCode : Step → Nat
  | .mk a b => stepData.con 0 [circuitDescCode a, circuitDescCode b]

def stepAlg : Nat → List Nat → List Step → Step
  | 0, [a, b], _ => .mk (circuitDescAt a) (circuitDescAt b)
  | _, _, _ => .mk (circuitDescAt 0) (circuitDescAt 0)

abbrev stepAt : Nat → Step := stepData.fold rfl stepAlg

theorem stepAt_code (t : Step) : stepAt (stepCode t) = t := by have := @circuitDescAt_code; cases t <;> code_case

theorem step_surj : ∀ n, ∃ t, stepCode t = n :=
  Data.ind_ctors (S := stepData) rfl
    ⟨fun a b => let ⟨a, ha⟩ := circuitDesc_surj a; let ⟨b, hb⟩ := circuitDesc_surj b; ⟨.mk a b, ha ▸ hb ▸ rfl⟩, trivial⟩

noncomputable instance : Rep M Step := .coded stepCode stepAt stepAt_code (enc_dec stepAt_code step_surj)
instance : IsCode M Step stepCode := ⟨rfl, fun _ => rfl, step_surj⟩

instance : Pair CircuitDesc CircuitDesc Step := ⟨.mk, fun | .mk a _ => a, fun | .mk _ b => b, fun _ _ => rfl, fun _ _ => rfl, fun | .mk _ _ => rfl⟩

/-! ## The constants -/

variable (M) in
noncomputable def constVal (i : Nat) (ns : List Nat) : Pt M :=
  match i with
  | iStep | iCircuitDesc | iGates | iGate | iWire => (M.nat, M.U 1)
  | iStepMk => lean M Step.mk
  | iStepRec => stepData.recV rfl (ns.getD 0 0)
  | iCircuitDescMk => lean M CircuitDesc.mk
  | iCircuitDescRec => circuitDescData.recV rfl (ns.getD 0 0)
  | iGatesNil => lean M Gates.nil
  | iGatesCons => lean M Gates.cons
  | iGatesRec => gatesData.recV rfl (ns.getD 0 0)
  | iGateMul => lean M Gate.mul
  | iGateAdd => lean M Gate.add
  | iGateRec => gateData.recV rfl (ns.getD 0 0)
  | iWireInp => lean M Wire.inp
  | iWireOut => lean M Wire.out
  | iWireWit => lean M Wire.wit
  | iWireLit => lean M Wire.lit
  | iWireRec => wireData.recV rfl (ns.getD 0 0)
  | iMul => lean M mul
  | iWireVal => lean M wireVal
  | iGateSat => lean M gateSat
  | iGatesSat => lean M gatesSat
  | iRowsSat => lean M rowsSat
  | iCircuitSat => lean M CircuitSat
  | iWithin => lean M Within
  | iSame => lean M Same
  | iLt => lean M Lt
  | iPerRow => lean M perRow
  | iTotal => lean M total
  | iGateRows => lean M gateRows
  | iCost => lean M cost
  | iLe => lean M Le
  | iGateSteps => lean M gateSteps
  | iSteps => lean M steps
  | iWireReads => lean M wireReads
  | iGateReads => lean M gateReads
  | iReads => lean M reads
  | iRatchets => lean M Ratchets
  | _ => preludeVal M i ns

/-- A field of a structure of the statement. -/
noncomputable def field (s i : Nat) (x : M.V) : M.V :=
  match s, i with
  | iCircuitDesc, 0 => c (Pair.fst (r x : CircuitDesc))
  | iCircuitDesc, _ => c (Pair.snd (r x : CircuitDesc))
  | iStep, 0 => c (Pair.fst (r x : Step))
  | iStep, _ => c (Pair.snd (r x : Step))
  | _, _ => x

variable (M) in
noncomputable def val : Vals M where
  const := constVal M
  dom := fun s => if s = iCircuitDesc ∨ s = iStep then M.nat else M.fa
  fld := field
  fty := fun _ _ => M.nat

instance : HasPrelude (val M) where
  val i ns h := match i, h with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
    | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | i + 26, h => absurd h (by omega)

end PanZk.ZkLean.RatchetFloorModel
