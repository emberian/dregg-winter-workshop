-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.VaultFloorEnv
import PanZk.ZkLean.KernelDen

/-!
# PanZk.ZkLean.VaultFloorValues — what the constants of `VaultAdmits`' environment stand for in a set model

The inductive types of the statement (`Wire`, `Gate`, `Gates`, `FloorSpec`, `CircuitDesc`, `Claim`) are plain: each is described (`wireData` …)
and is the set of numbers, by a code that every number is of one term (`wireCode`, `wireAt`). A constructor denotes Lean's, a definition
denotes the Lean definition it was exported from, and a recursor is its description's. `FloorSpec`, `CircuitDesc` and `Claim` have projections
(`Vals.fld`), and those of `And` are proofs. `PanZk.ZkLean.VaultFloorModel` proves that all this is what the declarations say.
-/

namespace PanZk.ZkLean.VaultFloorModel

open PanZk.ZkLean PanZk.ZkLean.KernelPrelude PanZk.ZkLean.VaultFloorEnv PanZk.ZkLean.KernelData PanZk.ZkLean.KernelPreludeModel
open PanZk.ZkLean.KernelModel hiding val entries constVal
open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc mul wireVal gateSat gatesSat rowsSat CircuitSat)
open PanZk.ZkLean.VaultFloor (FloorSpec Claim capOf Allows VaultSafe VaultLive VaultAdmits)
open Rep

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N}

/-! ## Codes -/

def wireData : Data :=
  ⟨iWire, iWireRec, 2, [(iWireInp, []), (iWireOut, []), (iWireWit, [.of iNat]), (iWireLit, [.of iNat])]⟩

def wireCode : Wire → Nat
  | .inp => wireData.con 0 []
  | .out => wireData.con 1 []
  | .wit a => wireData.con 2 [a]
  | .lit a => wireData.con 3 [a]

def wireAlg : Nat → List Nat → List Wire → Wire
  | 0, _, _ => .inp
  | 1, _, _ => .out
  | 2, [a], _ => .wit a
  | 3, [a], _ => .lit a
  | _, _, _ => .inp

abbrev wireAt : Nat → Wire := wireData.fold rfl wireAlg

theorem wireAt_code (t : Wire) : wireAt (wireCode t) = t := by cases t <;> code_case

theorem wire_surj : ∀ n, ∃ t, wireCode t = n :=
  Data.ind_ctors (S := wireData) rfl
    ⟨⟨.inp, rfl⟩,
     ⟨.out, rfl⟩,
     fun a => ⟨.wit a, rfl⟩,
     fun a => ⟨.lit a, rfl⟩, trivial⟩

noncomputable instance : Rep M Wire := .coded wireCode wireAt wireAt_code (enc_dec wireAt_code wire_surj)
instance : IsCode M Wire wireCode := ⟨rfl, fun _ => rfl, wire_surj⟩

def gateData : Data :=
  ⟨iGate, iGateRec, 0, [(iGateMul, [.of iWire, .of iWire, .of iWire]), (iGateAdd, [.of iWire, .of iWire, .of iWire])]⟩

def gateCode : Gate → Nat
  | .mul a b c => gateData.con 0 [wireCode a, wireCode b, wireCode c]
  | .add a b c => gateData.con 1 [wireCode a, wireCode b, wireCode c]

def gateAlg : Nat → List Nat → List Gate → Gate
  | 0, [a, b, c], _ => .mul (wireAt a) (wireAt b) (wireAt c)
  | 1, [a, b, c], _ => .add (wireAt a) (wireAt b) (wireAt c)
  | _, _, _ => .mul (wireAt 0) (wireAt 0) (wireAt 0)

abbrev gateAt : Nat → Gate := gateData.fold rfl gateAlg

theorem gateAt_code (t : Gate) : gateAt (gateCode t) = t := by have := @wireAt_code; cases t <;> code_case

theorem gate_surj : ∀ n, ∃ t, gateCode t = n :=
  Data.ind_ctors (S := gateData) rfl
    ⟨fun a b c => let ⟨a, ha⟩ := wire_surj a; let ⟨b, hb⟩ := wire_surj b; let ⟨c, hc⟩ := wire_surj c; ⟨.mul a b c, ha ▸ hb ▸ hc ▸ rfl⟩,
     fun a b c => let ⟨a, ha⟩ := wire_surj a; let ⟨b, hb⟩ := wire_surj b; let ⟨c, hc⟩ := wire_surj c; ⟨.add a b c, ha ▸ hb ▸ hc ▸ rfl⟩, trivial⟩

noncomputable instance : Rep M Gate := .coded gateCode gateAt gateAt_code (enc_dec gateAt_code gate_surj)
instance : IsCode M Gate gateCode := ⟨rfl, fun _ => rfl, gate_surj⟩

def gatesData : Data :=
  ⟨iGates, iGatesRec, 1, [(iGatesNil, []), (iGatesCons, [.of iGate, .self])]⟩

def gatesCode : Gates → Nat
  | .nil => gatesData.con 0 []
  | .cons a b => gatesData.con 1 [gateCode a, gatesCode b]

def gatesAlg : Nat → List Nat → List Gates → Gates
  | 0, _, _ => .nil
  | 1, [a, _], [b] => .cons (gateAt a) b
  | _, _, _ => .nil

abbrev gatesAt : Nat → Gates := gatesData.fold rfl gatesAlg

theorem gatesAt_code (t : Gates) : gatesAt (gatesCode t) = t := by have := @gateAt_code; induction t <;> code_case

theorem gates_surj : ∀ n, ∃ t, gatesCode t = n :=
  Data.ind_ctors (S := gatesData) rfl
    ⟨⟨.nil, rfl⟩,
     fun a _ ⟨b, hb⟩ => let ⟨a, ha⟩ := gate_surj a; ⟨.cons a b, ha ▸ hb ▸ rfl⟩, trivial⟩

noncomputable instance : Rep M Gates := .coded gatesCode gatesAt gatesAt_code (enc_dec gatesAt_code gates_surj)
instance : IsCode M Gates gatesCode := ⟨rfl, fun _ => rfl, gates_surj⟩

def floorSpecData : Data :=
  ⟨iFloorSpec, iFloorSpecRec, 0, [(iFloorSpecMk, [.of iNat, .of iNat])]⟩

def floorSpecCode : FloorSpec → Nat
  | .mk a b => floorSpecData.con 0 [a, b]

def floorSpecAlg : Nat → List Nat → List FloorSpec → FloorSpec
  | 0, [a, b], _ => .mk a b
  | _, _, _ => .mk 0 0

abbrev floorSpecAt : Nat → FloorSpec := floorSpecData.fold rfl floorSpecAlg

theorem floorSpecAt_code (t : FloorSpec) : floorSpecAt (floorSpecCode t) = t := by cases t <;> code_case

theorem floorSpec_surj : ∀ n, ∃ t, floorSpecCode t = n :=
  Data.ind_ctors (S := floorSpecData) rfl
    ⟨fun a b => ⟨.mk a b, rfl⟩, trivial⟩

noncomputable instance : Rep M FloorSpec := .coded floorSpecCode floorSpecAt floorSpecAt_code (enc_dec floorSpecAt_code floorSpec_surj)
instance : IsCode M FloorSpec floorSpecCode := ⟨rfl, fun _ => rfl, floorSpec_surj⟩

def circuitDescData : Data :=
  ⟨iCircuitDesc, iCircuitDescRec, 0, [(iCircuitDescMk, [.of iNat, .of iGates])]⟩

def circuitDescCode : CircuitDesc → Nat
  | .mk a b => circuitDescData.con 0 [a, gatesCode b]

def circuitDescAlg : Nat → List Nat → List CircuitDesc → CircuitDesc
  | 0, [a, b], _ => .mk a (gatesAt b)
  | _, _, _ => .mk 0 (gatesAt 0)

abbrev circuitDescAt : Nat → CircuitDesc := circuitDescData.fold rfl circuitDescAlg

theorem circuitDescAt_code (t : CircuitDesc) : circuitDescAt (circuitDescCode t) = t := by have := @gatesAt_code; cases t <;> code_case

theorem circuitDesc_surj : ∀ n, ∃ t, circuitDescCode t = n :=
  Data.ind_ctors (S := circuitDescData) rfl
    ⟨fun a b => let ⟨b, hb⟩ := gates_surj b; ⟨.mk a b, hb ▸ rfl⟩, trivial⟩

noncomputable instance : Rep M CircuitDesc := .coded circuitDescCode circuitDescAt circuitDescAt_code (enc_dec circuitDescAt_code circuitDesc_surj)
instance : IsCode M CircuitDesc circuitDescCode := ⟨rfl, fun _ => rfl, circuitDesc_surj⟩

def claimData : Data :=
  ⟨iClaim, iClaimRec, 0, [(iClaimMk, [.of iFloorSpec, .of iCircuitDesc])]⟩

def claimCode : Claim → Nat
  | .mk a b => claimData.con 0 [floorSpecCode a, circuitDescCode b]

def claimAlg : Nat → List Nat → List Claim → Claim
  | 0, [a, b], _ => .mk (floorSpecAt a) (circuitDescAt b)
  | _, _, _ => .mk (floorSpecAt 0) (circuitDescAt 0)

abbrev claimAt : Nat → Claim := claimData.fold rfl claimAlg

theorem claimAt_code (t : Claim) : claimAt (claimCode t) = t := by have := @floorSpecAt_code; have := @circuitDescAt_code; cases t <;> code_case

theorem claim_surj : ∀ n, ∃ t, claimCode t = n :=
  Data.ind_ctors (S := claimData) rfl
    ⟨fun a b => let ⟨a, ha⟩ := floorSpec_surj a; let ⟨b, hb⟩ := circuitDesc_surj b; ⟨.mk a b, ha ▸ hb ▸ rfl⟩, trivial⟩

noncomputable instance : Rep M Claim := .coded claimCode claimAt claimAt_code (enc_dec claimAt_code claim_surj)
instance : IsCode M Claim claimCode := ⟨rfl, fun _ => rfl, claim_surj⟩

/-- `T` is the pairs of an `A` and a `B`. -/
class Pair (A B : outParam Type) (T : Type) where
  pair : A → B → T
  fst : T → A
  snd : T → B
  fst_pair : ∀ a b, fst (pair a b) = a
  snd_pair : ∀ a b, snd (pair a b) = b
  eta : ∀ t, pair (fst t) (snd t) = t

instance : Pair Nat Nat FloorSpec := ⟨.mk, fun | .mk a _ => a, fun | .mk _ b => b, fun _ _ => rfl, fun _ _ => rfl, fun | .mk _ _ => rfl⟩
instance : Pair Nat Gates CircuitDesc := ⟨.mk, fun | .mk a _ => a, fun | .mk _ b => b, fun _ _ => rfl, fun _ _ => rfl, fun | .mk _ _ => rfl⟩
instance : Pair FloorSpec CircuitDesc Claim := ⟨.mk, fun | .mk a _ => a, fun | .mk _ b => b, fun _ _ => rfl, fun _ _ => rfl, fun | .mk _ _ => rfl⟩

/-! ## The constants -/

variable (M) in
noncomputable def constVal (i : Nat) (ns : List Nat) : Pt M :=
  match i with
  | iClaim | iFloorSpec | iCircuitDesc | iGates | iGate | iWire => (M.nat, M.U 1)
  | iClaimMk => lean M Claim.mk
  | iClaimRec => claimData.recV rfl (ns.getD 0 0)
  | iFloorSpecMk => lean M FloorSpec.mk
  | iFloorSpecRec => floorSpecData.recV rfl (ns.getD 0 0)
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
  | iCapOf => lean M capOf
  | iAllows => lean M Allows
  | iVaultSafe => lean M VaultSafe
  | iVaultLive => lean M VaultLive
  | iVaultAdmits => lean M VaultAdmits
  | _ => preludeVal M i ns

/-- A field of a structure of the statement. -/
noncomputable def field (s i : Nat) (x : M.V) : M.V :=
  match s, i with
  | iFloorSpec, 0 => c (Pair.fst (r x : FloorSpec))
  | iFloorSpec, _ => c (Pair.snd (r x : FloorSpec))
  | iCircuitDesc, 0 => c (Pair.fst (r x : CircuitDesc))
  | iCircuitDesc, _ => c (Pair.snd (r x : CircuitDesc))
  | iClaim, 0 => c (Pair.fst (r x : Claim))
  | iClaim, _ => c (Pair.snd (r x : Claim))
  | _, _ => x

variable (M) in
noncomputable def val : Vals M where
  const := constVal M
  dom := fun s => if s = iFloorSpec ∨ s = iCircuitDesc ∨ s = iClaim then M.nat else M.fa
  fld := field
  fty := fun _ _ => M.nat

instance : HasPrelude (val M) where
  val i ns h := match i, h with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
    | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | i + 26, h => absurd h (by omega)

end PanZk.ZkLean.VaultFloorModel
