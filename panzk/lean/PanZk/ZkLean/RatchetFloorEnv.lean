-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelPrelude
import PanZk.ZkLean.NamedGoal
import PanZk.ZkLean.ParetoRatchetFloor

/-!
# PanZk.ZkLean.RatchetFloorEnv — the environment the statement `Ratchets` is exported in

`env` is what `PanZk.ZkLean.LeanExport` makes of `ParetoRatchetFloor.Ratchets` and everything it uses, over the constants of `PanZk.ZkLean.KernelPrelude`. The
constants have the names `iStep … iRatchets` after those. `goalE s` is the statement about a circuit and its successor, and `namedE s f` the same beside the bits `f` of the address of whoever is
paid for it (`PanZk.ZkLean.NamedGoal`). Both are closed terms over `env`.

`zklean-vaultfloor-emit` compares `env` and `goalE` with what it exports, and writes nothing if they differ. The names, the values and `entries` are written by a program. When a definition under
`Ratchets` changes, in `panzk/lean`:

    lake build zklean-vaultfloor-emit && lake env .lake/build/bin/zklean-vaultfloor-emit --env PanZk/ZkLean/RatchetFloorEnv.lean
-/

namespace PanZk.ZkLean.RatchetFloorEnv

open PanZk.ZkLean PanZk.ZkLean.KernelPrelude

set_option autoImplicit false

/-! ## Names -/

@[match_pattern] abbrev iStep : Nat := 26
@[match_pattern] abbrev iStepMk : Nat := 27
@[match_pattern] abbrev iStepRec : Nat := 28
@[match_pattern] abbrev iCircuitDesc : Nat := 29
@[match_pattern] abbrev iCircuitDescMk : Nat := 30
@[match_pattern] abbrev iCircuitDescRec : Nat := 31
@[match_pattern] abbrev iGates : Nat := 32
@[match_pattern] abbrev iGatesNil : Nat := 33
@[match_pattern] abbrev iGatesCons : Nat := 34
@[match_pattern] abbrev iGatesRec : Nat := 35
@[match_pattern] abbrev iGate : Nat := 36
@[match_pattern] abbrev iGateMul : Nat := 37
@[match_pattern] abbrev iGateAdd : Nat := 38
@[match_pattern] abbrev iGateRec : Nat := 39
@[match_pattern] abbrev iWire : Nat := 40
@[match_pattern] abbrev iWireInp : Nat := 41
@[match_pattern] abbrev iWireOut : Nat := 42
@[match_pattern] abbrev iWireWit : Nat := 43
@[match_pattern] abbrev iWireLit : Nat := 44
@[match_pattern] abbrev iWireRec : Nat := 45
@[match_pattern] abbrev iMul : Nat := 46
@[match_pattern] abbrev iWireVal : Nat := 47
@[match_pattern] abbrev iGateSat : Nat := 48
@[match_pattern] abbrev iGatesSat : Nat := 49
@[match_pattern] abbrev iRowsSat : Nat := 50
@[match_pattern] abbrev iCircuitSat : Nat := 51
@[match_pattern] abbrev iWithin : Nat := 52
@[match_pattern] abbrev iSame : Nat := 53
@[match_pattern] abbrev iLt : Nat := 54
@[match_pattern] abbrev iPerRow : Nat := 55
@[match_pattern] abbrev iTotal : Nat := 56
@[match_pattern] abbrev iGateRows : Nat := 57
@[match_pattern] abbrev iCost : Nat := 58
@[match_pattern] abbrev iLe : Nat := 59
@[match_pattern] abbrev iGateSteps : Nat := 60
@[match_pattern] abbrev iSteps : Nat := 61
@[match_pattern] abbrev iWireReads : Nat := 62
@[match_pattern] abbrev iGateReads : Nat := 63
@[match_pattern] abbrev iReads : Nat := 64
@[match_pattern] abbrev iRatchets : Nat := 65

/-! ## Declarations -/

local notation "Pi" => Expr.forallE
local notation "L" => Expr.lam
local notation "v" => Expr.bvar
local infixl:90 " ⬝ " => Expr.app

/-! The values of the definitions. -/

def mulBody : Expr := L (k iNat) (L (k iNat) (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat) (k iNat)) ⬝ (k iNatZero) ⬝ (L (k iNat) (L (k iNat) (k
  iAdd ⬝ (v 0) ⬝ (v 3)))) ⬝ (v 0)))
def wireValBody : Expr := L (k iNat) (L (k iNat) (L (Pi (k iNat) (k iNat)) (L (k iWire) (.const iWireRec [(.succ .zero)] ⬝ (L (k iWire) (k iNat)) ⬝
  (v 3) ⬝ (v 2) ⬝ (v 1) ⬝ (L (k iNat) (v 0)) ⬝ (v 0)))))
def gateSatBody : Expr := L (k iNat) (L (k iNat) (L (Pi (k iNat) (k iNat)) (L (k iGate) (.const iGateRec [(.succ .zero)] ⬝ (L (k iGate) propS) ⬝ (L
  (k iWire) (L (k iWire) (L (k iWire) (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k iMul ⬝ (k iWireVal ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 2)) ⬝ (k iWireVal
  ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 1))) ⬝ (k iWireVal ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 0)))))) ⬝ (L (k iWire) (L (k iWire) (L (k iWire) (.const iEq [(.succ
  .zero)] ⬝ (k iNat) ⬝ (k iAdd ⬝ (k iWireVal ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 2)) ⬝ (k iWireVal ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 1))) ⬝ (k iWireVal ⬝ (v 6)
  ⬝ (v 5) ⬝ (v 4) ⬝ (v 0)))))) ⬝ (v 0)))))
def gatesSatBody : Expr := L (k iNat) (L (k iNat) (L (Pi (k iNat) (k iNat)) (L (k iGates) (.const iGatesRec [(.succ .zero)] ⬝ (L (k iGates) propS) ⬝
  (k iTrue) ⬝ (L (k iGate) (L (k iGates) (L propS (k iAnd ⬝ (k iGateSat ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 2)) ⬝ (v 0))))) ⬝ (v 0)))))
def rowsSatBody : Expr := L (k iGates) (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (k iNat) (L (k iNat) (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat)
  (Pi (k iNat) propS)) ⬝ (L (k iNat) (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 1) ⬝ (v 0))) ⬝ (L (k iNat) (L (Pi (k iNat) propS) (L (k iNat)
  (.const iExists [(.succ .zero)] ⬝ (k iNat) ⬝ (L (k iNat) (k iAnd ⬝ (v 2 ⬝ (v 0)) ⬝ (k iGatesSat ⬝ (v 0) ⬝ (v 1) ⬝ (v 6 ⬝ (v 3)) ⬝ (v 7)))))))) ⬝
  (v 1)))))
def circuitSatBody : Expr := L (k iCircuitDesc) (L (k iNat) (L (k iNat) (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (.const iCircuitDescRec [(.succ
  .zero)] ⬝ (L (k iCircuitDesc) propS) ⬝ (L (k iNat) (L (k iGates) (k iRowsSat ⬝ (v 0) ⬝ (v 2) ⬝ (v 1) ⬝ (v 4) ⬝ (v 3)))) ⬝ (v 3)))))
def withinBody : Expr := L (k iCircuitDesc) (L (k iCircuitDesc) (Pi (k iNat) (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (k
  iCircuitSat ⬝ (v 4) ⬝ (v 2) ⬝ (v 1) ⬝ (v 0)) (.const iExists [(.succ .zero)] ⬝ (Pi (k iNat) (Pi (k iNat) (k iNat))) ⬝ (L (Pi (k iNat) (Pi (k iNat)
  (k iNat))) (k iCircuitSat ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 0)))))))))
def sameBody : Expr := L (k iCircuitDesc) (L (k iCircuitDesc) (k iAnd ⬝ (k iWithin ⬝ (v 1) ⬝ (v 0)) ⬝ (k iWithin ⬝ (v 0) ⬝ (v 1))))
def ltBody : Expr := L (k iNat) (L (k iNat) (.const iExists [(.succ .zero)] ⬝ (k iNat) ⬝ (L (k iNat) (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k
  iAdd ⬝ (v 2) ⬝ (k iNatSucc ⬝ (v 0))) ⬝ (v 1)))))
def perRowBody : Expr := L (Pi (k iGate) (k iNat)) (L (k iGates) (.const iGatesRec [(.succ .zero)] ⬝ (L (k iGates) (k iNat)) ⬝ (k iNatZero) ⬝ (L (k
  iGate) (L (k iGates) (L (k iNat) (k iAdd ⬝ (v 0) ⬝ (v 4 ⬝ (v 2)))))) ⬝ (v 0)))
def totalBody : Expr := L (Pi (k iGate) (k iNat)) (L (k iCircuitDesc) (.const iCircuitDescRec [(.succ .zero)] ⬝ (L (k iCircuitDesc) (k iNat)) ⬝ (L
  (k iNat) (L (k iGates) (k iMul ⬝ (k iPerRow ⬝ (v 3) ⬝ (v 0)) ⬝ (v 1)))) ⬝ (v 0)))
def gateRowsBody : Expr := L (k iGate) (.const iGateRec [(.succ .zero)] ⬝ (L (k iGate) (k iNat)) ⬝ (L (k iWire) (L (k iWire) (L (k iWire) (k
  iNatSucc ⬝ (k iNatZero))))) ⬝ (L (k iWire) (L (k iWire) (L (k iWire) (k iNatSucc ⬝ (k iNatSucc ⬝ (k iNatZero)))))) ⬝ (v 0))
def costBody : Expr := L (k iCircuitDesc) (k iTotal ⬝ (k iGateRows) ⬝ (v 0))
def leBody : Expr := L (k iNat) (L (k iNat) (.const iExists [(.succ .zero)] ⬝ (k iNat) ⬝ (L (k iNat) (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k
  iAdd ⬝ (v 2) ⬝ (v 0)) ⬝ (v 1)))))
def gateStepsBody : Expr := L (k iGate) (.const iGateRec [(.succ .zero)] ⬝ (L (k iGate) (k iNat)) ⬝ (L (k iWire) (L (k iWire) (L (k iWire) (k
  iNatSucc ⬝ (k iNatZero))))) ⬝ (L (k iWire) (L (k iWire) (L (k iWire) (k iNatSucc ⬝ (k iNatZero))))) ⬝ (v 0))
def stepsBody : Expr := L (k iCircuitDesc) (k iTotal ⬝ (k iGateSteps) ⬝ (v 0))
def wireReadsBody : Expr := L (k iWire) (.const iWireRec [(.succ .zero)] ⬝ (L (k iWire) (k iNat)) ⬝ (k iNatZero) ⬝ (k iNatZero) ⬝ (L (k iNat) (k
  iNatSucc ⬝ (k iNatZero))) ⬝ (L (k iNat) (k iNatZero)) ⬝ (v 0))
def gateReadsBody : Expr := L (k iGate) (.const iGateRec [(.succ .zero)] ⬝ (L (k iGate) (k iNat)) ⬝ (L (k iWire) (L (k iWire) (L (k iWire) (k iAdd ⬝
  (k iAdd ⬝ (k iWireReads ⬝ (v 2)) ⬝ (k iWireReads ⬝ (v 1))) ⬝ (k iWireReads ⬝ (v 0)))))) ⬝ (L (k iWire) (L (k iWire) (L (k iWire) (k iAdd ⬝ (k iAdd
  ⬝ (k iWireReads ⬝ (v 2)) ⬝ (k iWireReads ⬝ (v 1))) ⬝ (k iWireReads ⬝ (v 0)))))) ⬝ (v 0))
def readsBody : Expr := L (k iCircuitDesc) (k iTotal ⬝ (k iGateReads) ⬝ (v 0))
def ratchetsBody : Expr := L (k iStep) (.const iStepRec [(.succ .zero)] ⬝ (L (k iStep) propS) ⬝ (L (k iCircuitDesc) (L (k iCircuitDesc) (k iAnd ⬝ (k
  iSame ⬝ (v 1) ⬝ (v 0)) ⬝ (k iAnd ⬝ (k iLt ⬝ (k iCost ⬝ (v 0)) ⬝ (k iCost ⬝ (v 1))) ⬝ (k iAnd ⬝ (k iLe ⬝ (k iSteps ⬝ (v 0)) ⬝ (k iSteps ⬝ (v 1))) ⬝
  (k iLe ⬝ (k iReads ⬝ (v 0)) ⬝ (k iReads ⬝ (v 1)))))))) ⬝ (v 0))

/-- The declarations, newest first. -/
def entries : List ConstInfo :=
  [⟨iRatchets, [], (Pi (k iStep) propS), .defn ratchetsBody⟩,
   ⟨iReads, [], (Pi (k iCircuitDesc) (k iNat)), .defn readsBody⟩,
   ⟨iGateReads, [], (Pi (k iGate) (k iNat)), .defn gateReadsBody⟩,
   ⟨iWireReads, [], (Pi (k iWire) (k iNat)), .defn wireReadsBody⟩,
   ⟨iSteps, [], (Pi (k iCircuitDesc) (k iNat)), .defn stepsBody⟩,
   ⟨iGateSteps, [], (Pi (k iGate) (k iNat)), .defn gateStepsBody⟩,
   ⟨iLe, [], (Pi (k iNat) (Pi (k iNat) propS)), .defn leBody⟩,
   ⟨iCost, [], (Pi (k iCircuitDesc) (k iNat)), .defn costBody⟩,
   ⟨iGateRows, [], (Pi (k iGate) (k iNat)), .defn gateRowsBody⟩,
   ⟨iTotal, [], (Pi (Pi (k iGate) (k iNat)) (Pi (k iCircuitDesc) (k iNat))), .defn totalBody⟩,
   ⟨iPerRow, [], (Pi (Pi (k iGate) (k iNat)) (Pi (k iGates) (k iNat))), .defn perRowBody⟩,
   ⟨iLt, [], (Pi (k iNat) (Pi (k iNat) propS)), .defn ltBody⟩,
   ⟨iSame, [], (Pi (k iCircuitDesc) (Pi (k iCircuitDesc) propS)), .defn sameBody⟩,
   ⟨iWithin, [], (Pi (k iCircuitDesc) (Pi (k iCircuitDesc) propS)), .defn withinBody⟩,
   ⟨iCircuitSat, [], (Pi (k iCircuitDesc) (Pi (k iNat) (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) propS)))), .defn circuitSatBody⟩,
   ⟨iRowsSat, [], (Pi (k iGates) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) propS))))), .defn rowsSatBody⟩,
   ⟨iGatesSat, [], (Pi (k iNat) (Pi (k iNat) (Pi (Pi (k iNat) (k iNat)) (Pi (k iGates) propS)))), .defn gatesSatBody⟩,
   ⟨iGateSat, [], (Pi (k iNat) (Pi (k iNat) (Pi (Pi (k iNat) (k iNat)) (Pi (k iGate) propS)))), .defn gateSatBody⟩,
   ⟨iWireVal, [], (Pi (k iNat) (Pi (k iNat) (Pi (Pi (k iNat) (k iNat)) (Pi (k iWire) (k iNat))))), .defn wireValBody⟩,
   ⟨iMul, [], (Pi (k iNat) (Pi (k iNat) (k iNat))), .defn mulBody⟩,
   ⟨iStep, [], typeS, .induct ⟨0, 0, [iStepMk], [iStep], false, (.succ .zero), [false, false]⟩⟩,
   ⟨iStepMk, [], (Pi (k iCircuitDesc) (Pi (k iCircuitDesc) (k iStep))), .ctor iStep 0 0 2⟩,
   ⟨iStepRec, [1], (Pi (Pi (k iStep) (.sort (.param 1))) (Pi (Pi (k iCircuitDesc) (Pi (k iCircuitDesc) (v 2 ⬝ (k iStepMk ⬝ (v 1) ⬝ (v 0))))) (Pi (k
     iStep) (v 2 ⬝ (v 0))))), .recursor ⟨iStep, 0, 1, 1, 0, [⟨iStepMk, 2, (L (Pi (k iStep) (.sort (.param 1))) (L (Pi (k iCircuitDesc) (Pi (k
     iCircuitDesc) (v 2 ⬝ (k iStepMk ⬝ (v 1) ⬝ (v 0))))) (L (k iCircuitDesc) (L (k iCircuitDesc) (v 2 ⬝ (v 1) ⬝ (v 0))))))⟩], true⟩⟩,
   ⟨iCircuitDesc, [], typeS, .induct ⟨0, 0, [iCircuitDescMk], [iCircuitDesc], false, (.succ .zero), [false, false]⟩⟩,
   ⟨iCircuitDescMk, [], (Pi (k iNat) (Pi (k iGates) (k iCircuitDesc))), .ctor iCircuitDesc 0 0 2⟩,
   ⟨iCircuitDescRec, [1], (Pi (Pi (k iCircuitDesc) (.sort (.param 1))) (Pi (Pi (k iNat) (Pi (k iGates) (v 2 ⬝ (k iCircuitDescMk ⬝ (v 1) ⬝ (v 0)))))
     (Pi (k iCircuitDesc) (v 2 ⬝ (v 0))))), .recursor ⟨iCircuitDesc, 0, 1, 1, 0, [⟨iCircuitDescMk, 2, (L (Pi (k iCircuitDesc) (.sort (.param 1))) (L
     (Pi (k iNat) (Pi (k iGates) (v 2 ⬝ (k iCircuitDescMk ⬝ (v 1) ⬝ (v 0))))) (L (k iNat) (L (k iGates) (v 2 ⬝ (v 1) ⬝ (v 0))))))⟩], true⟩⟩,
   ⟨iGates, [], typeS, .induct ⟨0, 0, [iGatesNil, iGatesCons], [iGates], true, (.succ .zero), []⟩⟩,
   ⟨iGatesNil, [], (k iGates), .ctor iGates 0 0 0⟩,
   ⟨iGatesCons, [], (Pi (k iGate) (Pi (k iGates) (k iGates))), .ctor iGates 1 0 2⟩,
   ⟨iGatesRec, [1], (Pi (Pi (k iGates) (.sort (.param 1))) (Pi (v 0 ⬝ (k iGatesNil)) (Pi (Pi (k iGate) (Pi (k iGates) (Pi (v 3 ⬝ (v 0)) (v 4 ⬝ (k
     iGatesCons ⬝ (v 2) ⬝ (v 1)))))) (Pi (k iGates) (v 3 ⬝ (v 0)))))), .recursor ⟨iGates, 0, 1, 2, 0, [⟨iGatesNil, 0, (L (Pi (k iGates) (.sort
     (.param 1))) (L (v 0 ⬝ (k iGatesNil)) (L (Pi (k iGate) (Pi (k iGates) (Pi (v 3 ⬝ (v 0)) (v 4 ⬝ (k iGatesCons ⬝ (v 2) ⬝ (v 1)))))) (v 1))))⟩,
     ⟨iGatesCons, 2, (L (Pi (k iGates) (.sort (.param 1))) (L (v 0 ⬝ (k iGatesNil)) (L (Pi (k iGate) (Pi (k iGates) (Pi (v 3 ⬝ (v 0)) (v 4 ⬝ (k
     iGatesCons ⬝ (v 2) ⬝ (v 1)))))) (L (k iGate) (L (k iGates) (v 2 ⬝ (v 1) ⬝ (v 0) ⬝ (.const iGatesRec [(.param 1)] ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v
     0))))))))⟩], true⟩⟩,
   ⟨iGate, [], typeS, .induct ⟨0, 0, [iGateMul, iGateAdd], [iGate], false, (.succ .zero), []⟩⟩,
   ⟨iGateMul, [], (Pi (k iWire) (Pi (k iWire) (Pi (k iWire) (k iGate)))), .ctor iGate 0 0 3⟩,
   ⟨iGateAdd, [], (Pi (k iWire) (Pi (k iWire) (Pi (k iWire) (k iGate)))), .ctor iGate 1 0 3⟩,
   ⟨iGateRec, [1], (Pi (Pi (k iGate) (.sort (.param 1))) (Pi (Pi (k iWire) (Pi (k iWire) (Pi (k iWire) (v 3 ⬝ (k iGateMul ⬝ (v 2) ⬝ (v 1) ⬝ (v
     0)))))) (Pi (Pi (k iWire) (Pi (k iWire) (Pi (k iWire) (v 4 ⬝ (k iGateAdd ⬝ (v 2) ⬝ (v 1) ⬝ (v 0)))))) (Pi (k iGate) (v 3 ⬝ (v 0)))))),
     .recursor ⟨iGate, 0, 1, 2, 0, [⟨iGateMul, 3, (L (Pi (k iGate) (.sort (.param 1))) (L (Pi (k iWire) (Pi (k iWire) (Pi (k iWire) (v 3 ⬝ (k
     iGateMul ⬝ (v 2) ⬝ (v 1) ⬝ (v 0)))))) (L (Pi (k iWire) (Pi (k iWire) (Pi (k iWire) (v 4 ⬝ (k iGateAdd ⬝ (v 2) ⬝ (v 1) ⬝ (v 0)))))) (L (k iWire)
     (L (k iWire) (L (k iWire) (v 4 ⬝ (v 2) ⬝ (v 1) ⬝ (v 0))))))))⟩, ⟨iGateAdd, 3, (L (Pi (k iGate) (.sort (.param 1))) (L (Pi (k iWire) (Pi (k
     iWire) (Pi (k iWire) (v 3 ⬝ (k iGateMul ⬝ (v 2) ⬝ (v 1) ⬝ (v 0)))))) (L (Pi (k iWire) (Pi (k iWire) (Pi (k iWire) (v 4 ⬝ (k iGateAdd ⬝ (v 2) ⬝
     (v 1) ⬝ (v 0)))))) (L (k iWire) (L (k iWire) (L (k iWire) (v 3 ⬝ (v 2) ⬝ (v 1) ⬝ (v 0))))))))⟩], true⟩⟩,
   ⟨iWire, [], typeS, .induct ⟨0, 0, [iWireInp, iWireOut, iWireWit, iWireLit], [iWire], false, (.succ .zero), []⟩⟩,
   ⟨iWireInp, [], (k iWire), .ctor iWire 0 0 0⟩,
   ⟨iWireOut, [], (k iWire), .ctor iWire 1 0 0⟩,
   ⟨iWireWit, [], (Pi (k iNat) (k iWire)), .ctor iWire 2 0 1⟩,
   ⟨iWireLit, [], (Pi (k iNat) (k iWire)), .ctor iWire 3 0 1⟩,
   ⟨iWireRec, [1], (Pi (Pi (k iWire) (.sort (.param 1))) (Pi (v 0 ⬝ (k iWireInp)) (Pi (v 1 ⬝ (k iWireOut)) (Pi (Pi (k iNat) (v 3 ⬝ (k iWireWit ⬝ (v
     0)))) (Pi (Pi (k iNat) (v 4 ⬝ (k iWireLit ⬝ (v 0)))) (Pi (k iWire) (v 5 ⬝ (v 0)))))))), .recursor ⟨iWire, 0, 1, 4, 0, [⟨iWireInp, 0, (L (Pi (k
     iWire) (.sort (.param 1))) (L (v 0 ⬝ (k iWireInp)) (L (v 1 ⬝ (k iWireOut)) (L (Pi (k iNat) (v 3 ⬝ (k iWireWit ⬝ (v 0)))) (L (Pi (k iNat) (v 4 ⬝
     (k iWireLit ⬝ (v 0)))) (v 3))))))⟩, ⟨iWireOut, 0, (L (Pi (k iWire) (.sort (.param 1))) (L (v 0 ⬝ (k iWireInp)) (L (v 1 ⬝ (k iWireOut)) (L (Pi
     (k iNat) (v 3 ⬝ (k iWireWit ⬝ (v 0)))) (L (Pi (k iNat) (v 4 ⬝ (k iWireLit ⬝ (v 0)))) (v 2))))))⟩, ⟨iWireWit, 1, (L (Pi (k iWire) (.sort (.param
     1))) (L (v 0 ⬝ (k iWireInp)) (L (v 1 ⬝ (k iWireOut)) (L (Pi (k iNat) (v 3 ⬝ (k iWireWit ⬝ (v 0)))) (L (Pi (k iNat) (v 4 ⬝ (k iWireLit ⬝ (v
     0)))) (L (k iNat) (v 2 ⬝ (v 0))))))))⟩, ⟨iWireLit, 1, (L (Pi (k iWire) (.sort (.param 1))) (L (v 0 ⬝ (k iWireInp)) (L (v 1 ⬝ (k iWireOut)) (L
     (Pi (k iNat) (v 3 ⬝ (k iWireWit ⬝ (v 0)))) (L (Pi (k iNat) (v 4 ⬝ (k iWireLit ⬝ (v 0)))) (L (k iNat) (v 1 ⬝ (v 0))))))))⟩], true⟩⟩] ++ prelude

def env : Env := ⟨entries, none⟩

/-! ## The statement about a circuit and its successor -/

open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc)
open PanZk.ZkLean.VaultFloor (bitsOf)
open PanZk.ZkLean.ParetoRatchetFloor (Step)

/-- A number, by its bits. -/
def numE (n : Nat) : Expr := k iNum ⬝ bitsE (bitsOf n)

def wireE : Wire → Expr
  | .inp => k iWireInp
  | .out => k iWireOut
  | .wit i => k iWireWit ⬝ indexE i
  | .lit n => k iWireLit ⬝ numE n

def gateE : Gate → Expr
  | .mul a b c => k iGateMul ⬝ wireE a ⬝ wireE b ⬝ wireE c
  | .add a b c => k iGateAdd ⬝ wireE a ⬝ wireE b ⬝ wireE c

def gatesE : Gates → Expr
  | .nil => k iGatesNil
  | .cons g gs => k iGatesCons ⬝ gateE g ⬝ gatesE gs

def circuitE : CircuitDesc → Expr
  | .mk rows gs => k iCircuitDescMk ⬝ numE rows ⬝ gatesE gs

def stepE : Step → Expr
  | .mk old new => k iStepMk ⬝ circuitE old ⬝ circuitE new

/-- `Ratchets s`. -/
def goalE (s : Step) : Expr := k iRatchets ⬝ stepE s

/-- The constants that a goal with a finder is made of. -/
def names : NamedGoal.Names := ⟨k iAnd, .const iEq [.succ .zero], k iBits, k iBitsNil, k iBitsB0, k iBitsB1⟩

/-- `Ratchets s ∧ f = f`, where `f` are the bits of the finder's address, the low one outside. -/
def namedE (s : Step) (f : List Bool) : Expr := names.named (goalE s) f

end PanZk.ZkLean.RatchetFloorEnv
