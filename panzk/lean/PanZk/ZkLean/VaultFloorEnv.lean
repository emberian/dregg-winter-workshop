-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.InductiveSynth
import PanZk.ZkLean.VaultFloor

/-!
# PanZk.ZkLean.VaultFloorEnv — the environment the statement `VaultAdmits` is exported in

`env` is what `PanZk.ZkLean.LeanExport` makes of `VaultAdmits`, everything it uses, the numerals `num`, and the constants of logic that the proofs of
`PanZk.ZkLean.VaultFloor` take from the interface: `Eq`, `rfl`, `congrArg`, `And`, `Exists`, `True` and `Nat`. The constants have the names
`iEq … iVaultAdmits`. `goalE c` is the statement about the claim `c`, as a closed term over it, the way L1 writes it
(`dsig_solana_wire::vault_floor`).

`zklean-vaultfloor-emit` compares both with what it exports, constant by constant, and writes nothing if they differ.
-/

namespace PanZk.ZkLean.VaultFloorEnv

open PanZk.ZkLean

set_option autoImplicit false

/-! ## Names -/

@[match_pattern] abbrev iEq : Nat := 1
@[match_pattern] abbrev iEqRefl : Nat := 2
@[match_pattern] abbrev iEqRec : Nat := 3
@[match_pattern] abbrev iRfl : Nat := 4
@[match_pattern] abbrev iCongrArg : Nat := 5
@[match_pattern] abbrev iAnd : Nat := 6
@[match_pattern] abbrev iAndIntro : Nat := 7
@[match_pattern] abbrev iAndRec : Nat := 8
@[match_pattern] abbrev iExists : Nat := 9
@[match_pattern] abbrev iExistsIntro : Nat := 10
@[match_pattern] abbrev iExistsRec : Nat := 11
@[match_pattern] abbrev iTrue : Nat := 12
@[match_pattern] abbrev iTrueIntro : Nat := 13
@[match_pattern] abbrev iTrueRec : Nat := 14
@[match_pattern] abbrev iNat : Nat := 15
@[match_pattern] abbrev iNatZero : Nat := 16
@[match_pattern] abbrev iNatSucc : Nat := 17
@[match_pattern] abbrev iNatRec : Nat := 18
@[match_pattern] abbrev iBits : Nat := 19
@[match_pattern] abbrev iBitsNil : Nat := 20
@[match_pattern] abbrev iBitsB0 : Nat := 21
@[match_pattern] abbrev iBitsB1 : Nat := 22
@[match_pattern] abbrev iBitsRec : Nat := 23
@[match_pattern] abbrev iAdd : Nat := 24
@[match_pattern] abbrev iNum : Nat := 25
@[match_pattern] abbrev iClaim : Nat := 26
@[match_pattern] abbrev iClaimMk : Nat := 27
@[match_pattern] abbrev iClaimRec : Nat := 28
@[match_pattern] abbrev iFloorSpec : Nat := 29
@[match_pattern] abbrev iFloorSpecMk : Nat := 30
@[match_pattern] abbrev iFloorSpecRec : Nat := 31
@[match_pattern] abbrev iCircuitDesc : Nat := 32
@[match_pattern] abbrev iCircuitDescMk : Nat := 33
@[match_pattern] abbrev iCircuitDescRec : Nat := 34
@[match_pattern] abbrev iGates : Nat := 35
@[match_pattern] abbrev iGatesNil : Nat := 36
@[match_pattern] abbrev iGatesCons : Nat := 37
@[match_pattern] abbrev iGatesRec : Nat := 38
@[match_pattern] abbrev iGate : Nat := 39
@[match_pattern] abbrev iGateMul : Nat := 40
@[match_pattern] abbrev iGateAdd : Nat := 41
@[match_pattern] abbrev iGateRec : Nat := 42
@[match_pattern] abbrev iWire : Nat := 43
@[match_pattern] abbrev iWireInp : Nat := 44
@[match_pattern] abbrev iWireOut : Nat := 45
@[match_pattern] abbrev iWireWit : Nat := 46
@[match_pattern] abbrev iWireLit : Nat := 47
@[match_pattern] abbrev iWireRec : Nat := 48
@[match_pattern] abbrev iMul : Nat := 49
@[match_pattern] abbrev iWireVal : Nat := 50
@[match_pattern] abbrev iGateSat : Nat := 51
@[match_pattern] abbrev iGatesSat : Nat := 52
@[match_pattern] abbrev iRowsSat : Nat := 53
@[match_pattern] abbrev iCircuitSat : Nat := 54
@[match_pattern] abbrev iCapOf : Nat := 55
@[match_pattern] abbrev iAllows : Nat := 56
@[match_pattern] abbrev iVaultSafe : Nat := 57
@[match_pattern] abbrev iVaultLive : Nat := 58
@[match_pattern] abbrev iVaultAdmits : Nat := 59

/-! ## Declarations -/

abbrev k (c : Nat) : Expr := .const c []
abbrev propS : Expr := .sort .zero
abbrev typeS : Expr := .sort (.succ .zero)
local notation "Pi" => Expr.forallE
local notation "L" => Expr.lam
local notation "v" => Expr.bvar
local infixl:90 " ⬝ " => Expr.app

/-! The values of the definitions. -/

def addBody : Expr := L (k iNat) (L (k iNat) (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat) (k iNat)) ⬝ (v 1) ⬝ (L (k iNat) (L (k iNat) (k iNatSucc ⬝
  (v 0)))) ⬝ (v 0)))
def numBody : Expr := L (k iBits) (.const iBitsRec [(.succ .zero)] ⬝ (L (k iBits) (k iNat)) ⬝ (k iNatZero) ⬝ (L (k iBits) (L (k iNat) (k iAdd ⬝ (v 0)
  ⬝ (v 0)))) ⬝ (L (k iBits) (L (k iNat) (k iNatSucc ⬝ (k iAdd ⬝ (v 0) ⬝ (v 0))))) ⬝ (v 0))
def mulBody : Expr := L (k iNat) (L (k iNat) (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat) (k iNat)) ⬝ (k iNatZero) ⬝ (L (k iNat) (L (k iNat) (k iAdd
  ⬝ (v 0) ⬝ (v 3)))) ⬝ (v 0)))
def wireValBody : Expr := L (k iNat) (L (k iNat) (L (Pi (k iNat) (k iNat)) (L (k iWire) (.const iWireRec [(.succ .zero)] ⬝ (L (k iWire) (k iNat)) ⬝
  (v 3) ⬝ (v 2) ⬝ (v 1) ⬝ (L (k iNat) (v 0)) ⬝ (v 0)))))
def gateSatBody : Expr := L (k iNat) (L (k iNat) (L (Pi (k iNat) (k iNat)) (L (k iGate) (.const iGateRec [(.succ .zero)] ⬝ (L (k iGate) propS) ⬝ (L
  (k iWire) (L (k iWire) (L (k iWire) (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k iMul ⬝ (k iWireVal ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 2)) ⬝ (k iWireVal ⬝
  (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 1))) ⬝ (k iWireVal ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 0)))))) ⬝ (L (k iWire) (L (k iWire) (L (k iWire) (.const iEq [(.succ
  .zero)] ⬝ (k iNat) ⬝ (k iAdd ⬝ (k iWireVal ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 2)) ⬝ (k iWireVal ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 1))) ⬝ (k iWireVal ⬝ (v 6) ⬝
  (v 5) ⬝ (v 4) ⬝ (v 0)))))) ⬝ (v 0)))))
def gatesSatBody : Expr := L (k iNat) (L (k iNat) (L (Pi (k iNat) (k iNat)) (L (k iGates) (.const iGatesRec [(.succ .zero)] ⬝ (L (k iGates) propS) ⬝
  (k iTrue) ⬝ (L (k iGate) (L (k iGates) (L propS (k iAnd ⬝ (k iGateSat ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 2)) ⬝ (v 0))))) ⬝ (v 0)))))
def rowsSatBody : Expr := L (k iGates) (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (k iNat) (L (k iNat) (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat)
  (Pi (k iNat) propS)) ⬝ (L (k iNat) (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 1) ⬝ (v 0))) ⬝ (L (k iNat) (L (Pi (k iNat) propS) (L (k iNat)
  (.const iExists [(.succ .zero)] ⬝ (k iNat) ⬝ (L (k iNat) (k iAnd ⬝ (v 2 ⬝ (v 0)) ⬝ (k iGatesSat ⬝ (v 0) ⬝ (v 1) ⬝ (v 6 ⬝ (v 3)) ⬝ (v 7)))))))) ⬝ (v
  1)))))
def circuitSatBody : Expr := L (k iCircuitDesc) (L (k iNat) (L (k iNat) (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (.const iCircuitDescRec [(.succ
  .zero)] ⬝ (L (k iCircuitDesc) propS) ⬝ (L (k iNat) (L (k iGates) (k iRowsSat ⬝ (v 0) ⬝ (v 2) ⬝ (v 1) ⬝ (v 4) ⬝ (v 3)))) ⬝ (v 3)))))
def capOfBody : Expr := L (k iFloorSpec) (.const iFloorSpecRec [(.succ .zero)] ⬝ (L (k iFloorSpec) (k iNat)) ⬝ (L (k iNat) (L (k iNat) (k iMul ⬝ (v
  1) ⬝ (v 0)))) ⬝ (v 0))
def allowsBody : Expr := L (k iFloorSpec) (L (k iNat) (L (k iNat) (.const iExists [(.succ .zero)] ⬝ (k iNat) ⬝ (L (k iNat) (k iAnd ⬝ (.const iEq
  [(.succ .zero)] ⬝ (k iNat) ⬝ (k iAdd ⬝ (v 2) ⬝ (v 0)) ⬝ (v 1)) ⬝ (.const iExists [(.succ .zero)] ⬝ (k iNat) ⬝ (L (k iNat) (.const iEq [(.succ
  .zero)] ⬝ (k iNat) ⬝ (k iAdd ⬝ (v 1) ⬝ (v 0)) ⬝ (k iCapOf ⬝ (v 4))))))))))
def vaultSafeBody : Expr := L (k iFloorSpec) (L (k iCircuitDesc) (Pi (k iNat) (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (k
  iCircuitSat ⬝ (v 3) ⬝ (v 2) ⬝ (v 1) ⬝ (v 0)) (k iAllows ⬝ (v 5) ⬝ (v 3) ⬝ (v 2)))))))
def vaultLiveBody : Expr := L (k iCircuitDesc) (Pi (k iNat) (.const iExists [(.succ .zero)] ⬝ (k iNat) ⬝ (L (k iNat) (.const iExists [(.succ .zero)]
  ⬝ (Pi (k iNat) (Pi (k iNat) (k iNat))) ⬝ (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iCircuitSat ⬝ (v 3) ⬝ (v 2) ⬝ (k iAdd ⬝ (v 2) ⬝ (k iNatSucc ⬝
  (v 1))) ⬝ (v 0)))))))
def vaultAdmitsBody : Expr := L (k iClaim) (.const iClaimRec [(.succ .zero)] ⬝ (L (k iClaim) propS) ⬝ (L (k iFloorSpec) (L (k iCircuitDesc) (k iAnd ⬝
  (k iVaultSafe ⬝ (v 1) ⬝ (v 0)) ⬝ (k iVaultLive ⬝ (v 0))))) ⬝ (v 0))

/-- The declarations, newest first. -/
def entries : List ConstInfo :=
  [⟨iVaultAdmits, [], (Pi (k iClaim) propS), .defn vaultAdmitsBody⟩,
   ⟨iVaultLive, [], (Pi (k iCircuitDesc) propS), .defn vaultLiveBody⟩,
   ⟨iVaultSafe, [], (Pi (k iFloorSpec) (Pi (k iCircuitDesc) propS)), .defn vaultSafeBody⟩,
   ⟨iAllows, [], (Pi (k iFloorSpec) (Pi (k iNat) (Pi (k iNat) propS))), .defn allowsBody⟩,
   ⟨iCapOf, [], (Pi (k iFloorSpec) (k iNat)), .defn capOfBody⟩,
   ⟨iCircuitSat, [], (Pi (k iCircuitDesc) (Pi (k iNat) (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) propS)))), .defn circuitSatBody⟩,
   ⟨iRowsSat, [], (Pi (k iGates) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) propS))))), .defn rowsSatBody⟩,
   ⟨iGatesSat, [], (Pi (k iNat) (Pi (k iNat) (Pi (Pi (k iNat) (k iNat)) (Pi (k iGates) propS)))), .defn gatesSatBody⟩,
   ⟨iGateSat, [], (Pi (k iNat) (Pi (k iNat) (Pi (Pi (k iNat) (k iNat)) (Pi (k iGate) propS)))), .defn gateSatBody⟩,
   ⟨iWireVal, [], (Pi (k iNat) (Pi (k iNat) (Pi (Pi (k iNat) (k iNat)) (Pi (k iWire) (k iNat))))), .defn wireValBody⟩,
   ⟨iMul, [], (Pi (k iNat) (Pi (k iNat) (k iNat))), .defn mulBody⟩,
   ⟨iClaim, [], typeS, .induct ⟨0, 0, [iClaimMk], [iClaim], false, (.succ .zero), [false, false]⟩⟩,
   ⟨iClaimMk, [], (Pi (k iFloorSpec) (Pi (k iCircuitDesc) (k iClaim))), .ctor iClaim 0 0 2⟩,
   ⟨iClaimRec, [1], (Pi (Pi (k iClaim) (.sort (.param 1))) (Pi (Pi (k iFloorSpec) (Pi (k iCircuitDesc) (v 2 ⬝ (k iClaimMk ⬝ (v 1) ⬝ (v 0))))) (Pi (k
     iClaim) (v 2 ⬝ (v 0))))), .recursor ⟨iClaim, 0, 1, 1, 0, [⟨iClaimMk, 2, (L (Pi (k iClaim) (.sort (.param 1))) (L (Pi (k iFloorSpec) (Pi (k
     iCircuitDesc) (v 2 ⬝ (k iClaimMk ⬝ (v 1) ⬝ (v 0))))) (L (k iFloorSpec) (L (k iCircuitDesc) (v 2 ⬝ (v 1) ⬝ (v 0))))))⟩], true⟩⟩,
   ⟨iCircuitDesc, [], typeS, .induct ⟨0, 0, [iCircuitDescMk], [iCircuitDesc], false, (.succ .zero), [false, false]⟩⟩,
   ⟨iCircuitDescMk, [], (Pi (k iNat) (Pi (k iGates) (k iCircuitDesc))), .ctor iCircuitDesc 0 0 2⟩,
   ⟨iCircuitDescRec, [1], (Pi (Pi (k iCircuitDesc) (.sort (.param 1))) (Pi (Pi (k iNat) (Pi (k iGates) (v 2 ⬝ (k iCircuitDescMk ⬝ (v 1) ⬝ (v 0)))))
     (Pi (k iCircuitDesc) (v 2 ⬝ (v 0))))), .recursor ⟨iCircuitDesc, 0, 1, 1, 0, [⟨iCircuitDescMk, 2, (L (Pi (k iCircuitDesc) (.sort (.param 1))) (L
     (Pi (k iNat) (Pi (k iGates) (v 2 ⬝ (k iCircuitDescMk ⬝ (v 1) ⬝ (v 0))))) (L (k iNat) (L (k iGates) (v 2 ⬝ (v 1) ⬝ (v 0))))))⟩], true⟩⟩,
   ⟨iGates, [], typeS, .induct ⟨0, 0, [iGatesNil, iGatesCons], [iGates], true, (.succ .zero), []⟩⟩,
   ⟨iGatesNil, [], k iGates, .ctor iGates 0 0 0⟩,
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
     0)))))) (Pi (Pi (k iWire) (Pi (k iWire) (Pi (k iWire) (v 4 ⬝ (k iGateAdd ⬝ (v 2) ⬝ (v 1) ⬝ (v 0)))))) (Pi (k iGate) (v 3 ⬝ (v 0)))))), .recursor
     ⟨iGate, 0, 1, 2, 0, [⟨iGateMul, 3, (L (Pi (k iGate) (.sort (.param 1))) (L (Pi (k iWire) (Pi (k iWire) (Pi (k iWire) (v 3 ⬝ (k iGateMul ⬝ (v 2)
     ⬝ (v 1) ⬝ (v 0)))))) (L (Pi (k iWire) (Pi (k iWire) (Pi (k iWire) (v 4 ⬝ (k iGateAdd ⬝ (v 2) ⬝ (v 1) ⬝ (v 0)))))) (L (k iWire) (L (k iWire) (L
     (k iWire) (v 4 ⬝ (v 2) ⬝ (v 1) ⬝ (v 0))))))))⟩, ⟨iGateAdd, 3, (L (Pi (k iGate) (.sort (.param 1))) (L (Pi (k iWire) (Pi (k iWire) (Pi (k iWire)
     (v 3 ⬝ (k iGateMul ⬝ (v 2) ⬝ (v 1) ⬝ (v 0)))))) (L (Pi (k iWire) (Pi (k iWire) (Pi (k iWire) (v 4 ⬝ (k iGateAdd ⬝ (v 2) ⬝ (v 1) ⬝ (v 0)))))) (L
     (k iWire) (L (k iWire) (L (k iWire) (v 3 ⬝ (v 2) ⬝ (v 1) ⬝ (v 0))))))))⟩], true⟩⟩,
   ⟨iWire, [], typeS, .induct ⟨0, 0, [iWireInp, iWireOut, iWireWit, iWireLit], [iWire], false, (.succ .zero), []⟩⟩,
   ⟨iWireInp, [], k iWire, .ctor iWire 0 0 0⟩,
   ⟨iWireOut, [], k iWire, .ctor iWire 1 0 0⟩,
   ⟨iWireWit, [], (Pi (k iNat) (k iWire)), .ctor iWire 2 0 1⟩,
   ⟨iWireLit, [], (Pi (k iNat) (k iWire)), .ctor iWire 3 0 1⟩,
   ⟨iWireRec, [1], (Pi (Pi (k iWire) (.sort (.param 1))) (Pi (v 0 ⬝ (k iWireInp)) (Pi (v 1 ⬝ (k iWireOut)) (Pi (Pi (k iNat) (v 3 ⬝ (k iWireWit ⬝ (v
     0)))) (Pi (Pi (k iNat) (v 4 ⬝ (k iWireLit ⬝ (v 0)))) (Pi (k iWire) (v 5 ⬝ (v 0)))))))), .recursor ⟨iWire, 0, 1, 4, 0, [⟨iWireInp, 0, (L (Pi (k
     iWire) (.sort (.param 1))) (L (v 0 ⬝ (k iWireInp)) (L (v 1 ⬝ (k iWireOut)) (L (Pi (k iNat) (v 3 ⬝ (k iWireWit ⬝ (v 0)))) (L (Pi (k iNat) (v 4 ⬝
     (k iWireLit ⬝ (v 0)))) (v 3))))))⟩, ⟨iWireOut, 0, (L (Pi (k iWire) (.sort (.param 1))) (L (v 0 ⬝ (k iWireInp)) (L (v 1 ⬝ (k iWireOut)) (L (Pi (k
     iNat) (v 3 ⬝ (k iWireWit ⬝ (v 0)))) (L (Pi (k iNat) (v 4 ⬝ (k iWireLit ⬝ (v 0)))) (v 2))))))⟩, ⟨iWireWit, 1, (L (Pi (k iWire) (.sort (.param
     1))) (L (v 0 ⬝ (k iWireInp)) (L (v 1 ⬝ (k iWireOut)) (L (Pi (k iNat) (v 3 ⬝ (k iWireWit ⬝ (v 0)))) (L (Pi (k iNat) (v 4 ⬝ (k iWireLit ⬝ (v 0))))
     (L (k iNat) (v 2 ⬝ (v 0))))))))⟩, ⟨iWireLit, 1, (L (Pi (k iWire) (.sort (.param 1))) (L (v 0 ⬝ (k iWireInp)) (L (v 1 ⬝ (k iWireOut)) (L (Pi (k
     iNat) (v 3 ⬝ (k iWireWit ⬝ (v 0)))) (L (Pi (k iNat) (v 4 ⬝ (k iWireLit ⬝ (v 0)))) (L (k iNat) (v 1 ⬝ (v 0))))))))⟩], true⟩⟩,
   ⟨iFloorSpec, [], typeS, .induct ⟨0, 0, [iFloorSpecMk], [iFloorSpec], false, (.succ .zero), [false, false]⟩⟩,
   ⟨iFloorSpecMk, [], (Pi (k iNat) (Pi (k iNat) (k iFloorSpec))), .ctor iFloorSpec 0 0 2⟩,
   ⟨iFloorSpecRec, [1], (Pi (Pi (k iFloorSpec) (.sort (.param 1))) (Pi (Pi (k iNat) (Pi (k iNat) (v 2 ⬝ (k iFloorSpecMk ⬝ (v 1) ⬝ (v 0))))) (Pi (k
     iFloorSpec) (v 2 ⬝ (v 0))))), .recursor ⟨iFloorSpec, 0, 1, 1, 0, [⟨iFloorSpecMk, 2, (L (Pi (k iFloorSpec) (.sort (.param 1))) (L (Pi (k iNat)
     (Pi (k iNat) (v 2 ⬝ (k iFloorSpecMk ⬝ (v 1) ⬝ (v 0))))) (L (k iNat) (L (k iNat) (v 2 ⬝ (v 1) ⬝ (v 0))))))⟩], true⟩⟩,
   ⟨iNum, [], (Pi (k iBits) (k iNat)), .defn numBody⟩,
   ⟨iAdd, [], (Pi (k iNat) (Pi (k iNat) (k iNat))), .defn addBody⟩,
   ⟨iBits, [], typeS, .induct ⟨0, 0, [iBitsNil, iBitsB0, iBitsB1], [iBits], true, (.succ .zero), []⟩⟩,
   ⟨iBitsNil, [], k iBits, .ctor iBits 0 0 0⟩,
   ⟨iBitsB0, [], (Pi (k iBits) (k iBits)), .ctor iBits 1 0 1⟩,
   ⟨iBitsB1, [], (Pi (k iBits) (k iBits)), .ctor iBits 2 0 1⟩,
   ⟨iBitsRec, [1], (Pi (Pi (k iBits) (.sort (.param 1))) (Pi (v 0 ⬝ (k iBitsNil)) (Pi (Pi (k iBits) (Pi (v 2 ⬝ (v 0)) (v 3 ⬝ (k iBitsB0 ⬝ (v 1)))))
     (Pi (Pi (k iBits) (Pi (v 3 ⬝ (v 0)) (v 4 ⬝ (k iBitsB1 ⬝ (v 1))))) (Pi (k iBits) (v 4 ⬝ (v 0))))))), .recursor ⟨iBits, 0, 1, 3, 0, [⟨iBitsNil, 0,
     (L (Pi (k iBits) (.sort (.param 1))) (L (v 0 ⬝ (k iBitsNil)) (L (Pi (k iBits) (Pi (v 2 ⬝ (v 0)) (v 3 ⬝ (k iBitsB0 ⬝ (v 1))))) (L (Pi (k iBits)
     (Pi (v 3 ⬝ (v 0)) (v 4 ⬝ (k iBitsB1 ⬝ (v 1))))) (v 2)))))⟩, ⟨iBitsB0, 1, (L (Pi (k iBits) (.sort (.param 1))) (L (v 0 ⬝ (k iBitsNil)) (L (Pi (k
     iBits) (Pi (v 2 ⬝ (v 0)) (v 3 ⬝ (k iBitsB0 ⬝ (v 1))))) (L (Pi (k iBits) (Pi (v 3 ⬝ (v 0)) (v 4 ⬝ (k iBitsB1 ⬝ (v 1))))) (L (k iBits) (v 2 ⬝ (v
     0) ⬝ (.const iBitsRec [(.param 1)] ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1) ⬝ (v 0))))))))⟩, ⟨iBitsB1, 1, (L (Pi (k iBits) (.sort (.param 1))) (L (v 0 ⬝
     (k iBitsNil)) (L (Pi (k iBits) (Pi (v 2 ⬝ (v 0)) (v 3 ⬝ (k iBitsB0 ⬝ (v 1))))) (L (Pi (k iBits) (Pi (v 3 ⬝ (v 0)) (v 4 ⬝ (k iBitsB1 ⬝ (v 1)))))
     (L (k iBits) (v 1 ⬝ (v 0) ⬝ (.const iBitsRec [(.param 1)] ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1) ⬝ (v 0))))))))⟩], true⟩⟩,
   ⟨iNat, [], typeS, .induct ⟨0, 0, [iNatZero, iNatSucc], [iNat], true, (.succ .zero), []⟩⟩,
   ⟨iNatZero, [], k iNat, .ctor iNat 0 0 0⟩,
   ⟨iNatSucc, [], (Pi (k iNat) (k iNat)), .ctor iNat 1 0 1⟩,
   ⟨iNatRec, [1], (Pi (Pi (k iNat) (.sort (.param 1))) (Pi (v 0 ⬝ (k iNatZero)) (Pi (Pi (k iNat) (Pi (v 2 ⬝ (v 0)) (v 3 ⬝ (k iNatSucc ⬝ (v 1))))) (Pi
     (k iNat) (v 3 ⬝ (v 0)))))), .recursor ⟨iNat, 0, 1, 2, 0, [⟨iNatZero, 0, (L (Pi (k iNat) (.sort (.param 1))) (L (v 0 ⬝ (k iNatZero)) (L (Pi (k
     iNat) (Pi (v 2 ⬝ (v 0)) (v 3 ⬝ (k iNatSucc ⬝ (v 1))))) (v 1))))⟩, ⟨iNatSucc, 1, (L (Pi (k iNat) (.sort (.param 1))) (L (v 0 ⬝ (k iNatZero)) (L
     (Pi (k iNat) (Pi (v 2 ⬝ (v 0)) (v 3 ⬝ (k iNatSucc ⬝ (v 1))))) (L (k iNat) (v 1 ⬝ (v 0) ⬝ (.const iNatRec [(.param 1)] ⬝ (v 3) ⬝ (v 2) ⬝ (v 1) ⬝
     (v 0)))))))⟩], true⟩⟩,
   ⟨iTrue, [], propS, .induct ⟨0, 0, [iTrueIntro], [iTrue], false, .zero, []⟩⟩,
   ⟨iTrueIntro, [], k iTrue, .ctor iTrue 0 0 0⟩,
   ⟨iTrueRec, [1], (Pi (Pi (k iTrue) (.sort (.param 1))) (Pi (v 0 ⬝ (k iTrueIntro)) (Pi (k iTrue) (v 2 ⬝ (v 0))))), .recursor ⟨iTrue, 0, 1, 1, 0,
     [⟨iTrueIntro, 0, (L (Pi (k iTrue) (.sort (.param 1))) (L (v 0 ⬝ (k iTrueIntro)) (v 0)))⟩], true⟩⟩,
   ⟨iExists, [0], (Pi (.sort (.param 0)) (Pi (Pi (v 0) propS) propS)), .induct ⟨2, 0, [iExistsIntro], [iExists], false, .zero, [false, true]⟩⟩,
   ⟨iExistsIntro, [0], (Pi (.sort (.param 0)) (Pi (Pi (v 0) propS) (Pi (v 1) (Pi (v 1 ⬝ (v 0)) (.const iExists [(.param 0)] ⬝ (v 3) ⬝ (v 2)))))),
     .ctor iExists 0 2 2⟩,
   ⟨iExistsRec, [0], (Pi (.sort (.param 0)) (Pi (Pi (v 0) propS) (Pi (Pi (.const iExists [(.param 0)] ⬝ (v 1) ⬝ (v 0)) propS) (Pi (Pi (v 2) (Pi (v 2
     ⬝ (v 0)) (v 2 ⬝ (.const iExistsIntro [(.param 0)] ⬝ (v 4) ⬝ (v 3) ⬝ (v 1) ⬝ (v 0))))) (Pi (.const iExists [(.param 0)] ⬝ (v 3) ⬝ (v 2)) (v 2 ⬝
     (v 0))))))), .recursor ⟨iExists, 2, 1, 1, 0, [⟨iExistsIntro, 2, (L (.sort (.param 0)) (L (Pi (v 0) propS) (L (Pi (.const iExists [(.param 0)] ⬝
     (v 1) ⬝ (v 0)) propS) (L (Pi (v 2) (Pi (v 2 ⬝ (v 0)) (v 2 ⬝ (.const iExistsIntro [(.param 0)] ⬝ (v 4) ⬝ (v 3) ⬝ (v 1) ⬝ (v 0))))) (L (v 3) (L (v
     3 ⬝ (v 0)) (v 2 ⬝ (v 1) ⬝ (v 0))))))))⟩], false⟩⟩,
   ⟨iAnd, [], (Pi propS (Pi propS propS)), .induct ⟨2, 0, [iAndIntro], [iAnd], false, .zero, [true, true]⟩⟩,
   ⟨iAndIntro, [], (Pi propS (Pi propS (Pi (v 1) (Pi (v 1) (k iAnd ⬝ (v 3) ⬝ (v 2)))))), .ctor iAnd 0 2 2⟩,
   ⟨iAndRec, [1], (Pi propS (Pi propS (Pi (Pi (k iAnd ⬝ (v 1) ⬝ (v 0)) (.sort (.param 1))) (Pi (Pi (v 2) (Pi (v 2) (v 2 ⬝ (k iAndIntro ⬝ (v 4) ⬝ (v
     3) ⬝ (v 1) ⬝ (v 0))))) (Pi (k iAnd ⬝ (v 3) ⬝ (v 2)) (v 2 ⬝ (v 0))))))), .recursor ⟨iAnd, 2, 1, 1, 0, [⟨iAndIntro, 2, (L propS (L propS (L (Pi (k
     iAnd ⬝ (v 1) ⬝ (v 0)) (.sort (.param 1))) (L (Pi (v 2) (Pi (v 2) (v 2 ⬝ (k iAndIntro ⬝ (v 4) ⬝ (v 3) ⬝ (v 1) ⬝ (v 0))))) (L (v 3) (L (v 3) (v 2
     ⬝ (v 1) ⬝ (v 0))))))))⟩], true⟩⟩,
   ⟨iCongrArg, [0, 1], (Pi (.sort (.param 0)) (Pi (.sort (.param 1)) (Pi (v 1) (Pi (v 2) (Pi (Pi (v 3) (v 3)) (Pi (.const iEq [(.param 0)] ⬝ (v 4) ⬝
     (v 2) ⬝ (v 1)) (.const iEq [(.param 1)] ⬝ (v 4) ⬝ (v 1 ⬝ (v 3)) ⬝ (v 1 ⬝ (v 2))))))))), .thm (L (.sort (.param 0)) (L (.sort (.param 1)) (L (v
     1) (L (v 2) (L (Pi (v 3) (v 3)) (L (.const iEq [(.param 0)] ⬝ (v 4) ⬝ (v 2) ⬝ (v 1)) (.const iEqRec [.zero, (.param 0)] ⬝ (v 5) ⬝ (v 3) ⬝ (L (v
     5) (L (.const iEq [(.param 0)] ⬝ (v 6) ⬝ (v 4) ⬝ (v 0)) (.const iEq [(.param 1)] ⬝ (v 6) ⬝ (v 3 ⬝ (v 5)) ⬝ (v 3 ⬝ (v 1))))) ⬝ (.const iRfl
     [(.param 1)] ⬝ (v 4) ⬝ (v 1 ⬝ (v 3))) ⬝ (v 2) ⬝ (v 0))))))))⟩,
   ⟨iRfl, [0], (Pi (.sort (.param 0)) (Pi (v 0) (.const iEq [(.param 0)] ⬝ (v 1) ⬝ (v 0) ⬝ (v 0)))), .defn (L (.sort (.param 0)) (L (v 0) (.const
     iEqRefl [(.param 0)] ⬝ (v 1) ⬝ (v 0))))⟩,
   ⟨iEq, [0], (Pi (.sort (.param 0)) (Pi (v 0) (Pi (v 1) propS))), .induct ⟨2, 1, [iEqRefl], [iEq], false, .zero, []⟩⟩,
   ⟨iEqRefl, [0], (Pi (.sort (.param 0)) (Pi (v 0) (.const iEq [(.param 0)] ⬝ (v 1) ⬝ (v 0) ⬝ (v 0)))), .ctor iEq 0 2 0⟩,
   ⟨iEqRec, [1, 0], (Pi (.sort (.param 0)) (Pi (v 0) (Pi (Pi (v 1) (Pi (.const iEq [(.param 0)] ⬝ (v 2) ⬝ (v 1) ⬝ (v 0)) (.sort (.param 1)))) (Pi (v
     0 ⬝ (v 1) ⬝ (.const iEqRefl [(.param 0)] ⬝ (v 2) ⬝ (v 1))) (Pi (v 3) (Pi (.const iEq [(.param 0)] ⬝ (v 4) ⬝ (v 3) ⬝ (v 0)) (v 3 ⬝ (v 1) ⬝ (v
     0)))))))), .recursor ⟨iEq, 2, 1, 1, 1, [⟨iEqRefl, 0, (L (.sort (.param 0)) (L (v 0) (L (Pi (v 1) (Pi (.const iEq [(.param 0)] ⬝ (v 2) ⬝ (v 1) ⬝
     (v 0)) (.sort (.param 1)))) (L (v 0 ⬝ (v 1) ⬝ (.const iEqRefl [(.param 0)] ⬝ (v 2) ⬝ (v 1))) (v 0)))))⟩], true⟩⟩]

def env : Env := ⟨entries, none⟩

/-! ## The statement about a claim -/

open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc)
open PanZk.ZkLean.VaultFloor (FloorSpec Claim Bits bitsOf)

def bitsE : Bits → Expr
  | .nil => k iBitsNil
  | .b0 b => k iBitsB0 ⬝ bitsE b
  | .b1 b => k iBitsB1 ⬝ bitsE b

/-- A number, by its bits. -/
def numE (n : Nat) : Expr := k iNum ⬝ bitsE (bitsOf n)

/-- The index of a private wire: a numeral of the kernel's, since the proofs compute with it and it is small. -/
def indexE : Nat → Expr
  | 0 => k iNatZero
  | n + 1 => k iNatSucc ⬝ indexE n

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

def floorE : FloorSpec → Expr
  | .mk u c => k iFloorSpecMk ⬝ numE u ⬝ numE c

def claimE : Claim → Expr
  | .mk f c => k iClaimMk ⬝ floorE f ⬝ circuitE c

/-- `VaultAdmits c`. -/
def goalE (c : Claim) : Expr := k iVaultAdmits ⬝ claimE c

end PanZk.ZkLean.VaultFloorEnv
