-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelPrelude
import PanZk.ZkLean.AgileVerifier

/-!
# PanZk.ZkLean.AgileVerifierEnv — the environment the statements about a cell's verifier are exported in

`env` is what `PanZk.ZkLean.LeanExport` makes of `AdmitsVerifier`, `CagedVerifier`, `Refines`, `Migrates` and `ParetoEquiv` and everything they use,
over the constants of `PanZk.ZkLean.KernelPrelude`: one environment for the five. The constants have the names `iPorts … iParetoEquiv` after those.

`goalE`, `goalCagedE`, `goalRefinesE`, `goalMigratesE` and `goalParetoE` are the statements about given arguments, as closed terms over it: a word of a
program is written by its bits, and a place, a round, a kind of port or the name of an external verifier is a numeral `Nat.succ (… Nat.zero)`.

`zklean-agile-emit` compares both with what it exports, constant by constant, and writes nothing if they differ.
`PanZk.ZkLean.AgileVerifierConsistency` says what a derivation of a goal over `env` means.

The names, the values and `entries` are written by a program. When a definition of `PanZk.ZkLean.AgileVerifier` changes, in `panzk/lean`:

    lake build zklean-agile-emit && lake env .lake/build/bin/zklean-agile-emit --env PanZk/ZkLean/AgileVerifierEnv.lean

A new statement former goes into `formers` of `ZkLeanAgileVerifierEmit.lean` first. Its goal and the reading of its arguments (`goalOf` there) are
written by hand, and its name here may have any number until the program has run. A constant that is new or gone has a line in `constVal`
(`AgileVerifierValues`), in `AgileVerifierDefs` and in `own_ok` (`AgileVerifierModel`), there in the order of `entries`.
-/

namespace PanZk.ZkLean.AgileVerifierEnv

open PanZk.ZkLean PanZk.ZkLean.KernelPrelude

set_option autoImplicit false

/-! ## Names -/

@[match_pattern] abbrev iPorts : Nat := 26
@[match_pattern] abbrev iPortsNil : Nat := 27
@[match_pattern] abbrev iPortsCons : Nat := 28
@[match_pattern] abbrev iPortsRec : Nat := 29
@[match_pattern] abbrev iLbls : Nat := 30
@[match_pattern] abbrev iLblsNil : Nat := 31
@[match_pattern] abbrev iLblsCons : Nat := 32
@[match_pattern] abbrev iLblsRec : Nat := 33
@[match_pattern] abbrev iCode : Nat := 34
@[match_pattern] abbrev iCodeSet : Nat := 35
@[match_pattern] abbrev iCodeAssert : Nat := 36
@[match_pattern] abbrev iCodeSeq : Nat := 37
@[match_pattern] abbrev iCodeLoop : Nat := 38
@[match_pattern] abbrev iCodeRec : Nat := 39
@[match_pattern] abbrev iTm : Nat := 40
@[match_pattern] abbrev iTmLit : Nat := 41
@[match_pattern] abbrev iTmReg : Nat := 42
@[match_pattern] abbrev iTmRd : Nat := 43
@[match_pattern] abbrev iTmHash : Nat := 44
@[match_pattern] abbrev iTmAdd : Nat := 45
@[match_pattern] abbrev iTmMul : Nat := 46
@[match_pattern] abbrev iTmOp : Nat := 47
@[match_pattern] abbrev iTmSig : Nat := 48
@[match_pattern] abbrev iTmExt : Nat := 49
@[match_pattern] abbrev iTmRec : Nat := 50
@[match_pattern] abbrev iFm : Nat := 51
@[match_pattern] abbrev iFmTt : Nat := 52
@[match_pattern] abbrev iFmEq : Nat := 53
@[match_pattern] abbrev iFmAnd : Nat := 54
@[match_pattern] abbrev iFmOr : Nat := 55
@[match_pattern] abbrev iFmRec : Nat := 56
@[match_pattern] abbrev iTms : Nat := 57
@[match_pattern] abbrev iTmsNil : Nat := 58
@[match_pattern] abbrev iTmsCons : Nat := 59
@[match_pattern] abbrev iTmsRec : Nat := 60
@[match_pattern] abbrev iAbsurd : Nat := 61
@[match_pattern] abbrev iEither : Nat := 62
@[match_pattern] abbrev iMemL : Nat := 63
@[match_pattern] abbrev iWithin : Nat := 64
@[match_pattern] abbrev iLt : Nat := 65
@[match_pattern] abbrev iPow2 : Nat := 66
@[match_pattern] abbrev iSixtyFour : Nat := 67
@[match_pattern] abbrev iTwo64 : Nat := 68
@[match_pattern] abbrev iMul : Nat := 69
@[match_pattern] abbrev iLe : Nat := 70
@[match_pattern] abbrev iArith : Nat := 71
@[match_pattern] abbrev iBitwise : Nat := 72
@[match_pattern] abbrev iShifts : Nat := 73
@[match_pattern] abbrev iCyclic : Nat := 74
@[match_pattern] abbrev iCarryless : Nat := 75
@[match_pattern] abbrev iLawful : Nat := 76
@[match_pattern] abbrev iPushT : Nat := 77
@[match_pattern] abbrev iTapes : Nat := 78
@[match_pattern] abbrev iZeros : Nat := 79
@[match_pattern] abbrev iNoMsgs : Nat := 80
@[match_pattern] abbrev iSingle : Nat := 81
@[match_pattern] abbrev iVal : Nat := 82
@[match_pattern] abbrev iSat : Nat := 83
@[match_pattern] abbrev iPush : Nat := 84
@[match_pattern] abbrev iExec : Nat := 85
@[match_pattern] abbrev iRun : Nat := 86
@[match_pattern] abbrev iAcc : Nat := 87
@[match_pattern] abbrev iExtOk : Nat := 88
@[match_pattern] abbrev iHolds : Nat := 89
@[match_pattern] abbrev iTab : Nat := 90
@[match_pattern] abbrev iOwn : Nat := 91
@[match_pattern] abbrev iLook : Nat := 92
@[match_pattern] abbrev iInvHolds : Nat := 93
@[match_pattern] abbrev iDistinct : Nat := 94
@[match_pattern] abbrev iSound : Nat := 95
@[match_pattern] abbrev iHead : Nat := 96
@[match_pattern] abbrev iRoot : Nat := 97
@[match_pattern] abbrev iSigned : Nat := 98
@[match_pattern] abbrev iKindAt : Nat := 99
@[match_pattern] abbrev iNoneOut : Nat := 100
@[match_pattern] abbrev iFloorAt : Nat := 101
@[match_pattern] abbrev iCapAt : Nat := 102
@[match_pattern] abbrev iFloor : Nat := 103
@[match_pattern] abbrev iShift : Nat := 104
@[match_pattern] abbrev iFlows : Nat := 105
@[match_pattern] abbrev iDig : Nat := 106
@[match_pattern] abbrev iKept : Nat := 107
@[match_pattern] abbrev iClash : Nat := 108
@[match_pattern] abbrev iCage : Nat := 109
@[match_pattern] abbrev iLeaves : Nat := 110
@[match_pattern] abbrev iAuthd : Nat := 111
@[match_pattern] abbrev iWins : Nat := 112
@[match_pattern] abbrev iFireExit : Nat := 113
@[match_pattern] abbrev iAdmitsVerifier : Nat := 114
@[match_pattern] abbrev iCagedVerifier : Nat := 115
@[match_pattern] abbrev iRefines : Nat := 116
@[match_pattern] abbrev iPair : Nat := 117
@[match_pattern] abbrev iCarried : Nat := 118
@[match_pattern] abbrev iMigrates : Nat := 119
@[match_pattern] abbrev iClashAt : Nat := 120
@[match_pattern] abbrev iResigned : Nat := 121
@[match_pattern] abbrev iSeen : Nat := 122
@[match_pattern] abbrev iLanded : Nat := 123
@[match_pattern] abbrev iFollows : Nat := 124
@[match_pattern] abbrev iParetoEquiv : Nat := 125

/-! ## Declarations -/

local notation "Pi" => Expr.forallE
local notation "L" => Expr.lam
local notation "v" => Expr.bvar
local infixl:90 " ⬝ " => Expr.app

/-! The values of the definitions. -/

def absurdBody : Expr := .const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k iNatZero) ⬝ (k iNatSucc ⬝ (k iNatZero))
def eitherBody : Expr := L propS (L propS (Pi propS (Pi (Pi (v 2) (v 1)) (Pi (Pi (v 2) (v 2)) (v 2)))))
def memLBody : Expr := L (k iNat) (L (k iCode) (L (k iLbls) (.const iLblsRec [(.succ .zero)] ⬝ (L (k iLbls) propS) ⬝ (k iAbsurd) ⬝ (L (k iNat) (L (k
  iCode) (L (k iLbls) (L propS (k iEither ⬝ (k iAnd ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 6) ⬝ (v 3)) ⬝ (.const iEq [(.succ .zero)] ⬝ (k
  iCode) ⬝ (v 5) ⬝ (v 2))) ⬝ (v 0)))))) ⬝ (v 0))))
def withinBody : Expr := L (k iLbls) (L (k iLbls) (Pi (k iNat) (Pi (k iCode) (Pi (k iMemL ⬝ (v 1) ⬝ (v 0) ⬝ (v 3)) (k iMemL ⬝ (v 2) ⬝ (v 1) ⬝ (v
  3))))))
def ltBody : Expr := L (k iNat) (L (k iNat) (.const iExists [(.succ .zero)] ⬝ (k iNat) ⬝ (L (k iNat) (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k
  iNatSucc ⬝ (k iAdd ⬝ (v 2) ⬝ (v 0))) ⬝ (v 1)))))
def pow2Body : Expr := L (k iNat) (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat) (k iNat)) ⬝ (k iNatSucc ⬝ (k iNatZero)) ⬝ (L (k iNat) (L (k iNat) (k
  iAdd ⬝ (v 0) ⬝ (v 0)))) ⬝ (v 0))
def sixtyFourBody : Expr := k iNum ⬝ (k iBitsB0 ⬝ (k iBitsB0 ⬝ (k iBitsB0 ⬝ (k iBitsB0 ⬝ (k iBitsB0 ⬝ (k iBitsB0 ⬝ (k iBitsB1 ⬝ (k iBitsNil))))))))
def two64Body : Expr := k iPow2 ⬝ (k iSixtyFour)
def mulBody : Expr := L (k iNat) (L (k iNat) (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat) (k iNat)) ⬝ (k iNatZero) ⬝ (L (k iNat) (L (k iNat) (k
  iAdd ⬝ (v 0) ⬝ (v 3)))) ⬝ (v 0)))
def leBody : Expr := L (k iNat) (L (k iNat) (.const iExists [(.succ .zero)] ⬝ (k iNat) ⬝ (L (k iNat) (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k
  iAdd ⬝ (v 2) ⬝ (v 0)) ⬝ (v 1)))))
def arithBody : Expr := L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (k iAnd ⬝ (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iLt ⬝ (v 3 ⬝ (v 2)
  ⬝ (v 1) ⬝ (v 0)) ⬝ (k iTwo64))))) ⬝ (k iAnd ⬝ (Pi (k iNat) (Pi (k iNat) (Pi (k iLt ⬝ (v 1) ⬝ (k iTwo64)) (Pi (k iLt ⬝ (v 1) ⬝ (k iTwo64)) (.const
  iExists [(.succ .zero)] ⬝ (k iNat) ⬝ (L (k iNat) (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k iAdd ⬝ (v 5 ⬝ (k iNatZero) ⬝ (v 4) ⬝ (v 3)) ⬝ (k iMul
  ⬝ (v 0) ⬝ (k iTwo64))) ⬝ (k iAdd ⬝ (v 4) ⬝ (v 3))))))))) ⬝ (k iAnd ⬝ (Pi (k iNat) (Pi (k iNat) (Pi (k iLt ⬝ (v 1) ⬝ (k iTwo64)) (Pi (k iLt ⬝ (v 1)
  ⬝ (k iTwo64)) (Pi (k iLe ⬝ (v 2) ⬝ (v 3)) (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k iAdd ⬝ (v 5 ⬝ (k iNatSucc ⬝ (k iNatZero)) ⬝ (v 4) ⬝ (v 3)) ⬝
  (v 3)) ⬝ (v 4))))))) ⬝ (k iAnd ⬝ (Pi (k iNat) (Pi (k iNat) (Pi (k iLt ⬝ (v 1) ⬝ (k iTwo64)) (Pi (k iLt ⬝ (v 1) ⬝ (k iTwo64)) (.const iEq [(.succ
  .zero)] ⬝ (k iNat) ⬝ (k iAdd ⬝ (v 4 ⬝ (k iNatSucc ⬝ (k iNatSucc ⬝ (k iNatZero))) ⬝ (v 3) ⬝ (v 2)) ⬝ (k iMul ⬝ (v 4 ⬝ (k iNatSucc ⬝ (k iNatSucc ⬝
  (k iNatSucc ⬝ (k iNatZero)))) ⬝ (v 3) ⬝ (v 2)) ⬝ (k iTwo64))) ⬝ (k iMul ⬝ (v 3) ⬝ (v 2))))))) ⬝ (Pi (k iNat) (Pi (k iNat) (Pi (k iLt ⬝ (v 1) ⬝ (k
  iTwo64)) (Pi (k iLt ⬝ (v 1) ⬝ (k iTwo64)) (k iEither ⬝ (k iAnd ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 4 ⬝ (k iNatSucc ⬝ (k iNatSucc ⬝ (k
  iNatSucc ⬝ (k iNatSucc ⬝ (k iNatZero))))) ⬝ (v 3) ⬝ (v 2)) ⬝ (k iNatSucc ⬝ (k iNatZero))) ⬝ (k iLt ⬝ (v 3) ⬝ (v 2))) ⬝ (k iAnd ⬝ (.const iEq
  [(.succ .zero)] ⬝ (k iNat) ⬝ (v 4 ⬝ (k iNatSucc ⬝ (k iNatSucc ⬝ (k iNatSucc ⬝ (k iNatSucc ⬝ (k iNatZero))))) ⬝ (v 3) ⬝ (v 2)) ⬝ (k iNatZero)) ⬝ (k
  iLe ⬝ (v 2) ⬝ (v 3))))))))))))
def bitwiseBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (k iNat) (L (k iNat) (L (k iNat) (k iAnd ⬝ (.const iEq [(.succ .zero)] ⬝ (k
  iNat) ⬝ (v 3 ⬝ (k iNatZero) ⬝ (k iNatZero)) ⬝ (k iNatZero)) ⬝ (Pi (k iNat) (Pi (k iNat) (Pi (k iLt ⬝ (k iAdd ⬝ (v 1) ⬝ (v 1)) ⬝ (k iTwo64)) (Pi (k
  iLt ⬝ (k iAdd ⬝ (v 1) ⬝ (v 1)) ⬝ (k iTwo64)) (k iAnd ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 7 ⬝ (k iAdd ⬝ (v 3) ⬝ (v 3)) ⬝ (k iAdd ⬝ (v 2)
  ⬝ (v 2))) ⬝ (k iAdd ⬝ (v 7 ⬝ (v 3) ⬝ (v 2)) ⬝ (v 7 ⬝ (v 3) ⬝ (v 2)))) ⬝ (k iAnd ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 7 ⬝ (k iNatSucc ⬝ (k
  iAdd ⬝ (v 3) ⬝ (v 3))) ⬝ (k iAdd ⬝ (v 2) ⬝ (v 2))) ⬝ (k iAdd ⬝ (k iAdd ⬝ (v 7 ⬝ (v 3) ⬝ (v 2)) ⬝ (v 7 ⬝ (v 3) ⬝ (v 2))) ⬝ (v 6))) ⬝ (k iAnd ⬝
  (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 7 ⬝ (k iAdd ⬝ (v 3) ⬝ (v 3)) ⬝ (k iNatSucc ⬝ (k iAdd ⬝ (v 2) ⬝ (v 2)))) ⬝ (k iAdd ⬝ (k iAdd ⬝ (v 7 ⬝
  (v 3) ⬝ (v 2)) ⬝ (v 7 ⬝ (v 3) ⬝ (v 2))) ⬝ (v 5))) ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 7 ⬝ (k iNatSucc ⬝ (k iAdd ⬝ (v 3) ⬝ (v 3))) ⬝ (k
  iNatSucc ⬝ (k iAdd ⬝ (v 2) ⬝ (v 2)))) ⬝ (k iAdd ⬝ (k iAdd ⬝ (v 7 ⬝ (v 3) ⬝ (v 2)) ⬝ (v 7 ⬝ (v 3) ⬝ (v 2))) ⬝ (v 4))))))))))))))
def shiftsBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (k
  iAnd ⬝ (Pi (k iNat) (Pi (k iNat) (Pi (k iLt ⬝ (v 1) ⬝ (k iTwo64)) (Pi (k iLt ⬝ (v 1) ⬝ (k iSixtyFour)) (.const iExists [(.succ .zero)] ⬝ (k iNat)
  ⬝ (L (k iNat) (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k iAdd ⬝ (v 7 ⬝ (v 4) ⬝ (v 3)) ⬝ (k iMul ⬝ (v 0) ⬝ (k iTwo64))) ⬝ (k iMul ⬝ (v 4) ⬝ (k
  iPow2 ⬝ (v 3)))))))))) ⬝ (k iAnd ⬝ (Pi (k iNat) (Pi (k iNat) (Pi (k iLt ⬝ (v 1) ⬝ (k iTwo64)) (Pi (k iLt ⬝ (v 1) ⬝ (k iSixtyFour)) (.const iExists
  [(.succ .zero)] ⬝ (k iNat) ⬝ (L (k iNat) (k iAnd ⬝ (k iLt ⬝ (v 0) ⬝ (k iPow2 ⬝ (v 3))) ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k iAdd ⬝ (k
  iMul ⬝ (v 6 ⬝ (v 4) ⬝ (v 3)) ⬝ (k iPow2 ⬝ (v 3))) ⬝ (v 0)) ⬝ (v 4))))))))) ⬝ (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (Pi (k iLt ⬝ (v 2) ⬝ (k
  iTwo64)) (Pi (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k iAdd ⬝ (v 2) ⬝ (k iNatSucc ⬝ (v 1))) ⬝ (k iSixtyFour)) (.const iExists [(.succ .zero)] ⬝
  (k iNat) ⬝ (L (k iNat) (.const iExists [(.succ .zero)] ⬝ (k iNat) ⬝ (L (k iNat) (k iAnd ⬝ (k iLt ⬝ (v 0) ⬝ (k iPow2 ⬝ (k iNatSucc ⬝ (v 4)))) ⬝ (k
  iAnd ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k iAdd ⬝ (k iMul ⬝ (v 1) ⬝ (k iPow2 ⬝ (k iNatSucc ⬝ (v 4)))) ⬝ (v 0)) ⬝ (v 6)) ⬝ (.const iEq
  [(.succ .zero)] ⬝ (k iNat) ⬝ (v 7 ⬝ (v 6) ⬝ (v 5)) ⬝ (k iAdd ⬝ (k iMul ⬝ (v 0) ⬝ (k iPow2 ⬝ (v 5))) ⬝ (v 1))))))))))))))))))
def cyclicBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (k iNat) (Pi (k iNat) (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 2 ⬝ (v 1) ⬝ (k
  iAdd ⬝ (v 0) ⬝ (k iSixtyFour))) ⬝ (v 2 ⬝ (v 1) ⬝ (v 0)))))
def carrylessBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (k iNat)))
  (k iAnd ⬝ (Pi (k iNat) (k iAnd ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 2 ⬝ (v 0) ⬝ (k iNatZero)) ⬝ (k iNatZero)) ⬝ (.const iEq [(.succ
  .zero)] ⬝ (k iNat) ⬝ (v 1 ⬝ (v 0) ⬝ (k iNatZero)) ⬝ (k iNatZero)))) ⬝ (Pi (k iNat) (Pi (k iNat) (Pi (k iLt ⬝ (v 1) ⬝ (k iTwo64)) (Pi (k iLt ⬝ (k
  iAdd ⬝ (v 1) ⬝ (v 1)) ⬝ (k iTwo64)) (k iAnd ⬝ (.const iExists [(.succ .zero)] ⬝ (k iNat) ⬝ (L (k iNat) (k iAnd ⬝ (.const iEq [(.succ .zero)] ⬝ (k
  iNat) ⬝ (k iAdd ⬝ (v 6 ⬝ (v 4) ⬝ (k iAdd ⬝ (v 3) ⬝ (v 3))) ⬝ (k iMul ⬝ (v 0) ⬝ (k iTwo64))) ⬝ (k iAdd ⬝ (v 6 ⬝ (v 4) ⬝ (v 3)) ⬝ (v 6 ⬝ (v 4) ⬝ (v
  3)))) ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 5 ⬝ (v 4) ⬝ (k iAdd ⬝ (v 3) ⬝ (v 3))) ⬝ (k iAdd ⬝ (k iAdd ⬝ (v 5 ⬝ (v 4) ⬝ (v 3)) ⬝ (v 5 ⬝ (v
  4) ⬝ (v 3))) ⬝ (v 0)))))) ⬝ (k iAnd ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 5 ⬝ (v 3) ⬝ (k iNatSucc ⬝ (k iAdd ⬝ (v 2) ⬝ (v 2)))) ⬝ (v 6 ⬝ (v
  5 ⬝ (v 3) ⬝ (k iAdd ⬝ (v 2) ⬝ (v 2))) ⬝ (v 3))) ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 4 ⬝ (v 3) ⬝ (k iNatSucc ⬝ (k iAdd ⬝ (v 2) ⬝ (v 2))))
  ⬝ (v 4 ⬝ (v 3) ⬝ (k iAdd ⬝ (v 2) ⬝ (v 2)))))))))))))
def lawfulBody : Expr := L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (k iAnd ⬝ (k iArith ⬝ (v 0)) ⬝ (k iAnd ⬝ (k iBitwise ⬝ (v 0 ⬝ (k iNum
  ⬝ (k iBitsB1 ⬝ (k iBitsB0 ⬝ (k iBitsB1 ⬝ (k iBitsNil)))))) ⬝ (k iNatSucc ⬝ (k iNatZero)) ⬝ (k iNatSucc ⬝ (k iNatZero)) ⬝ (k iNatZero)) ⬝ (k iAnd ⬝
  (k iBitwise ⬝ (v 0 ⬝ (k iNum ⬝ (k iBitsB0 ⬝ (k iBitsB1 ⬝ (k iBitsB1 ⬝ (k iBitsNil)))))) ⬝ (k iNatZero) ⬝ (k iNatZero) ⬝ (k iNatSucc ⬝ (k
  iNatZero))) ⬝ (k iAnd ⬝ (k iBitwise ⬝ (v 0 ⬝ (k iNum ⬝ (k iBitsB1 ⬝ (k iBitsB1 ⬝ (k iBitsB1 ⬝ (k iBitsNil)))))) ⬝ (k iNatSucc ⬝ (k iNatZero)) ⬝ (k
  iNatSucc ⬝ (k iNatZero)) ⬝ (k iNatSucc ⬝ (k iNatZero))) ⬝ (k iAnd ⬝ (k iShifts ⬝ (v 0 ⬝ (k iNum ⬝ (k iBitsB0 ⬝ (k iBitsB0 ⬝ (k iBitsB0 ⬝ (k
  iBitsB1 ⬝ (k iBitsNil))))))) ⬝ (v 0 ⬝ (k iNum ⬝ (k iBitsB1 ⬝ (k iBitsB0 ⬝ (k iBitsB0 ⬝ (k iBitsB1 ⬝ (k iBitsNil))))))) ⬝ (v 0 ⬝ (k iNum ⬝ (k
  iBitsB0 ⬝ (k iBitsB0 ⬝ (k iBitsB1 ⬝ (k iBitsB1 ⬝ (k iBitsNil)))))))) ⬝ (k iAnd ⬝ (k iCyclic ⬝ (v 0 ⬝ (k iNum ⬝ (k iBitsB0 ⬝ (k iBitsB0 ⬝ (k
  iBitsB0 ⬝ (k iBitsB1 ⬝ (k iBitsNil)))))))) ⬝ (k iAnd ⬝ (k iCyclic ⬝ (v 0 ⬝ (k iNum ⬝ (k iBitsB1 ⬝ (k iBitsB0 ⬝ (k iBitsB0 ⬝ (k iBitsB1 ⬝ (k
  iBitsNil)))))))) ⬝ (k iAnd ⬝ (k iCyclic ⬝ (v 0 ⬝ (k iNum ⬝ (k iBitsB0 ⬝ (k iBitsB0 ⬝ (k iBitsB1 ⬝ (k iBitsB1 ⬝ (k iBitsNil)))))))) ⬝ (k iCarryless
  ⬝ (v 0 ⬝ (k iNum ⬝ (k iBitsB1 ⬝ (k iBitsB0 ⬝ (k iBitsB1 ⬝ (k iBitsNil)))))) ⬝ (v 0 ⬝ (k iNum ⬝ (k iBitsB0 ⬝ (k iBitsB1 ⬝ (k iBitsB0 ⬝ (k iBitsB1 ⬝
  (k iBitsNil))))))) ⬝ (v 0 ⬝ (k iNum ⬝ (k iBitsB1 ⬝ (k iBitsB1 ⬝ (k iBitsB0 ⬝ (k iBitsB1 ⬝ (k iBitsNil))))))))))))))))
def pushTBody : Expr := L (Pi (k iNat) (k iNat)) (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (k iNat) (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat)
  (Pi (k iNat) (k iNat))) ⬝ (v 2) ⬝ (L (k iNat) (L (Pi (k iNat) (k iNat)) (v 3 ⬝ (v 1)))) ⬝ (v 0))))
def tapesBody : Expr := L (Pi (k iNat) (k iNat)) (L (Pi (k iNat) (k iNat)) (L (Pi (k iNat) (k iNat)) (L (Pi (k iNat) (k iNat)) (L (Pi (k iNat) (k
  iNat)) (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iPushT ⬝ (v 5) ⬝ (k iPushT ⬝ (v 4) ⬝ (k iPushT ⬝ (v 3) ⬝ (k iPushT ⬝ (v 2) ⬝ (k iPushT ⬝ (v 1) ⬝
  (v 0)))))))))))
def zerosBody : Expr := L (k iNat) (k iNatZero)
def noMsgsBody : Expr := L (k iNat) (k iZeros)
def singleBody : Expr := L (Pi (k iNat) (k iNat)) (k iPushT ⬝ (v 0) ⬝ (k iNoMsgs))
def valBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat) (Pi
  (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L
  (k iTm) (.const iTmRec [(.succ .zero)] ⬝ (L (k iTm) (Pi (Pi (k iNat) (k iNat)) (k iNat))) ⬝ (L (k iBits) (L (Pi (k iNat) (k iNat)) (k iNum ⬝ (v
  1)))) ⬝ (L (k iNat) (L (Pi (k iNat) (k iNat)) (v 0 ⬝ (v 1)))) ⬝ (L (k iTm) (L (k iTm) (L (Pi (Pi (k iNat) (k iNat)) (k iNat)) (L (Pi (Pi (k iNat)
  (k iNat)) (k iNat)) (L (Pi (k iNat) (k iNat)) (v 6 ⬝ (v 2 ⬝ (v 0)) ⬝ (v 1 ⬝ (v 0)))))))) ⬝ (L (k iTm) (L (k iTm) (L (Pi (Pi (k iNat) (k iNat)) (k
  iNat)) (L (Pi (Pi (k iNat) (k iNat)) (k iNat)) (L (Pi (k iNat) (k iNat)) (v 10 ⬝ (v 2 ⬝ (v 0)) ⬝ (v 1 ⬝ (v 0)))))))) ⬝ (L (k iTm) (L (k iTm) (L
  (Pi (Pi (k iNat) (k iNat)) (k iNat)) (L (Pi (Pi (k iNat) (k iNat)) (k iNat)) (L (Pi (k iNat) (k iNat)) (k iAdd ⬝ (v 2 ⬝ (v 0)) ⬝ (v 1 ⬝ (v
  0)))))))) ⬝ (L (k iTm) (L (k iTm) (L (Pi (Pi (k iNat) (k iNat)) (k iNat)) (L (Pi (Pi (k iNat) (k iNat)) (k iNat)) (L (Pi (k iNat) (k iNat)) (k
  iMul ⬝ (v 2 ⬝ (v 0)) ⬝ (v 1 ⬝ (v 0)))))))) ⬝ (L (k iBits) (L (k iTm) (L (k iTm) (L (Pi (Pi (k iNat) (k iNat)) (k iNat)) (L (Pi (Pi (k iNat) (k
  iNat)) (k iNat)) (L (Pi (k iNat) (k iNat)) (v 10 ⬝ (k iNum ⬝ (v 5)) ⬝ (v 2 ⬝ (v 0)) ⬝ (v 1 ⬝ (v 0))))))))) ⬝ (L (k iTm) (L (k iTm) (L (k iTm) (L
  (k iTm) (L (Pi (Pi (k iNat) (k iNat)) (k iNat)) (L (Pi (Pi (k iNat) (k iNat)) (k iNat)) (L (Pi (Pi (k iNat) (k iNat)) (k iNat)) (L (Pi (Pi (k
  iNat) (k iNat)) (k iNat)) (L (Pi (k iNat) (k iNat)) (v 12 ⬝ (v 4 ⬝ (v 0)) ⬝ (v 3 ⬝ (v 0)) ⬝ (v 2 ⬝ (v 0)) ⬝ (v 1 ⬝ (v 0)))))))))))) ⬝ (L (k iNat)
  (L (Pi (k iNat) (k iNat)) (v 4 ⬝ (v 1) ⬝ (v 3)))) ⬝ (v 0)))))))
def satBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat) (Pi
  (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L
  (k iFm) (.const iFmRec [(.succ .zero)] ⬝ (L (k iFm) (Pi (Pi (k iNat) (k iNat)) propS)) ⬝ (L (Pi (k iNat) (k iNat)) (k iTrue)) ⬝ (L (k iTm) (L (k
  iTm) (L (Pi (k iNat) (k iNat)) (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k iVal ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 2) ⬝ (v 0)) ⬝ (k iVal
  ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 1) ⬝ (v 0)))))) ⬝ (L (k iFm) (L (k iFm) (L (Pi (Pi (k iNat) (k iNat)) propS) (L (Pi (Pi (k iNat) (k
  iNat)) propS) (L (Pi (k iNat) (k iNat)) (k iAnd ⬝ (v 2 ⬝ (v 0)) ⬝ (v 1 ⬝ (v 0)))))))) ⬝ (L (k iFm) (L (k iFm) (L (Pi (Pi (k iNat) (k iNat)) propS)
  (L (Pi (Pi (k iNat) (k iNat)) propS) (L (Pi (k iNat) (k iNat)) (k iEither ⬝ (v 2 ⬝ (v 0)) ⬝ (v 1 ⬝ (v 0)))))))) ⬝ (v 0)))))))
def pushBody : Expr := L (k iNat) (L (Pi (k iNat) (k iNat)) (L (k iNat) (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat) (k iNat)) ⬝ (v 2) ⬝ (L (k
  iNat) (L (k iNat) (v 3 ⬝ (v 1)))) ⬝ (v 0))))
def execBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat) (Pi
  (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L
  (k iCode) (.const iCodeRec [(.succ .zero)] ⬝ (L (k iCode) (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat) (k iNat)))) ⬝ (L (k iTm) (L (Pi (k iNat) (k
  iNat)) (k iPush ⬝ (k iVal ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 1) ⬝ (v 0)) ⬝ (v 0)))) ⬝ (L (k iFm) (L (Pi (k iNat) (k iNat)) (v 0))) ⬝ (L
  (k iCode) (L (k iCode) (L (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat) (k iNat))) (L (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat) (k iNat))) (L (Pi (k iNat)
  (k iNat)) (v 1 ⬝ (v 2 ⬝ (v 0)))))))) ⬝ (L (k iBits) (L (k iCode) (L (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (k iNat))
  (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat) (Pi (k iNat) (k iNat))) ⬝ (v 0) ⬝ (L (k iNat) (L (Pi (k iNat) (k iNat)) (v 3 ⬝ (v 0)))) ⬝ (k iNum ⬝
  (v 3))))))) ⬝ (v 0)))))))
def runBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat) (Pi
  (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L
  (k iCode) (.const iCodeRec [(.succ .zero)] ⬝ (L (k iCode) (Pi (Pi (k iNat) (k iNat)) propS)) ⬝ (L (k iTm) (L (Pi (k iNat) (k iNat)) (k iTrue))) ⬝
  (L (k iFm) (L (Pi (k iNat) (k iNat)) (k iSat ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 1) ⬝ (v 0)))) ⬝ (L (k iCode) (L (k iCode) (L (Pi (Pi (k
  iNat) (k iNat)) propS) (L (Pi (Pi (k iNat) (k iNat)) propS) (L (Pi (k iNat) (k iNat)) (k iAnd ⬝ (v 2 ⬝ (v 0)) ⬝ (v 1 ⬝ (k iExec ⬝ (v 10) ⬝ (v 9) ⬝
  (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 4) ⬝ (v 0))))))))) ⬝ (L (k iBits) (L (k iCode) (L (Pi (Pi (k iNat) (k iNat)) propS) (L (Pi (k iNat) (k iNat)) (.const
  iNatRec [(.succ .zero)] ⬝ (L (k iNat) (Pi (Pi (k iNat) (k iNat)) propS)) ⬝ (L (Pi (k iNat) (k iNat)) (k iTrue)) ⬝ (L (k iNat) (L (Pi (Pi (k iNat)
  (k iNat)) propS) (L (Pi (k iNat) (k iNat)) (k iAnd ⬝ (v 4 ⬝ (v 0)) ⬝ (v 1 ⬝ (k iExec ⬝ (v 12) ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 5) ⬝ (v
  0))))))) ⬝ (k iNum ⬝ (v 3)) ⬝ (v 0)))))) ⬝ (v 0)))))))
def accBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat) (Pi
  (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (k iCode) (L (Pi (k iNat) (k iNat)) (L
  (Pi (k iNat) (k iNat)) (L (Pi (k iNat) (k iNat)) (L (Pi (k iNat) (k iNat)) (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (k iNat)) (k
  iRun ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (k iTapes ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 0) ⬝ (v 1)) ⬝ (v 6) ⬝ (k iZeros))))))))))))
def extOkBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat)
  (Pi (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (Pi (k iNat) (k iNat)) (L (k iNat)
  (L (k iCode) (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) (k iAnd ⬝ (Pi (Pi (k iNat) (k iNat)) (Pi (.const iEq
  [(.succ .zero)] ⬝ (k iNat) ⬝ (v 7 ⬝ (v 5) ⬝ (k iTapes ⬝ (v 6) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1) ⬝ (k iZeros) ⬝ (k iSingle ⬝ (v 0)))) ⬝ (k iNatSucc ⬝ (k
  iNatZero))) (.const iExists [(.succ .zero)] ⬝ (Pi (k iNat) (k iNat)) ⬝ (L (Pi (k iNat) (k iNat)) (k iAcc ⬝ (v 12) ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v
  6) ⬝ (v 8) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (k iSingle ⬝ (v 0)) ⬝ (k iZeros)))))) ⬝ (Pi (Pi (k iNat) (k iNat)) (Pi (k iAcc ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v
  7) ⬝ (v 4) ⬝ (v 6) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1) ⬝ (k iSingle ⬝ (v 0)) ⬝ (k iZeros)) (.const iExists [(.succ .zero)] ⬝ (Pi (k iNat) (k iNat)) ⬝ (L (Pi
  (k iNat) (k iNat)) (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 9 ⬝ (v 7) ⬝ (k iTapes ⬝ (v 8) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (k iZeros) ⬝ (k iSingle ⬝
  (v 0)))) ⬝ (k iNatSucc ⬝ (k iNatZero)))))))))))))))))
def holdsBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat)
  (Pi (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (Pi (k iNat) (k iNat)) (L (k iLbls)
  (.const iLblsRec [(.succ .zero)] ⬝ (L (k iLbls) propS) ⬝ (k iTrue) ⬝ (L (k iNat) (L (k iCode) (L (k iLbls) (L propS (k iAnd ⬝ (k iExtOk ⬝ (v 9) ⬝
  (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 3) ⬝ (v 2)) ⬝ (v 0)))))) ⬝ (v 0)))))))
def tabBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat) (Pi
  (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L
  (k iTms) (.const iTmsRec [(.succ .zero)] ⬝ (L (k iTms) (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat) (k iNat)))) ⬝ (L (Pi (k iNat) (k iNat)) (k iZeros))
  ⬝ (L (k iTm) (L (k iTms) (L (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (k iNat)) (k iPush ⬝ (k iVal ⬝ (v 9) ⬝ (v 8) ⬝ (v
  7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 3) ⬝ (v 0)) ⬝ (v 1 ⬝ (v 0))))))) ⬝ (v 0)))))))
def ownBody : Expr := L (Pi (k iNat) (k iNat)) (L (k iNat) (v 1))
def lookBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat) (Pi
  (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (k iTms) (L (Pi (k iNat) (k iNat)) (k
  iTab ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (k iOwn ⬝ (v 0)) ⬝ (v 1) ⬝ (k iZeros)))))))
def invHoldsBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat)
  (Pi (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (k iFm) (L (Pi (k iNat) (k iNat)) (k
  iSat ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (k iOwn ⬝ (v 0)) ⬝ (v 1) ⬝ (k iZeros)))))))
def distinctBody : Expr := L (Pi (k iNat) (k iNat)) (L (k iNat) (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (Pi (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝
  (k iAdd ⬝ (k iAdd ⬝ (v 2) ⬝ (k iNatSucc ⬝ (v 1))) ⬝ (v 0)) ⬝ (v 3)) (Pi (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 5 ⬝ (v 3)) ⬝ (v 5 ⬝ (k iAdd ⬝
  (v 3) ⬝ (k iNatSucc ⬝ (v 2))))) (k iAbsurd)))))))
def soundBody : Expr := L (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (k iNat)) propS)) (L (k iNat) (L propS (L (k iNat) (.const
  iNatRec [(.succ .zero)] ⬝ (L (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (k iNat)) propS))) ⬝ (L (Pi (k iNat) (Pi (k iNat)
  (k iNat))) (L (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) (Pi (v 6 ⬝ (k iPushT ⬝ (v 0) ⬝ (v 2)) ⬝ (v 1)) (v 5))))) ⬝ (L (k iNat) (L (Pi (Pi
  (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (k iNat)) propS)) (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (k iNat)) (Pi (Pi (k
  iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) (Pi (k iDistinct ⬝ (v 0) ⬝ (v 8)) (.const iExists [(.succ .zero)] ⬝ (k iNat) ⬝ (L (k iNat) (.const
  iExists [(.succ .zero)] ⬝ (k iNat) ⬝ (L (k iNat) (k iAnd ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k iAdd ⬝ (v 1) ⬝ (v 0)) ⬝ (v 11)) ⬝ (v 7 ⬝ (k
  iPushT ⬝ (v 4) ⬝ (v 6)) ⬝ (k iPush ⬝ (v 3 ⬝ (v 1)) ⬝ (v 5))))))))))))))) ⬝ (v 0)))))
def headBody : Expr := L (k iNat) (L (k iNat) (L (k iNat) (k iPush ⬝ (v 2) ⬝ (k iPush ⬝ (v 1) ⬝ (k iPush ⬝ (v 0) ⬝ (k iZeros))))))
def rootBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat) (Pi
  (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (k iTm) (L (Pi (k iNat) (k iNat)) (k
  iVal ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (k iOwn ⬝ (v 0)) ⬝ (v 1) ⬝ (k iZeros)))))))
def signedBody : Expr := L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat))))) (L (k iNat) (L (k iNat) (.const iExists [(.succ .zero)]
  ⬝ (k iNat) ⬝ (L (k iNat) (.const iExists [(.succ .zero)] ⬝ (k iNat) ⬝ (L (k iNat) (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 4 ⬝ (v 3) ⬝ (v 2) ⬝
  (v 1) ⬝ (v 0)) ⬝ (k iNatSucc ⬝ (k iNatZero)))))))))
def kindAtBody : Expr := L (k iPorts) (.const iPortsRec [(.succ .zero)] ⬝ (L (k iPorts) (Pi (k iNat) (k iNat))) ⬝ (k iZeros) ⬝ (L (k iNat) (L (k
  iBits) (L (k iPorts) (L (Pi (k iNat) (k iNat)) (k iPush ⬝ (v 3) ⬝ (v 0)))))) ⬝ (v 0))
def noneOutBody : Expr := L (k iPorts) (L (Pi (k iNat) (k iNat)) (Pi (k iNat) (Pi (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k iKindAt ⬝ (v 2) ⬝ (v
  0)) ⬝ (k iNatSucc ⬝ (k iNatZero))) (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 2 ⬝ (v 1)) ⬝ (k iNatZero)))))
def floorAtBody : Expr := L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat))))) (L (k iPorts) (L (Pi (k iNat) (k iNat)) (L (k iNat) (L
  (k iNat) (L (k iNat) (L (k iNat) (L (k iNat) (L (k iNat) (L (k iNat) (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat) propS) ⬝ (k iTrue) ⬝ (L (k
  iNat) (L propS (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat) propS) ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k iAdd ⬝ (v 5) ⬝ (v 3)) ⬝ (k iAdd
  ⬝ (v 4) ⬝ (v 2))) ⬝ (L (k iNat) (L propS (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat) propS) ⬝ (k iEither ⬝ (k iAnd ⬝ (.const iEq [(.succ .zero)]
  ⬝ (k iNat) ⬝ (v 4) ⬝ (k iNatZero)) ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 6) ⬝ (v 7))) ⬝ (k iSigned ⬝ (v 13) ⬝ (v 7) ⬝ (v 10))) ⬝ (L (k
  iNat) (L propS (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat) propS) ⬝ (k iEither ⬝ (k iAnd ⬝ (k iNoneOut ⬝ (v 14) ⬝ (v 13)) ⬝ (.const iEq [(.succ
  .zero)] ⬝ (k iNat) ⬝ (v 8) ⬝ (v 9))) ⬝ (k iSigned ⬝ (v 15) ⬝ (v 9) ⬝ (v 12))) ⬝ (L (k iNat) (L propS (k iAnd ⬝ (.const iEq [(.succ .zero)] ⬝ (k
  iNat) ⬝ (v 10) ⬝ (k iAdd ⬝ (v 11) ⬝ (v 8))) ⬝ (.const iExists [(.succ .zero)] ⬝ (k iNat) ⬝ (L (k iNat) (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k
  iAdd ⬝ (v 9) ⬝ (v 0)) ⬝ (v 14))))))) ⬝ (v 1)))) ⬝ (v 1)))) ⬝ (v 1)))) ⬝ (v 4)))))))))))
def capAtBody : Expr := L (k iPorts) (.const iPortsRec [(.succ .zero)] ⬝ (L (k iPorts) (Pi (k iNat) (k iNat))) ⬝ (k iZeros) ⬝ (L (k iNat) (L (k
  iBits) (L (k iPorts) (L (Pi (k iNat) (k iNat)) (k iPush ⬝ (k iNum ⬝ (v 2)) ⬝ (v 0)))))) ⬝ (v 0))
def floorBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat)
  (Pi (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (k iPorts) (L (k iTms) (L (k iNat)
  (L (Pi (k iNat) (k iNat)) (L (Pi (k iNat) (k iNat)) (L (Pi (k iNat) (k iNat)) (L (Pi (k iNat) (k iNat)) (Pi (k iNat) (k iFloorAt ⬝ (v 9) ⬝ (v 7) ⬝
  (v 1) ⬝ (v 5) ⬝ (k iCapAt ⬝ (v 7) ⬝ (v 0)) ⬝ (k iKindAt ⬝ (v 7) ⬝ (v 0)) ⬝ (k iLook ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 6) ⬝ (v 4) ⬝ (v 0)) ⬝
  (k iLook ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 6) ⬝ (v 3) ⬝ (v 0)) ⬝ (v 2 ⬝ (v 0)) ⬝ (v 1 ⬝ (v 0))))))))))))))
def shiftBody : Expr := L (Pi (k iNat) (k iNat)) (L (k iNat) (v 1 ⬝ (k iNatSucc ⬝ (v 0))))
def flowsBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (k iPorts) (.const iPortsRec [(.succ .zero)] ⬝ (L (k iPorts) (Pi (Pi (k iNat) (k
  iNat)) (Pi (Pi (k iNat) (k iNat)) (k iNat)))) ⬝ (L (Pi (k iNat) (k iNat)) (L (Pi (k iNat) (k iNat)) (k iNatZero))) ⬝ (L (k iNat) (L (k iBits) (L
  (k iPorts) (L (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) (k iNat))) (L (Pi (k iNat) (k iNat)) (L (Pi (k iNat) (k iNat)) (v 7 ⬝ (v 1 ⬝
  (k iNatZero)) ⬝ (v 7 ⬝ (v 0 ⬝ (k iNatZero)) ⬝ (v 2 ⬝ (k iShift ⬝ (v 1)) ⬝ (k iShift ⬝ (v 0))))))))))) ⬝ (v 0)))
def digBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (k iPorts) (L (k iNat) (L (k iNat) (L (k iNat) (L (Pi (k iNat) (k iNat)) (L (Pi (k
  iNat) (k iNat)) (v 6 ⬝ (v 4) ⬝ (v 6 ⬝ (v 3) ⬝ (v 6 ⬝ (v 2) ⬝ (k iFlows ⬝ (v 6) ⬝ (v 5) ⬝ (v 1) ⬝ (v 0)))))))))))
def keptBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat) (Pi
  (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (k iPorts) (L (k iTm) (L (k iTms) (L (k
  iFm) (L (Pi (k iNat) (k iNat)) (L (k iNat) (L (k iNat) (L (Pi (k iNat) (k iNat)) (L (Pi (k iNat) (k iNat)) (.const iExists [(.succ .zero)] ⬝ (Pi
  (k iNat) (k iNat)) ⬝ (L (Pi (k iNat) (k iNat)) (k iAnd ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 4) ⬝ (k iRoot ⬝ (v 13) ⬝ (v 12) ⬝ (v 11) ⬝ (v
  10) ⬝ (v 8) ⬝ (v 0))) ⬝ (k iAnd ⬝ (k iFloor ⬝ (v 13) ⬝ (v 12) ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 7) ⬝ (k iDig ⬝ (v 13) ⬝ (v 9) ⬝ (v 3) ⬝ (k iRoot ⬝ (v
  13) ⬝ (v 12) ⬝ (v 11) ⬝ (v 10) ⬝ (v 8) ⬝ (v 5)) ⬝ (v 4) ⬝ (v 2) ⬝ (v 1)) ⬝ (v 5) ⬝ (v 0) ⬝ (v 2) ⬝ (v 1)) ⬝ (k iInvHolds ⬝ (v 13) ⬝ (v 12) ⬝ (v
  11) ⬝ (v 10) ⬝ (v 6) ⬝ (v 0))))))))))))))))))
def clashBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat)
  (Pi (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (k iTm) (L (Pi (k iNat) (k iNat))
  (.const iTmRec [(.succ .zero)] ⬝ (L (k iTm) propS) ⬝ (L (k iBits) (k iAbsurd)) ⬝ (L (k iNat) (k iAbsurd)) ⬝ (L (k iTm) (L (k iTm) (L propS (L
  propS (k iEither ⬝ (v 1) ⬝ (v 0)))))) ⬝ (L (k iTm) (L (k iTm) (L propS (L propS (k iEither ⬝ (v 1) ⬝ (k iEither ⬝ (v 0) ⬝ (.const iExists [(.succ
  .zero)] ⬝ (k iNat) ⬝ (L (k iNat) (.const iExists [(.succ .zero)] ⬝ (k iNat) ⬝ (L (k iNat) (k iAnd ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 11
  ⬝ (k iVal ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (k iOwn ⬝ (v 6)) ⬝ (v 5) ⬝ (k iZeros)) ⬝ (k iVal ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (k iOwn ⬝ (v
  6)) ⬝ (v 4) ⬝ (k iZeros))) ⬝ (v 11 ⬝ (v 1) ⬝ (v 0))) ⬝ (Pi (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k iVal ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (k
  iOwn ⬝ (v 6)) ⬝ (v 5) ⬝ (k iZeros)) ⬝ (v 1)) (Pi (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k iVal ⬝ (v 12) ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (k iOwn ⬝
  (v 7)) ⬝ (v 5) ⬝ (k iZeros)) ⬝ (v 1)) (k iAbsurd)))))))))))))) ⬝ (L (k iTm) (L (k iTm) (L propS (L propS (k iEither ⬝ (v 1) ⬝ (v 0)))))) ⬝ (L (k
  iTm) (L (k iTm) (L propS (L propS (k iEither ⬝ (v 1) ⬝ (v 0)))))) ⬝ (L (k iBits) (L (k iTm) (L (k iTm) (L propS (L propS (k iEither ⬝ (v 1) ⬝ (v
  0))))))) ⬝ (L (k iTm) (L (k iTm) (L (k iTm) (L (k iTm) (L propS (L propS (L propS (L propS (k iEither ⬝ (v 3) ⬝ (k iEither ⬝ (v 2) ⬝ (k iEither ⬝
  (v 1) ⬝ (v 0)))))))))))) ⬝ (L (k iNat) (k iAbsurd)) ⬝ (v 1)))))))
def cageBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat) (Pi
  (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (k iPorts) (L (k iCode) (L (Pi (k iNat)
  (k iNat)) (L (k iNat) (L (k iNat) (L (k iTm) (L (k iTms) (L (k iFm) (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat) (Pi (k iNat) (Pi (Pi (k iNat) (k
  iNat)) (Pi (Pi (k iNat) (k iNat)) (Pi (k iInvHolds ⬝ (v 16) ⬝ (v 15) ⬝ (v 14) ⬝ (v 13) ⬝ (v 5) ⬝ (v 4)) (k iSound ⬝ (L (Pi (k iNat) (Pi (k iNat)
  (k iNat))) (L (Pi (k iNat) (k iNat)) (k iAcc ⬝ (v 19) ⬝ (v 18) ⬝ (v 17) ⬝ (v 16) ⬝ (v 14) ⬝ (v 13) ⬝ (k iHead ⬝ (k iRoot ⬝ (v 19) ⬝ (v 18) ⬝ (v
  17) ⬝ (v 16) ⬝ (v 10) ⬝ (v 7)) ⬝ (v 6) ⬝ (v 5)) ⬝ (v 4) ⬝ (v 3) ⬝ (v 1) ⬝ (v 0)))) ⬝ (v 9) ⬝ (k iEither ⬝ (k iKept ⬝ (v 17) ⬝ (v 16) ⬝ (v 15) ⬝ (v
  14) ⬝ (v 13) ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1)) ⬝ (k iClash ⬝ (v 17) ⬝ (v 16) ⬝ (v 15) ⬝ (v 14) ⬝ (v 8) ⬝ (v 5))) ⬝
  (v 10) ⬝ (k iNoMsgs) ⬝ (k iZeros)))))))))))))))))))
def leavesBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat)
  (Pi (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (k iPorts) (L (k iNat) (L (k iTms)
  (L (Pi (k iNat) (k iNat)) (L (Pi (k iNat) (k iNat)) (L (Pi (k iNat) (k iNat)) (Pi (k iNat) (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat) propS) ⬝
  (k iTrue) ⬝ (L (k iNat) (L propS (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat) propS) ⬝ (k iAnd ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 4 ⬝
  (v 2)) ⬝ (k iNatZero)) ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 3 ⬝ (v 2)) ⬝ (k iLook ⬝ (v 12) ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 6) ⬝ (v 5) ⬝ (v
  2)))) ⬝ (L (k iNat) (L propS (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat) propS) ⬝ (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat) propS) ⬝ (k
  iTrue) ⬝ (L (k iNat) (L propS (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 7 ⬝ (v 6)) ⬝ (k iNatZero)))) ⬝ (v 9)) ⬝ (L (k iNat) (L propS (.const
  iNatRec [(.succ .zero)] ⬝ (L (k iNat) propS) ⬝ (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat) propS) ⬝ (k iTrue) ⬝ (L (k iNat) (L propS (.const iEq
  [(.succ .zero)] ⬝ (k iNat) ⬝ (v 9 ⬝ (v 8)) ⬝ (k iNatZero)))) ⬝ (v 11)) ⬝ (L (k iNat) (L propS (.const iExists [(.succ .zero)] ⬝ (k iNat) ⬝ (L (k
  iNat) (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 10 ⬝ (v 9)) ⬝ (k iNatSucc ⬝ (v 0))))))) ⬝ (v 1)))) ⬝ (v 1)))) ⬝ (v 1)))) ⬝ (k iKindAt ⬝ (v 6) ⬝
  (v 0)))))))))))))
def authdBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat)
  (Pi (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (k iPorts) (L (k iNat) (L (k iTms)
  (L (k iNat) (L (Pi (k iNat) (k iNat)) (Pi (k iNat) (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat) propS) ⬝ (k iTrue) ⬝ (L (k iNat) (L propS (.const
  iNatRec [(.succ .zero)] ⬝ (L (k iNat) propS) ⬝ (k iTrue) ⬝ (L (k iNat) (L propS (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat) propS) ⬝ (.const
  iNatRec [(.succ .zero)] ⬝ (L (k iNat) propS) ⬝ (k iSigned ⬝ (v 11) ⬝ (k iLook ⬝ (v 13) ⬝ (v 12) ⬝ (v 11) ⬝ (v 10) ⬝ (v 7) ⬝ (v 5) ⬝ (v 4)) ⬝ (v
  6)) ⬝ (L (k iNat) (L propS (k iTrue))) ⬝ (v 8)) ⬝ (L (k iNat) (L propS (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat) propS) ⬝ (.const iNatRec
  [(.succ .zero)] ⬝ (L (k iNat) propS) ⬝ (k iSigned ⬝ (v 13) ⬝ (k iLook ⬝ (v 15) ⬝ (v 14) ⬝ (v 13) ⬝ (v 12) ⬝ (v 9) ⬝ (v 7) ⬝ (v 6)) ⬝ (v 8)) ⬝ (L
  (k iNat) (L propS (k iTrue))) ⬝ (v 10)) ⬝ (L (k iNat) (L propS (k iTrue))) ⬝ (v 1)))) ⬝ (v 1)))) ⬝ (v 1)))) ⬝ (k iKindAt ⬝ (v 5) ⬝ (v
  0))))))))))))
def winsBody : Expr := L (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (k iNat)) propS)) (L (k iNat) (.const iNatRec [(.succ .zero)] ⬝
  (L (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (k iNat)) propS))) ⬝ (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat)
  (k iNat)) (.const iExists [(.succ .zero)] ⬝ (Pi (k iNat) (k iNat)) ⬝ (L (Pi (k iNat) (k iNat)) (v 4 ⬝ (k iPushT ⬝ (v 0) ⬝ (v 2)) ⬝ (v 1)))))) ⬝ (L
  (k iNat) (L (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (k iNat)) propS)) (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (k
  iNat)) (.const iExists [(.succ .zero)] ⬝ (Pi (k iNat) (k iNat)) ⬝ (L (Pi (k iNat) (k iNat)) (Pi (k iNat) (v 4 ⬝ (k iPushT ⬝ (v 1) ⬝ (v 3)) ⬝ (k
  iPush ⬝ (v 0) ⬝ (v 2)))))))))) ⬝ (v 0)))
def fireExitBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat)
  (Pi (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (k iPorts) (L (k iNat) (L (k iCode)
  (L (Pi (k iNat) (k iNat)) (L (k iNat) (L (k iTm) (L (k iTms) (L (k iFm) (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat) (Pi (k iInvHolds ⬝ (v 13) ⬝ (v 12)
  ⬝ (v 11) ⬝ (v 10) ⬝ (v 2) ⬝ (v 1)) (.const iExists [(.succ .zero)] ⬝ (Pi (k iNat) (k iNat)) ⬝ (L (Pi (k iNat) (k iNat)) (.const iExists [(.succ
  .zero)] ⬝ (Pi (k iNat) (k iNat)) ⬝ (L (Pi (k iNat) (k iNat)) (.const iExists [(.succ .zero)] ⬝ (k iNat) ⬝ (L (k iNat) (k iAnd ⬝ (k iLeaves ⬝ (v
  17) ⬝ (v 16) ⬝ (v 15) ⬝ (v 14) ⬝ (v 13) ⬝ (v 12) ⬝ (v 7) ⬝ (v 5) ⬝ (v 2) ⬝ (v 1)) ⬝ (Pi (k iAuthd ⬝ (v 17) ⬝ (v 16) ⬝ (v 15) ⬝ (v 14) ⬝ (v 13) ⬝
  (v 12) ⬝ (v 7) ⬝ (k iDig ⬝ (v 17) ⬝ (v 13) ⬝ (v 4) ⬝ (k iRoot ⬝ (v 17) ⬝ (v 16) ⬝ (v 15) ⬝ (v 14) ⬝ (v 8) ⬝ (v 5)) ⬝ (v 0) ⬝ (v 2) ⬝ (v 1)) ⬝ (v
  5)) (k iWins ⬝ (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (k iNat)) (k iAcc ⬝ (v 20) ⬝ (v 19) ⬝ (v 18) ⬝ (v 17) ⬝ (v 14) ⬝ (v 13) ⬝
  (k iHead ⬝ (k iRoot ⬝ (v 20) ⬝ (v 19) ⬝ (v 18) ⬝ (v 17) ⬝ (v 11) ⬝ (v 8)) ⬝ (v 3) ⬝ (v 7)) ⬝ (v 5) ⬝ (v 4) ⬝ (v 1) ⬝ (v 0)))) ⬝ (v 10) ⬝ (k
  iNoMsgs) ⬝ (k iZeros))))))))))))))))))))))))
def admitsVerifierBody : Expr := L (k iPorts) (L (k iNat) (L (k iLbls) (L (k iCode) (L (k iTms) (L (k iNat) (L (k iBits) (L (k iTm) (L (k iTms) (L
  (k iFm) (L (k iLbls) (k iAnd ⬝ (k iWithin ⬝ (v 0) ⬝ (v 8)) ⬝ (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat)
  (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k
  iNat))) (Pi (k iLawful ⬝ (v 2)) (Pi (k iHolds ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1) ⬝ (k iLook ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1) ⬝ (v 11) ⬝ (k iZeros)) ⬝
  (v 5)) (k iAnd ⬝ (k iCage ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 16) ⬝ (v 13) ⬝ (k iLook ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 12) ⬝ (k iZeros)) ⬝ (v
  11) ⬝ (k iNum ⬝ (v 10)) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7)) ⬝ (k iFireExit ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 16) ⬝ (v 15) ⬝ (v 13) ⬝ (k iLook ⬝ (v 5) ⬝ (v
  4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 12) ⬝ (k iZeros)) ⬝ (v 11) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7))))))))))))))))))))
def cagedVerifierBody : Expr := L (k iPorts) (L (k iLbls) (L (k iCode) (L (k iTms) (L (k iNat) (L (k iBits) (L (k iTm) (L (k iTms) (L (k iFm) (L (k
  iLbls) (k iAnd ⬝ (k iWithin ⬝ (v 0) ⬝ (v 8)) ⬝ (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi
  (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (k
  iLawful ⬝ (v 2)) (Pi (k iHolds ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1) ⬝ (k iLook ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1) ⬝ (v 11) ⬝ (k iZeros)) ⬝ (v 5)) (k iCage
  ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 15) ⬝ (v 13) ⬝ (k iLook ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 12) ⬝ (k iZeros)) ⬝ (v 11) ⬝ (k iNum ⬝ (v 10)) ⬝
  (v 9) ⬝ (v 8) ⬝ (v 7))))))))))))))))))
def refinesBody : Expr := L (k iCode) (L (k iTms) (L (k iNat) (L (k iBits) (L (k iCode) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat)
  (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi
  (k iNat) (k iNat))) (k iNat))) (Pi (k iLawful ⬝ (v 2)) (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) (k iAnd ⬝
  (k iSound ⬝ (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (k iNat)) (k iAcc ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 14) ⬝ (k iLook ⬝ (v 9)
  ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 13) ⬝ (k iZeros)) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1) ⬝ (v 0)))) ⬝ (k iNum ⬝ (v 9)) ⬝ (.const iExists [(.succ .zero)] ⬝
  (Pi (k iNat) (k iNat)) ⬝ (L (Pi (k iNat) (k iNat)) (k iAcc ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 9) ⬝ (k iLook ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v
  12) ⬝ (k iZeros)) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1) ⬝ (k iSingle ⬝ (v 0)) ⬝ (k iZeros)))) ⬝ (v 10) ⬝ (k iNoMsgs) ⬝ (k iZeros)) ⬝ (Pi (Pi (k iNat) (k iNat))
  (Pi (k iAcc ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 9) ⬝ (k iLook ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 12) ⬝ (k iZeros)) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1) ⬝ (k
  iSingle ⬝ (v 0)) ⬝ (k iZeros)) (k iWins ⬝ (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (k iNat)) (k iAcc ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v
  8) ⬝ (v 16) ⬝ (k iLook ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 15) ⬝ (k iZeros)) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 1) ⬝ (v 0)))) ⬝ (v 12) ⬝ (k iNoMsgs)
  ⬝ (k iZeros)))))))))))))))))
def pairBody : Expr := L (k iNat) (L (k iNat) (k iPush ⬝ (v 1) ⬝ (k iPush ⬝ (v 0) ⬝ (k iZeros))))
def carriedBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat)
  (Pi (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (k iTms) (L (k iTm) (L (k iTms) (L
  (k iFm) (L (Pi (k iNat) (k iNat)) (L (k iNat) (.const iExists [(.succ .zero)] ⬝ (Pi (k iNat) (k iNat)) ⬝ (L (Pi (k iNat) (k iNat)) (k iAnd ⬝
  (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 1) ⬝ (k iRoot ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 5) ⬝ (v 0))) ⬝ (k iAnd ⬝ (Pi (k iNat) (.const iEq
  [(.succ .zero)] ⬝ (k iNat) ⬝ (k iLook ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 3) ⬝ (v 0)) ⬝ (k iLook ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v
  5) ⬝ (v 1) ⬝ (v 0)))) ⬝ (k iInvHolds ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 3) ⬝ (v 0)))))))))))))))
def migratesBody : Expr := L (k iCode) (L (k iTms) (L (k iNat) (L (k iBits) (L (k iTm) (L (k iTms) (L (k iFm) (L (k iTm) (L (k iTms) (L (k iFm) (Pi
  (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (Pi (k
  iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (k iLawful ⬝ (v 2)) (Pi (Pi (k iNat) (k iNat)) (Pi (k
  iInvHolds ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 9) ⬝ (v 0)) (k iAnd ⬝ (Pi (k iNat) (k iSound ⬝ (L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k
  iNat) (k iNat)) (k iAcc ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 19) ⬝ (k iLook ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 18) ⬝ (k iZeros)) ⬝ (k iPair ⬝ (k
  iRoot ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 15) ⬝ (v 4)) ⬝ (v 2)) ⬝ (k iZeros) ⬝ (k iZeros) ⬝ (v 1) ⬝ (v 0)))) ⬝ (k iNum ⬝ (v 14)) ⬝ (k iEither ⬝
  (k iCarried ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 12) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 2) ⬝ (v 0)) ⬝ (k iClash ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v
  13) ⬝ (v 2))) ⬝ (v 15) ⬝ (k iNoMsgs) ⬝ (k iZeros))) ⬝ (.const iExists [(.succ .zero)] ⬝ (k iNat) ⬝ (L (k iNat) (k iWins ⬝ (L (Pi (k iNat) (Pi (k
  iNat) (k iNat))) (L (Pi (k iNat) (k iNat)) (k iAcc ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 19) ⬝ (k iLook ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 18) ⬝
  (k iZeros)) ⬝ (k iPair ⬝ (k iRoot ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 15) ⬝ (v 4)) ⬝ (v 2)) ⬝ (k iZeros) ⬝ (k iZeros) ⬝ (v 1) ⬝ (v 0)))) ⬝ (v 15)
  ⬝ (k iNoMsgs) ⬝ (k iZeros)))))))))))))))))))))
def clashAtBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat)
  (Pi (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (k iTm) (L (Pi (k iNat) (k iNat)) (L
  (Pi (k iNat) (k iNat)) (.const iTmRec [(.succ .zero)] ⬝ (L (k iTm) propS) ⬝ (L (k iBits) (k iAbsurd)) ⬝ (L (k iNat) (k iAbsurd)) ⬝ (L (k iTm) (L
  (k iTm) (L propS (L propS (k iEither ⬝ (v 1) ⬝ (v 0)))))) ⬝ (L (k iTm) (L (k iTm) (L propS (L propS (k iEither ⬝ (v 1) ⬝ (k iEither ⬝ (v 0) ⬝ (k
  iAnd ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 10 ⬝ (k iVal ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (k iOwn ⬝ (v 5)) ⬝ (v 3) ⬝ (k iZeros)) ⬝ (k
  iVal ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (k iOwn ⬝ (v 5)) ⬝ (v 2) ⬝ (k iZeros))) ⬝ (v 10 ⬝ (k iVal ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (k iOwn ⬝ (v
  4)) ⬝ (v 3) ⬝ (k iZeros)) ⬝ (k iVal ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (k iOwn ⬝ (v 4)) ⬝ (v 2) ⬝ (k iZeros)))) ⬝ (Pi (.const iEq [(.succ .zero)]
  ⬝ (k iNat) ⬝ (k iVal ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (k iOwn ⬝ (v 5)) ⬝ (v 3) ⬝ (k iZeros)) ⬝ (k iVal ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (k
  iOwn ⬝ (v 4)) ⬝ (v 3) ⬝ (k iZeros))) (Pi (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k iVal ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (k iOwn ⬝ (v 6)) ⬝
  (v 3) ⬝ (k iZeros)) ⬝ (k iVal ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (k iOwn ⬝ (v 5)) ⬝ (v 3) ⬝ (k iZeros))) (k iAbsurd)))))))))) ⬝ (L (k iTm) (L (k
  iTm) (L propS (L propS (k iEither ⬝ (v 1) ⬝ (v 0)))))) ⬝ (L (k iTm) (L (k iTm) (L propS (L propS (k iEither ⬝ (v 1) ⬝ (v 0)))))) ⬝ (L (k iBits) (L
  (k iTm) (L (k iTm) (L propS (L propS (k iEither ⬝ (v 1) ⬝ (v 0))))))) ⬝ (L (k iTm) (L (k iTm) (L (k iTm) (L (k iTm) (L propS (L propS (L propS (L
  propS (k iEither ⬝ (v 3) ⬝ (k iEither ⬝ (v 2) ⬝ (k iEither ⬝ (v 1) ⬝ (v 0)))))))))))) ⬝ (L (k iNat) (k iAbsurd)) ⬝ (v 2))))))))
def resignedBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat)
  (Pi (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (k iPorts) (L (k iTms) (L (Pi (k
  iNat) (k iNat)) (L (k iNat) (L (k iNat) (L (Pi (k iNat) (k iNat)) (Pi (k iNat) (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat) propS) ⬝ (k iTrue) ⬝
  (L (k iNat) (L propS (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat) propS) ⬝ (k iTrue) ⬝ (L (k iNat) (L propS (.const iNatRec [(.succ .zero)] ⬝ (L
  (k iNat) propS) ⬝ (Pi (k iSigned ⬝ (v 12) ⬝ (k iLook ⬝ (v 14) ⬝ (v 13) ⬝ (v 12) ⬝ (v 11) ⬝ (v 9) ⬝ (v 8) ⬝ (v 4)) ⬝ (v 7)) (.const iEq [(.succ
  .zero)] ⬝ (k iNat) ⬝ (v 13 ⬝ (k iLook ⬝ (v 15) ⬝ (v 14) ⬝ (v 13) ⬝ (v 12) ⬝ (v 10) ⬝ (v 9) ⬝ (v 5)) ⬝ (v 7) ⬝ (v 6 ⬝ (k iAdd ⬝ (v 5) ⬝ (v 5))) ⬝
  (v 6 ⬝ (k iNatSucc ⬝ (k iAdd ⬝ (v 5) ⬝ (v 5))))) ⬝ (k iNatSucc ⬝ (k iNatZero)))) ⬝ (L (k iNat) (L propS (.const iNatRec [(.succ .zero)] ⬝ (L (k
  iNat) propS) ⬝ (Pi (k iSigned ⬝ (v 14) ⬝ (k iLook ⬝ (v 16) ⬝ (v 15) ⬝ (v 14) ⬝ (v 13) ⬝ (v 11) ⬝ (v 10) ⬝ (v 6)) ⬝ (v 9)) (.const iEq [(.succ
  .zero)] ⬝ (k iNat) ⬝ (v 15 ⬝ (k iLook ⬝ (v 17) ⬝ (v 16) ⬝ (v 15) ⬝ (v 14) ⬝ (v 12) ⬝ (v 11) ⬝ (v 7)) ⬝ (v 9) ⬝ (v 8 ⬝ (k iAdd ⬝ (v 7) ⬝ (v 7))) ⬝
  (v 8 ⬝ (k iNatSucc ⬝ (k iAdd ⬝ (v 7) ⬝ (v 7))))) ⬝ (k iNatSucc ⬝ (k iNatZero)))) ⬝ (L (k iNat) (L propS (k iTrue))) ⬝ (v 1)))) ⬝ (v 1)))) ⬝ (v
  1)))) ⬝ (k iKindAt ⬝ (v 6) ⬝ (v 0)))))))))))))
def seenBody : Expr := L (Pi (k iNat) (k iNat)) (L (k iNat) (L (k iNat) (L (k iNat) (L (Pi (k iNat) (k iNat)) (L (Pi (k iNat) (k iNat)) (L (Pi (k
  iNat) (k iNat)) (L (Pi (k iNat) (k iNat)) (k iTapes ⬝ (v 7) ⬝ (k iHead ⬝ (v 6) ⬝ (v 5) ⬝ (v 4)) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1) ⬝ (k iSingle ⬝ (v
  0))))))))))
def landedBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat)
  (Pi (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (k iTm) (L (k iTms) (L (Pi (k iNat)
  (k iNat)) (L (k iNat) (L (k iNat) (L (Pi (k iNat) (k iNat)) (L (Pi (k iNat) (k iNat)) (L (Pi (k iNat) (k iNat)) (k iTab ⬝ (v 11) ⬝ (v 10) ⬝ (v 9)
  ⬝ (v 8) ⬝ (k iSeen ⬝ (v 5) ⬝ (k iRoot ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 5)) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1) ⬝ (k iZeros) ⬝ (v 0)) ⬝
  (v 6) ⬝ (k iZeros)))))))))))))
def followsBody : Expr := L (Pi (k iNat) (Pi (k iNat) (k iNat))) (L (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (L (Pi (k iNat) (Pi (k iNat)
  (Pi (k iNat) (Pi (k iNat) (k iNat))))) (L (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (L (k iPorts) (L (k iCode) (L (Pi (k
  iNat) (k iNat)) (L (k iTm) (L (k iTms) (L (k iFm) (L (k iCode) (L (Pi (k iNat) (k iNat)) (L (k iTm) (L (k iTms) (L (k iFm) (L (k iTms) (L (k iTms)
  (L (k iTms) (L (k iTms) (Pi (Pi (k iNat) (k iNat)) (Pi (k iInvHolds ⬝ (v 19) ⬝ (v 18) ⬝ (v 17) ⬝ (v 16) ⬝ (v 10) ⬝ (v 0)) (k iAnd ⬝ (k iInvHolds ⬝
  (v 20) ⬝ (v 19) ⬝ (v 18) ⬝ (v 17) ⬝ (v 6) ⬝ (k iLook ⬝ (v 20) ⬝ (v 19) ⬝ (v 18) ⬝ (v 17) ⬝ (v 5) ⬝ (v 1))) ⬝ (k iAnd ⬝ (Pi (k iNat) (.const iEq
  [(.succ .zero)] ⬝ (k iNat) ⬝ (k iLook ⬝ (v 21) ⬝ (v 20) ⬝ (v 19) ⬝ (v 18) ⬝ (v 13) ⬝ (v 2) ⬝ (v 0)) ⬝ (k iLook ⬝ (v 21) ⬝ (v 20) ⬝ (v 19) ⬝ (v 18)
  ⬝ (v 8) ⬝ (k iLook ⬝ (v 21) ⬝ (v 20) ⬝ (v 19) ⬝ (v 18) ⬝ (v 6) ⬝ (v 2)) ⬝ (v 0)))) ⬝ (k iAnd ⬝ (Pi (Pi (k iNat) (k iNat)) (Pi (k iInvHolds ⬝ (v
  21) ⬝ (v 20) ⬝ (v 19) ⬝ (v 18) ⬝ (v 12) ⬝ (v 0)) (Pi (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k iRoot ⬝ (v 22) ⬝ (v 21) ⬝ (v 20) ⬝ (v 19) ⬝ (v
  15) ⬝ (v 1)) ⬝ (k iRoot ⬝ (v 22) ⬝ (v 21) ⬝ (v 20) ⬝ (v 19) ⬝ (v 15) ⬝ (v 3))) (k iEither ⬝ (k iAnd ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k
  iRoot ⬝ (v 23) ⬝ (v 22) ⬝ (v 21) ⬝ (v 20) ⬝ (v 11) ⬝ (k iLook ⬝ (v 23) ⬝ (v 22) ⬝ (v 21) ⬝ (v 20) ⬝ (v 8) ⬝ (v 2))) ⬝ (k iRoot ⬝ (v 23) ⬝ (v 22) ⬝
  (v 21) ⬝ (v 20) ⬝ (v 11) ⬝ (k iLook ⬝ (v 23) ⬝ (v 22) ⬝ (v 21) ⬝ (v 20) ⬝ (v 8) ⬝ (v 4)))) ⬝ (Pi (k iNat) (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝
  (k iLook ⬝ (v 24) ⬝ (v 23) ⬝ (v 22) ⬝ (v 21) ⬝ (v 16) ⬝ (v 3) ⬝ (v 0)) ⬝ (k iLook ⬝ (v 24) ⬝ (v 23) ⬝ (v 22) ⬝ (v 21) ⬝ (v 16) ⬝ (v 5) ⬝ (v 0)))))
  ⬝ (k iClashAt ⬝ (v 23) ⬝ (v 22) ⬝ (v 21) ⬝ (v 20) ⬝ (v 16) ⬝ (v 4) ⬝ (v 2)))))) ⬝ (Pi (k iNat) (Pi (k iNat) (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k
  iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) (Pi (k iAcc ⬝ (v 25) ⬝ (v 24) ⬝ (v 23) ⬝ (v 22) ⬝ (v 20) ⬝ (v 19) ⬝ (k iHead ⬝ (k iRoot ⬝ (v 25) ⬝ (v
  24) ⬝ (v 23) ⬝ (v 22) ⬝ (v 18) ⬝ (v 6)) ⬝ (v 4) ⬝ (v 3)) ⬝ (v 2) ⬝ (v 1) ⬝ (k iSingle ⬝ (v 0)) ⬝ (k iZeros)) (k iEither ⬝ (k iAnd ⬝ (Pi (Pi (k
  iNat) (k iNat)) (Pi (k iResigned ⬝ (v 27) ⬝ (v 26) ⬝ (v 25) ⬝ (v 24) ⬝ (v 23) ⬝ (v 19) ⬝ (v 8) ⬝ (k iDig ⬝ (v 27) ⬝ (v 23) ⬝ (v 5) ⬝ (k iRoot ⬝ (v
  27) ⬝ (v 26) ⬝ (v 25) ⬝ (v 24) ⬝ (v 20) ⬝ (v 8)) ⬝ (v 6) ⬝ (v 4) ⬝ (v 3)) ⬝ (k iDig ⬝ (v 27) ⬝ (v 23) ⬝ (v 5) ⬝ (k iRoot ⬝ (v 27) ⬝ (v 26) ⬝ (v
  25) ⬝ (v 24) ⬝ (v 15) ⬝ (k iLook ⬝ (v 27) ⬝ (v 26) ⬝ (v 25) ⬝ (v 24) ⬝ (v 12) ⬝ (v 8))) ⬝ (k iRoot ⬝ (v 27) ⬝ (v 26) ⬝ (v 25) ⬝ (v 24) ⬝ (v 15) ⬝
  (k iLanded ⬝ (v 27) ⬝ (v 26) ⬝ (v 25) ⬝ (v 24) ⬝ (v 20) ⬝ (v 11) ⬝ (v 8) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2))) ⬝ (v 4) ⬝ (v 3)) ⬝ (v 0)) (k
  iAcc ⬝ (v 28) ⬝ (v 27) ⬝ (v 26) ⬝ (v 25) ⬝ (v 18) ⬝ (v 17) ⬝ (k iHead ⬝ (k iRoot ⬝ (v 28) ⬝ (v 27) ⬝ (v 26) ⬝ (v 25) ⬝ (v 16) ⬝ (k iLook ⬝ (v 28)
  ⬝ (v 27) ⬝ (v 26) ⬝ (v 25) ⬝ (v 13) ⬝ (v 9))) ⬝ (k iRoot ⬝ (v 28) ⬝ (v 27) ⬝ (v 26) ⬝ (v 25) ⬝ (v 16) ⬝ (k iLanded ⬝ (v 28) ⬝ (v 27) ⬝ (v 26) ⬝ (v
  25) ⬝ (v 21) ⬝ (v 12) ⬝ (v 9) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3))) ⬝ (v 6)) ⬝ (v 5) ⬝ (v 4) ⬝ (k iSingle ⬝ (k iTab ⬝ (v 28) ⬝ (v 27) ⬝ (v 26)
  ⬝ (v 25) ⬝ (k iSeen ⬝ (v 9) ⬝ (k iRoot ⬝ (v 28) ⬝ (v 27) ⬝ (v 26) ⬝ (v 25) ⬝ (v 21) ⬝ (v 9)) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 1) ⬝ (v 3)) ⬝ (v
  11) ⬝ (k iZeros))) ⬝ (k iZeros)))) ⬝ (Pi (Pi (k iNat) (k iNat)) (Pi (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (v 6) ⬝ (k iRoot ⬝ (v 27) ⬝ (v 26) ⬝
  (v 25) ⬝ (v 24) ⬝ (v 20) ⬝ (v 0))) (k iEither ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k iRoot ⬝ (v 28) ⬝ (v 27) ⬝ (v 26) ⬝ (v 25) ⬝ (v 16) ⬝
  (k iLanded ⬝ (v 28) ⬝ (v 27) ⬝ (v 26) ⬝ (v 25) ⬝ (v 21) ⬝ (v 12) ⬝ (v 9) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3))) ⬝ (k iRoot ⬝ (v 28) ⬝ (v 27) ⬝
  (v 26) ⬝ (v 25) ⬝ (v 16) ⬝ (k iLook ⬝ (v 28) ⬝ (v 27) ⬝ (v 26) ⬝ (v 25) ⬝ (v 13) ⬝ (v 1)))) ⬝ (k iAnd ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝
  (v 7) ⬝ (k iRoot ⬝ (v 28) ⬝ (v 27) ⬝ (v 26) ⬝ (v 25) ⬝ (v 21) ⬝ (k iLanded ⬝ (v 28) ⬝ (v 27) ⬝ (v 26) ⬝ (v 25) ⬝ (v 21) ⬝ (v 10) ⬝ (v 9) ⬝ (v 7) ⬝
  (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3)))) ⬝ (k iClashAt ⬝ (v 28) ⬝ (v 27) ⬝ (v 26) ⬝ (v 25) ⬝ (v 21) ⬝ (v 1) ⬝ (k iLanded ⬝ (v 28) ⬝ (v 27) ⬝ (v 26) ⬝ (v
  25) ⬝ (v 21) ⬝ (v 10) ⬝ (v 9) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3)))))))) ⬝ (k iAnd ⬝ (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k iRoot ⬝ (v
  26) ⬝ (v 25) ⬝ (v 24) ⬝ (v 23) ⬝ (v 19) ⬝ (k iLanded ⬝ (v 26) ⬝ (v 25) ⬝ (v 24) ⬝ (v 23) ⬝ (v 19) ⬝ (v 8) ⬝ (v 7) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2)
  ⬝ (k iPush ⬝ (k iNatZero) ⬝ (k iPush ⬝ (k iNatZero) ⬝ (k iPush ⬝ (k iNatZero) ⬝ (v 1)))))) ⬝ (k iRoot ⬝ (v 26) ⬝ (v 25) ⬝ (v 24) ⬝ (v 23) ⬝ (v 19)
  ⬝ (v 7))) ⬝ (k iClashAt ⬝ (v 26) ⬝ (v 25) ⬝ (v 24) ⬝ (v 23) ⬝ (v 19) ⬝ (v 7) ⬝ (k iLanded ⬝ (v 26) ⬝ (v 25) ⬝ (v 24) ⬝ (v 23) ⬝ (v 19) ⬝ (v 8) ⬝
  (v 7) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (k iPush ⬝ (k iNatZero) ⬝ (k iPush ⬝ (k iNatZero) ⬝ (k iPush ⬝ (k iNatZero) ⬝ (v
  1)))))))))))))))))))))))))))))))))))))
def paretoEquivBody : Expr := L (k iPorts) (L (k iCode) (L (k iTms) (L (k iTm) (L (k iTms) (L (k iFm) (L (k iCode) (L (k iTms) (L (k iTm) (L (k
  iTms) (L (k iFm) (L (k iTms) (L (k iTms) (L (k iTms) (L (k iTms) (L (k iTms) (L (k iTms) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat)
  (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi
  (k iNat) (k iNat))) (k iNat))) (Pi (k iLawful ⬝ (v 2)) (k iAnd ⬝ (k iFollows ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1) ⬝ (v 21) ⬝ (v 20) ⬝ (k iLook ⬝ (v 4)
  ⬝ (v 3) ⬝ (v 2) ⬝ (v 1) ⬝ (v 19) ⬝ (k iZeros)) ⬝ (v 18) ⬝ (v 17) ⬝ (v 16) ⬝ (v 15) ⬝ (k iLook ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1) ⬝ (v 14) ⬝ (k
  iZeros)) ⬝ (v 13) ⬝ (v 12) ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 6)) ⬝ (k iAnd ⬝ (k iFollows ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1) ⬝ (v 21) ⬝ (v 15) ⬝
  (k iLook ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1) ⬝ (v 14) ⬝ (k iZeros)) ⬝ (v 13) ⬝ (v 12) ⬝ (v 11) ⬝ (v 20) ⬝ (k iLook ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1) ⬝
  (v 19) ⬝ (k iZeros)) ⬝ (v 18) ⬝ (v 17) ⬝ (v 16) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 9)) ⬝ (k iAnd ⬝ (Pi (Pi (k iNat) (k iNat)) (Pi (k iInvHolds ⬝ (v 5) ⬝
  (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 17) ⬝ (v 0)) (.const iEq [(.succ .zero)] ⬝ (k iNat) ⬝ (k iRoot ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 20) ⬝ (k iLook ⬝ (v
  6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 9) ⬝ (k iLook ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 12) ⬝ (v 1)))) ⬝ (k iRoot ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v
  20) ⬝ (v 1))))) ⬝ (Pi (Pi (k iNat) (k iNat)) (Pi (k iInvHolds ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 12) ⬝ (v 0)) (.const iEq [(.succ .zero)] ⬝ (k
  iNat) ⬝ (k iRoot ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 15) ⬝ (k iLook ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 12) ⬝ (k iLook ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝
  (v 3) ⬝ (v 9) ⬝ (v 1)))) ⬝ (k iRoot ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 15) ⬝ (v 1)))))))))))))))))))))))))))))

/-- The declarations, newest first. -/
def entries : List ConstInfo :=
  [⟨iParetoEquiv, [], (Pi (k iPorts) (Pi (k iCode) (Pi (k iTms) (Pi (k iTm) (Pi (k iTms) (Pi (k iFm) (Pi (k iCode) (Pi (k iTms) (Pi (k iTm) (Pi (k
     iTms) (Pi (k iFm) (Pi (k iTms) (Pi (k iTms) (Pi (k iTms) (Pi (k iTms) (Pi (k iTms) (Pi (k iTms) propS))))))))))))))))), .defn paretoEquivBody⟩,
   ⟨iFollows, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi
     (k iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (k iPorts) (Pi (k iCode) (Pi (Pi (k
     iNat) (k iNat)) (Pi (k iTm) (Pi (k iTms) (Pi (k iFm) (Pi (k iCode) (Pi (Pi (k iNat) (k iNat)) (Pi (k iTm) (Pi (k iTms) (Pi (k iFm) (Pi (k iTms)
     (Pi (k iTms) (Pi (k iTms) (Pi (k iTms) propS))))))))))))))))))), .defn followsBody⟩,
   ⟨iLanded, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi
     (k iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (k iTm) (Pi (k iTms) (Pi (Pi (k
     iNat) (k iNat)) (Pi (k iNat) (Pi (k iNat) (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat) (k
     iNat)))))))))))))), .defn landedBody⟩,
   ⟨iSeen, [], (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k
     iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat) (Pi (k iNat) (k iNat))))))))))), .defn seenBody⟩,
   ⟨iResigned, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi
     (k iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (k iPorts) (Pi (k iTms) (Pi (Pi (k
     iNat) (k iNat)) (Pi (k iNat) (Pi (k iNat) (Pi (Pi (k iNat) (k iNat)) propS)))))))))), .defn resignedBody⟩,
   ⟨iClashAt, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi
     (k iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (k iTm) (Pi (Pi (k iNat) (k iNat))
     (Pi (Pi (k iNat) (k iNat)) propS))))))), .defn clashAtBody⟩,
   ⟨iMigrates, [], (Pi (k iCode) (Pi (k iTms) (Pi (k iNat) (Pi (k iBits) (Pi (k iTm) (Pi (k iTms) (Pi (k iFm) (Pi (k iTm) (Pi (k iTms) (Pi (k iFm)
     propS)))))))))), .defn migratesBody⟩,
   ⟨iCarried, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi
     (k iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (k iTms) (Pi (k iTm) (Pi (k iTms)
     (Pi (k iFm) (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat) propS)))))))))), .defn carriedBody⟩,
   ⟨iPair, [], (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))), .defn pairBody⟩,
   ⟨iRefines, [], (Pi (k iCode) (Pi (k iTms) (Pi (k iNat) (Pi (k iBits) (Pi (k iCode) propS))))), .defn refinesBody⟩,
   ⟨iCagedVerifier, [], (Pi (k iPorts) (Pi (k iLbls) (Pi (k iCode) (Pi (k iTms) (Pi (k iNat) (Pi (k iBits) (Pi (k iTm) (Pi (k iTms) (Pi (k iFm) (Pi
     (k iLbls) propS)))))))))), .defn cagedVerifierBody⟩,
   ⟨iAdmitsVerifier, [], (Pi (k iPorts) (Pi (k iNat) (Pi (k iLbls) (Pi (k iCode) (Pi (k iTms) (Pi (k iNat) (Pi (k iBits) (Pi (k iTm) (Pi (k iTms)
     (Pi (k iFm) (Pi (k iLbls) propS))))))))))), .defn admitsVerifierBody⟩,
   ⟨iFireExit, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi
     (k iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (k iPorts) (Pi (k iNat) (Pi (k
     iCode) (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat) (Pi (k iTm) (Pi (k iTms) (Pi (k iFm) propS)))))))))))), .defn fireExitBody⟩,
   ⟨iWins, [], (Pi (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (k iNat)) propS)) (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat)))
     (Pi (Pi (k iNat) (k iNat)) propS)))), .defn winsBody⟩,
   ⟨iAuthd, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k
     iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (k iPorts) (Pi (k iNat) (Pi (k iTms)
     (Pi (k iNat) (Pi (Pi (k iNat) (k iNat)) propS))))))))), .defn authdBody⟩,
   ⟨iLeaves, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi
     (k iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (k iPorts) (Pi (k iNat) (Pi (k
     iTms) (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) propS)))))))))), .defn leavesBody⟩,
   ⟨iCage, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k
     iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (k iPorts) (Pi (k iCode) (Pi (Pi (k
     iNat) (k iNat)) (Pi (k iNat) (Pi (k iNat) (Pi (k iTm) (Pi (k iTms) (Pi (k iFm) propS)))))))))))), .defn cageBody⟩,
   ⟨iClash, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k
     iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (k iTm) (Pi (Pi (k iNat) (k iNat))
     propS)))))), .defn clashBody⟩,
   ⟨iKept, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k
     iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (k iPorts) (Pi (k iTm) (Pi (k iTms)
     (Pi (k iFm) (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat) (Pi (k iNat) (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) propS))))))))))))),
     .defn keptBody⟩,
   ⟨iDig, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (k iPorts) (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k
     iNat) (k iNat)) (k iNat)))))))), .defn digBody⟩,
   ⟨iFlows, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (k iPorts) (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) (k iNat))))), .defn
     flowsBody⟩,
   ⟨iShift, [], (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat) (k iNat))), .defn shiftBody⟩,
   ⟨iFloor, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k
     iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (k iPorts) (Pi (k iTms) (Pi (k iNat)
     (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) propS))))))))))), .defn floorBody⟩,
   ⟨iCapAt, [], (Pi (k iPorts) (Pi (k iNat) (k iNat))), .defn capAtBody⟩,
   ⟨iFloorAt, [], (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat))))) (Pi (k iPorts) (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat) (Pi (k
     iNat) (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) propS)))))))))), .defn floorAtBody⟩,
   ⟨iNoneOut, [], (Pi (k iPorts) (Pi (Pi (k iNat) (k iNat)) propS)), .defn noneOutBody⟩,
   ⟨iKindAt, [], (Pi (k iPorts) (Pi (k iNat) (k iNat))), .defn kindAtBody⟩,
   ⟨iSigned, [], (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat))))) (Pi (k iNat) (Pi (k iNat) propS))), .defn signedBody⟩,
   ⟨iRoot, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k
     iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (k iTm) (Pi (Pi (k iNat) (k iNat)) (k
     iNat))))))), .defn rootBody⟩,
   ⟨iHead, [], (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat))))), .defn headBody⟩,
   ⟨iSound, [], (Pi (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (k iNat)) propS)) (Pi (k iNat) (Pi propS (Pi (k iNat) (Pi (Pi (k iNat)
     (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (k iNat)) propS)))))), .defn soundBody⟩,
   ⟨iDistinct, [], (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat) propS)), .defn distinctBody⟩,
   ⟨iInvHolds, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi
     (k iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (k iFm) (Pi (Pi (k iNat) (k iNat))
     propS)))))), .defn invHoldsBody⟩,
   ⟨iLook, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k
     iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (k iTms) (Pi (Pi (k iNat) (k iNat))
     (Pi (k iNat) (k iNat)))))))), .defn lookBody⟩,
   ⟨iOwn, [], (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat) (Pi (k iNat) (k iNat)))), .defn ownBody⟩,
   ⟨iTab, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k
     iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat)))
     (Pi (k iTms) (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat) (k iNat))))))))), .defn tabBody⟩,
   ⟨iHolds, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k
     iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (Pi (k iNat) (k iNat)) (Pi (k iLbls)
     propS)))))), .defn holdsBody⟩,
   ⟨iExtOk, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k
     iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat)
     (Pi (k iCode) propS))))))), .defn extOkBody⟩,
   ⟨iAcc, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k
     iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (k iCode) (Pi (Pi (k iNat) (k iNat))
     (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (k
     iNat)) propS))))))))))), .defn accBody⟩,
   ⟨iRun, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k
     iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat)))
     (Pi (k iCode) (Pi (Pi (k iNat) (k iNat)) propS))))))), .defn runBody⟩,
   ⟨iExec, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k
     iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat)))
     (Pi (k iCode) (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat) (k iNat))))))))), .defn execBody⟩,
   ⟨iPush, [], (Pi (k iNat) (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat) (k iNat)))), .defn pushBody⟩,
   ⟨iSat, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k
     iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat)))
     (Pi (k iFm) (Pi (Pi (k iNat) (k iNat)) propS))))))), .defn satBody⟩,
   ⟨iVal, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k
     iNat) (Pi (k iNat) (k iNat))))) (Pi (Pi (k iNat) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat)))
     (Pi (k iTm) (Pi (Pi (k iNat) (k iNat)) (k iNat)))))))), .defn valBody⟩,
   ⟨iSingle, [], (Pi (Pi (k iNat) (k iNat)) (Pi (k iNat) (Pi (k iNat) (k iNat)))), .defn singleBody⟩,
   ⟨iNoMsgs, [], (Pi (k iNat) (Pi (k iNat) (k iNat))), .defn noMsgsBody⟩,
   ⟨iZeros, [], (Pi (k iNat) (k iNat)), .defn zerosBody⟩,
   ⟨iTapes, [], (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (k
     iNat)) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (k iNat) (Pi (k iNat) (k iNat))))))))), .defn tapesBody⟩,
   ⟨iPushT, [], (Pi (Pi (k iNat) (k iNat)) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (k iNat) (Pi (k iNat) (k iNat))))), .defn pushTBody⟩,
   ⟨iLawful, [], (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) propS), .defn lawfulBody⟩,
   ⟨iCarryless, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat)))
     propS))), .defn carrylessBody⟩,
   ⟨iCyclic, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) propS), .defn cyclicBody⟩,
   ⟨iShifts, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (Pi (k iNat) (Pi (k iNat) (k iNat)))
     propS))), .defn shiftsBody⟩,
   ⟨iBitwise, [], (Pi (Pi (k iNat) (Pi (k iNat) (k iNat))) (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) propS)))), .defn bitwiseBody⟩,
   ⟨iArith, [], (Pi (Pi (k iNat) (Pi (k iNat) (Pi (k iNat) (k iNat)))) propS), .defn arithBody⟩,
   ⟨iLe, [], (Pi (k iNat) (Pi (k iNat) propS)), .defn leBody⟩,
   ⟨iMul, [], (Pi (k iNat) (Pi (k iNat) (k iNat))), .defn mulBody⟩,
   ⟨iTwo64, [], (k iNat), .defn two64Body⟩,
   ⟨iSixtyFour, [], (k iNat), .defn sixtyFourBody⟩,
   ⟨iPow2, [], (Pi (k iNat) (k iNat)), .defn pow2Body⟩,
   ⟨iLt, [], (Pi (k iNat) (Pi (k iNat) propS)), .defn ltBody⟩,
   ⟨iWithin, [], (Pi (k iLbls) (Pi (k iLbls) propS)), .defn withinBody⟩,
   ⟨iMemL, [], (Pi (k iNat) (Pi (k iCode) (Pi (k iLbls) propS))), .defn memLBody⟩,
   ⟨iEither, [], (Pi propS (Pi propS propS)), .defn eitherBody⟩,
   ⟨iAbsurd, [], propS, .defn absurdBody⟩,
   ⟨iTms, [], typeS, .induct ⟨0, 0, [iTmsNil, iTmsCons], [iTms], true, (.succ .zero), []⟩⟩,
   ⟨iTmsNil, [], (k iTms), .ctor iTms 0 0 0⟩,
   ⟨iTmsCons, [], (Pi (k iTm) (Pi (k iTms) (k iTms))), .ctor iTms 1 0 2⟩,
   ⟨iTmsRec, [1], (Pi (Pi (k iTms) (.sort (.param 1))) (Pi (v 0 ⬝ (k iTmsNil)) (Pi (Pi (k iTm) (Pi (k iTms) (Pi (v 3 ⬝ (v 0)) (v 4 ⬝ (k iTmsCons ⬝
     (v 2) ⬝ (v 1)))))) (Pi (k iTms) (v 3 ⬝ (v 0)))))), .recursor ⟨iTms, 0, 1, 2, 0, [⟨iTmsNil, 0, (L (Pi (k iTms) (.sort (.param 1))) (L (v 0 ⬝ (k
     iTmsNil)) (L (Pi (k iTm) (Pi (k iTms) (Pi (v 3 ⬝ (v 0)) (v 4 ⬝ (k iTmsCons ⬝ (v 2) ⬝ (v 1)))))) (v 1))))⟩, ⟨iTmsCons, 2, (L (Pi (k iTms) (.sort
     (.param 1))) (L (v 0 ⬝ (k iTmsNil)) (L (Pi (k iTm) (Pi (k iTms) (Pi (v 3 ⬝ (v 0)) (v 4 ⬝ (k iTmsCons ⬝ (v 2) ⬝ (v 1)))))) (L (k iTm) (L (k
     iTms) (v 2 ⬝ (v 1) ⬝ (v 0) ⬝ (.const iTmsRec [(.param 1)] ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 0))))))))⟩], true⟩⟩,
   ⟨iLbls, [], typeS, .induct ⟨0, 0, [iLblsNil, iLblsCons], [iLbls], true, (.succ .zero), []⟩⟩,
   ⟨iLblsNil, [], (k iLbls), .ctor iLbls 0 0 0⟩,
   ⟨iLblsCons, [], (Pi (k iNat) (Pi (k iCode) (Pi (k iLbls) (k iLbls)))), .ctor iLbls 1 0 3⟩,
   ⟨iLblsRec, [1], (Pi (Pi (k iLbls) (.sort (.param 1))) (Pi (v 0 ⬝ (k iLblsNil)) (Pi (Pi (k iNat) (Pi (k iCode) (Pi (k iLbls) (Pi (v 4 ⬝ (v 0)) (v
     5 ⬝ (k iLblsCons ⬝ (v 3) ⬝ (v 2) ⬝ (v 1))))))) (Pi (k iLbls) (v 3 ⬝ (v 0)))))), .recursor ⟨iLbls, 0, 1, 2, 0, [⟨iLblsNil, 0, (L (Pi (k iLbls)
     (.sort (.param 1))) (L (v 0 ⬝ (k iLblsNil)) (L (Pi (k iNat) (Pi (k iCode) (Pi (k iLbls) (Pi (v 4 ⬝ (v 0)) (v 5 ⬝ (k iLblsCons ⬝ (v 3) ⬝ (v 2) ⬝
     (v 1))))))) (v 1))))⟩, ⟨iLblsCons, 3, (L (Pi (k iLbls) (.sort (.param 1))) (L (v 0 ⬝ (k iLblsNil)) (L (Pi (k iNat) (Pi (k iCode) (Pi (k iLbls)
     (Pi (v 4 ⬝ (v 0)) (v 5 ⬝ (k iLblsCons ⬝ (v 3) ⬝ (v 2) ⬝ (v 1))))))) (L (k iNat) (L (k iCode) (L (k iLbls) (v 3 ⬝ (v 2) ⬝ (v 1) ⬝ (v 0) ⬝
     (.const iLblsRec [(.param 1)] ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 0)))))))))⟩], true⟩⟩,
   ⟨iCode, [], typeS, .induct ⟨0, 0, [iCodeSet, iCodeAssert, iCodeSeq, iCodeLoop], [iCode], true, (.succ .zero), []⟩⟩,
   ⟨iCodeSet, [], (Pi (k iTm) (k iCode)), .ctor iCode 0 0 1⟩,
   ⟨iCodeAssert, [], (Pi (k iFm) (k iCode)), .ctor iCode 1 0 1⟩,
   ⟨iCodeSeq, [], (Pi (k iCode) (Pi (k iCode) (k iCode))), .ctor iCode 2 0 2⟩,
   ⟨iCodeLoop, [], (Pi (k iBits) (Pi (k iCode) (k iCode))), .ctor iCode 3 0 2⟩,
   ⟨iCodeRec, [1], (Pi (Pi (k iCode) (.sort (.param 1))) (Pi (Pi (k iTm) (v 1 ⬝ (k iCodeSet ⬝ (v 0)))) (Pi (Pi (k iFm) (v 2 ⬝ (k iCodeAssert ⬝ (v
     0)))) (Pi (Pi (k iCode) (Pi (k iCode) (Pi (v 4 ⬝ (v 1)) (Pi (v 5 ⬝ (v 1)) (v 6 ⬝ (k iCodeSeq ⬝ (v 3) ⬝ (v 2))))))) (Pi (Pi (k iBits) (Pi (k
     iCode) (Pi (v 5 ⬝ (v 0)) (v 6 ⬝ (k iCodeLoop ⬝ (v 2) ⬝ (v 1)))))) (Pi (k iCode) (v 5 ⬝ (v 0)))))))), .recursor ⟨iCode, 0, 1, 4, 0, [⟨iCodeSet,
     1, (L (Pi (k iCode) (.sort (.param 1))) (L (Pi (k iTm) (v 1 ⬝ (k iCodeSet ⬝ (v 0)))) (L (Pi (k iFm) (v 2 ⬝ (k iCodeAssert ⬝ (v 0)))) (L (Pi (k
     iCode) (Pi (k iCode) (Pi (v 4 ⬝ (v 1)) (Pi (v 5 ⬝ (v 1)) (v 6 ⬝ (k iCodeSeq ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iBits) (Pi (k iCode) (Pi (v 5 ⬝ (v
     0)) (v 6 ⬝ (k iCodeLoop ⬝ (v 2) ⬝ (v 1)))))) (L (k iTm) (v 4 ⬝ (v 0))))))))⟩, ⟨iCodeAssert, 1, (L (Pi (k iCode) (.sort (.param 1))) (L (Pi (k
     iTm) (v 1 ⬝ (k iCodeSet ⬝ (v 0)))) (L (Pi (k iFm) (v 2 ⬝ (k iCodeAssert ⬝ (v 0)))) (L (Pi (k iCode) (Pi (k iCode) (Pi (v 4 ⬝ (v 1)) (Pi (v 5 ⬝
     (v 1)) (v 6 ⬝ (k iCodeSeq ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iBits) (Pi (k iCode) (Pi (v 5 ⬝ (v 0)) (v 6 ⬝ (k iCodeLoop ⬝ (v 2) ⬝ (v 1)))))) (L (k
     iFm) (v 3 ⬝ (v 0))))))))⟩, ⟨iCodeSeq, 2, (L (Pi (k iCode) (.sort (.param 1))) (L (Pi (k iTm) (v 1 ⬝ (k iCodeSet ⬝ (v 0)))) (L (Pi (k iFm) (v 2
     ⬝ (k iCodeAssert ⬝ (v 0)))) (L (Pi (k iCode) (Pi (k iCode) (Pi (v 4 ⬝ (v 1)) (Pi (v 5 ⬝ (v 1)) (v 6 ⬝ (k iCodeSeq ⬝ (v 3) ⬝ (v 2))))))) (L (Pi
     (k iBits) (Pi (k iCode) (Pi (v 5 ⬝ (v 0)) (v 6 ⬝ (k iCodeLoop ⬝ (v 2) ⬝ (v 1)))))) (L (k iCode) (L (k iCode) (v 3 ⬝ (v 1) ⬝ (v 0) ⬝ (.const
     iCodeRec [(.param 1)] ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1)) ⬝ (.const iCodeRec [(.param 1)] ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2)
     ⬝ (v 0))))))))))⟩, ⟨iCodeLoop, 2, (L (Pi (k iCode) (.sort (.param 1))) (L (Pi (k iTm) (v 1 ⬝ (k iCodeSet ⬝ (v 0)))) (L (Pi (k iFm) (v 2 ⬝ (k
     iCodeAssert ⬝ (v 0)))) (L (Pi (k iCode) (Pi (k iCode) (Pi (v 4 ⬝ (v 1)) (Pi (v 5 ⬝ (v 1)) (v 6 ⬝ (k iCodeSeq ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k
     iBits) (Pi (k iCode) (Pi (v 5 ⬝ (v 0)) (v 6 ⬝ (k iCodeLoop ⬝ (v 2) ⬝ (v 1)))))) (L (k iBits) (L (k iCode) (v 2 ⬝ (v 1) ⬝ (v 0) ⬝ (.const
     iCodeRec [(.param 1)] ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 0))))))))))⟩], true⟩⟩,
   ⟨iFm, [], typeS, .induct ⟨0, 0, [iFmTt, iFmEq, iFmAnd, iFmOr], [iFm], true, (.succ .zero), []⟩⟩,
   ⟨iFmTt, [], (k iFm), .ctor iFm 0 0 0⟩,
   ⟨iFmEq, [], (Pi (k iTm) (Pi (k iTm) (k iFm))), .ctor iFm 1 0 2⟩,
   ⟨iFmAnd, [], (Pi (k iFm) (Pi (k iFm) (k iFm))), .ctor iFm 2 0 2⟩,
   ⟨iFmOr, [], (Pi (k iFm) (Pi (k iFm) (k iFm))), .ctor iFm 3 0 2⟩,
   ⟨iFmRec, [1], (Pi (Pi (k iFm) (.sort (.param 1))) (Pi (v 0 ⬝ (k iFmTt)) (Pi (Pi (k iTm) (Pi (k iTm) (v 3 ⬝ (k iFmEq ⬝ (v 1) ⬝ (v 0))))) (Pi (Pi
     (k iFm) (Pi (k iFm) (Pi (v 4 ⬝ (v 1)) (Pi (v 5 ⬝ (v 1)) (v 6 ⬝ (k iFmAnd ⬝ (v 3) ⬝ (v 2))))))) (Pi (Pi (k iFm) (Pi (k iFm) (Pi (v 5 ⬝ (v 1))
     (Pi (v 6 ⬝ (v 1)) (v 7 ⬝ (k iFmOr ⬝ (v 3) ⬝ (v 2))))))) (Pi (k iFm) (v 5 ⬝ (v 0)))))))), .recursor ⟨iFm, 0, 1, 4, 0, [⟨iFmTt, 0, (L (Pi (k iFm)
     (.sort (.param 1))) (L (v 0 ⬝ (k iFmTt)) (L (Pi (k iTm) (Pi (k iTm) (v 3 ⬝ (k iFmEq ⬝ (v 1) ⬝ (v 0))))) (L (Pi (k iFm) (Pi (k iFm) (Pi (v 4 ⬝
     (v 1)) (Pi (v 5 ⬝ (v 1)) (v 6 ⬝ (k iFmAnd ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iFm) (Pi (k iFm) (Pi (v 5 ⬝ (v 1)) (Pi (v 6 ⬝ (v 1)) (v 7 ⬝ (k iFmOr
     ⬝ (v 3) ⬝ (v 2))))))) (v 3))))))⟩, ⟨iFmEq, 2, (L (Pi (k iFm) (.sort (.param 1))) (L (v 0 ⬝ (k iFmTt)) (L (Pi (k iTm) (Pi (k iTm) (v 3 ⬝ (k
     iFmEq ⬝ (v 1) ⬝ (v 0))))) (L (Pi (k iFm) (Pi (k iFm) (Pi (v 4 ⬝ (v 1)) (Pi (v 5 ⬝ (v 1)) (v 6 ⬝ (k iFmAnd ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iFm)
     (Pi (k iFm) (Pi (v 5 ⬝ (v 1)) (Pi (v 6 ⬝ (v 1)) (v 7 ⬝ (k iFmOr ⬝ (v 3) ⬝ (v 2))))))) (L (k iTm) (L (k iTm) (v 4 ⬝ (v 1) ⬝ (v 0)))))))))⟩,
     ⟨iFmAnd, 2, (L (Pi (k iFm) (.sort (.param 1))) (L (v 0 ⬝ (k iFmTt)) (L (Pi (k iTm) (Pi (k iTm) (v 3 ⬝ (k iFmEq ⬝ (v 1) ⬝ (v 0))))) (L (Pi (k
     iFm) (Pi (k iFm) (Pi (v 4 ⬝ (v 1)) (Pi (v 5 ⬝ (v 1)) (v 6 ⬝ (k iFmAnd ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iFm) (Pi (k iFm) (Pi (v 5 ⬝ (v 1)) (Pi (v
     6 ⬝ (v 1)) (v 7 ⬝ (k iFmOr ⬝ (v 3) ⬝ (v 2))))))) (L (k iFm) (L (k iFm) (v 3 ⬝ (v 1) ⬝ (v 0) ⬝ (.const iFmRec [(.param 1)] ⬝ (v 6) ⬝ (v 5) ⬝ (v
     4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1)) ⬝ (.const iFmRec [(.param 1)] ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 0))))))))))⟩, ⟨iFmOr, 2, (L (Pi (k iFm)
     (.sort (.param 1))) (L (v 0 ⬝ (k iFmTt)) (L (Pi (k iTm) (Pi (k iTm) (v 3 ⬝ (k iFmEq ⬝ (v 1) ⬝ (v 0))))) (L (Pi (k iFm) (Pi (k iFm) (Pi (v 4 ⬝
     (v 1)) (Pi (v 5 ⬝ (v 1)) (v 6 ⬝ (k iFmAnd ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iFm) (Pi (k iFm) (Pi (v 5 ⬝ (v 1)) (Pi (v 6 ⬝ (v 1)) (v 7 ⬝ (k iFmOr
     ⬝ (v 3) ⬝ (v 2))))))) (L (k iFm) (L (k iFm) (v 2 ⬝ (v 1) ⬝ (v 0) ⬝ (.const iFmRec [(.param 1)] ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1))
     ⬝ (.const iFmRec [(.param 1)] ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 0))))))))))⟩], true⟩⟩,
   ⟨iTm, [], typeS, .induct ⟨0, 0, [iTmLit, iTmReg, iTmRd, iTmHash, iTmAdd, iTmMul, iTmOp, iTmSig, iTmExt], [iTm], true, (.succ .zero), []⟩⟩,
   ⟨iTmLit, [], (Pi (k iBits) (k iTm)), .ctor iTm 0 0 1⟩,
   ⟨iTmReg, [], (Pi (k iNat) (k iTm)), .ctor iTm 1 0 1⟩,
   ⟨iTmRd, [], (Pi (k iTm) (Pi (k iTm) (k iTm))), .ctor iTm 2 0 2⟩,
   ⟨iTmHash, [], (Pi (k iTm) (Pi (k iTm) (k iTm))), .ctor iTm 3 0 2⟩,
   ⟨iTmAdd, [], (Pi (k iTm) (Pi (k iTm) (k iTm))), .ctor iTm 4 0 2⟩,
   ⟨iTmMul, [], (Pi (k iTm) (Pi (k iTm) (k iTm))), .ctor iTm 5 0 2⟩,
   ⟨iTmOp, [], (Pi (k iBits) (Pi (k iTm) (Pi (k iTm) (k iTm)))), .ctor iTm 6 0 3⟩,
   ⟨iTmSig, [], (Pi (k iTm) (Pi (k iTm) (Pi (k iTm) (Pi (k iTm) (k iTm))))), .ctor iTm 7 0 4⟩,
   ⟨iTmExt, [], (Pi (k iNat) (k iTm)), .ctor iTm 8 0 1⟩,
   ⟨iTmRec, [1], (Pi (Pi (k iTm) (.sort (.param 1))) (Pi (Pi (k iBits) (v 1 ⬝ (k iTmLit ⬝ (v 0)))) (Pi (Pi (k iNat) (v 2 ⬝ (k iTmReg ⬝ (v 0)))) (Pi
     (Pi (k iTm) (Pi (k iTm) (Pi (v 4 ⬝ (v 1)) (Pi (v 5 ⬝ (v 1)) (v 6 ⬝ (k iTmRd ⬝ (v 3) ⬝ (v 2))))))) (Pi (Pi (k iTm) (Pi (k iTm) (Pi (v 5 ⬝ (v 1))
     (Pi (v 6 ⬝ (v 1)) (v 7 ⬝ (k iTmHash ⬝ (v 3) ⬝ (v 2))))))) (Pi (Pi (k iTm) (Pi (k iTm) (Pi (v 6 ⬝ (v 1)) (Pi (v 7 ⬝ (v 1)) (v 8 ⬝ (k iTmAdd ⬝ (v
     3) ⬝ (v 2))))))) (Pi (Pi (k iTm) (Pi (k iTm) (Pi (v 7 ⬝ (v 1)) (Pi (v 8 ⬝ (v 1)) (v 9 ⬝ (k iTmMul ⬝ (v 3) ⬝ (v 2))))))) (Pi (Pi (k iBits) (Pi
     (k iTm) (Pi (k iTm) (Pi (v 9 ⬝ (v 1)) (Pi (v 10 ⬝ (v 1)) (v 11 ⬝ (k iTmOp ⬝ (v 4) ⬝ (v 3) ⬝ (v 2)))))))) (Pi (Pi (k iTm) (Pi (k iTm) (Pi (k
     iTm) (Pi (k iTm) (Pi (v 11 ⬝ (v 3)) (Pi (v 12 ⬝ (v 3)) (Pi (v 13 ⬝ (v 3)) (Pi (v 14 ⬝ (v 3)) (v 15 ⬝ (k iTmSig ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v
     4))))))))))) (Pi (Pi (k iNat) (v 9 ⬝ (k iTmExt ⬝ (v 0)))) (Pi (k iTm) (v 10 ⬝ (v 0))))))))))))), .recursor ⟨iTm, 0, 1, 9, 0, [⟨iTmLit, 1, (L
     (Pi (k iTm) (.sort (.param 1))) (L (Pi (k iBits) (v 1 ⬝ (k iTmLit ⬝ (v 0)))) (L (Pi (k iNat) (v 2 ⬝ (k iTmReg ⬝ (v 0)))) (L (Pi (k iTm) (Pi (k
     iTm) (Pi (v 4 ⬝ (v 1)) (Pi (v 5 ⬝ (v 1)) (v 6 ⬝ (k iTmRd ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 5 ⬝ (v 1)) (Pi (v 6 ⬝ (v 1))
     (v 7 ⬝ (k iTmHash ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 6 ⬝ (v 1)) (Pi (v 7 ⬝ (v 1)) (v 8 ⬝ (k iTmAdd ⬝ (v 3) ⬝ (v 2)))))))
     (L (Pi (k iTm) (Pi (k iTm) (Pi (v 7 ⬝ (v 1)) (Pi (v 8 ⬝ (v 1)) (v 9 ⬝ (k iTmMul ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iBits) (Pi (k iTm) (Pi (k iTm)
     (Pi (v 9 ⬝ (v 1)) (Pi (v 10 ⬝ (v 1)) (v 11 ⬝ (k iTmOp ⬝ (v 4) ⬝ (v 3) ⬝ (v 2)))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (k iTm) (Pi (k iTm) (Pi (v
     11 ⬝ (v 3)) (Pi (v 12 ⬝ (v 3)) (Pi (v 13 ⬝ (v 3)) (Pi (v 14 ⬝ (v 3)) (v 15 ⬝ (k iTmSig ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4))))))))))) (L (Pi (k
     iNat) (v 9 ⬝ (k iTmExt ⬝ (v 0)))) (L (k iBits) (v 9 ⬝ (v 0)))))))))))))⟩, ⟨iTmReg, 1, (L (Pi (k iTm) (.sort (.param 1))) (L (Pi (k iBits) (v 1
     ⬝ (k iTmLit ⬝ (v 0)))) (L (Pi (k iNat) (v 2 ⬝ (k iTmReg ⬝ (v 0)))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 4 ⬝ (v 1)) (Pi (v 5 ⬝ (v 1)) (v 6 ⬝ (k
     iTmRd ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 5 ⬝ (v 1)) (Pi (v 6 ⬝ (v 1)) (v 7 ⬝ (k iTmHash ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k
     iTm) (Pi (k iTm) (Pi (v 6 ⬝ (v 1)) (Pi (v 7 ⬝ (v 1)) (v 8 ⬝ (k iTmAdd ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 7 ⬝ (v 1)) (Pi (v
     8 ⬝ (v 1)) (v 9 ⬝ (k iTmMul ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iBits) (Pi (k iTm) (Pi (k iTm) (Pi (v 9 ⬝ (v 1)) (Pi (v 10 ⬝ (v 1)) (v 11 ⬝ (k
     iTmOp ⬝ (v 4) ⬝ (v 3) ⬝ (v 2)))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (k iTm) (Pi (k iTm) (Pi (v 11 ⬝ (v 3)) (Pi (v 12 ⬝ (v 3)) (Pi (v 13 ⬝ (v
     3)) (Pi (v 14 ⬝ (v 3)) (v 15 ⬝ (k iTmSig ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4))))))))))) (L (Pi (k iNat) (v 9 ⬝ (k iTmExt ⬝ (v 0)))) (L (k iNat) (v 8
     ⬝ (v 0)))))))))))))⟩, ⟨iTmRd, 2, (L (Pi (k iTm) (.sort (.param 1))) (L (Pi (k iBits) (v 1 ⬝ (k iTmLit ⬝ (v 0)))) (L (Pi (k iNat) (v 2 ⬝ (k
     iTmReg ⬝ (v 0)))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 4 ⬝ (v 1)) (Pi (v 5 ⬝ (v 1)) (v 6 ⬝ (k iTmRd ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iTm) (Pi (k
     iTm) (Pi (v 5 ⬝ (v 1)) (Pi (v 6 ⬝ (v 1)) (v 7 ⬝ (k iTmHash ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 6 ⬝ (v 1)) (Pi (v 7 ⬝ (v 1))
     (v 8 ⬝ (k iTmAdd ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 7 ⬝ (v 1)) (Pi (v 8 ⬝ (v 1)) (v 9 ⬝ (k iTmMul ⬝ (v 3) ⬝ (v 2))))))) (L
     (Pi (k iBits) (Pi (k iTm) (Pi (k iTm) (Pi (v 9 ⬝ (v 1)) (Pi (v 10 ⬝ (v 1)) (v 11 ⬝ (k iTmOp ⬝ (v 4) ⬝ (v 3) ⬝ (v 2)))))))) (L (Pi (k iTm) (Pi
     (k iTm) (Pi (k iTm) (Pi (k iTm) (Pi (v 11 ⬝ (v 3)) (Pi (v 12 ⬝ (v 3)) (Pi (v 13 ⬝ (v 3)) (Pi (v 14 ⬝ (v 3)) (v 15 ⬝ (k iTmSig ⬝ (v 7) ⬝ (v 6) ⬝
     (v 5) ⬝ (v 4))))))))))) (L (Pi (k iNat) (v 9 ⬝ (k iTmExt ⬝ (v 0)))) (L (k iTm) (L (k iTm) (v 8 ⬝ (v 1) ⬝ (v 0) ⬝ (.const iTmRec [(.param 1)] ⬝
     (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1)) ⬝ (.const iTmRec [(.param 1)] ⬝ (v 11) ⬝ (v 10) ⬝ (v
     9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 0)))))))))))))))⟩, ⟨iTmHash, 2, (L (Pi (k iTm) (.sort (.param 1))) (L (Pi (k
     iBits) (v 1 ⬝ (k iTmLit ⬝ (v 0)))) (L (Pi (k iNat) (v 2 ⬝ (k iTmReg ⬝ (v 0)))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 4 ⬝ (v 1)) (Pi (v 5 ⬝ (v 1))
     (v 6 ⬝ (k iTmRd ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 5 ⬝ (v 1)) (Pi (v 6 ⬝ (v 1)) (v 7 ⬝ (k iTmHash ⬝ (v 3) ⬝ (v 2))))))) (L
     (Pi (k iTm) (Pi (k iTm) (Pi (v 6 ⬝ (v 1)) (Pi (v 7 ⬝ (v 1)) (v 8 ⬝ (k iTmAdd ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 7 ⬝ (v 1))
     (Pi (v 8 ⬝ (v 1)) (v 9 ⬝ (k iTmMul ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iBits) (Pi (k iTm) (Pi (k iTm) (Pi (v 9 ⬝ (v 1)) (Pi (v 10 ⬝ (v 1)) (v 11 ⬝
     (k iTmOp ⬝ (v 4) ⬝ (v 3) ⬝ (v 2)))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (k iTm) (Pi (k iTm) (Pi (v 11 ⬝ (v 3)) (Pi (v 12 ⬝ (v 3)) (Pi (v 13 ⬝ (v
     3)) (Pi (v 14 ⬝ (v 3)) (v 15 ⬝ (k iTmSig ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4))))))))))) (L (Pi (k iNat) (v 9 ⬝ (k iTmExt ⬝ (v 0)))) (L (k iTm) (L (k
     iTm) (v 7 ⬝ (v 1) ⬝ (v 0) ⬝ (.const iTmRec [(.param 1)] ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v
     1)) ⬝ (.const iTmRec [(.param 1)] ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 0)))))))))))))))⟩,
     ⟨iTmAdd, 2, (L (Pi (k iTm) (.sort (.param 1))) (L (Pi (k iBits) (v 1 ⬝ (k iTmLit ⬝ (v 0)))) (L (Pi (k iNat) (v 2 ⬝ (k iTmReg ⬝ (v 0)))) (L (Pi
     (k iTm) (Pi (k iTm) (Pi (v 4 ⬝ (v 1)) (Pi (v 5 ⬝ (v 1)) (v 6 ⬝ (k iTmRd ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 5 ⬝ (v 1)) (Pi
     (v 6 ⬝ (v 1)) (v 7 ⬝ (k iTmHash ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 6 ⬝ (v 1)) (Pi (v 7 ⬝ (v 1)) (v 8 ⬝ (k iTmAdd ⬝ (v 3) ⬝
     (v 2))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 7 ⬝ (v 1)) (Pi (v 8 ⬝ (v 1)) (v 9 ⬝ (k iTmMul ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iBits) (Pi (k iTm)
     (Pi (k iTm) (Pi (v 9 ⬝ (v 1)) (Pi (v 10 ⬝ (v 1)) (v 11 ⬝ (k iTmOp ⬝ (v 4) ⬝ (v 3) ⬝ (v 2)))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (k iTm) (Pi (k
     iTm) (Pi (v 11 ⬝ (v 3)) (Pi (v 12 ⬝ (v 3)) (Pi (v 13 ⬝ (v 3)) (Pi (v 14 ⬝ (v 3)) (v 15 ⬝ (k iTmSig ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4))))))))))) (L
     (Pi (k iNat) (v 9 ⬝ (k iTmExt ⬝ (v 0)))) (L (k iTm) (L (k iTm) (v 6 ⬝ (v 1) ⬝ (v 0) ⬝ (.const iTmRec [(.param 1)] ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝
     (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1)) ⬝ (.const iTmRec [(.param 1)] ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 6)
     ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 0)))))))))))))))⟩, ⟨iTmMul, 2, (L (Pi (k iTm) (.sort (.param 1))) (L (Pi (k iBits) (v 1 ⬝ (k iTmLit ⬝ (v
     0)))) (L (Pi (k iNat) (v 2 ⬝ (k iTmReg ⬝ (v 0)))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 4 ⬝ (v 1)) (Pi (v 5 ⬝ (v 1)) (v 6 ⬝ (k iTmRd ⬝ (v 3) ⬝ (v
     2))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 5 ⬝ (v 1)) (Pi (v 6 ⬝ (v 1)) (v 7 ⬝ (k iTmHash ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi
     (v 6 ⬝ (v 1)) (Pi (v 7 ⬝ (v 1)) (v 8 ⬝ (k iTmAdd ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 7 ⬝ (v 1)) (Pi (v 8 ⬝ (v 1)) (v 9 ⬝ (k
     iTmMul ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iBits) (Pi (k iTm) (Pi (k iTm) (Pi (v 9 ⬝ (v 1)) (Pi (v 10 ⬝ (v 1)) (v 11 ⬝ (k iTmOp ⬝ (v 4) ⬝ (v 3) ⬝
     (v 2)))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (k iTm) (Pi (k iTm) (Pi (v 11 ⬝ (v 3)) (Pi (v 12 ⬝ (v 3)) (Pi (v 13 ⬝ (v 3)) (Pi (v 14 ⬝ (v 3)) (v
     15 ⬝ (k iTmSig ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4))))))))))) (L (Pi (k iNat) (v 9 ⬝ (k iTmExt ⬝ (v 0)))) (L (k iTm) (L (k iTm) (v 5 ⬝ (v 1) ⬝ (v 0)
     ⬝ (.const iTmRec [(.param 1)] ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 1)) ⬝ (.const iTmRec
     [(.param 1)] ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 2) ⬝ (v 0)))))))))))))))⟩, ⟨iTmOp, 3, (L (Pi (k
     iTm) (.sort (.param 1))) (L (Pi (k iBits) (v 1 ⬝ (k iTmLit ⬝ (v 0)))) (L (Pi (k iNat) (v 2 ⬝ (k iTmReg ⬝ (v 0)))) (L (Pi (k iTm) (Pi (k iTm)
     (Pi (v 4 ⬝ (v 1)) (Pi (v 5 ⬝ (v 1)) (v 6 ⬝ (k iTmRd ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 5 ⬝ (v 1)) (Pi (v 6 ⬝ (v 1)) (v 7 ⬝
     (k iTmHash ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 6 ⬝ (v 1)) (Pi (v 7 ⬝ (v 1)) (v 8 ⬝ (k iTmAdd ⬝ (v 3) ⬝ (v 2))))))) (L (Pi
     (k iTm) (Pi (k iTm) (Pi (v 7 ⬝ (v 1)) (Pi (v 8 ⬝ (v 1)) (v 9 ⬝ (k iTmMul ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iBits) (Pi (k iTm) (Pi (k iTm) (Pi (v
     9 ⬝ (v 1)) (Pi (v 10 ⬝ (v 1)) (v 11 ⬝ (k iTmOp ⬝ (v 4) ⬝ (v 3) ⬝ (v 2)))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (k iTm) (Pi (k iTm) (Pi (v 11 ⬝ (v
     3)) (Pi (v 12 ⬝ (v 3)) (Pi (v 13 ⬝ (v 3)) (Pi (v 14 ⬝ (v 3)) (v 15 ⬝ (k iTmSig ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4))))))))))) (L (Pi (k iNat) (v 9 ⬝
     (k iTmExt ⬝ (v 0)))) (L (k iBits) (L (k iTm) (L (k iTm) (v 5 ⬝ (v 2) ⬝ (v 1) ⬝ (v 0) ⬝ (.const iTmRec [(.param 1)] ⬝ (v 12) ⬝ (v 11) ⬝ (v 10) ⬝
     (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 1)) ⬝ (.const iTmRec [(.param 1)] ⬝ (v 12) ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7)
     ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 0))))))))))))))))⟩, ⟨iTmSig, 4, (L (Pi (k iTm) (.sort (.param 1))) (L (Pi (k iBits) (v 1 ⬝ (k iTmLit ⬝ (v
     0)))) (L (Pi (k iNat) (v 2 ⬝ (k iTmReg ⬝ (v 0)))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 4 ⬝ (v 1)) (Pi (v 5 ⬝ (v 1)) (v 6 ⬝ (k iTmRd ⬝ (v 3) ⬝ (v
     2))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 5 ⬝ (v 1)) (Pi (v 6 ⬝ (v 1)) (v 7 ⬝ (k iTmHash ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi
     (v 6 ⬝ (v 1)) (Pi (v 7 ⬝ (v 1)) (v 8 ⬝ (k iTmAdd ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 7 ⬝ (v 1)) (Pi (v 8 ⬝ (v 1)) (v 9 ⬝ (k
     iTmMul ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iBits) (Pi (k iTm) (Pi (k iTm) (Pi (v 9 ⬝ (v 1)) (Pi (v 10 ⬝ (v 1)) (v 11 ⬝ (k iTmOp ⬝ (v 4) ⬝ (v 3) ⬝
     (v 2)))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (k iTm) (Pi (k iTm) (Pi (v 11 ⬝ (v 3)) (Pi (v 12 ⬝ (v 3)) (Pi (v 13 ⬝ (v 3)) (Pi (v 14 ⬝ (v 3)) (v
     15 ⬝ (k iTmSig ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4))))))))))) (L (Pi (k iNat) (v 9 ⬝ (k iTmExt ⬝ (v 0)))) (L (k iTm) (L (k iTm) (L (k iTm) (L (k
     iTm) (v 5 ⬝ (v 3) ⬝ (v 2) ⬝ (v 1) ⬝ (v 0) ⬝ (.const iTmRec [(.param 1)] ⬝ (v 13) ⬝ (v 12) ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝
     (v 5) ⬝ (v 4) ⬝ (v 3)) ⬝ (.const iTmRec [(.param 1)] ⬝ (v 13) ⬝ (v 12) ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v
     2)) ⬝ (.const iTmRec [(.param 1)] ⬝ (v 13) ⬝ (v 12) ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 1)) ⬝ (.const iTmRec
     [(.param 1)] ⬝ (v 13) ⬝ (v 12) ⬝ (v 11) ⬝ (v 10) ⬝ (v 9) ⬝ (v 8) ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4) ⬝ (v 0)))))))))))))))))⟩, ⟨iTmExt, 1, (L (Pi
     (k iTm) (.sort (.param 1))) (L (Pi (k iBits) (v 1 ⬝ (k iTmLit ⬝ (v 0)))) (L (Pi (k iNat) (v 2 ⬝ (k iTmReg ⬝ (v 0)))) (L (Pi (k iTm) (Pi (k iTm)
     (Pi (v 4 ⬝ (v 1)) (Pi (v 5 ⬝ (v 1)) (v 6 ⬝ (k iTmRd ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 5 ⬝ (v 1)) (Pi (v 6 ⬝ (v 1)) (v 7 ⬝
     (k iTmHash ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (v 6 ⬝ (v 1)) (Pi (v 7 ⬝ (v 1)) (v 8 ⬝ (k iTmAdd ⬝ (v 3) ⬝ (v 2))))))) (L (Pi
     (k iTm) (Pi (k iTm) (Pi (v 7 ⬝ (v 1)) (Pi (v 8 ⬝ (v 1)) (v 9 ⬝ (k iTmMul ⬝ (v 3) ⬝ (v 2))))))) (L (Pi (k iBits) (Pi (k iTm) (Pi (k iTm) (Pi (v
     9 ⬝ (v 1)) (Pi (v 10 ⬝ (v 1)) (v 11 ⬝ (k iTmOp ⬝ (v 4) ⬝ (v 3) ⬝ (v 2)))))))) (L (Pi (k iTm) (Pi (k iTm) (Pi (k iTm) (Pi (k iTm) (Pi (v 11 ⬝ (v
     3)) (Pi (v 12 ⬝ (v 3)) (Pi (v 13 ⬝ (v 3)) (Pi (v 14 ⬝ (v 3)) (v 15 ⬝ (k iTmSig ⬝ (v 7) ⬝ (v 6) ⬝ (v 5) ⬝ (v 4))))))))))) (L (Pi (k iNat) (v 9 ⬝
     (k iTmExt ⬝ (v 0)))) (L (k iNat) (v 1 ⬝ (v 0)))))))))))))⟩], true⟩⟩,
   ⟨iPorts, [], typeS, .induct ⟨0, 0, [iPortsNil, iPortsCons], [iPorts], true, (.succ .zero), []⟩⟩,
   ⟨iPortsNil, [], (k iPorts), .ctor iPorts 0 0 0⟩,
   ⟨iPortsCons, [], (Pi (k iNat) (Pi (k iBits) (Pi (k iPorts) (k iPorts)))), .ctor iPorts 1 0 3⟩,
   ⟨iPortsRec, [1], (Pi (Pi (k iPorts) (.sort (.param 1))) (Pi (v 0 ⬝ (k iPortsNil)) (Pi (Pi (k iNat) (Pi (k iBits) (Pi (k iPorts) (Pi (v 4 ⬝ (v 0))
     (v 5 ⬝ (k iPortsCons ⬝ (v 3) ⬝ (v 2) ⬝ (v 1))))))) (Pi (k iPorts) (v 3 ⬝ (v 0)))))), .recursor ⟨iPorts, 0, 1, 2, 0, [⟨iPortsNil, 0, (L (Pi (k
     iPorts) (.sort (.param 1))) (L (v 0 ⬝ (k iPortsNil)) (L (Pi (k iNat) (Pi (k iBits) (Pi (k iPorts) (Pi (v 4 ⬝ (v 0)) (v 5 ⬝ (k iPortsCons ⬝ (v
     3) ⬝ (v 2) ⬝ (v 1))))))) (v 1))))⟩, ⟨iPortsCons, 3, (L (Pi (k iPorts) (.sort (.param 1))) (L (v 0 ⬝ (k iPortsNil)) (L (Pi (k iNat) (Pi (k
     iBits) (Pi (k iPorts) (Pi (v 4 ⬝ (v 0)) (v 5 ⬝ (k iPortsCons ⬝ (v 3) ⬝ (v 2) ⬝ (v 1))))))) (L (k iNat) (L (k iBits) (L (k iPorts) (v 3 ⬝ (v 2)
     ⬝ (v 1) ⬝ (v 0) ⬝ (.const iPortsRec [(.param 1)] ⬝ (v 5) ⬝ (v 4) ⬝ (v 3) ⬝ (v 0)))))))))⟩], true⟩⟩] ++ prelude

def env : Env := ⟨entries, none⟩

/-! ## The statements about given arguments -/

open PanZk.ZkLean.VaultFloor (Bits)
open PanZk.ZkLean.AgileVerifier (Tm Fm Code Tms Ports Lbls)

def tmE : Tm → Expr
  | .lit b => k iTmLit ⬝ bitsE b
  | .reg r => k iTmReg ⬝ indexE r
  | .rd t i => k iTmRd ⬝ tmE t ⬝ tmE i
  | .hash a b => k iTmHash ⬝ tmE a ⬝ tmE b
  | .add a b => k iTmAdd ⬝ tmE a ⬝ tmE b
  | .mul a b => k iTmMul ⬝ tmE a ⬝ tmE b
  | .op o a b => k iTmOp ⬝ bitsE o ⬝ tmE a ⬝ tmE b
  | .sig key m r s => k iTmSig ⬝ tmE key ⬝ tmE m ⬝ tmE r ⬝ tmE s
  | .ext n => k iTmExt ⬝ indexE n

def fmE : Fm → Expr
  | .tt => k iFmTt
  | .eq a b => k iFmEq ⬝ tmE a ⬝ tmE b
  | .and f g => k iFmAnd ⬝ fmE f ⬝ fmE g
  | .or f g => k iFmOr ⬝ fmE f ⬝ fmE g

def codeE : Code → Expr
  | .set e => k iCodeSet ⬝ tmE e
  | .assert f => k iCodeAssert ⬝ fmE f
  | .seq c d => k iCodeSeq ⬝ codeE c ⬝ codeE d
  | .loop n c => k iCodeLoop ⬝ bitsE n ⬝ codeE c

def tmsE : Tms → Expr
  | .nil => k iTmsNil
  | .cons t r => k iTmsCons ⬝ tmE t ⬝ tmsE r

def portsE : Ports → Expr
  | .nil => k iPortsNil
  | .cons kind cap r => k iPortsCons ⬝ indexE kind ⬝ bitsE cap ⬝ portsE r

def lblsE : Lbls → Expr
  | .nil => k iLblsNil
  | .cons n spec r => k iLblsCons ⬝ indexE n ⬝ codeE spec ⬝ lblsE r

/-- `AdmitsVerifier ports exit permitted code vk rounds bound com view inv labels`. -/
def goalE (ports : Ports) (exit : Nat) (permitted : Lbls) (code : Code) (vk : Tms) (rounds : Nat) (bound : Bits) (com : Tm) (view : Tms) (inv : Fm)
    (labels : Lbls) : Expr :=
  k iAdmitsVerifier ⬝ portsE ports ⬝ indexE exit ⬝ lblsE permitted ⬝ codeE code ⬝ tmsE vk ⬝ indexE rounds ⬝ bitsE bound ⬝ tmE com ⬝ tmsE view ⬝
    fmE inv ⬝ lblsE labels

/-- `CagedVerifier ports permitted code vk rounds bound com view inv labels`. -/
def goalCagedE (ports : Ports) (permitted : Lbls) (code : Code) (vk : Tms) (rounds : Nat) (bound : Bits) (com : Tm) (view : Tms) (inv : Fm)
    (labels : Lbls) : Expr :=
  k iCagedVerifier ⬝ portsE ports ⬝ lblsE permitted ⬝ codeE code ⬝ tmsE vk ⬝ indexE rounds ⬝ bitsE bound ⬝ tmE com ⬝ tmsE view ⬝ fmE inv ⬝
    lblsE labels

/-- `Refines code vk rounds bound spec`. -/
def goalRefinesE (code : Code) (vk : Tms) (rounds : Nat) (bound : Bits) (spec : Code) : Expr :=
  k iRefines ⬝ codeE code ⬝ tmsE vk ⬝ indexE rounds ⬝ bitsE bound ⬝ codeE spec

/-- `Migrates code vk rounds bound com view inv com' view' inv'`. -/
def goalMigratesE (code : Code) (vk : Tms) (rounds : Nat) (bound : Bits) (com : Tm) (view : Tms) (inv : Fm) (com' : Tm) (view' : Tms) (inv' : Fm) :
    Expr :=
  k iMigrates ⬝ codeE code ⬝ tmsE vk ⬝ indexE rounds ⬝ bitsE bound ⬝ tmE com ⬝ tmsE view ⬝ fmE inv ⬝ tmE com' ⬝ tmsE view' ⬝ fmE inv'

/-- `ParetoEquiv ports code vk com view inv code' vk' com' view' inv' to nxt wit back nxt' wit'`. -/
def goalParetoE (ports : Ports) (code : Code) (vk : Tms) (com : Tm) (view : Tms) (inv : Fm) (code' : Code) (vk' : Tms) (com' : Tm) (view' : Tms)
    (inv' : Fm) (to nxt wit back nxt' wit' : Tms) : Expr :=
  k iParetoEquiv ⬝ portsE ports ⬝ codeE code ⬝ tmsE vk ⬝ tmE com ⬝ tmsE view ⬝ fmE inv ⬝ codeE code' ⬝ tmsE vk' ⬝ tmE com' ⬝ tmsE view' ⬝
    fmE inv' ⬝ tmsE to ⬝ tmsE nxt ⬝ tmsE wit ⬝ tmsE back ⬝ tmsE nxt' ⬝ tmsE wit'

end PanZk.ZkLean.AgileVerifierEnv
