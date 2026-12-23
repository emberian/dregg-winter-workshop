-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.InductiveSynth
import PanZk.ZkLean.VaultFloor

/-!
# PanZk.ZkLean.KernelPrelude — the constants that every exported statement starts from

`prelude` is what `PanZk.ZkLean.LeanExport` makes of the constants an interface lists first: `Eq`, `rfl`, `congrArg`, `And`, `Exists`,
`True`, `Nat` and the numbers by their bits `num`, with what these use. They get the same names, `iEq … iNum`, in every environment that
lists them first. `PanZk.ZkLean.KernelPreludeModel` says what they stand for.
-/

namespace PanZk.ZkLean.KernelPrelude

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

/-! ## Declarations -/

abbrev k (c : Nat) : Expr := .const c []
abbrev propS : Expr := .sort .zero
abbrev typeS : Expr := .sort (.succ .zero)
local notation "Pi" => Expr.forallE
local notation "L" => Expr.lam
local notation "v" => Expr.bvar
local infixl:90 " ⬝ " => Expr.app

def addBody : Expr := L (k iNat) (L (k iNat) (.const iNatRec [(.succ .zero)] ⬝ (L (k iNat) (k iNat)) ⬝ (v 1) ⬝ (L (k iNat) (L (k iNat) (k iNatSucc ⬝
  (v 0)))) ⬝ (v 0)))
def numBody : Expr := L (k iBits) (.const iBitsRec [(.succ .zero)] ⬝ (L (k iBits) (k iNat)) ⬝ (k iNatZero) ⬝ (L (k iBits) (L (k iNat) (k iAdd ⬝ (v 0)
  ⬝ (v 0)))) ⬝ (L (k iBits) (L (k iNat) (k iNatSucc ⬝ (k iAdd ⬝ (v 0) ⬝ (v 0))))) ⬝ (v 0))

/-- The declarations, newest first. -/
def prelude : List ConstInfo :=
  [⟨iNum, [], (Pi (k iBits) (k iNat)), .defn numBody⟩,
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

/-! ## Closed terms -/

open PanZk.ZkLean.VaultFloor (Bits)

def bitsE : Bits → Expr
  | .nil => k iBitsNil
  | .b0 b => k iBitsB0 ⬝ bitsE b
  | .b1 b => k iBitsB1 ⬝ bitsE b

/-- A numeral of the kernel's: `Nat.succ (… Nat.zero)`. -/
def indexE : Nat → Expr
  | 0 => k iNatZero
  | n + 1 => k iNatSucc ⬝ indexE n

end PanZk.ZkLean.KernelPrelude
