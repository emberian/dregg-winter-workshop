-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsBytes
import PanZk.Zkvm.PublicHttpsJsonScalar

/-! # The public HTTPS scanner's byte classes and scalar step

Only the low bit of the continuation gate is relevant to an enabled
requirement. The selected next state is computed even on a disabled
step. Its validity is asserted only on continuation.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

/- The accumulator of a long series of SemBWP steps has one wire bound
per returned value and an increasing sequence of wire counts. Follow
those inequalities directly, avoiding an arithmetic search through
the whole series at each operand. -/
open Lean Meta Elab Tactic in
elab "jsonIdx" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  let strict := target.isAppOfArity ``LT.lt 4
  unless strict || target.isAppOfArity ``LE.le 4 do throwError "expected a wire bound"
  let lhs := target.getAppArgs[2]!.consumeMData
  let rhs := target.getAppArgs[3]!.consumeMData
  let mut bounds : Std.HashMap Expr Expr := {}
  bounds := bounds.insert rhs (mkApp (mkConst ``Nat.le_refl) rhs)
  let lctx ← getLCtx
  for id in lctx.getFVarIds.reverse do
    let d := lctx.get! id
    let ty := d.type.consumeMData
    let lt := ty.isAppOfArity ``LT.lt 4
    unless lt || ty.isAppOfArity ``LE.le 4 do continue
    let b := ty.getAppArgs[3]!.consumeMData
    let some h := bounds[b]? | continue
    let a := ty.getAppArgs[2]!.consumeMData
    if strict && lt && a == lhs then
      closeMainGoalUsing `jsonIdx fun _ _ => pure <|
        mkApp5 (mkConst ``Nat.lt_of_lt_of_le) a b rhs d.toExpr h
      return
    unless a.isFVar do continue
    if bounds.contains a then continue
    let ab := if lt then mkApp3 (mkConst ``Nat.le_of_lt) a b d.toExpr else d.toExpr
    let ar := mkApp5 (mkConst ``Nat.le_trans) a b rhs ab h
    if !strict && a == lhs then
      closeMainGoalUsing `jsonIdx fun _ _ => pure ar
      return
    bounds := bounds.insert a ar
  throwError "missing wire bound {target}"

open Lean Meta Elab Tactic in
elab "jsonOp" : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  unless tgt.isAppOfArity ``SemBWP 11 do throwError "expected SemBWP"
  let m := tgt.getAppArgs[9]!.consumeMData.headBeta
  unless m.isAppOfArity ``Bind.bind 6 do throwError "end of binds"
  let some n := m.getAppArgs[4]!.consumeMData.getAppFn.constName? | throwError "expected a wire operation"
  let rule ←
    if n == ``constW then `(wp_constW _)
    else if n == ``andW then `(wp_andW (by jsonIdx) (by jsonIdx))
    else if n == ``orW then `(wp_orW (by jsonIdx) (by jsonIdx))
    else if n == ``eqW then `(wp_eqW (by jsonIdx) (by jsonIdx))
    else if n == ``leW then `(wp_leW (by jsonIdx) (by jsonIdx))
    else if n == ``muxW then `(wp_muxW (by jsonIdx) (by jsonIdx) (by jsonIdx))
    else throwError "unhandled operation {n}"
  evalTactic (← `(tactic| refine (SemBWP.of_semWP $rule).step ?_))
  evalTactic (← `(tactic| (intro _ _ _ _ ⟨_, _, _, _⟩; try dsimp only)))

def delimiter (b : Nat) : Bool :=
  ((decide (b = 32) || decide (b = 9)) || (decide (b = 10) || decide (b = 13))) ||
    ((decide (b = 44) || decide (b = 125)) || decide (b = 93))

structure Classified (V : Nat → Word) (n : Nat) (f : JsonByteFlags) (b : Nat) : Prop where
  isWS : f.isWS.id < n ∧ (V f.isWS.id).getLsbD 0 = ((decide (b = 32) || decide (b = 9)) || (decide (b = 10) || decide (b = 13)))
  isLBrace : f.isLBrace.id < n ∧ (V f.isLBrace.id).getLsbD 0 = decide (b = 123)
  isRBrace : f.isRBrace.id < n ∧ (V f.isRBrace.id).getLsbD 0 = decide (b = 125)
  isLBrack : f.isLBrack.id < n ∧ (V f.isLBrack.id).getLsbD 0 = decide (b = 91)
  isRBrack : f.isRBrack.id < n ∧ (V f.isRBrack.id).getLsbD 0 = decide (b = 93)
  isQuote : f.isQuote.id < n ∧ (V f.isQuote.id).getLsbD 0 = decide (b = 34)
  isBackslash : f.isBackslash.id < n ∧ (V f.isBackslash.id).getLsbD 0 = decide (b = 92)
  isColon : f.isColon.id < n ∧ (V f.isColon.id).getLsbD 0 = decide (b = 58)
  isComma : f.isComma.id < n ∧ (V f.isComma.id).getLsbD 0 = decide (b = 44)
  isZeroDig : f.isZeroDig.id < n ∧ (V f.isZeroDig.id).getLsbD 0 = decide (b = 48)
  isDig19 : f.isDig19.id < n ∧ (V f.isDig19.id).getLsbD 0 = (nonzeroDigit b)
  isDig : f.isDig.id < n ∧ (V f.isDig.id).getLsbD 0 = (digit b)
  isMinus : f.isMinus.id < n ∧ (V f.isMinus.id).getLsbD 0 = decide (b = 45)
  isPlus : f.isPlus.id < n ∧ (V f.isPlus.id).getLsbD 0 = decide (b = 43)
  isDot : f.isDot.id < n ∧ (V f.isDot.id).getLsbD 0 = decide (b = 46)
  isExpE : f.isExpE.id < n ∧ (V f.isExpE.id).getLsbD 0 = (expByte b)
  isLowerT : f.isLowerT.id < n ∧ (V f.isLowerT.id).getLsbD 0 = decide (b = 116)
  isLowerF : f.isLowerF.id < n ∧ (V f.isLowerF.id).getLsbD 0 = decide (b = 102)
  isLowerN : f.isLowerN.id < n ∧ (V f.isLowerN.id).getLsbD 0 = decide (b = 110)
  isScalarStart : f.isScalarStart.id < n ∧ (V f.isScalarStart.id).getLsbD 0 = (starts b)
  skStart : f.skStart.id < n ∧ (V f.skStart.id).toNat = (initial b)
  isDelim : f.isDelim.id < n ∧ (V f.isDelim.id).getLsbD 0 = (delimiter b)

variable {mem : Heap} {sp : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
  {g : W .mask} {n : Nat} {es : ESt}

private theorem eqNat (x y : Word) :
    decide (x = y) = decide (x.toNat = y.toNat) := by simp only [BitVec.toNat_inj]

private theorem toNat_mux (c : Prop) [Decidable c] (x y : Word) :
    (if c then x else y).toNat = if c then x.toNat else y.toNat := by split <;> rfl

theorem byteClass_bwp {b one five : U} (hb : b.id < n) (h1 : one.id < n) (h5 : five.id < n)
    (v1 : V one.id = 1#64) (v5 : V five.id = 5#64) :
    SemBWP mem sp CallOk V g true n es (jsonByteClass b one five)
      (fun f n' _ => n ≤ n' ∧ Classified V n' f (V b.id).toNat) := by
  unfold jsonByteClass lit
  repeat jsonOp
  refine SemBWP.pure fun _ _ _ => ⟨by jsonIdx, ?_⟩
  constructor <;> refine ⟨by dsimp only; jsonIdx, ?_⟩
  all_goals
    simp only [*, BitVec.getLsbD_or, BitVec.getLsbD_and, maskOf_getLsbD_zero, toNat_mux,
      eqNat, initial, decide_eq_true_eq] <;> rfl

theorem scalarDfa_bwp {c : W .mask} {k b one two three four five six seven : U}
    {f : JsonByteFlags} {m : Nat} (hc : c.id < n) (hk : k.id < n) (hb : b.id < n)
    (h1 : one.id < n) (h2 : two.id < n) (h3 : three.id < n) (h4 : four.id < n)
    (h5 : five.id < n) (h6 : six.id < n) (h7 : seven.id < n)
    (v1 : V one.id = 1#64) (v2 : V two.id = 2#64) (v3 : V three.id = 3#64)
    (v4 : V four.id = 4#64) (v5 : V five.id = 5#64) (v6 : V six.id = 6#64)
    (v7 : V seven.id = 7#64) (cf : Classified V m f (V b.id).toNat) (le : m ≤ n) :
    SemBWP mem sp CallOk V g true n es (jsonScalarDfa c k b one two three four five six seven f)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
        (V o.id).toNat = (advance (V k.id).toNat (V b.id).toNat).2 ∧
        ((V c.id).getLsbD 0 = true → (advance (V k.id).toNat (V b.id).toNat).1 = true)) := by
  obtain ⟨_, z⟩ := cf.isZeroDig
  obtain ⟨_, nz⟩ := cf.isDig19
  obtain ⟨_, dig⟩ := cf.isDig
  obtain ⟨_, dot⟩ := cf.isDot
  obtain ⟨_, exp⟩ := cf.isExpE
  obtain ⟨_, plus⟩ := cf.isPlus
  obtain ⟨_, minus⟩ := cf.isMinus
  -- Move the shared upper bound after the projections for the backwards scan.
  revert le
  intro le
  unfold jsonScalarDfa lit
  repeat jsonOp
  refine bwp_withGuard_bind (cond := c) (by jsonIdx) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by jsonIdx))).weaken ?_
  intro _ _ _ _ ⟨_, _, gate⟩
  repeat jsonOp
  refine (SemBWP.of_semWP (wp_muxW (by jsonIdx) (by jsonIdx) (by jsonIdx))).weaken ?_
  intro out _ _ _ ⟨_, ho, _, hv⟩
  refine ⟨by jsonIdx, ho, ?_, fun h => ?_⟩
  · simp only [*, BitVec.getLsbD_or, BitVec.getLsbD_and, maskOf_getLsbD_zero, toNat_mux,
      eqNat] <;> rfl
  · have ok := gate (by rw [h]; rfl)
    simp only [*, BitVec.getLsbD_or, BitVec.getLsbD_and, maskOf_getLsbD_zero, eqNat] at ok
    exact ok

#assert_std_axioms byteClass_bwp scalarDfa_bwp
#print axioms scalarDfa_bwp

end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
