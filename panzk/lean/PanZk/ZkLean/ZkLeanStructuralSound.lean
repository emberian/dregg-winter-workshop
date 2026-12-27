import PanZk.ZkLean.ZkLeanTables

/-!
# `PanZk.ZkLean.ZkLeanStructuralSound`: what runs of `R_9` and `R_10` check

`ValidEqStructStep` (`R_9`) and `ValidStructuralStep` (`R_10`) state, row by row, every relation the
region checks between the fact it returns, the premises it cites and the table entries it opens; the
`_eval_sound` theorems prove them of every run of the emitted regions that does not trap. The step
from the rows to the typing judgment is in `PanZk.ZkLean.ZkLeanKernelRefine`, and malformed rows that
trap are in `PanZk.ZkLean.ZkLeanRefusals`.
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

section Rows
variable (mem : Heap) (CallOk : SRec → Prop) (advPtr bundlePtr : BitVec 64)

local notation "rd" => readHash4 mem
local notation "row" => rowFact mem advPtr
local notation "Open" => OpenAt CallOk bundlePtr
local notation "OpenLvl" => OpenLvlAt CallOk bundlePtr
local notation "Prem" => PremAt mem CallOk advPtr bundlePtr
local notation "spec1" => rowSpec1 mem advPtr
local notation "spec2" => rowSpec2 mem advPtr
local notation "spec3" => rowSpec3 mem advPtr

/-! ## 1. The rows of `R_9`

Its advice puts the two premise words right after the fact: `specA` and `specB`. -/

local notation "specA" => Prod.fst (mem (advPtr + 2#64))
local notation "specB" => Prod.snd (mem (advPtr + 2#64))

/-- `sub = 0`: `a ≡ a : C` from `a : C`. -/
def RowRefl : Prop :=
  ∃ p1, Prem specA p1 ∧ factCls row = 0#64 ∧ TypesLeft row (rd p1) ∧ factA row = factB row

/-- `sub = 1`: symmetry. -/
def RowSymm : Prop :=
  ∃ p1, Prem specA p1 ∧ factCls row = 0#64 ∧ factCls (rd p1) = 0#64 ∧ factG row = factG (rd p1) ∧
    factA row = factB (rd p1) ∧ factB row = factA (rd p1) ∧ factC row = factC (rd p1)

/-- `sub = 2`: transitivity, both premises at the type of the conclusion. -/
def RowTrans : Prop :=
  ∃ p1 p2, Prem specA p1 ∧ Prem specB p2 ∧ factCls row = 0#64 ∧
    factCls (rd p1) = 0#64 ∧ factCls (rd p2) = 0#64 ∧
    factG row = factG (rd p1) ∧ factG row = factG (rd p2) ∧
    factA row = factA (rd p1) ∧ factB (rd p1) = factA (rd p2) ∧ factB row = factB (rd p2) ∧
    factC row = factC (rd p1) ∧ factC row = factC (rd p2)

/-- `sub = 3`: a typing moved along an equation of types at a sort. -/
def RowTyConv : Prop :=
  ∃ p1 p2 eS, Prem specA p1 ∧ Prem specB p2 ∧ Open (factC (rd p2)) eS ∧ factCls row = 1#64 ∧
    factCls (rd p1) = 1#64 ∧ factCls (rd p2) = 0#64 ∧ entTag (rd eS) = 2#64 ∧
    factG row = factG (rd p1) ∧ factG row = factG (rd p2) ∧
    factA row = factA (rd p1) ∧ factB (rd p1) = factA (rd p2) ∧ factB row = factB (rd p2)

/-- `sub = 4`: a typing in a context that is the empty one, read in the empty context. -/
def RowCloseEmptyCtx : Prop :=
  ∃ p1 p2, Prem specA p1 ∧ Prem specB p2 ∧ factCls row = 1#64 ∧ factG row = emptyCtxSentinel ∧
    factCls (rd p1) = 1#64 ∧ factA row = factA (rd p1) ∧ factB row = factB (rd p1) ∧
    factCls (rd p2) = 2#64 ∧ factN3 (rd p2) = 0#64 ∧ factG (rd p1) = factC (rd p2)

/-- `sub = 5`: a constant is its definition, at the type a typing gives it. -/
def RowDelta : Prop :=
  ∃ p1 p2, Prem specA p1 ∧ Prem specB p2 ∧ factCls row = 0#64 ∧ factCls (rd p1) = 7#64 ∧
    factA row = factA (rd p1) ∧ factB row = factB (rd p1) ∧ TypesLeft row (rd p2)

/-- `sub = 6`: a constant's typing, in the row's context. -/
def RowTyAxUse : Prop :=
  ∃ p1, Prem specA p1 ∧ factCls row = 1#64 ∧ factCls (rd p1) = 8#64 ∧
    factA row = factA (rd p1) ∧ factB row = factB (rd p1) ∧
    CtxCited mem CallOk advPtr bundlePtr (factG row) specB

/-- `sub = 7`: an equation moved along an equation of types at a sort. -/
def RowConvType : Prop :=
  ∃ p1 p2 eS, Prem specA p1 ∧ Prem specB p2 ∧ Open (factC (rd p2)) eS ∧ factCls row = 0#64 ∧
    factCls (rd p1) = 0#64 ∧ factCls (rd p2) = 0#64 ∧ entTag (rd eS) = 2#64 ∧
    factG row = factG (rd p1) ∧ factG row = factG (rd p2) ∧
    factA row = factA (rd p1) ∧ factB row = factB (rd p1) ∧
    factC (rd p1) = factA (rd p2) ∧ factC row = factB (rd p2)

/-- `sub = 8`: the right side of an equation has the equation's type. -/
def RowTyOfConv : Prop :=
  ∃ p1, Prem specA p1 ∧ factCls row = 1#64 ∧ factCls (rd p1) = 0#64 ∧ factG row = factG (rd p1) ∧
    factA row = factB (rd p1) ∧ factB row = factC (rd p1)

/-! ## 2. The rows of `R_10` -/

/-- `sub = 0`: `f a ≡ f' a' : B[a]` from `f ≡ f' : Π (x : A), B` and `a ≡ a' : A`. -/
def RowCongApp : Prop :=
  ∃ eL eR p1 p2 ePi eBody, Open (factA row) eL ∧ Open (factB row) eR ∧ Prem spec1 p1 ∧ Prem spec2 p2 ∧
    Open (factC (rd p1)) ePi ∧ Open (entK2 (rd ePi)) eBody ∧
    factCls row = 0#64 ∧ entTag (rd eL) = 4#64 ∧ entTag (rd eR) = 4#64 ∧
    factCls (rd p1) = 0#64 ∧ factCls (rd p2) = 0#64 ∧
    factG row = factG (rd p1) ∧ factG row = factG (rd p2) ∧
    entK1 (rd eL) = factA (rd p1) ∧ entK1 (rd eR) = factB (rd p1) ∧
    entK2 (rd eL) = factA (rd p2) ∧ entK2 (rd eR) = factB (rd p2) ∧
    entTag (rd ePi) = 6#64 ∧ entK1 (rd ePi) = factC (rd p2) ∧
    InstCodomain mem CallOk advPtr bundlePtr spec3 (entK2 (rd eL)) (entK2 (rd ePi)) eBody (factC row)

/-- `sub = 2`: two sorts at equivalent levels (one handle, or closed levels of one value), or one
constant at equivalent universe lists, at the type a typing gives the left side; no level parameter
on the right. -/
def RowLevels : Prop :=
  ∃ eL eR p1, Open (factA row) eL ∧ Open (factB row) eR ∧ Prem spec1 p1 ∧
    factCls row = 0#64 ∧ TypesLeft row (rd p1) ∧ entTag (rd eL) = entTag (rd eR) ∧
    entLp (rd eR) = 0#64 ∧ (entTag (rd eL) = 2#64 ∨ entTag (rd eL) = 3#64) ∧
    (entTag (rd eL) = 2#64 → ∃ lL lR, OpenLvl (entD2 (rd eL)) lL ∧ OpenLvl (entD2 (rd eR)) lR ∧
      (entD2 (rd eL) = entD2 (rd eR) ∨
        ((entBit8 (rd lL) = 0#64 ∧ entBit8 (rd lR) = 0#64) ∧ lvlVal (rd lL) = lvlVal (rd lR)))) ∧
    (entTag (rd eL) = 3#64 → entD1 (rd eL) = entD1 (rd eR) ∧
      (entD2 (rd eL) ≠ entD2 (rd eR) →
        LvlListEqAt CallOk bundlePtr (entD2 (rd eL)) (entD2 (rd eR))))

/-- `sub = 3`: `sort u : sort (succ u)` for a level without parameters, below three. -/
def RowTySort : Prop :=
  ∃ eL eR lL lR, Open (factA row) eL ∧ Open (factB row) eR ∧ OpenLvl (entD2 (rd eL)) lL ∧
    OpenLvl (entD2 (rd eR)) lR ∧
    factCls row = 1#64 ∧ entTag (rd eL) = 2#64 ∧ entLp (rd eL) = 0#64 ∧ entTag (rd eR) = 2#64 ∧
    entTag (rd lR) = 1#64 ∧ entK1 (rd lR) = entD2 (rd eL) ∧
    CtxCited mem CallOk advPtr bundlePtr (factG row) spec1 ∧
    entBit8 (rd lL) = 0#64 ∧ (lvlVal (rd lL)).toNat < 3

/-- `sub = 4`: a variable has its declared type. -/
def RowTyFVar : Prop :=
  ∃ eL p1, Open (factA row) eL ∧ Prem spec1 p1 ∧ factCls row = 1#64 ∧ entTag (rd eL) = 1#64 ∧
    factCls (rd p1) = 3#64 ∧ factG row = factG (rd p1) ∧ entD1 (rd eL) = factLo (rd p1) ∧
    factB row = factA (rd p1)

/-- `sub = 5`: a literal has the type `Nat` named at `natIdsPtr`. -/
def RowTyLit : Prop :=
  let ids := (mem (bundlePtr + 11#64)).2
  ∃ eL eR lR, Open (factA row) eL ∧ Open (factB row) eR ∧ OpenLvl (entD2 (rd eR)) lR ∧
    factCls row = 1#64 ∧ entTag (rd eL) = 8#64 ∧ entTag (rd eR) = 3#64 ∧ entTag (rd lR) = 5#64 ∧
    ids ≠ 0#64 ∧ entD1 (rd eR) = (mem ids).1 ∧
    CtxCited mem CallOk advPtr bundlePtr (factG row) spec1

/-- `sub = 6`: `f a : B[a]` from `f : Π (x : A), B` and `a : A`. -/
def RowTyApp : Prop :=
  ∃ eL p1 p2 ePi eBody, Open (factA row) eL ∧ Prem spec1 p1 ∧ Prem spec2 p2 ∧
    Open (factB (rd p1)) ePi ∧ Open (entK2 (rd ePi)) eBody ∧
    factCls row = 1#64 ∧ entTag (rd eL) = 4#64 ∧
    factCls (rd p1) = 1#64 ∧ factCls (rd p2) = 1#64 ∧
    factG row = factG (rd p1) ∧ factG row = factG (rd p2) ∧
    entK1 (rd eL) = factA (rd p1) ∧ entK2 (rd eL) = factA (rd p2) ∧
    entTag (rd ePi) = 6#64 ∧ entK1 (rd ePi) = factB (rd p2) ∧
    InstCodomain mem CallOk advPtr bundlePtr spec3 (entK2 (rd eL)) (entK2 (rd ePi)) eBody (factB row)

/-- `sub = 7`: an operation that the summaries of a term show to leave it unchanged. -/
def RowOpKeep : Prop :=
  ∃ eL, Open (factA row) eL ∧ factCls row = 4#64 ∧ factA row = factB row ∧
    (((factOp row = 0#64 ∨ factOp row = 1#64) ∨ factOp row = 2#64) ∨ factOp row = 3#64) ∧
    (factOp row = 0#64 ∨ factOp row = 1#64 → (entRng (rd eL)).toNat ≤ (factN3 row).toNat) ∧
    (factOp row = 2#64 → entBit8 (rd eL) = 0#64 ∨ (entFvb (rd eL)).toNat ≤ (factLo row).toNat) ∧
    (factOp row = 3#64 → entLp (rd eL) = 0#64 ∧ factN3 row = 0#64 ∧ factLo row = 0#64)

/-- `sub = 8`: an operation on a leaf. -/
def RowOpLeaf : Prop :=
  ∃ eL eR, Open (factA row) eL ∧ Open (factB row) eR ∧ factCls row = 4#64 ∧ (factOp row).toNat < 3 ∧
    ((entTag (rd eL) = 0#64 ∨ entTag (rd eL) = 1#64) ∨
      (entTag (rd eL) = 2#64 ∨ (entTag (rd eL) = 3#64 ∨ entTag (rd eL) = 8#64))) ∧
    (factOp row = 0#64 →
      (entTag (rd eL) ≠ 0#64 → factA row = factB row) ∧
      (entTag (rd eL) = 0#64 → (entD1 (rd eL)).toNat < (factN3 row).toNat → factA row = factB row) ∧
      (entTag (rd eL) = 0#64 → entD1 (rd eL) = factN3 row → factN3 row = 0#64 → factB row = factC row) ∧
      (entTag (rd eL) = 0#64 → entD1 (rd eL) = factN3 row → factN3 row ≠ 0#64 →
        ∃ p1, Prem spec1 p1 ∧ IsOp (rd p1) 1#64 0#64 ∧ factLo (rd p1) = factN3 row ∧
          factA (rd p1) = factC row ∧ factB (rd p1) = factB row) ∧
      (entTag (rd eL) = 0#64 → (factN3 row).toNat < (entD1 (rd eL)).toNat →
        entTag (rd eR) = 0#64 ∧ (entD1 (rd eR)).toNat < 65535 ∧ entD1 (rd eR) + 1#64 = entD1 (rd eL))) ∧
    (factOp row = 1#64 →
      (entTag (rd eL) ≠ 0#64 → factA row = factB row) ∧
      (entTag (rd eL) = 0#64 → (entD1 (rd eL)).toNat < (factN3 row).toNat → factA row = factB row) ∧
      (entTag (rd eL) = 0#64 → ¬ (entD1 (rd eL)).toNat < (factN3 row).toNat →
        entTag (rd eR) = 0#64 ∧ (entD1 (rd eL)).toNat < 65536 ∧ (factLo row).toNat < 65536 ∧
          entD1 (rd eR) = entD1 (rd eL) + factLo row)) ∧
    (factOp row = 2#64 →
      (entTag (rd eL) ≠ 1#64 → factA row = factB row) ∧
      (entTag (rd eL) = 1#64 → entD1 (rd eL) = factLo row →
        entTag (rd eR) = 0#64 ∧ entD1 (rd eR) = factN3 row) ∧
      (entTag (rd eL) = 1#64 → entD1 (rd eL) ≠ factLo row → factA row = factB row))

/-- `sub = 9`: an operation on a compound term, from the same operation on its children, at the next
cutoff under a binder. -/
def RowOpCong : Prop :=
  ∃ eL eR p1, Open (factA row) eL ∧ Open (factB row) eR ∧ Prem spec1 p1 ∧
    factCls row = 4#64 ∧ (factOp row).toNat < 3 ∧ entTag (rd eL) = entTag (rd eR) ∧
    ((entTag (rd eL) = 4#64 ∨ entTag (rd eL) = 5#64) ∨
      (entTag (rd eL) = 6#64 ∨ (entTag (rd eL) = 7#64 ∨ entTag (rd eL) = 9#64))) ∧
    (entTag (rd eL) = 9#64 → entD1 (rd eL) = entD1 (rd eR) ∧ entD2 (rd eL) = entD2 (rd eR)) ∧
    IsOp (rd p1) (factOp row) (factN3 row) ∧ factC (rd p1) = factC row ∧ factLo (rd p1) = factLo row ∧
    entK1 (rd eL) = factA (rd p1) ∧ entK1 (rd eR) = factB (rd p1) ∧
    (entTag (rd eL) ≠ 9#64 → ∃ p2, Prem spec2 p2 ∧ factCls (rd p2) = 4#64 ∧
      factOp (rd p2) = factOp row ∧ factC (rd p2) = factC row ∧ factLo (rd p2) = factLo row ∧
      entK2 (rd eL) = factA (rd p2) ∧ entK2 (rd eR) = factB (rd p2) ∧
      (entTag (rd eL) = 5#64 → factN3 (rd p2) = factN3 row + 1#64) ∧
      (entTag (rd eL) = 6#64 → factN3 (rd p2) = factN3 row + 1#64) ∧
      (entTag (rd eL) ≠ 5#64 → entTag (rd eL) ≠ 6#64 → factN3 (rd p2) = factN3 row)) ∧
    (entTag (rd eL) = 7#64 → ∃ p3, Prem spec3 p3 ∧ IsOp (rd p3) (factOp row) (factN3 row + 1#64) ∧
      factC (rd p3) = factC row ∧ factLo (rd p3) = factLo row ∧
      factA (rd p3) = entK3 (rd eL) ∧ factB (rd p3) = entK3 (rd eR))

/-- `sub = 10`: two handles of one hash, at the type a typing gives the left one. -/
def RowHashEquiv : Prop :=
  ∃ eL eR p1, Open (factA row) eL ∧ Open (factB row) eR ∧ Prem spec1 p1 ∧
    factCls row = 0#64 ∧ TypesLeft row (rd p1) ∧ rd (eL + 2#64) = rd (eR + 2#64)

end Rows

/-- What a run of `R_9` that does not trap has checked, by the row's selector. The returned record's
last word is zero, not the advice's. -/
def ValidEqStructStep (mem : Heap) (advPtr bundlePtr ret : BitVec 64) (CallOk : SRec → Prop) : Prop :=
  let sub := (mem advPtr).1 &&& 0xFF#64
  sub.toNat ≤ 8 ∧
  readHash4 mem ret = ((mem advPtr).2, (mem (advPtr ^^^ 1#64)).1, (mem (advPtr ^^^ 1#64)).2, 0#64) ∧
  (sub = 0#64 → RowRefl mem CallOk advPtr bundlePtr) ∧
  (sub = 1#64 → RowSymm mem CallOk advPtr bundlePtr) ∧
  (sub = 2#64 → RowTrans mem CallOk advPtr bundlePtr) ∧
  (sub = 3#64 → RowTyConv mem CallOk advPtr bundlePtr) ∧
  (sub = 4#64 → RowCloseEmptyCtx mem CallOk advPtr bundlePtr) ∧
  (sub = 5#64 → RowDelta mem CallOk advPtr bundlePtr) ∧
  (sub = 6#64 → RowTyAxUse mem CallOk advPtr bundlePtr) ∧
  (sub = 7#64 → RowConvType mem CallOk advPtr bundlePtr) ∧
  (sub = 8#64 → RowTyOfConv mem CallOk advPtr bundlePtr)

/-- What a run of `R_10` that does not trap has checked, by the row's selector. -/
def ValidStructuralStep (mem : Heap) (advPtr bundlePtr ret : BitVec 64) (CallOk : SRec → Prop) : Prop :=
  let sub := (mem advPtr).1 &&& 0xFF#64
  (sub.toNat ≤ 10 ∧ sub ≠ 1#64) ∧ readHash4 mem ret = rowFact mem advPtr ∧
  (sub = 0#64 → RowCongApp mem CallOk advPtr bundlePtr) ∧
  (sub = 2#64 → RowLevels mem CallOk advPtr bundlePtr) ∧
  (sub = 3#64 → RowTySort mem CallOk advPtr bundlePtr) ∧
  (sub = 4#64 → RowTyFVar mem CallOk advPtr bundlePtr) ∧
  (sub = 5#64 → RowTyLit mem CallOk advPtr bundlePtr) ∧
  (sub = 6#64 → RowTyApp mem CallOk advPtr bundlePtr) ∧
  (sub = 7#64 → RowOpKeep mem CallOk advPtr bundlePtr) ∧
  (sub = 8#64 → RowOpLeaf mem CallOk advPtr bundlePtr) ∧
  (sub = 9#64 → RowOpCong mem CallOk advPtr bundlePtr) ∧
  (sub = 10#64 → RowHashEquiv mem CallOk advPtr bundlePtr)

/-- Closes one row's contract from the facts of the run at a fixed selector value: `sop_row` splits it, and
each implication's hypothesis fires the guards that depend on it. -/
local macro "eq_row_close" : tactic => `(tactic| (
  sop_split_ands
  dsimp only [RowRefl, RowSymm, RowTrans, RowTyConv, RowCloseEmptyCtx, RowDelta, RowTyAxUse, RowConvType, RowTyOfConv]
  sop_words
  sop_row (sop_close) intro h => (
    try zl_words
    try zl_fire [h] at *
    sop_split_ands)))

theorem zlCheckEqStructSrc_eval_sound
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (advPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlCheckEqStructSrc advPtr bundlePtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckEqStructSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    ValidEqStructStep mem advPtr bundlePtr
      (evalSrc zlCheckEqStructSrc advPtr bundlePtr fuelIn [] rs).ret CallOk := by
  apply evalSrc_of_opsBWP0 zlCheckEqStructSrc (by decide +kernel) mem sponge CallOk
    advPtr bundlePtr fuelIn rs
    (fun ret => ValidEqStructStep mem advPtr bundlePtr ret CallOk) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_prune_wires
  zl_words
  clear hok hlog
  dsimp only [ValidEqStructStep]
  generalize (mem advPtr).1 &&& 255#64 = T at *
  refine ⟨?_, ?_, ?_⟩
  · revert hn1; simp only [or_imp]
    repeat' refine And.intro ?_ ?_
    all_goals (intro h; rw [h]; decide)
  · obtain ⟨h0, h1⟩ : mem _ = _ ∧ mem (_ ^^^ 1#64) = _ := by assumption
    exact readHash4_of_alloc h0 h1
  repeat' (refine Or.elim hn1 ?_ ?_ <;> clear hn1 <;> intro hn1)
  all_goals
    subst hn1
    zl_fire [true_and] at *
    eq_row_close

/-- Closes one row's contract from the facts of the run at a fixed selector value: `sop_row` splits it, and
each implication's hypothesis fires the guards that depend on it. -/
local macro "structural_row_close" : tactic => `(tactic| (
  sop_split_ands
  dsimp only [RowCongApp, RowLevels, RowTySort, RowTyFVar, RowTyLit, RowTyApp, RowOpKeep, RowOpLeaf, RowOpCong, RowHashEquiv]
  sop_words
  sop_row (sop_close) intro h => (
    try zl_words
    try (have h' := Nat.not_lt.mp h; zl_fire [h'] at *)
    try zl_fire [h] at *
    sop_split_ands)))

theorem zlCheckStructuralSrc_eval_sound
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (advPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    ValidStructuralStep mem advPtr bundlePtr
      (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).ret CallOk := by
  apply evalSrc_of_opsBWP0 zlCheckCongSubstAppSrc (by decide +kernel) mem sponge CallOk
    advPtr bundlePtr fuelIn rs
    (fun ret => ValidStructuralStep mem advPtr bundlePtr ret CallOk) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_prune_wires
  zl_words
  try simp only [BitVec.reduceToNat] at *
  clear hok hlog
  dsimp only [ValidStructuralStep]
  generalize (mem advPtr).1 &&& 255#64 = T at *
  refine ⟨?_, ?_, ?_⟩
  · revert hn1; simp only [or_imp]
    repeat' refine And.intro ?_ ?_
    all_goals (intro h; rw [h]; decide)
  · obtain ⟨h0, h1⟩ : mem _ = _ ∧ mem (_ ^^^ 1#64) = _ := by assumption
    exact readHash4_of_alloc h0 h1
  repeat' (refine Or.elim hn1 ?_ ?_ <;> clear hn1 <;> intro hn1)
  all_goals
    subst hn1
    zl_fire [true_and] at *
    structural_row_close
  -- the row `OpLeaf` at the cut itself cites the lift, whose presence the row's split has just shown
  · exact he4 hn92
  · rw [if_pos hn92] at hn93; exact hn93
  · rw [if_pos hn92] at hn94; exact hn94
  · rw [if_pos hn92] at hn95; exact hn95
  · rw [if_pos hn92] at hn96; exact hn96
  · rw [if_pos hn92] at hn97; exact hn97
  · rw [if_pos hn92] at hn98; exact hn98
  · simp only [hn140l, hn140rl, hn140rrl, hn140rrr]

section CongSubstAppRows
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {advPtr bundlePtr fuelIn : BitVec 64} {rs : List Reply}
    (hok : (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr)
include hok hlog

theorem RowCongApp.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 0#64) :
    RowCongApp mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, check, _⟩ :=
    zlCheckStructuralSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowLevels.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 2#64) :
    RowLevels mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, check, _⟩ :=
    zlCheckStructuralSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowTySort.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 3#64) :
    RowTySort mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, check, _⟩ :=
    zlCheckStructuralSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowTyFVar.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 4#64) :
    RowTyFVar mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, check, _⟩ :=
    zlCheckStructuralSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowTyLit.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 5#64) :
    RowTyLit mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, _, check, _⟩ :=
    zlCheckStructuralSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowTyApp.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 6#64) :
    RowTyApp mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, _, _, check, _⟩ :=
    zlCheckStructuralSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowOpKeep.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 7#64) :
    RowOpKeep mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, _, _, _, check, _⟩ :=
    zlCheckStructuralSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowOpLeaf.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 8#64) :
    RowOpLeaf mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, _, _, _, _, check, _⟩ :=
    zlCheckStructuralSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowOpCong.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 9#64) :
    RowOpCong mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, check, _⟩ :=
    zlCheckStructuralSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowHashEquiv.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 10#64) :
    RowHashEquiv mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, check⟩ :=
    zlCheckStructuralSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

local notation "rd" => readHash4 mem
local notation "row" => rowFact mem advPtr
local notation "Open" => OpenAt CallOk bundlePtr
local notation "Prem" => PremAt mem CallOk advPtr bundlePtr

/-- Follow the function typing through its Π entry to the exact body whose range
selects the fast path. All four pointers come from the same execution. -/
theorem RowTyApp.codomain (hsub : (mem advPtr).1 &&& 0xFF#64 = 6#64) :
    ∃ eL p ePi eBody, Open (factA row) eL ∧ Prem (rowSpec1 mem advPtr) p ∧
      Open (factB (rd p)) ePi ∧ Open (entK2 (rd ePi)) eBody ∧
      InstCodomain mem CallOk advPtr bundlePtr (rowSpec3 mem advPtr)
        (entK2 (rd eL)) (entK2 (rd ePi)) eBody (factB row) := by
  obtain ⟨eL, p, _, ePi, eBody, oL, q, _, oPi, oBody, _, _, _, _, _, _, _, _, _, _, cod⟩ :=
    RowTyApp.of_eval hok hlog hsub
  exact ⟨eL, p, ePi, eBody, oL, q, oPi, oBody, cod⟩

/-- The level read for the source sort is closed and fits the kernel's three universes. -/
theorem RowTySort.sourceLevel (hsub : (mem advPtr).1 &&& 0xFF#64 = 3#64) :
    ∃ e l, Open (factA row) e ∧ OpenLvlAt CallOk bundlePtr (entD2 (rd e)) l ∧
      entBit8 (rd l) = 0#64 ∧ (lvlVal (rd l)).toNat < 3 := by
  obtain ⟨e, _, l, _, oe, _, ol, _, _, _, _, _, _, _, _, closed, low⟩ :=
    RowTySort.of_eval hok hlog hsub
  exact ⟨e, l, oe, ol, closed, low⟩

end CongSubstAppRows

section EqStructRows
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {advPtr bundlePtr fuelIn : BitVec 64} {rs : List Reply}
    (hok : (evalSrc zlCheckEqStructSrc advPtr bundlePtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckEqStructSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr)
include hok hlog

theorem RowRefl.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 0#64) :
    RowRefl mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, check, _⟩ :=
    zlCheckEqStructSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowSymm.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 1#64) :
    RowSymm mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, check, _⟩ :=
    zlCheckEqStructSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowTrans.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 2#64) :
    RowTrans mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, check, _⟩ :=
    zlCheckEqStructSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowTyConv.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 3#64) :
    RowTyConv mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, check, _⟩ :=
    zlCheckEqStructSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowCloseEmptyCtx.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 4#64) :
    RowCloseEmptyCtx mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, _, check, _⟩ :=
    zlCheckEqStructSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowDelta.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 5#64) :
    RowDelta mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, _, _, check, _⟩ :=
    zlCheckEqStructSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowTyAxUse.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 6#64) :
    RowTyAxUse mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, _, _, _, check, _⟩ :=
    zlCheckEqStructSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowConvType.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 7#64) :
    RowConvType mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, _, _, _, _, check, _⟩ :=
    zlCheckEqStructSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowTyOfConv.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 8#64) :
    RowTyOfConv mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, check⟩ :=
    zlCheckEqStructSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

/-- The one typing premise of reflexivity types both handles. -/
theorem RowRefl.typing (hsub : (mem advPtr).1 &&& 0xFF#64 = 0#64) :
    ∃ p, PremAt mem CallOk advPtr bundlePtr (mem (advPtr + 2#64)).1 p ∧
      TypesLeft (rowFact mem advPtr) (readHash4 mem p) ∧
      factB (rowFact mem advPtr) = factA (readHash4 mem p) := by
  obtain ⟨p, q, _, ty, hab⟩ := RowRefl.of_eval hok hlog hsub
  exact ⟨p, q, ty, hab.symm.trans ty.2.2.1⟩

end EqStructRows

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zlCheckEqStructSrc_eval_sound
  PanZk.ZkLean.SemVmBookSound.zlCheckStructuralSrc_eval_sound
