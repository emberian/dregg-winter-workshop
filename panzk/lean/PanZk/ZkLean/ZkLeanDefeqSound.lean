import PanZk.ZkLean.ZkLeanTables

/-!
# `PanZk.ZkLean.ZkLeanDefeqSound`: what a run of `R_11` (`zlCheckBindIotaSrc`) has checked

`ValidBindIotaStep` states, for each of the thirteen rows, every relation the row checks between the
fact it returns, the premises it cites and the table entries it opens. `zlCheckDefeqSrc_eval_sound`
proves it of every run of the emitted region that does not trap. The step from here to the typing
judgment is in `PanZk.ZkLean.ZkLeanKernelRefine`.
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
local notation "spec4" => rowSpec4 mem advPtr
local notation "spec5" => rowSpec5 mem advPtr
local notation "spec6" => rowSpec6 mem advPtr
local notation "spec7" => rowSpec7 mem advPtr

/-- `sub = 0`: `(fun (x : A) => t) u ≡ t[u] : B[u]`, from the substitution, the function at a `Π` over
the `λ`'s own domain and the argument in that domain. -/
def RowBeta : Prop :=
  ∃ eL eLam p1 p2 p3 ePi eBody,
    Open (factA row) eL ∧ Open (entK1 (rd eL)) eLam ∧
    Prem spec1 p1 ∧ Prem spec2 p2 ∧ Prem spec3 p3 ∧
    Open (factB (rd p2)) ePi ∧ Open (entK2 (rd ePi)) eBody ∧
    factCls row = 0#64 ∧ entTag (rd eL) = 4#64 ∧ entTag (rd eLam) = 5#64 ∧
    IsOp (rd p1) 0#64 0#64 ∧ factC (rd p1) = entK2 (rd eL) ∧
    factA (rd p1) = entK2 (rd eLam) ∧ factB (rd p1) = factB row ∧
    factCls (rd p2) = 1#64 ∧ factG row = factG (rd p2) ∧ factA (rd p2) = entK1 (rd eL) ∧
    entTag (rd ePi) = 6#64 ∧ entK1 (rd ePi) = entK1 (rd eLam) ∧
    factCls (rd p3) = 1#64 ∧ factG row = factG (rd p3) ∧ factA (rd p3) = entK2 (rd eL) ∧
    factB (rd p3) = entK1 (rd eLam) ∧
    InstCodomain mem CallOk advPtr bundlePtr spec4 (entK2 (rd eL)) (entK2 (rd ePi)) eBody (factC row)

/-- `sub = 1`: `let x : A := v; t ≡ t[v] : C`, from the substitution and a typing of the left side. -/
def RowZetaLet : Prop :=
  ∃ eL p1 p2, Open (factA row) eL ∧ Prem spec1 p1 ∧ Prem spec2 p2 ∧
    factCls row = 0#64 ∧ entTag (rd eL) = 7#64 ∧
    IsOp (rd p1) 0#64 0#64 ∧ factC (rd p1) = entK2 (rd eL) ∧
    factA (rd p1) = entK3 (rd eL) ∧ factB (rd p1) = factB row ∧ TypesLeft row (rd p2)

/-- `sub = 2`: a `let` variable is its value, at its declared type. -/
def RowZetaFVar : Prop :=
  ∃ eL p1, Open (factA row) eL ∧ Prem spec1 p1 ∧
    factCls row = 0#64 ∧ entTag (rd eL) = 1#64 ∧ factCls (rd p1) = 3#64 ∧
    factG row = factG (rd p1) ∧ factLo (rd p1) = entD1 (rd eL) ∧ factHi (rd p1) = 2#64 ∧
    factB (rd p1) = factB row ∧ factA (rd p1) = factC row

/-- `sub = 3`: congruence of `λ` (tag `5`) and `Π` (tag `6`): domains equal at a sort, bodies equal in
the context extended by the variable abstracted from both. -/
def RowCongBind : Prop :=
  ∃ eL eR p1 p2 p3 p4 p5 eSA eC,
    Open (factA row) eL ∧ Open (factB row) eR ∧ Prem spec1 p1 ∧ Prem spec2 p2 ∧ Prem spec3 p3 ∧
    Prem spec4 p4 ∧ Prem spec5 p5 ∧ Open (factC (rd p1)) eSA ∧ Open (factC row) eC ∧
    factCls row = 0#64 ∧ entTag (rd eL) = entTag (rd eR) ∧
    (entTag (rd eL) = 5#64 ∨ entTag (rd eL) = 6#64) ∧
    factCls (rd p1) = 0#64 ∧ factG row = factG (rd p1) ∧
    entK1 (rd eL) = factA (rd p1) ∧ entK1 (rd eR) = factB (rd p1) ∧ entTag (rd eSA) = 2#64 ∧
    factCls (rd p2) = 2#64 ∧ factN3 (rd p2) = 1#64 ∧ factG (rd p2) = factG row ∧
    factA (rd p2) = entK1 (rd eL) ∧
    factCls (rd p3) = 0#64 ∧ factG (rd p3) = factC (rd p2) ∧
    IsOp (rd p4) 2#64 0#64 ∧ factLo (rd p4) = factLo (rd p2) ∧
    factA (rd p4) = factA (rd p3) ∧ factB (rd p4) = entK2 (rd eL) ∧
    IsOp (rd p5) 2#64 0#64 ∧ factLo (rd p5) = factLo (rd p2) ∧
    factA (rd p5) = factB (rd p3) ∧ factB (rd p5) = entK2 (rd eR) ∧
    (entTag (rd eL) = 5#64 → ∃ p6, Prem spec6 p6 ∧
      entTag (rd eC) = 6#64 ∧ entK1 (rd eC) = entK1 (rd eL) ∧
      IsOp (rd p6) 2#64 0#64 ∧ factLo (rd p6) = factLo (rd p2) ∧
      factA (rd p6) = factC (rd p3) ∧ factB (rd p6) = entK2 (rd eC)) ∧
    (entTag (rd eL) = 6#64 → ∃ eSB lI, Open (factC (rd p3)) eSB ∧ OpenLvl (entD2 (rd eC)) lI ∧
      entTag (rd eC) = 2#64 ∧ entTag (rd eSB) = 2#64 ∧ entTag (rd lI) = 3#64 ∧
      entK1 (rd lI) = entD2 (rd eSA) ∧ entK2 (rd lI) = entD2 (rd eSB))

/-- `sub = 4`: `fun (x : A) => f x ≡ f : Π (x : A), B`, from a typing of `f` and its lift. -/
def RowEtaLam : Prop :=
  ∃ eL eApp p1 p2 ePi eArg,
    Open (factA row) eL ∧ Open (entK2 (rd eL)) eApp ∧ Prem spec1 p1 ∧ Prem spec2 p2 ∧
    Open (factB (rd p1)) ePi ∧ Open (entK2 (rd eApp)) eArg ∧
    factCls row = 0#64 ∧ entTag (rd eL) = 5#64 ∧ entTag (rd eApp) = 4#64 ∧
    entTag (rd eArg) = 0#64 ∧ entD1 (rd eArg) = 0#64 ∧
    factCls (rd p1) = 1#64 ∧ factG row = factG (rd p1) ∧ factA (rd p1) = factB row ∧
    factC row = factB (rd p1) ∧ entTag (rd ePi) = 6#64 ∧ entK1 (rd ePi) = entK1 (rd eL) ∧
    IsOp (rd p2) 1#64 0#64 ∧ factLo (rd p2) = 1#64 ∧
    factA (rd p2) = factB row ∧ factB (rd p2) = entK1 (rd eApp)

/-- `sub = 5`: two inhabitants of one proposition, equal at it. -/
def RowProofIrrel : Prop :=
  ∃ p1 p2 p3 eS lS, Prem spec1 p1 ∧ Prem spec2 p2 ∧ Prem spec3 p3 ∧
    Open (factB (rd p1)) eS ∧ OpenLvl (entD2 (rd eS)) lS ∧
    factCls row = 0#64 ∧ factCls (rd p1) = 1#64 ∧ factCls (rd p2) = 1#64 ∧ factCls (rd p3) = 1#64 ∧
    factG row = factG (rd p1) ∧ factG row = factG (rd p2) ∧ factG row = factG (rd p3) ∧
    factA (rd p2) = factA row ∧ factA (rd p3) = factB row ∧
    factB (rd p2) = factA (rd p1) ∧ factB (rd p3) = factA (rd p1) ∧ factC row = factA (rd p1) ∧
    entTag (rd eS) = 2#64 ∧ entBit8 (rd lS) = 0#64 ∧ lvlVal (rd lS) = 0#64

/-- `sub = 6`: a literal is `Nat.zero` or the successor of the previous one, at the type a typing gives
it. The constants are the ones named at `natIdsPtr`. -/
def RowNatLit : Prop :=
  let ids := (mem (bundlePtr + 11#64)).2
  ∃ eL p1 eR, Open (factA row) eL ∧ Prem spec1 p1 ∧ Open (factB row) eR ∧
    factCls row = 0#64 ∧ entTag (rd eL) = 8#64 ∧ TypesLeft row (rd p1) ∧ ids ≠ 0#64 ∧
    (entD1 (rd eL) = 0#64 → ∃ lU, OpenLvl (entD2 (rd eR)) lU ∧
      entTag (rd eR) = 3#64 ∧ entD1 (rd eR) = (mem ids).2 ∧ entTag (rd lU) = 5#64) ∧
    (entD1 (rd eL) ≠ 0#64 → ∃ eSc lU ePr, Open (entK1 (rd eR)) eSc ∧ OpenLvl (entD2 (rd eSc)) lU ∧
      Open (entK2 (rd eR)) ePr ∧
      entTag (rd eR) = 4#64 ∧ entTag (rd eSc) = 3#64 ∧ entD1 (rd eSc) = (mem (ids + 1#64)).1 ∧
      entTag (rd lU) = 5#64 ∧ entTag (rd ePr) = 8#64 ∧ entD1 (rd ePr) + 1#64 = entD1 (rd eL))

/-- `sub = 7`: typing of a `λ`. -/
def RowTyLam : Prop :=
  ∃ eL eR p1 p2 p3 p4 p5 eSA,
    Open (factA row) eL ∧ Open (factB row) eR ∧ Prem spec1 p1 ∧ Prem spec2 p2 ∧ Prem spec3 p3 ∧
    Prem spec4 p4 ∧ Prem spec5 p5 ∧ Open (factB (rd p1)) eSA ∧
    factCls row = 1#64 ∧ entTag (rd eL) = 5#64 ∧ entTag (rd eR) = 6#64 ∧
    entK1 (rd eL) = entK1 (rd eR) ∧
    factCls (rd p1) = 1#64 ∧ factG row = factG (rd p1) ∧ factA (rd p1) = entK1 (rd eL) ∧
    entTag (rd eSA) = 2#64 ∧
    factCls (rd p2) = 2#64 ∧ factN3 (rd p2) = 1#64 ∧ factG (rd p2) = factG row ∧
    factA (rd p2) = entK1 (rd eL) ∧
    factCls (rd p3) = 1#64 ∧ factG (rd p3) = factC (rd p2) ∧
    IsOp (rd p4) 2#64 0#64 ∧ factLo (rd p4) = factLo (rd p2) ∧
    factA (rd p4) = factA (rd p3) ∧ factB (rd p4) = entK2 (rd eL) ∧
    IsOp (rd p5) 2#64 0#64 ∧ factLo (rd p5) = factLo (rd p2) ∧
    factA (rd p5) = factB (rd p3) ∧ factB (rd p5) = entK2 (rd eR)

/-- `sub = 8`: typing of a `Π`, at `sort (imax u v)`. -/
def RowTyPi : Prop :=
  ∃ eL eR p1 p2 p3 p4 eSA eSB lI,
    Open (factA row) eL ∧ Open (factB row) eR ∧ Prem spec1 p1 ∧ Prem spec2 p2 ∧ Prem spec3 p3 ∧
    Prem spec4 p4 ∧ Open (factB (rd p1)) eSA ∧ Open (factB (rd p3)) eSB ∧
    OpenLvl (entD2 (rd eR)) lI ∧
    factCls row = 1#64 ∧ entTag (rd eL) = 6#64 ∧ entTag (rd eR) = 2#64 ∧
    factCls (rd p1) = 1#64 ∧ factG row = factG (rd p1) ∧ factA (rd p1) = entK1 (rd eL) ∧
    entTag (rd eSA) = 2#64 ∧
    factCls (rd p2) = 2#64 ∧ factN3 (rd p2) = 1#64 ∧ factG (rd p2) = factG row ∧
    factA (rd p2) = entK1 (rd eL) ∧
    factCls (rd p3) = 1#64 ∧ factG (rd p3) = factC (rd p2) ∧ entTag (rd eSB) = 2#64 ∧
    entTag (rd lI) = 3#64 ∧ entK1 (rd lI) = entD2 (rd eSA) ∧ entK2 (rd lI) = entD2 (rd eSB) ∧
    IsOp (rd p4) 2#64 0#64 ∧ factLo (rd p4) = factLo (rd p2) ∧
    factA (rd p4) = factA (rd p3) ∧ factB (rd p4) = entK2 (rd eL)

/-- `sub = 9`: typing of a `let`, at the body's type with the value substituted. -/
def RowTyLet : Prop :=
  ∃ eL p1 p2 p3 p4 p5 p6 p7 eSA,
    Open (factA row) eL ∧ Prem spec1 p1 ∧ Prem spec2 p2 ∧ Prem spec3 p3 ∧ Prem spec4 p4 ∧
    Prem spec5 p5 ∧ Prem spec6 p6 ∧ Prem spec7 p7 ∧ Open (factB (rd p1)) eSA ∧
    factCls row = 1#64 ∧ entTag (rd eL) = 7#64 ∧
    factCls (rd p1) = 1#64 ∧ factG row = factG (rd p1) ∧ factA (rd p1) = entK1 (rd eL) ∧
    entTag (rd eSA) = 2#64 ∧
    factCls (rd p2) = 1#64 ∧ factG row = factG (rd p2) ∧ factA (rd p2) = entK2 (rd eL) ∧
    factB (rd p2) = entK1 (rd eL) ∧
    factCls (rd p3) = 2#64 ∧ factN3 (rd p3) = 2#64 ∧ factG (rd p3) = factG row ∧
    factA (rd p3) = entK1 (rd eL) ∧ factB (rd p3) = entK2 (rd eL) ∧
    factCls (rd p4) = 1#64 ∧ factG (rd p4) = factC (rd p3) ∧
    IsOp (rd p5) 2#64 0#64 ∧ factLo (rd p5) = factLo (rd p3) ∧
    factA (rd p5) = factA (rd p4) ∧ factB (rd p5) = entK3 (rd eL) ∧
    IsOp (rd p6) 2#64 0#64 ∧ factLo (rd p6) = factLo (rd p3) ∧ factA (rd p6) = factB (rd p4) ∧
    IsOp (rd p7) 0#64 0#64 ∧ factC (rd p7) = entK2 (rd eL) ∧
    factA (rd p7) = factB (rd p6) ∧ factB (rd p7) = factB row

/-- `sub = 10`: the walk over a schema's redex before any argument. -/
def RowIStart : Prop :=
  ∃ p1, Prem spec1 p1 ∧ factCls row = 5#64 ∧ factCls (rd p1) = 6#64 ∧
    factG row = factG (rd p1) ∧ factLo row = 0#64 ∧
    factA row = factA (rd p1) ∧ factB row = factB (rd p1) ∧ factC row = factC (rd p1)

/-- `sub = 11`: the walk `p2` over the schema `p1`, extended by the argument at handle `spec3`: before
the major premise it extends the redex (and the right side while it is kept), after it the
constructor (and the right side once past the dropped parameters). -/
def RowIStep : Prop :=
  ∃ p1 p2 eL eR, Prem spec1 p1 ∧ Prem spec2 p2 ∧ Open (factA row) eL ∧ Open (factB row) eR ∧
    factCls row = 5#64 ∧ factCls (rd p1) = 6#64 ∧ factCls (rd p2) = 5#64 ∧
    factG row = factG (rd p1) ∧ factG row = factG (rd p2) ∧ factLo row = factLo (rd p2) + 1#64 ∧
    (factLo (rd p2)).toNat < (schBefore (rd p1) + schCargs (rd p1)).toNat ∧
    ((factLo (rd p2)).toNat < (schBefore (rd p1)).toNat →
      entTag (rd eL) = 4#64 ∧ entK1 (rd eL) = factA (rd p2) ∧ entK2 (rd eL) = spec3 ∧
      factC row = factC (rd p2) ∧
      (¬ (factLo (rd p2)).toNat < (schKeep (rd p1)).toNat → factB row = factB (rd p2))) ∧
    (¬ (factLo (rd p2)).toNat < (schBefore (rd p1)).toNat →
      ∃ eC, Open (factC row) eC ∧ entTag (rd eC) = 4#64 ∧ entK1 (rd eC) = factC (rd p2) ∧
        entK2 (rd eC) = spec3 ∧ factA row = factA (rd p2) ∧
        ((factLo (rd p2)).toNat < (schBefore (rd p1) + schDrop (rd p1)).toNat →
          factB row = factB (rd p2)) ∧
        (¬ (factLo (rd p2)).toNat < (schBefore (rd p1) + schDrop (rd p1)).toNat →
          entTag (rd eR) = 4#64 ∧ entK1 (rd eR) = factB (rd p2) ∧ entK2 (rd eR) = spec3)) ∧
    ((factLo (rd p2)).toNat < (schKeep (rd p1)).toNat →
      entTag (rd eR) = 4#64 ∧ entK1 (rd eR) = factB (rd p2) ∧ entK2 (rd eR) = spec3)

/-- `sub = 12`: the completed walk `p1` over the schema `p2` gives the reduction, at the type `p3` finds
for the redex. -/
def RowIota : Prop :=
  ∃ eL p1 p2 p3, Open (factA row) eL ∧ Prem spec1 p1 ∧ Prem spec2 p2 ∧ Prem spec3 p3 ∧
    factCls row = 0#64 ∧ factCls (rd p1) = 5#64 ∧ factCls (rd p2) = 6#64 ∧
    factG (rd p1) = factG (rd p2) ∧
    factLo (rd p1) = schBefore (rd p2) + schCargs (rd p2) ∧
    entTag (rd eL) = 4#64 ∧ entK1 (rd eL) = factA (rd p1) ∧ entK2 (rd eL) = factC (rd p1) ∧
    factB row = factB (rd p1) ∧ TypesLeft row (rd p3)

end Rows

/-- What a run of `R_11` that does not trap has checked, by the row's selector. -/
def ValidBindIotaStep (mem : Heap) (advPtr bundlePtr ret : BitVec 64) (CallOk : SRec → Prop) : Prop :=
  let sub := (mem advPtr).1 &&& 0xFF#64
  sub.toNat ≤ 12 ∧ readHash4 mem ret = rowFact mem advPtr ∧
  (sub = 0#64 → RowBeta mem CallOk advPtr bundlePtr) ∧
  (sub = 1#64 → RowZetaLet mem CallOk advPtr bundlePtr) ∧
  (sub = 2#64 → RowZetaFVar mem CallOk advPtr bundlePtr) ∧
  (sub = 3#64 → RowCongBind mem CallOk advPtr bundlePtr) ∧
  (sub = 4#64 → RowEtaLam mem CallOk advPtr bundlePtr) ∧
  (sub = 5#64 → RowProofIrrel mem CallOk advPtr bundlePtr) ∧
  (sub = 6#64 → RowNatLit mem CallOk advPtr bundlePtr) ∧
  (sub = 7#64 → RowTyLam mem CallOk advPtr bundlePtr) ∧
  (sub = 8#64 → RowTyPi mem CallOk advPtr bundlePtr) ∧
  (sub = 9#64 → RowTyLet mem CallOk advPtr bundlePtr) ∧
  (sub = 10#64 → RowIStart mem CallOk advPtr bundlePtr) ∧
  (sub = 11#64 → RowIStep mem CallOk advPtr bundlePtr) ∧
  (sub = 12#64 → RowIota mem CallOk advPtr bundlePtr)

/-- Closes one row's contract from the facts of the run at a fixed selector value: `sop_row` splits it, and
each implication's hypothesis fires the guards that depend on it. -/
local macro "row_close" : tactic => `(tactic| (
  sop_split_ands
  dsimp only [RowBeta, RowZetaLet, RowZetaFVar, RowCongBind, RowEtaLam, RowProofIrrel, RowNatLit, RowTyLam, RowTyPi, RowTyLet, RowIStart, RowIStep, RowIota]
  sop_words
  sop_row (sop_close) intro h => (
    try zl_words
    try (have h' := Nat.not_lt.mp h; zl_fire [h'] at *)
    try zl_fire [h] at *
    sop_split_ands)))

theorem zlCheckDefeqSrc_eval_sound
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (advPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlCheckBindIotaSrc advPtr bundlePtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckBindIotaSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    ValidBindIotaStep mem advPtr bundlePtr
      (evalSrc zlCheckBindIotaSrc advPtr bundlePtr fuelIn [] rs).ret CallOk := by
  apply evalSrc_of_opsBWP0 zlCheckBindIotaSrc (by decide +kernel) mem sponge CallOk
    advPtr bundlePtr fuelIn rs
    (fun ret => ValidBindIotaStep mem advPtr bundlePtr ret CallOk) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_prune_wires
  zl_words
  clear hok hlog
  dsimp only [ValidBindIotaStep]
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
    row_close

section BindIotaRows
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {advPtr bundlePtr fuelIn : BitVec 64} {rs : List Reply}
    (hok : (evalSrc zlCheckBindIotaSrc advPtr bundlePtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckBindIotaSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr)
include hok hlog

theorem RowBeta.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 0#64) :
    RowBeta mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, check, _⟩ :=
    zlCheckDefeqSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowZetaLet.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 1#64) :
    RowZetaLet mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, check, _⟩ :=
    zlCheckDefeqSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowZetaFVar.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 2#64) :
    RowZetaFVar mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, check, _⟩ :=
    zlCheckDefeqSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowCongBind.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 3#64) :
    RowCongBind mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, check, _⟩ :=
    zlCheckDefeqSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowEtaLam.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 4#64) :
    RowEtaLam mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, _, check, _⟩ :=
    zlCheckDefeqSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowProofIrrel.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 5#64) :
    RowProofIrrel mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, _, _, check, _⟩ :=
    zlCheckDefeqSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowNatLit.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 6#64) :
    RowNatLit mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, _, _, _, check, _⟩ :=
    zlCheckDefeqSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowTyLam.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 7#64) :
    RowTyLam mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, _, _, _, _, check, _⟩ :=
    zlCheckDefeqSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowTyPi.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 8#64) :
    RowTyPi mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, check, _⟩ :=
    zlCheckDefeqSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowTyLet.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 9#64) :
    RowTyLet mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, check, _⟩ :=
    zlCheckDefeqSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowIStart.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 10#64) :
    RowIStart mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, check, _⟩ :=
    zlCheckDefeqSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowIStep.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 11#64) :
    RowIStep mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, check, _⟩ :=
    zlCheckDefeqSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

theorem RowIota.of_eval (hsub : (mem advPtr).1 &&& 0xFF#64 = 12#64) :
    RowIota mem CallOk advPtr bundlePtr := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, check⟩ :=
    zlCheckDefeqSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact check hsub

/-- The first premise substitutes the actual argument in the actual lambda body.
It is mandatory even when the codomain is closed. -/
theorem RowBeta.substitution (hsub : (mem advPtr).1 &&& 0xFF#64 = 0#64) :
    ∃ eL eLam p, OpenAt CallOk bundlePtr (factA (rowFact mem advPtr)) eL ∧
      OpenAt CallOk bundlePtr (entK1 (readHash4 mem eL)) eLam ∧
      PremAt mem CallOk advPtr bundlePtr (rowSpec1 mem advPtr) p ∧
      IsOp (readHash4 mem p) 0#64 0#64 ∧
      factC (readHash4 mem p) = entK2 (readHash4 mem eL) ∧
      factA (readHash4 mem p) = entK2 (readHash4 mem eLam) ∧
      factB (readHash4 mem p) = factB (rowFact mem advPtr) := by
  obtain ⟨eL, eLam, p, _, _, _, _, oL, oLam, q, _, _, _, _, _, _, _, op, arg, src, dst, _⟩ :=
    RowBeta.of_eval hok hlog hsub
  exact ⟨eL, eLam, p, oL, oLam, q, op, arg, src, dst⟩

end BindIotaRows

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zlCheckDefeqSrc_eval_sound
