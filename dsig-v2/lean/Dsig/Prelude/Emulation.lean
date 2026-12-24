-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import Dsig.Prelude.FinDist

/-!
# Emulation of one interactive module by another

A module is a state machine with its own coins (`UcModule`), an environment is a randomized client that takes a bounded
number of turns with it and answers with one bit (`UcEnv`), and a simulator turns a module of one interface into a
module of another (`UcSim`, `UcSim.wrap`). `UcEmulates` says of a named simulator `S` that no environment tells `M₁`
from `S.wrap M₂` with an advantage above `ε`, the advantage being the distance of the two distributions of the
environment's bit (`Dsig.Prelude.FinDist`). `UcEmulatesWithin` lets the bound grow with the environment's turns.

Two composition theorems hold for both: emulations chain, and the bounds add up (`ucEmulates_trans`,
`ucEmulatesWithin_trans`); and an independent module that runs beside both sides changes nothing
(`ucEmulates_bunched_frame`, `ucEmulatesWithin_bunched_frame`).

The environment is any function, without a bound on its work. The simulator stands on the whole interface: it sees every
input of the environment and gives every answer, and it need not ask the ideal module. So what an emulation says is read
in the simulator that it names. The list of assumptions is a label beside the bound: an emulation is withdrawn when one of
them is deprecated, and nothing in the bound refers to them.
-/

namespace Dsig.Prelude.Emulation

set_option autoImplicit false

open Dsig.Prelude.FinDist

/-! ## The assumptions an emulation names -/

/-- The name of a cryptographic assumption. -/
inductive CryptoPrimitiveTag where
  | sha3Qrom
  | moduleSisKappaGe2
  | rlweRankGe2
  | volePrg
  | rank1SmoothRingSis
  | mlKem768
  | mlDsa65
  | blake3Rom
  deriving DecidableEq, Repr, Inhabited

/-- No assumption of `cone` is deprecated. -/
def ConeActive (deprecated cone : List CryptoPrimitiveTag) : Prop :=
  ∀ tag ∈ cone, tag ∉ deprecated

theorem coneActive_append {deprecated C₁ C₂ : List CryptoPrimitiveTag}
    (h₁ : ConeActive deprecated C₁) (h₂ : ConeActive deprecated C₂) : ConeActive deprecated (C₁ ++ C₂) := by
  intro tag hMem
  cases List.mem_append.mp hMem with
  | inl hIn1 => exact h₁ tag hIn1
  | inr hIn2 => exact h₂ tag hIn2

/-! ## Pairs of coins as one coin -/

/-- The two coins in a coin of the product. -/
def unpackPair {a b : Nat} (hb : 0 < b) (idx : Fin (a * b)) : Fin a × Fin b :=
  (⟨idx.val / b, (Nat.div_lt_iff_lt_mul hb).mpr idx.isLt⟩,
   ⟨idx.val % b, Nat.mod_lt idx.val hb⟩)

/-- The coin of the product that two coins make. -/
def packPair {a b : Nat} (p : Fin a × Fin b) : Fin (a * b) :=
  ⟨p.1.val * b + p.2.val, by
    have h1 : p.1.val * b + p.2.val < p.1.val * b + b := Nat.add_lt_add_left p.2.isLt _
    have h2 : p.1.val * b + b = (p.1.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
    have h3 : (p.1.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b p.1.isLt
    exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩

private theorem packPair_unpackPair {a b : Nat} (hb : 0 < b) (idx : Fin (a * b)) :
    packPair (unpackPair hb idx) = idx := by
  apply Fin.ext
  dsimp only [packPair, unpackPair]
  rw [Nat.mul_comm (idx.val / b) b, Nat.div_add_mod]

private theorem packPair_unpackPair_eta {a b : Nat} (hb : 0 < b) (idx : Fin (a * b)) :
    packPair ((unpackPair hb idx).1, (unpackPair hb idx).2) = idx :=
  packPair_unpackPair hb idx

private theorem unpackPair_packPair {a b : Nat} (hb : 0 < b) (p : Fin a × Fin b) :
    unpackPair hb (packPair p) = p := by
  apply Prod.ext
  · apply Fin.ext
    dsimp only [unpackPair, packPair]
    rw [Nat.add_comm (p.1.val * b) p.2.val, Nat.add_mul_div_right _ _ hb,
        Nat.div_eq_of_lt p.2.isLt, Nat.zero_add]
  · apply Fin.ext
    dsimp only [unpackPair, packPair]
    rw [Nat.add_comm (p.1.val * b) p.2.val, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt p.2.isLt]

/-! ## Modules, simulators, environments -/

/-- A state machine that answers each input with an output. Its coins are drawn once, uniformly, and give its first state. -/
structure UcModule (In Out : Type) where
  State    : Type
  coins    : Nat
  coinsPos : 0 < coins
  init     : Fin coins → State
  step     : State → In → State × Out

/-- The state and the outputs after a list of inputs, from the state `st`. -/
def UcModule.runTraceFrom {In Out : Type} (M : UcModule In Out) :
    M.State → List In → M.State × List Out
  | st, [] => (st, [])
  | st, x :: xs =>
    let (st', y) := M.step st x
    let (stFinal, ys) := M.runTraceFrom st' xs
    (stFinal, y :: ys)

/-- The state and the outputs after a list of inputs, from the first state for the coin `ω`. -/
def UcModule.runTrace {In Out : Type} (M : UcModule In Out) (xs : List In)
    (ω : Fin M.coins := ⟨0, M.coinsPos⟩) : M.State × List Out :=
  M.runTraceFrom (M.init ω) xs

/-- Two modules side by side with independent coins; each input goes to the one it names, in any order. -/
def parFrame {In Out InF OutF : Type}
    (M : UcModule In Out) (Frame : UcModule InF OutF) :
    UcModule (Sum In InF) (Sum Out OutF) where
  State    := M.State × Frame.State
  coins    := M.coins * Frame.coins
  coinsPos := Nat.mul_pos M.coinsPos Frame.coinsPos
  init     := fun idx =>
    let (iM, iF) := unpackPair Frame.coinsPos idx
    (M.init iM, Frame.init iF)
  step     := fun (mSt, fSt) inp =>
    match inp with
    | .inl x =>
      let (mSt', out) := M.step mSt x
      ((mSt', fSt), .inl out)
    | .inr y =>
      let (fSt', outF) := Frame.step fSt y
      ((mSt, fSt'), .inr outF)

/-- A simulator: it presents the interface `(InA, OutA)` in front of a module of the interface `(InB, OutB)`. It answers each
input itself (`.inl`) or with one query to that module (`.inr`), and it has coins of its own. -/
structure UcSim (InA OutA InB OutB : Type) where
  SimState    : Type
  simCoins    : Nat
  simCoinsPos : 0 < simCoins
  initSim     : Fin simCoins → SimState
  step        : SimState → InA → Sum (SimState × OutA) (InB × (OutB → SimState × OutA))

namespace UcSim

/-- The simulator that passes everything through. -/
def id (In Out : Type) : UcSim In Out In Out where
  SimState    := Unit
  simCoins    := 1
  simCoinsPos := Nat.zero_lt_one
  initSim     := fun _ => ()
  step        := fun _ inp => .inr (inp, fun out => ((), out))

/-- The module `M` behind the simulator `S`, with independent coins. -/
def wrap {InA OutA InB OutB : Type}
    (S : UcSim InA OutA InB OutB) (M : UcModule InB OutB) : UcModule InA OutA where
  State    := S.SimState × M.State
  coins    := S.simCoins * M.coins
  coinsPos := Nat.mul_pos S.simCoinsPos M.coinsPos
  init     := fun idx =>
    let (iS, iM) := unpackPair M.coinsPos idx
    (S.initSim iS, M.init iM)
  step     := fun (sSt, mSt) inpA =>
    match S.step sSt inpA with
    | .inl (sSt', outA) => ((sSt', mSt), outA)
    | .inr (inpB, cont) =>
      let (mSt', outB) := M.step mSt inpB
      let (sSt', outA) := cont outB
      ((sSt', mSt'), outA)

/-- The simulator `S₁` in front of the simulator `S₂`. -/
def comp {InA OutA InB OutB InC OutC : Type}
    (S₁ : UcSim InA OutA InB OutB) (S₂ : UcSim InB OutB InC OutC) :
    UcSim InA OutA InC OutC where
  SimState    := S₁.SimState × S₂.SimState
  simCoins    := S₁.simCoins * S₂.simCoins
  simCoinsPos := Nat.mul_pos S₁.simCoinsPos S₂.simCoinsPos
  initSim     := fun idx =>
    let (i1, i2) := unpackPair S₂.simCoinsPos idx
    (S₁.initSim i1, S₂.initSim i2)
  step        := fun (s1, s2) inpA =>
    match S₁.step s1 inpA with
    | .inl (s1', outA) => .inl ((s1', s2), outA)
    | .inr (inpB, cont1) =>
      match S₂.step s2 inpB with
      | .inl (s2', outB) =>
        let (s1', outA) := cont1 outB
        .inl ((s1', s2'), outA)
      | .inr (inpC, cont2) =>
        .inr (inpC, fun outC =>
          let (s2', outB) := cont2 outC
          let (s1', outA) := cont1 outB
          ((s1', s2'), outA))

/-- The simulator `S` beside a second interface `(InF, OutF)`, which it passes through. -/
def liftFrame {InA OutA InB OutB : Type} [Inhabited OutA]
    (S : UcSim InA OutA InB OutB) (InF OutF : Type) :
    UcSim (Sum InA InF) (Sum OutA OutF) (Sum InB InF) (Sum OutB OutF) where
  SimState    := S.SimState
  simCoins    := S.simCoins
  simCoinsPos := S.simCoinsPos
  initSim     := S.initSim
  step        := fun sSt inp =>
    match inp with
    | .inl inpA =>
      match S.step sSt inpA with
      | .inl (sSt', outA) => .inl (sSt', .inl outA)
      | .inr (inpB, cont) =>
        .inr (.inl inpB, fun outSum =>
          match outSum with
          | .inl outB =>
            let (sSt', outA) := cont outB
            (sSt', .inl outA)
          | .inr outF => (sSt, .inr outF))
    | .inr inpF =>
      .inr (.inr inpF, fun outSum =>
        match outSum with
        | .inl _ => (sSt, .inl default)
        | .inr outF => (sSt, .inr outF))

end UcSim

/-- A randomized client of the interface `(In, Out)`. At each turn it stops with a bit (`.inl`) or sends an input and goes on
from the answer (`.inr`); after `turns` turns `decideBit` gives the bit. -/
structure UcEnv (In Out : Type) where
  EnvState  : Type
  coins     : Nat
  coinsPos  : 0 < coins
  initEnv   : Fin coins → EnvState
  turns     : Nat
  stepEnv   : EnvState → Sum Bool (In × (Out → EnvState))
  decideBit : EnvState → Bool

/-- The environment's bit after at most the given number of turns with the module. -/
def runUcAux {In Out : Type} (M : UcModule In Out) (E : UcEnv In Out) :
    Nat → M.State → E.EnvState → Bool
  | 0, _, eSt => E.decideBit eSt
  | t + 1, mSt, eSt =>
    match E.stepEnv eSt with
    | .inl b => b
    | .inr (inp, cont) =>
      let (mSt', out) := M.step mSt inp
      runUcAux M E t mSt' (cont out)

/-- The distribution of the environment's bit, over independent coins of the module and of the environment. -/
def ucExecDist {In Out : Type} (M : UcModule In Out) (E : UcEnv In Out) :
    SampleDist Bool where
  card    := M.coins * E.coins
  cardPos := Nat.mul_pos M.coinsPos E.coinsPos
  sample  := fun idx =>
    let (iM, iE) := unpackPair E.coinsPos idx
    runUcAux M E E.turns (M.init iM) (E.initEnv iE)

/-- The environment and the simulator run together until the simulator asks the module behind it, for at most the given number
of turns. -/
def pullbackAdvance {InA OutA InB OutB : Type}
    (E : UcEnv InA OutA) (S : UcSim InA OutA InB OutB) :
    Nat → E.EnvState → S.SimState →
    Sum Bool (InB × (OutB → Nat × E.EnvState × S.SimState))
  | 0, eSt, _ => .inl (E.decideBit eSt)
  | rem + 1, eSt, sSt =>
    match E.stepEnv eSt with
    | .inl b => .inl b
    | .inr (inpA, eCont) =>
      match S.step sSt inpA with
      | .inl (sSt', outA) => pullbackAdvance E S rem (eCont outA) sSt'
      | .inr (inpB, sCont) =>
        .inr (inpB, fun outB =>
          let (sSt', outA) := sCont outB
          (rem, eCont outA, sSt'))

/-- The environment with the simulator inside it, an environment of the simulator's inner interface. -/
def UcEnv.pullback {InA OutA InB OutB : Type}
    (E : UcEnv InA OutA) (S : UcSim InA OutA InB OutB) : UcEnv InB OutB where
  EnvState  := Nat × E.EnvState × S.SimState
  coins     := S.simCoins * E.coins
  coinsPos  := Nat.mul_pos S.simCoinsPos E.coinsPos
  initEnv   := fun idx =>
    let (iS, iE) := unpackPair E.coinsPos idx
    (E.turns, E.initEnv iE, S.initSim iS)
  turns     := E.turns
  stepEnv   := fun (rem, eSt, sSt) => pullbackAdvance E S rem eSt sSt
  decideBit := fun (_, eSt, _) => E.decideBit eSt

/-- The environment and the framed module run together until the environment addresses the other module, for at most the given
number of turns. -/
def absorbFrameAdvance {InA OutA InF OutF : Type}
    (E : UcEnv (Sum InA InF) (Sum OutA OutF)) (Frame : UcModule InF OutF) :
    Nat → E.EnvState → Frame.State →
    Sum Bool (InA × (OutA → Nat × E.EnvState × Frame.State))
  | 0, eSt, _ => .inl (E.decideBit eSt)
  | rem + 1, eSt, fSt =>
    match E.stepEnv eSt with
    | .inl b => .inl b
    | .inr (.inr inpF, eCont) =>
      let (fSt', outF) := Frame.step fSt inpF
      absorbFrameAdvance E Frame rem (eCont (.inr outF)) fSt'
    | .inr (.inl inpA, eCont) =>
      .inr (inpA, fun outA => (rem, eCont (.inl outA), fSt))

/-- The environment with the framed module inside it, an environment of the other module. -/
def UcEnv.absorbFrame {InA OutA InF OutF : Type}
    (E : UcEnv (Sum InA InF) (Sum OutA OutF)) (Frame : UcModule InF OutF) : UcEnv InA OutA where
  EnvState  := Nat × E.EnvState × Frame.State
  coins     := Frame.coins * E.coins
  coinsPos  := Nat.mul_pos Frame.coinsPos E.coinsPos
  initEnv   := fun idx =>
    let (iF, iE) := unpackPair E.coinsPos idx
    (E.turns, E.initEnv iE, Frame.init iF)
  turns     := E.turns
  stepEnv   := fun (rem, eSt, fSt) => absorbFrameAdvance E Frame rem eSt fSt
  decideBit := fun (_, eSt, _) => E.decideBit eSt

private theorem runUcAux_comp_assoc {InA OutA InB OutB InC OutC : Type}
    (S₁ : UcSim InA OutA InB OutB) (S₂ : UcSim InB OutB InC OutC)
    (F : UcModule InC OutC) (E : UcEnv InA OutA) :
    (t : Nat) → (s1 : S₁.SimState) → (s2 : S₂.SimState) → (fSt : F.State) → (eSt : E.EnvState) →
    runUcAux ((S₁.comp S₂).wrap F) E t ((s1, s2), fSt) eSt =
      runUcAux (S₁.wrap (S₂.wrap F)) E t (s1, (s2, fSt)) eSt
  | 0, _, _, _, _ => rfl
  | t + 1, s1, s2, fSt, eSt => by
    simp only [runUcAux]
    cases E.stepEnv eSt with
    | inl b => rfl
    | inr p =>
      dsimp only [UcSim.wrap, UcSim.comp]
      cases S₁.step s1 p.1 with
      | inl l1 =>
        dsimp only
        exact runUcAux_comp_assoc S₁ S₂ F E t l1.1 s2 fSt (p.2 l1.2)
      | inr r1 =>
        dsimp only
        cases S₂.step s2 r1.1 with
        | inl l2 =>
          dsimp only
          exact runUcAux_comp_assoc S₁ S₂ F E t (r1.2 l2.2).1 l2.1 fSt (p.2 (r1.2 l2.2).2)
        | inr r2 =>
          dsimp only
          exact runUcAux_comp_assoc S₁ S₂ F E t
            (r1.2 (r2.2 (F.step fSt r2.1).2).2).1
            (r2.2 (F.step fSt r2.1).2).1
            (F.step fSt r2.1).1
            (p.2 (r1.2 (r2.2 (F.step fSt r2.1).2).2).2)

private theorem runUcAux_pullback {InA OutA InB OutB : Type}
    (S : UcSim InA OutA InB OutB) (M : UcModule InB OutB) (E : UcEnv InA OutA) :
    (rem t : Nat) → rem ≤ t → (sSt : S.SimState) → (mSt : M.State) → (eSt : E.EnvState) →
    runUcAux (S.wrap M) E rem (sSt, mSt) eSt =
      runUcAux M (E.pullback S) t mSt (rem, eSt, sSt)
  | 0, 0, _, _, _, _ => rfl
  | 0, t' + 1, _, _, _, _ => rfl
  | rem' + 1, 0, hLe, _, _, _ => by cases hLe
  | rem' + 1, t' + 1, hLe, sSt, mSt, eSt => by
    have hLe' : rem' ≤ t' := Nat.le_of_succ_le_succ hLe
    have hLeFull : rem' ≤ t' + 1 := Nat.le_trans hLe' (Nat.le_succ t')
    simp only [runUcAux, UcEnv.pullback, pullbackAdvance]
    cases hStepE : E.stepEnv eSt with
    | inl b => rfl
    | inr p =>
      dsimp only [UcSim.wrap]
      cases hStepS : S.step sSt p.1 with
      | inl l =>
        dsimp only
        have ih := runUcAux_pullback S M E rem' (t' + 1) hLeFull l.1 mSt (p.2 l.2)
        exact ih
      | inr r =>
        dsimp only
        exact runUcAux_pullback S M E rem' t' hLe'
          (r.2 (M.step mSt r.1).2).1 (M.step mSt r.1).1 (p.2 (r.2 (M.step mSt r.1).2).2)

private theorem runUcAux_absorbFrame_direct {InA OutA InF OutF : Type}
    (M : UcModule InA OutA) (Frame : UcModule InF OutF)
    (E : UcEnv (Sum InA InF) (Sum OutA OutF)) :
    (rem t : Nat) → rem ≤ t → (mSt : M.State) → (fSt : Frame.State) → (eSt : E.EnvState) →
    runUcAux (parFrame M Frame) E rem (mSt, fSt) eSt =
      runUcAux M (E.absorbFrame Frame) t mSt (rem, eSt, fSt)
  | 0, 0, _, _, _, _ => rfl
  | 0, t' + 1, _, _, _, _ => rfl
  | rem' + 1, 0, hLe, _, _, _ => by cases hLe
  | rem' + 1, t' + 1, hLe, mSt, fSt, eSt => by
    have hLe' : rem' ≤ t' := Nat.le_of_succ_le_succ hLe
    have hLeFull : rem' ≤ t' + 1 := Nat.le_trans hLe' (Nat.le_succ t')
    simp only [runUcAux, UcEnv.absorbFrame, absorbFrameAdvance]
    cases hStepE : E.stepEnv eSt with
    | inl b => rfl
    | inr p =>
      rcases p with ⟨inp, eCont⟩
      cases inp with
      | inl inpA =>
        dsimp only [parFrame]
        exact runUcAux_absorbFrame_direct M Frame E rem' t' hLe'
          (M.step mSt inpA).1 fSt (eCont (.inl (M.step mSt inpA).2))
      | inr inpF =>
        dsimp only [parFrame]
        exact runUcAux_absorbFrame_direct M Frame E rem' (t' + 1) hLeFull
          mSt (Frame.step fSt inpF).1 (eCont (.inr (Frame.step fSt inpF).2))

private theorem runUcAux_absorbFrame_sim {InA OutA InB OutB InF OutF : Type} [Inhabited OutA]
    (S : UcSim InA OutA InB OutB) (M : UcModule InB OutB) (Frame : UcModule InF OutF)
    (E : UcEnv (Sum InA InF) (Sum OutA OutF)) :
    (rem t : Nat) → rem ≤ t → (sSt : S.SimState) → (mSt : M.State) →
    (fSt : Frame.State) → (eSt : E.EnvState) →
    runUcAux ((S.liftFrame InF OutF).wrap (parFrame M Frame)) E rem (sSt, (mSt, fSt)) eSt =
      runUcAux (S.wrap M) (E.absorbFrame Frame) t (sSt, mSt) (rem, eSt, fSt)
  | 0, 0, _, _, _, _, _ => rfl
  | 0, t' + 1, _, _, _, _, _ => rfl
  | rem' + 1, 0, hLe, _, _, _, _ => by cases hLe
  | rem' + 1, t' + 1, hLe, sSt, mSt, fSt, eSt => by
    have hLe' : rem' ≤ t' := Nat.le_of_succ_le_succ hLe
    have hLeFull : rem' ≤ t' + 1 := Nat.le_trans hLe' (Nat.le_succ t')
    simp only [runUcAux, UcEnv.absorbFrame, absorbFrameAdvance]
    cases hStepE : E.stepEnv eSt with
    | inl b => rfl
    | inr p =>
      rcases p with ⟨inp, eCont⟩
      cases inp with
      | inl inpA =>
        dsimp only [UcSim.wrap, UcSim.liftFrame, parFrame]
        cases hStepS : S.step sSt inpA with
        | inl l =>
          dsimp only
          exact runUcAux_absorbFrame_sim S M Frame E rem' t' hLe' l.1 mSt fSt (eCont (.inl l.2))
        | inr r =>
          dsimp only
          exact runUcAux_absorbFrame_sim S M Frame E rem' t' hLe'
            (r.2 (M.step mSt r.1).2).1 (M.step mSt r.1).1 fSt
            (eCont (.inl (r.2 (M.step mSt r.1).2).2))
      | inr inpF =>
        dsimp only [UcSim.wrap, UcSim.liftFrame, parFrame]
        exact runUcAux_absorbFrame_sim S M Frame E rem' (t' + 1) hLeFull
          sSt mSt (Frame.step fSt inpF).1 (eCont (.inr (Frame.step fSt inpF).2))

/-! ## Emulation -/

/-- With no assumption of `cone` deprecated: for every environment, the distance between its bit with `M₁` and its bit with `M₂`
behind the simulator `S` is at most `ε`. -/
def UcEmulates {InA OutA InB OutB : Type}
    (deprecated : List CryptoPrimitiveTag)
    (M₁ : UcModule InA OutA) (M₂ : UcModule InB OutB)
    (S : UcSim InA OutA InB OutB) (ε : QProb)
    (cone : List CryptoPrimitiveTag) : Prop :=
  ConeActive deprecated cone ∧
  ∀ (E : UcEnv InA OutA),
    QProb.le (SampleDist.tv (ucExecDist M₁ E) (ucExecDist (S.wrap M₂) E)) ε

/-- Emulation within an advantage that may grow with the environment's turns. -/
def UcEmulatesWithin {InA OutA InB OutB : Type} (deprecated : List CryptoPrimitiveTag)
    (M₁ : UcModule InA OutA) (M₂ : UcModule InB OutB) (S : UcSim InA OutA InB OutB)
    (ε : Nat → QProb) (cone : List CryptoPrimitiveTag) : Prop :=
  ConeActive deprecated cone ∧
  ∀ (E : UcEnv InA OutA), QProb.le (SampleDist.tv (ucExecDist M₁ E) (ucExecDist (S.wrap M₂) E)) (ε E.turns)

/-- For one environment `E`: the bound for `E` against `M₁` and `M₂`, and the bound for `E` with the simulator `S₁` inside it
against `M₂` and `F`, add up to a bound for `E` against `M₁` and `F`. -/
theorem ucExecDist_comp_tv_le {InA OutA InB OutB InC OutC : Type}
    {M₁ : UcModule InA OutA} {M₂ : UcModule InB OutB} {F : UcModule InC OutC}
    {S₁ : UcSim InA OutA InB OutB} {S₂ : UcSim InB OutB InC OutC} {ε₁ ε₂ : QProb} (E : UcEnv InA OutA)
    (h₁ : QProb.le (SampleDist.tv (ucExecDist M₁ E) (ucExecDist (S₁.wrap M₂) E)) ε₁)
    (h₂ : QProb.le (SampleDist.tv (ucExecDist M₂ (E.pullback S₁)) (ucExecDist (S₂.wrap F) (E.pullback S₁))) ε₂) :
    QProb.le (SampleDist.tv (ucExecDist M₁ E) (ucExecDist ((S₁.comp S₂).wrap F) E)) (QProb.add ε₁ ε₂) := by
  have hZeroAssoc :
      (SampleDist.tv (ucExecDist (S₁.wrap (S₂.wrap F)) E)
                     (ucExecDist ((S₁.comp S₂).wrap F) E)).num = 0 := by
    let f : Fin ((S₁.simCoins * (S₂.simCoins * F.coins)) * E.coins) →
            Fin (((S₁.simCoins * S₂.simCoins) * F.coins) * E.coins) := fun idx =>
      let (iSM, iE) := unpackPair E.coinsPos idx
      let (i1, i2F) := unpackPair (Nat.mul_pos S₂.simCoinsPos F.coinsPos) iSM
      let (i2, iF)  := unpackPair F.coinsPos i2F
      packPair (packPair (packPair (i1, i2), iF), iE)
    let g : Fin (((S₁.simCoins * S₂.simCoins) * F.coins) * E.coins) →
            Fin ((S₁.simCoins * (S₂.simCoins * F.coins)) * E.coins) := fun jdx =>
      let (iCF, iE) := unpackPair E.coinsPos jdx
      let (i12, iF) := unpackPair F.coinsPos iCF
      let (i1, i2)  := unpackPair S₂.simCoinsPos i12
      packPair (packPair (i1, packPair (i2, iF)), iE)
    refine sampleDist_tv_zero_of_bijection
      (ucExecDist (S₁.wrap (S₂.wrap F)) E)
      (ucExecDist ((S₁.comp S₂).wrap F) E) ?_ f g ?_ ?_ ?_
    · dsimp only [ucExecDist, UcSim.wrap, UcSim.comp]
      rw [Nat.mul_assoc S₁.simCoins S₂.simCoins F.coins]
    · intro idx
      simp only [f, g, unpackPair_packPair, packPair_unpackPair_eta]
      exact packPair_unpackPair_eta _ idx
    · intro jdx
      simp only [f, g, unpackPair_packPair, packPair_unpackPair_eta]
      exact packPair_unpackPair_eta _ jdx
    · intro idx
      dsimp only [ucExecDist, UcSim.wrap, UcSim.comp, f]
      simp only [unpackPair_packPair]
      exact runUcAux_comp_assoc S₁ S₂ F E E.turns _ _ _ _
  have hZeroPullM2 :
      (SampleDist.tv (ucExecDist (S₁.wrap M₂) E)
                     (ucExecDist M₂ (E.pullback S₁))).num = 0 := by
    let f : Fin ((S₁.simCoins * M₂.coins) * E.coins) →
            Fin (M₂.coins * (S₁.simCoins * E.coins)) := fun idx =>
      let (iSM, iE) := unpackPair E.coinsPos idx
      let (iS, iM)  := unpackPair M₂.coinsPos iSM
      packPair (iM, packPair (iS, iE))
    let g : Fin (M₂.coins * (S₁.simCoins * E.coins)) →
            Fin ((S₁.simCoins * M₂.coins) * E.coins) := fun jdx =>
      let (iM, iSE) := unpackPair (Nat.mul_pos S₁.simCoinsPos E.coinsPos) jdx
      let (iS, iE)  := unpackPair E.coinsPos iSE
      packPair (packPair (iS, iM), iE)
    refine sampleDist_tv_zero_of_bijection
      (ucExecDist (S₁.wrap M₂) E)
      (ucExecDist M₂ (E.pullback S₁)) ?_ f g ?_ ?_ ?_
    · dsimp only [ucExecDist, UcSim.wrap, UcEnv.pullback]
      rw [Nat.mul_comm S₁.simCoins M₂.coins, Nat.mul_assoc]
    · intro idx
      simp only [f, g, unpackPair_packPair, packPair_unpackPair_eta]
      exact packPair_unpackPair_eta _ idx
    · intro jdx
      simp only [f, g, unpackPair_packPair, packPair_unpackPair_eta]
      exact packPair_unpackPair_eta _ jdx
    · intro idx
      dsimp only [ucExecDist, UcSim.wrap, UcEnv.pullback, f]
      simp only [unpackPair_packPair]
      exact (runUcAux_pullback S₁ M₂ E E.turns E.turns (Nat.le_refl _) _ _ _).symm
  have hZeroPullF :
      (SampleDist.tv (ucExecDist (S₂.wrap F) (E.pullback S₁))
                     (ucExecDist (S₁.wrap (S₂.wrap F)) E)).num = 0 := by
    let f : Fin ((S₂.simCoins * F.coins) * (S₁.simCoins * E.coins)) →
            Fin ((S₁.simCoins * (S₂.simCoins * F.coins)) * E.coins) := fun idx =>
      let (i2F, iSE) := unpackPair (Nat.mul_pos S₁.simCoinsPos E.coinsPos) idx
      let (iS, iE)   := unpackPair E.coinsPos iSE
      packPair (packPair (iS, i2F), iE)
    let g : Fin ((S₁.simCoins * (S₂.simCoins * F.coins)) * E.coins) →
            Fin ((S₂.simCoins * F.coins) * (S₁.simCoins * E.coins)) := fun jdx =>
      let (i12F, iE) := unpackPair E.coinsPos jdx
      let (iS, i2F)  := unpackPair (Nat.mul_pos S₂.simCoinsPos F.coinsPos) i12F
      packPair (i2F, packPair (iS, iE))
    refine sampleDist_tv_zero_of_bijection
      (ucExecDist (S₂.wrap F) (E.pullback S₁))
      (ucExecDist (S₁.wrap (S₂.wrap F)) E) ?_ f g ?_ ?_ ?_
    · dsimp only [ucExecDist, UcSim.wrap, UcEnv.pullback]
      rw [← Nat.mul_assoc, Nat.mul_comm (S₂.simCoins * F.coins) S₁.simCoins]
    · intro idx
      simp only [f, g, unpackPair_packPair, packPair_unpackPair_eta]
      exact packPair_unpackPair_eta _ idx
    · intro jdx
      simp only [f, g, unpackPair_packPair, packPair_unpackPair_eta]
      exact packPair_unpackPair_eta _ jdx
    · intro idx
      dsimp only [ucExecDist, UcSim.wrap, UcEnv.pullback, f]
      simp only [unpackPair_packPair]
      exact runUcAux_pullback S₁ (S₂.wrap F) E E.turns E.turns (Nat.le_refl _) _ _ _
  have hTri := sampleDistTv_triangle
    (ucExecDist M₁ E)
    (ucExecDist (S₁.wrap M₂) E)
    (ucExecDist (S₁.wrap (S₂.wrap F)) E)
  have hStep1 : QProb.le (SampleDist.tv (ucExecDist M₁ E) (ucExecDist (S₁.wrap M₂) E)) ε₁ :=
    h₁
  have hStep2 :
      QProb.le (SampleDist.tv (ucExecDist (S₁.wrap M₂) E) (ucExecDist (S₁.wrap (S₂.wrap F)) E)) ε₂ :=
    sampleDist_tv_le_of_zero_left hZeroPullM2
      (sampleDist_tv_le_of_zero_right hZeroPullF h₂)
  exact sampleDist_tv_le_of_zero_right hZeroAssoc
    (QProb.le_trans hTri (QProb.add_le_add hStep1 hStep2))

/-- For one environment `E`: the bound for `E` with `Frame` inside it against `M₁` and `M₂` is a bound for `E` against the two
with `Frame` beside them. -/
theorem ucExecDist_frame_tv_le {InA OutA InB OutB InF OutF : Type} [Inhabited OutA]
    {M₁ : UcModule InA OutA} {M₂ : UcModule InB OutB} {S : UcSim InA OutA InB OutB} {ε : QProb}
    (Frame : UcModule InF OutF) (E : UcEnv (Sum InA InF) (Sum OutA OutF))
    (h : QProb.le (SampleDist.tv (ucExecDist M₁ (E.absorbFrame Frame))
      (ucExecDist (S.wrap M₂) (E.absorbFrame Frame))) ε) :
    QProb.le (SampleDist.tv (ucExecDist (parFrame M₁ Frame) E)
      (ucExecDist ((S.liftFrame InF OutF).wrap (parFrame M₂ Frame)) E)) ε := by
  have hZeroLeft :
      (SampleDist.tv (ucExecDist (parFrame M₁ Frame) E)
                     (ucExecDist M₁ (E.absorbFrame Frame))).num = 0 := by
    let f : Fin ((M₁.coins * Frame.coins) * E.coins) →
            Fin (M₁.coins * (Frame.coins * E.coins)) := fun idx =>
      let (iMF, iE) := unpackPair E.coinsPos idx
      let (iM, iF)  := unpackPair Frame.coinsPos iMF
      packPair (iM, packPair (iF, iE))
    let g : Fin (M₁.coins * (Frame.coins * E.coins)) →
            Fin ((M₁.coins * Frame.coins) * E.coins) := fun jdx =>
      let (iM, iFE) := unpackPair (Nat.mul_pos Frame.coinsPos E.coinsPos) jdx
      let (iF, iE)  := unpackPair E.coinsPos iFE
      packPair (packPair (iM, iF), iE)
    refine sampleDist_tv_zero_of_bijection
      (ucExecDist (parFrame M₁ Frame) E)
      (ucExecDist M₁ (E.absorbFrame Frame)) ?_ f g ?_ ?_ ?_
    · dsimp only [ucExecDist, parFrame, UcEnv.absorbFrame]
      rw [Nat.mul_assoc]
    · intro idx
      simp only [f, g, unpackPair_packPair, packPair_unpackPair_eta]
      exact packPair_unpackPair_eta _ idx
    · intro jdx
      simp only [f, g, unpackPair_packPair, packPair_unpackPair_eta]
      exact packPair_unpackPair_eta _ jdx
    · intro idx
      dsimp only [ucExecDist, parFrame, UcEnv.absorbFrame, f]
      simp only [unpackPair_packPair]
      exact (runUcAux_absorbFrame_direct M₁ Frame E E.turns E.turns (Nat.le_refl _) _ _ _).symm
  have hZeroRight :
      (SampleDist.tv (ucExecDist (S.wrap M₂) (E.absorbFrame Frame))
                     (ucExecDist ((S.liftFrame InF OutF).wrap (parFrame M₂ Frame)) E)).num = 0 := by
    let f : Fin ((S.simCoins * M₂.coins) * (Frame.coins * E.coins)) →
            Fin ((S.simCoins * (M₂.coins * Frame.coins)) * E.coins) := fun idx =>
      let (iSM, iFE) := unpackPair (Nat.mul_pos Frame.coinsPos E.coinsPos) idx
      let (iS, iM)   := unpackPair M₂.coinsPos iSM
      let (iF, iE)   := unpackPair E.coinsPos iFE
      packPair (packPair (iS, packPair (iM, iF)), iE)
    let g : Fin ((S.simCoins * (M₂.coins * Frame.coins)) * E.coins) →
            Fin ((S.simCoins * M₂.coins) * (Frame.coins * E.coins)) := fun jdx =>
      let (iSMF, iE) := unpackPair E.coinsPos jdx
      let (iS, iMF)  := unpackPair (Nat.mul_pos M₂.coinsPos Frame.coinsPos) iSMF
      let (iM, iF)   := unpackPair Frame.coinsPos iMF
      packPair (packPair (iS, iM), packPair (iF, iE))
    refine sampleDist_tv_zero_of_bijection
      (ucExecDist (S.wrap M₂) (E.absorbFrame Frame))
      (ucExecDist ((S.liftFrame InF OutF).wrap (parFrame M₂ Frame)) E) ?_ f g ?_ ?_ ?_
    · dsimp only [ucExecDist, UcSim.wrap, UcSim.liftFrame, parFrame, UcEnv.absorbFrame]
      simp only [Nat.mul_assoc]
    · intro idx
      simp only [f, g, unpackPair_packPair, packPair_unpackPair_eta]
      exact packPair_unpackPair_eta _ idx
    · intro jdx
      simp only [f, g, unpackPair_packPair, packPair_unpackPair_eta]
      exact packPair_unpackPair_eta _ jdx
    · intro idx
      dsimp only [ucExecDist, UcSim.wrap, UcSim.liftFrame, parFrame, UcEnv.absorbFrame, f]
      simp only [unpackPair_packPair]
      exact runUcAux_absorbFrame_sim S M₂ Frame E E.turns E.turns (Nat.le_refl _) _ _ _ _
  exact sampleDist_tv_le_of_zero_left hZeroLeft
    (sampleDist_tv_le_of_zero_right hZeroRight h)

/-- Emulations chain: the simulators compose, the bounds add up, and the assumptions of both are named. -/
theorem ucEmulates_trans {InA OutA InB OutB InC OutC : Type}
    {deprecated : List CryptoPrimitiveTag}
    {M₁ : UcModule InA OutA} {M₂ : UcModule InB OutB} {F : UcModule InC OutC}
    {S₁ : UcSim InA OutA InB OutB} {S₂ : UcSim InB OutB InC OutC}
    {ε₁ ε₂ : QProb} {C₁ C₂ : List CryptoPrimitiveTag}
    (h₁ : UcEmulates deprecated M₁ M₂ S₁ ε₁ C₁)
    (h₂ : UcEmulates deprecated M₂ F S₂ ε₂ C₂) :
    UcEmulates deprecated M₁ F (S₁.comp S₂) (QProb.add ε₁ ε₂) (C₁ ++ C₂) :=
  ⟨coneActive_append h₁.1 h₂.1, fun E => ucExecDist_comp_tv_le E (h₁.2 E) (h₂.2 (E.pullback S₁))⟩

/-- An independent module that runs beside both sides changes neither the bound nor the assumptions. -/
theorem ucEmulates_bunched_frame {InA OutA InB OutB InF OutF : Type} [Inhabited OutA]
    {deprecated : List CryptoPrimitiveTag}
    {M₁ : UcModule InA OutA} {M₂ : UcModule InB OutB}
    {S : UcSim InA OutA InB OutB} {ε : QProb} {C : List CryptoPrimitiveTag}
    (Frame : UcModule InF OutF)
    (hEmul : UcEmulates deprecated M₁ M₂ S ε C) :
    UcEmulates deprecated (parFrame M₁ Frame) (parFrame M₂ Frame) (S.liftFrame InF OutF) ε C :=
  ⟨hEmul.1, fun E => ucExecDist_frame_tv_le Frame E (hEmul.2 (E.absorbFrame Frame))⟩

/-- A fixed advantage is one that does not grow. -/
theorem ucEmulatesWithin_of_const {InA OutA InB OutB : Type} {deprecated : List CryptoPrimitiveTag}
    {M₁ : UcModule InA OutA} {M₂ : UcModule InB OutB} {S : UcSim InA OutA InB OutB}
    {ε : QProb} {C : List CryptoPrimitiveTag} :
    UcEmulates deprecated M₁ M₂ S ε C → UcEmulatesWithin deprecated M₁ M₂ S (fun _ => ε) C :=
  fun h => h

/-- Emulations chain, and the bounds add up at each number of turns: an environment with a simulator inside it takes no more
turns than it did. -/
theorem ucEmulatesWithin_trans {InA OutA InB OutB InC OutC : Type} {deprecated : List CryptoPrimitiveTag}
    {M₁ : UcModule InA OutA} {M₂ : UcModule InB OutB} {F : UcModule InC OutC}
    {S₁ : UcSim InA OutA InB OutB} {S₂ : UcSim InB OutB InC OutC}
    {ε₁ ε₂ : Nat → QProb} {C₁ C₂ : List CryptoPrimitiveTag}
    (h₁ : UcEmulatesWithin deprecated M₁ M₂ S₁ ε₁ C₁) (h₂ : UcEmulatesWithin deprecated M₂ F S₂ ε₂ C₂) :
    UcEmulatesWithin deprecated M₁ F (S₁.comp S₂) (fun t => QProb.add (ε₁ t) (ε₂ t)) (C₁ ++ C₂) :=
  ⟨coneActive_append h₁.1 h₂.1, fun E => ucExecDist_comp_tv_le E (h₁.2 E) (h₂.2 (E.pullback S₁))⟩

/-- An independent module that runs beside both sides changes neither the bound nor the assumptions. -/
theorem ucEmulatesWithin_bunched_frame {InA OutA InB OutB InF OutF : Type} [Inhabited OutA]
    {deprecated : List CryptoPrimitiveTag} {M₁ : UcModule InA OutA} {M₂ : UcModule InB OutB}
    {S : UcSim InA OutA InB OutB} {ε : Nat → QProb} {C : List CryptoPrimitiveTag}
    (Frame : UcModule InF OutF) (h : UcEmulatesWithin deprecated M₁ M₂ S ε C) :
    UcEmulatesWithin deprecated (parFrame M₁ Frame) (parFrame M₂ Frame) (S.liftFrame InF OutF) ε C :=
  ⟨h.1, fun E => ucExecDist_frame_tv_le Frame E (h.2 (E.absorbFrame Frame))⟩

/-- When `tag` is deprecated, an emulation that names it no longer holds, and one that does not name it still does. -/
theorem deprecateAssumption_revokes_ucEmulates
    {InA OutA InB OutB : Type}
    (deprecated : List CryptoPrimitiveTag) (tag : CryptoPrimitiveTag)
    (M₁ : UcModule InA OutA) (M₂ : UcModule InB OutB)
    (S : UcSim InA OutA InB OutB) (ε : QProb) (cone : List CryptoPrimitiveTag) :
    (tag ∈ cone → ¬ UcEmulates (tag :: deprecated) M₁ M₂ S ε cone) ∧
    (tag ∉ cone → UcEmulates deprecated M₁ M₂ S ε cone →
      UcEmulates (tag :: deprecated) M₁ M₂ S ε cone) := by
  constructor
  · intro hIn hEmul
    exact hEmul.1 tag hIn (.head _)
  · intro hNotIn hEmul
    refine ⟨?_, hEmul.2⟩
    intro t ht hMem
    cases List.mem_cons.mp hMem with
    | inl hEq => exact hNotIn (hEq ▸ ht)
    | inr hOld => exact hEmul.1 t ht hOld

/-! ## Two instances -/

/-- A counter: it adds each input and answers with the sum. -/
def counterUcModule : UcModule Nat Nat where
  State    := Nat
  coins    := 1
  coinsPos := Nat.zero_lt_one
  init     := fun _ => 0
  step     := fun s n => (s + n, s + n)

/-- The counter emulates itself through the simulator that passes everything through, with advantage zero. -/
theorem ucEmulates_counter_witness :
    UcEmulates [] counterUcModule counterUcModule (UcSim.id Nat Nat) QProb.zero [.sha3Qrom] := by
  refine ⟨(fun _ _ h => by cases h), ?_⟩
  intro E
  have hZero :
      (SampleDist.tv (ucExecDist counterUcModule E)
                     (ucExecDist ((UcSim.id Nat Nat).wrap counterUcModule) E)).num = 0 := by
    let f : Fin (1 * E.coins) → Fin ((1 * 1) * E.coins) := fun idx =>
      let (_, iE) := unpackPair E.coinsPos idx
      packPair (packPair (⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩), iE)
    let g : Fin ((1 * 1) * E.coins) → Fin (1 * E.coins) := fun jdx =>
      let (_, iE) := unpackPair E.coinsPos jdx
      packPair (⟨0, Nat.zero_lt_one⟩, iE)
    refine sampleDist_tv_zero_of_bijection
      (ucExecDist counterUcModule E)
      (ucExecDist ((UcSim.id Nat Nat).wrap counterUcModule) E) rfl f g ?_ ?_ ?_
    · intro idx
      dsimp only [ucExecDist, counterUcModule] at idx
      simp only [f, g, unpackPair_packPair]
      have h1 : (unpackPair E.coinsPos idx).1 = ⟨0, Nat.zero_lt_one⟩ := by
        apply Fin.ext; exact Nat.lt_one_iff.mp (unpackPair E.coinsPos idx).1.isLt
      rw [← h1]
      exact packPair_unpackPair_eta E.coinsPos idx
    · intro jdx
      dsimp only [ucExecDist, UcSim.wrap, UcSim.id, counterUcModule] at jdx
      simp only [f, g, unpackPair_packPair]
      have h1 : (unpackPair E.coinsPos jdx).1 = packPair (⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩) := by
        apply Fin.ext; exact Nat.lt_one_iff.mp (unpackPair E.coinsPos jdx).1.isLt
      rw [← h1]
      exact packPair_unpackPair_eta E.coinsPos jdx
    · intro idx
      dsimp only [ucExecDist, UcSim.wrap, UcSim.id, counterUcModule, f]
      simp only [unpackPair_packPair]
      have aux : ∀ (t : Nat) (s : Nat) (eSt : E.EnvState),
          runUcAux ((UcSim.id Nat Nat).wrap counterUcModule) E t ((), s) eSt =
            runUcAux counterUcModule E t s eSt := by
        intro t
        induction t with
        | zero => intro _ _; rfl
        | succ k ih =>
          intro s eSt
          simp only [runUcAux]
          cases E.stepEnv eSt with
          | inl b => rfl
          | inr p =>
            dsimp only [UcSim.wrap, UcSim.id]
            exact ih (counterUcModule.step s p.1).1 (p.2 (counterUcModule.step s p.1).2)
      exact aux E.turns 0 (E.initEnv (unpackPair E.coinsPos idx).2)
  exact sampleDist_tv_zero_le hZero

/-- A one-time pad for one bit: the coin is the key, the first message is answered with its exclusive or with the key, and every
later one with `false`. -/
def realOtpChannel : UcModule Bool Bool where
  State    := Option Bool
  coins    := 2
  coinsPos := by decide
  init     := fun idx => some (idx.val == 1)
  step     := fun st m =>
    match st with
    | some k => (none, xor m k)
    | none   => (none, false)

/-- The ideal channel: it answers every message with `false`. -/
def idealLeakageChannel : UcModule Bool Bool where
  State    := Unit
  coins    := 1
  coinsPos := Nat.zero_lt_one
  init     := fun _ => ()
  step     := fun _ _ => ((), false)

/-- The simulator of the pad: it answers the first message with its own coin and later ones with the ideal channel's answer. It is
given the message `_m` and does not use it. -/
def otpChannelSim : UcSim Bool Bool Bool Bool where
  SimState    := Option Bool
  simCoins    := 2
  simCoinsPos := by decide
  initSim     := fun idx => some (idx.val == 1)
  step        := fun st _m =>
    match st with
    | some r => .inr (false, fun _ => (none, r))
    | none   => .inr (false, fun out => (none, out))

/-- The simulator of the pad is not `UcSim.id`: the two have different numbers of coins. -/
theorem otpChannelSim_ne_id : otpChannelSim ≠ UcSim.id Bool Bool := by
  intro h
  have hCoins : otpChannelSim.simCoins = (UcSim.id Bool Bool).simCoins :=
    congrArg UcSim.simCoins h
  exact absurd hCoins (by decide)

private def flipFin2 (b : Bool) (i : Fin 2) : Fin 2 :=
  if b then ⟨1 - i.val, by omega⟩ else i

private theorem flipFin2_invol (b : Bool) (i : Fin 2) : flipFin2 b (flipFin2 b i) = i := by
  cases b with
  | false => rfl
  | true =>
    rcases i with ⟨v, hv⟩
    apply Fin.ext
    simp only [flipFin2, ↓reduceIte]
    omega

private theorem flipFin2_bit (b : Bool) (i : Fin 2) :
    ((flipFin2 b i).val == 1) = xor b (i.val == 1) := by
  rcases i with ⟨v, hv⟩
  match v, hv, b with
  | 0, _, false => rfl
  | 0, _, true  => rfl
  | 1, _, false => rfl
  | 1, _, true  => rfl

private def firstOtpFlip (E : UcEnv Bool Bool) : Nat → E.EnvState → Bool
  | 0, _ => false
  | _ + 1, eSt =>
    match E.stepEnv eSt with
    | .inl _ => false
    | .inr (m, _) => m

private theorem runUcAux_otp_spent (E : UcEnv Bool Bool) :
    (t : Nat) → (eSt : E.EnvState) →
    runUcAux realOtpChannel E t none eSt =
      runUcAux (otpChannelSim.wrap idealLeakageChannel) E t (none, ()) eSt
  | 0, _ => rfl
  | t + 1, eSt => by
    simp only [runUcAux]
    cases E.stepEnv eSt with
    | inl b => rfl
    | inr p =>
      dsimp only [realOtpChannel, UcSim.wrap, otpChannelSim, idealLeakageChannel]
      exact runUcAux_otp_spent E t (p.2 false)

private theorem runUcAux_otp_fresh (E : UcEnv Bool Bool) (t : Nat) (eSt : E.EnvState) (k : Bool) :
    runUcAux realOtpChannel E t (some k) eSt =
      runUcAux (otpChannelSim.wrap idealLeakageChannel) E t
        (some (xor (firstOtpFlip E t eSt) k), ()) eSt := by
  cases t with
  | zero => rfl
  | succ t' =>
    simp only [runUcAux, firstOtpFlip]
    cases E.stepEnv eSt with
    | inl b => rfl
    | inr p =>
      dsimp only [realOtpChannel, UcSim.wrap, otpChannelSim, idealLeakageChannel]
      exact runUcAux_otp_spent E t' (p.2 (xor p.1 k))

/-- The pad emulates the ideal channel through `otpChannelSim` with advantage zero, and no longer does when the assumption it names
is deprecated. -/
theorem ucEmulates_otp_channel_witness :
    otpChannelSim ≠ UcSim.id Bool Bool ∧
    UcEmulates [] realOtpChannel idealLeakageChannel otpChannelSim QProb.zero [.volePrg] ∧
    ¬ UcEmulates [.volePrg] realOtpChannel idealLeakageChannel otpChannelSim QProb.zero [.volePrg] := by
  have hEmul :
      UcEmulates [] realOtpChannel idealLeakageChannel otpChannelSim QProb.zero [.volePrg] := by
    refine ⟨(fun _ _ h => by cases h), ?_⟩
    intro E
    have hZero :
        (SampleDist.tv (ucExecDist realOtpChannel E)
                       (ucExecDist (otpChannelSim.wrap idealLeakageChannel) E)).num = 0 := by
      let f : Fin (2 * E.coins) → Fin ((2 * 1) * E.coins) := fun idx =>
        let (kIdx, iE) := unpackPair E.coinsPos idx
        let b := firstOtpFlip E E.turns (E.initEnv iE)
        packPair (packPair (flipFin2 b kIdx, ⟨0, Nat.zero_lt_one⟩), iE)
      let g : Fin ((2 * 1) * E.coins) → Fin (2 * E.coins) := fun jdx =>
        let (sIdx, iE) := unpackPair E.coinsPos jdx
        let (rIdx, _)  := unpackPair Nat.zero_lt_one sIdx
        let b := firstOtpFlip E E.turns (E.initEnv iE)
        packPair (flipFin2 b rIdx, iE)
      refine sampleDist_tv_zero_of_bijection
        (ucExecDist realOtpChannel E)
        (ucExecDist (otpChannelSim.wrap idealLeakageChannel) E) ?_ f g ?_ ?_ ?_
      · rfl
      · intro idx
        simp only [f, g, unpackPair_packPair, flipFin2_invol]
        exact packPair_unpackPair_eta E.coinsPos idx
      · intro jdx
        dsimp only [ucExecDist, UcSim.wrap, otpChannelSim, idealLeakageChannel] at jdx
        simp only [f, g, unpackPair_packPair, flipFin2_invol]
        have hUnit : (unpackPair Nat.zero_lt_one (unpackPair E.coinsPos jdx).1).2 =
            ⟨0, Nat.zero_lt_one⟩ := by
          apply Fin.ext
          exact Nat.lt_one_iff.mp (unpackPair Nat.zero_lt_one (unpackPair E.coinsPos jdx).1).2.isLt
        rw [← hUnit, packPair_unpackPair_eta]
        exact packPair_unpackPair_eta E.coinsPos jdx
      · intro idx
        dsimp only [ucExecDist, realOtpChannel, UcSim.wrap, otpChannelSim, idealLeakageChannel, f]
        simp only [unpackPair_packPair, flipFin2_bit]
        exact (runUcAux_otp_fresh E E.turns (E.initEnv (unpackPair E.coinsPos idx).2)
          ((unpackPair E.coinsPos idx).1.val == 1)).symm
    exact sampleDist_tv_zero_le hZero
  have hRevoked :
      ¬ UcEmulates [.volePrg] realOtpChannel idealLeakageChannel otpChannelSim QProb.zero [.volePrg] :=
    (deprecateAssumption_revokes_ucEmulates [] .volePrg realOtpChannel idealLeakageChannel
      otpChannelSim QProb.zero [.volePrg]).1 (.head _)
  exact ⟨otpChannelSim_ne_id, hEmul, hRevoked⟩

end Dsig.Prelude.Emulation

#assert_std_axioms
  Dsig.Prelude.Emulation.coneActive_append
  Dsig.Prelude.Emulation.ucExecDist_comp_tv_le
  Dsig.Prelude.Emulation.ucExecDist_frame_tv_le
  Dsig.Prelude.Emulation.ucEmulates_trans
  Dsig.Prelude.Emulation.ucEmulates_bunched_frame
  Dsig.Prelude.Emulation.ucEmulatesWithin_of_const
  Dsig.Prelude.Emulation.ucEmulatesWithin_trans
  Dsig.Prelude.Emulation.ucEmulatesWithin_bunched_frame
  Dsig.Prelude.Emulation.deprecateAssumption_revokes_ucEmulates
  Dsig.Prelude.Emulation.ucEmulates_counter_witness
  Dsig.Prelude.Emulation.otpChannelSim_ne_id
  Dsig.Prelude.Emulation.ucEmulates_otp_channel_witness
