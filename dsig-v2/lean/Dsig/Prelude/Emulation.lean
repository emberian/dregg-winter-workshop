-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import Dsig.Prelude.FinDist

/-!
# Emulation of one interactive module by another

A module is a state machine with its own coins, and an environment is a randomized client that takes a bounded number of
turns with it and answers with one bit (`UcEnv`). `M₁` emulates `M₂` when no environment tells `M₁` from `M₂` behind a
simulator by more than an advantage `ε`, a function of the environment's turns; the advantage is the distance of the two
distributions of the environment's bit (`Dsig.Prelude.FinDist`).

`UcEmulatesOn` is the definition to state a system's security with. Its modules have two interfaces (`UcModule2`): the
honest parties' inputs go to the ideal module as they are, and only the adversary's pass through the simulator
(`UcSim.wrap2`). So the simulator learns of an honest input what the ideal module's adversary interface tells it, and what
an emulation says is read in that interface. A wire in the clear does not emulate a wire that shows only whether a bit was
sent, whatever the simulator (`clear_channel_not_emulated`); a padded one does (`pad_channel_emulated`).

`UcEmulatesWithin` is the same for modules of one interface (`UcModule`). A simulator there stands on the whole interface
and may answer everything itself, so the statement is about the simulator it names and nothing follows from one existing.

Both compose: emulations chain and the bounds add up (`ucEmulatesOn_trans`, `ucEmulatesWithin_trans`), and an independent
module beside both sides changes nothing (`ucEmulatesOn_par`, `ucEmulatesWithin_bunched_frame`).

The environment is any function, without a bound on its work. An assumption that a bound rests on is a term of `ε` or a
hypothesis of the theorem that uses it.
-/

namespace Dsig.Prelude.Emulation

set_option autoImplicit false

open Dsig.Prelude.FinDist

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

/-- The coins of `(a, (b, c))` as those of `((a, b), c)`. -/
private def coinAssoc {a b c : Nat} (hb : 0 < b) (hc : 0 < c) (i : Fin (a * (b * c))) : Fin ((a * b) * c) :=
  packPair (packPair ((unpackPair (Nat.mul_pos hb hc) i).1, (unpackPair hc (unpackPair (Nat.mul_pos hb hc) i).2).1),
    (unpackPair hc (unpackPair (Nat.mul_pos hb hc) i).2).2)

private def coinAssocInv {a b c : Nat} (hb : 0 < b) (hc : 0 < c) (j : Fin ((a * b) * c)) : Fin (a * (b * c)) :=
  packPair ((unpackPair hb (unpackPair hc j).1).1, packPair ((unpackPair hb (unpackPair hc j).1).2, (unpackPair hc j).2))

private theorem coinAssocInv_coinAssoc {a b c : Nat} (hb : 0 < b) (hc : 0 < c) (i : Fin (a * (b * c))) :
    coinAssocInv hb hc (coinAssoc hb hc i) = i := by
  simp only [coinAssoc, coinAssocInv, unpackPair_packPair, packPair_unpackPair_eta]

private theorem coinAssoc_coinAssocInv {a b c : Nat} (hb : 0 < b) (hc : 0 < c) (j : Fin ((a * b) * c)) :
    coinAssoc hb hc (coinAssocInv hb hc j) = j := by
  simp only [coinAssoc, coinAssocInv, unpackPair_packPair, packPair_unpackPair_eta]

/-- One experiment with the coins `(i, j, k)` drawn as `((i, j), k)` and one with them drawn as `(i, (j, k))`. -/
private theorem tv_zero_of_coins_assoc {α : Type} [DecidableEq α] {a b c : Nat} (hb : 0 < b) (hc : 0 < c)
    (p₁ : 0 < (a * b) * c) (p₂ : 0 < a * (b * c)) (K₁ K₂ : Fin a → Fin b → Fin c → α) (h : ∀ i j k, K₂ i j k = K₁ i j k) :
    (SampleDist.tv
      ⟨(a * b) * c, p₁, fun x => K₁ (unpackPair hb (unpackPair hc x).1).1 (unpackPair hb (unpackPair hc x).1).2 (unpackPair hc x).2⟩
      ⟨a * (b * c), p₂, fun y => K₂ (unpackPair (Nat.mul_pos hb hc) y).1 (unpackPair hc (unpackPair (Nat.mul_pos hb hc) y).2).1
        (unpackPair hc (unpackPair (Nat.mul_pos hb hc) y).2).2⟩).num = 0 := by
  refine sampleDist_tv_zero_of_bijection _ _ (Nat.mul_assoc a b c) (coinAssocInv hb hc) (coinAssoc hb hc)
    (coinAssoc_coinAssocInv hb hc) (coinAssocInv_coinAssoc hb hc) fun (x : Fin ((a * b) * c)) => ?_
  show K₂ (unpackPair (Nat.mul_pos hb hc) (coinAssocInv hb hc x)).1
    (unpackPair hc (unpackPair (Nat.mul_pos hb hc) (coinAssocInv hb hc x)).2).1
    (unpackPair hc (unpackPair (Nat.mul_pos hb hc) (coinAssocInv hb hc x)).2).2 = _
  simp only [coinAssocInv, unpackPair_packPair]
  exact h _ _ _

/-- The same with the coins drawn as `((i, j), k)` and as `(j, (i, k))`. -/
private theorem tv_zero_of_coins_swap {α : Type} [DecidableEq α] {a b c : Nat} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (p₁ : 0 < (a * b) * c) (p₂ : 0 < b * (a * c)) (K₁ K₂ : Fin a → Fin b → Fin c → α) (h : ∀ i j k, K₂ i j k = K₁ i j k) :
    (SampleDist.tv
      ⟨(a * b) * c, p₁, fun x => K₁ (unpackPair hb (unpackPair hc x).1).1 (unpackPair hb (unpackPair hc x).1).2 (unpackPair hc x).2⟩
      ⟨b * (a * c), p₂, fun y => K₂ (unpackPair hc (unpackPair (Nat.mul_pos ha hc) y).2).1 (unpackPair (Nat.mul_pos ha hc) y).1
        (unpackPair hc (unpackPair (Nat.mul_pos ha hc) y).2).2⟩).num = 0 := by
  have hcard : (a * b) * c = b * (a * c) := by rw [Nat.mul_comm a b, Nat.mul_assoc]
  let f : Fin ((a * b) * c) → Fin (b * (a * c)) := fun x =>
    packPair ((unpackPair hb (unpackPair hc x).1).2, packPair ((unpackPair hb (unpackPair hc x).1).1, (unpackPair hc x).2))
  let g : Fin (b * (a * c)) → Fin ((a * b) * c) := fun y =>
    packPair (packPair ((unpackPair hc (unpackPair (Nat.mul_pos ha hc) y).2).1, (unpackPair (Nat.mul_pos ha hc) y).1),
      (unpackPair hc (unpackPair (Nat.mul_pos ha hc) y).2).2)
  have hgf : ∀ x, g (f x) = x := fun x => by
    simp only [f, g, unpackPair_packPair, packPair_unpackPair_eta]
  have hfg : ∀ y, f (g y) = y := fun y => by
    simp only [f, g, unpackPair_packPair, packPair_unpackPair_eta]
  refine sampleDist_tv_zero_of_bijection _ _ hcard f g hgf hfg fun (x : Fin ((a * b) * c)) => ?_
  show K₂ (unpackPair hc (unpackPair (Nat.mul_pos ha hc) (f x)).2).1 (unpackPair (Nat.mul_pos ha hc) (f x)).1
    (unpackPair hc (unpackPair (Nat.mul_pos ha hc) (f x)).2).2 = _
  simp only [f, unpackPair_packPair]
  exact h _ _ _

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

/-! ## Runs that agree -/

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

/-- A map of states that commutes with every step keeps the environment's bit. -/
private theorem runUcAux_map {In Out : Type} {M N : UcModule In Out} (φ : M.State → N.State)
    (hstep : ∀ s x, N.step (φ s) x = (φ (M.step s x).1, (M.step s x).2)) (E : UcEnv In Out) :
    (t : Nat) → (s : M.State) → (e : E.EnvState) → runUcAux N E t (φ s) e = runUcAux M E t s e
  | 0, _, _ => rfl
  | t + 1, s, e => by
    simp only [runUcAux]
    cases E.stepEnv e with
    | inl b => rfl
    | inr p =>
      show runUcAux N E t (N.step (φ s) p.1).1 (p.2 (N.step (φ s) p.1).2) =
        runUcAux M E t (M.step s p.1).1 (p.2 (M.step s p.1).2)
      rw [hstep]
      exact runUcAux_map φ hstep E t (M.step s p.1).1 (p.2 (M.step s p.1).2)

/-- Two modules related by a map of states that commutes with every step, over a bijection of their coins, are the same to
every environment. -/
theorem ucExecDist_tv_zero_of_map {In Out : Type} (M N : UcModule In Out) (φ : M.State → N.State)
    (f : Fin M.coins → Fin N.coins) (g : Fin N.coins → Fin M.coins) (hCard : M.coins = N.coins)
    (hgf : ∀ i, g (f i) = i) (hfg : ∀ j, f (g j) = j) (hinit : ∀ i, N.init (f i) = φ (M.init i))
    (hstep : ∀ s x, N.step (φ s) x = (φ (M.step s x).1, (M.step s x).2)) (E : UcEnv In Out) :
    (SampleDist.tv (ucExecDist M E) (ucExecDist N E)).num = 0 := by
  let f' : Fin (M.coins * E.coins) → Fin (N.coins * E.coins) := fun idx =>
    packPair (f (unpackPair E.coinsPos idx).1, (unpackPair E.coinsPos idx).2)
  let g' : Fin (N.coins * E.coins) → Fin (M.coins * E.coins) := fun jdx =>
    packPair (g (unpackPair E.coinsPos jdx).1, (unpackPair E.coinsPos jdx).2)
  have hgf' : ∀ i, g' (f' i) = i := fun i => by
    simp only [f', g', unpackPair_packPair, hgf, packPair_unpackPair_eta]
  have hfg' : ∀ j, f' (g' j) = j := fun j => by
    simp only [f', g', unpackPair_packPair, hfg, packPair_unpackPair_eta]
  refine sampleDist_tv_zero_of_bijection (ucExecDist M E) (ucExecDist N E)
    (congrArg (· * E.coins) hCard) f' g' hgf' hfg' fun idx => ?_
  dsimp only [ucExecDist, f']
  simp only [unpackPair_packPair, hinit]
  exact runUcAux_map φ hstep E _ _ _

/-- The module with its inputs and outputs renamed. -/
def UcModule.relabel {In Out In' Out' : Type} (M : UcModule In' Out') (i : In → In') (o : Out' → Out) : UcModule In Out where
  State    := M.State
  coins    := M.coins
  coinsPos := M.coinsPos
  init     := M.init
  step     := fun s x => ((M.step s (i x)).1, o (M.step s (i x)).2)

/-- The environment with its inputs and outputs renamed, a client of the module before the renaming. -/
def UcEnv.relabel {In Out In' Out' : Type} (E : UcEnv In Out) (i : In → In') (o : Out' → Out) : UcEnv In' Out' where
  EnvState  := E.EnvState
  coins     := E.coins
  coinsPos  := E.coinsPos
  initEnv   := E.initEnv
  turns     := E.turns
  stepEnv   := fun e =>
    match E.stepEnv e with
    | .inl b => .inl b
    | .inr (x, cont) => .inr (i x, fun y => cont (o y))
  decideBit := E.decideBit

private theorem runUcAux_relabel {In Out In' Out' : Type} (M : UcModule In' Out') (i : In → In') (o : Out' → Out)
    (E : UcEnv In Out) : (t : Nat) → (s : M.State) → (e : E.EnvState) →
    runUcAux (M.relabel i o) E t s e = runUcAux M (E.relabel i o) t s e
  | 0, _, _ => rfl
  | t + 1, s, e => by
    simp only [runUcAux, UcEnv.relabel]
    cases E.stepEnv e with
    | inl b => rfl
    | inr p => exact runUcAux_relabel M i o E t (M.step s (i p.1)).1 (p.2 (o (M.step s (i p.1)).2))

theorem ucExecDist_relabel {In Out In' Out' : Type} (M : UcModule In' Out') (i : In → In') (o : Out' → Out)
    (E : UcEnv In Out) : ucExecDist (M.relabel i o) E = ucExecDist M (E.relabel i o) :=
  congrArg (SampleDist.mk (M.coins * E.coins) (Nat.mul_pos M.coinsPos E.coinsPos))
    (funext fun _ => runUcAux_relabel M i o E _ _ _)

/-- An environment with `Frame` beside the module is the environment with `Frame` inside it. -/
theorem ucExecDist_absorbFrame_tv_zero {InA OutA InF OutF : Type} (M : UcModule InA OutA) (Frame : UcModule InF OutF)
    (E : UcEnv (Sum InA InF) (Sum OutA OutF)) :
    (SampleDist.tv (ucExecDist (parFrame M Frame) E) (ucExecDist M (E.absorbFrame Frame))).num = 0 :=
  tv_zero_of_coins_assoc Frame.coinsPos E.coinsPos (Nat.mul_pos (parFrame M Frame).coinsPos E.coinsPos)
    (Nat.mul_pos M.coinsPos (E.absorbFrame Frame).coinsPos)
    (fun i j k => runUcAux (parFrame M Frame) E E.turns (M.init i, Frame.init j) (E.initEnv k))
    (fun i j k => runUcAux M (E.absorbFrame Frame) E.turns (M.init i) (E.turns, E.initEnv k, Frame.init j))
    (fun _ _ _ => (runUcAux_absorbFrame_direct M Frame E E.turns E.turns (Nat.le_refl _) _ _ _).symm)

/-! ## Emulation on one interface -/

/-- `M₁` emulates `M₂` with the simulator `S`: no environment tells `M₁` from `M₂` behind `S` by more than `ε` of its turns.
The simulator stands on the whole interface, so this is a statement about the `S` it names, and nothing follows from one
existing. -/
def UcEmulatesWithin {InA OutA InB OutB : Type} (M₁ : UcModule InA OutA) (M₂ : UcModule InB OutB)
    (S : UcSim InA OutA InB OutB) (ε : Nat → QProb) : Prop :=
  ∀ E : UcEnv InA OutA, QProb.le (SampleDist.tv (ucExecDist M₁ E) (ucExecDist (S.wrap M₂) E)) (ε E.turns)

/-- An environment with the simulator in front of the module is the environment with the simulator inside it. -/
theorem ucExecDist_pullback_tv_zero {InA OutA InB OutB : Type} (S : UcSim InA OutA InB OutB) (M : UcModule InB OutB)
    (E : UcEnv InA OutA) : (SampleDist.tv (ucExecDist (S.wrap M) E) (ucExecDist M (E.pullback S))).num = 0 :=
  tv_zero_of_coins_swap S.simCoinsPos M.coinsPos E.coinsPos (Nat.mul_pos (S.wrap M).coinsPos E.coinsPos)
    (Nat.mul_pos M.coinsPos (E.pullback S).coinsPos)
    (fun i j k => runUcAux (S.wrap M) E E.turns (S.initSim i, M.init j) (E.initEnv k))
    (fun i j k => runUcAux M (E.pullback S) E.turns (M.init j) (E.turns, E.initEnv k, S.initSim i))
    (fun _ _ _ => (runUcAux_pullback S M E E.turns E.turns (Nat.le_refl _) _ _ _).symm)

/-- Two simulators in front of each other are their composition. -/
theorem ucExecDist_comp_tv_zero {InA OutA InB OutB InC OutC : Type} (S₁ : UcSim InA OutA InB OutB)
    (S₂ : UcSim InB OutB InC OutC) (F : UcModule InC OutC) (E : UcEnv InA OutA) :
    (SampleDist.tv (ucExecDist (S₁.wrap (S₂.wrap F)) E) (ucExecDist ((S₁.comp S₂).wrap F) E)).num = 0 := by
  refine ucExecDist_tv_zero_of_map (S₁.wrap (S₂.wrap F)) ((S₁.comp S₂).wrap F) (fun s => ((s.1, s.2.1), s.2.2))
    (coinAssoc S₂.simCoinsPos F.coinsPos) (coinAssocInv S₂.simCoinsPos F.coinsPos) (Nat.mul_assoc _ _ _).symm
    (coinAssocInv_coinAssoc _ _) (coinAssoc_coinAssocInv _ _) (fun i => ?_) (fun s x => ?_) E
  · dsimp only [UcSim.wrap, UcSim.comp, coinAssoc]
    simp only [unpackPair_packPair]
  · dsimp only [UcSim.wrap, UcSim.comp]
    cases S₁.step s.1 x with
    | inl l => rfl
    | inr r =>
      dsimp only
      cases S₂.step s.2.1 r.1 with
      | inl l => rfl
      | inr q => rfl

/-- Emulations chain, and the bounds add up at each number of turns: an environment with a simulator inside it takes no more
turns than it did. Each hypothesis is about the simulator it names, and so is the conclusion. -/
theorem ucEmulatesWithin_trans {InA OutA InB OutB InC OutC : Type}
    {M₁ : UcModule InA OutA} {M₂ : UcModule InB OutB} {F : UcModule InC OutC}
    {S₁ : UcSim InA OutA InB OutB} {S₂ : UcSim InB OutB InC OutC} {ε₁ ε₂ : Nat → QProb}
    (h₁ : UcEmulatesWithin M₁ M₂ S₁ ε₁) (h₂ : UcEmulatesWithin M₂ F S₂ ε₂) :
    UcEmulatesWithin M₁ F (S₁.comp S₂) (fun t => QProb.add (ε₁ t) (ε₂ t)) := fun E =>
  sampleDist_tv_le_of_zero_right (ucExecDist_comp_tv_zero S₁ S₂ F E)
    (QProb.le_trans (sampleDistTv_triangle _ (ucExecDist (S₁.wrap M₂) E) _)
      (QProb.add_le_add (h₁ E)
        (sampleDist_tv_le_of_zero_left (ucExecDist_pullback_tv_zero S₁ M₂ E)
          (sampleDist_tv_le_of_zero_right (sampleDist_tv_zero_symm (ucExecDist_pullback_tv_zero S₁ (S₂.wrap F) E))
            (h₂ (E.pullback S₁))))))

/-- An independent module that runs beside both sides changes nothing in the bound. The statement is about the simulator it
names. -/
theorem ucEmulatesWithin_bunched_frame {InA OutA InB OutB InF OutF : Type} [Inhabited OutA]
    {M₁ : UcModule InA OutA} {M₂ : UcModule InB OutB} {S : UcSim InA OutA InB OutB} {ε : Nat → QProb}
    (Frame : UcModule InF OutF) (h : UcEmulatesWithin M₁ M₂ S ε) :
    UcEmulatesWithin (parFrame M₁ Frame) (parFrame M₂ Frame) (S.liftFrame InF OutF) ε := by
  intro E
  have hlift : (SampleDist.tv (ucExecDist ((S.liftFrame InF OutF).wrap (parFrame M₂ Frame)) E)
      (ucExecDist (parFrame (S.wrap M₂) Frame) E)).num = 0 := by
    refine ucExecDist_tv_zero_of_map ((S.liftFrame InF OutF).wrap (parFrame M₂ Frame)) (parFrame (S.wrap M₂) Frame)
      (fun s => ((s.1, s.2.1), s.2.2))
      (coinAssoc M₂.coinsPos Frame.coinsPos) (coinAssocInv M₂.coinsPos Frame.coinsPos) (Nat.mul_assoc _ _ _).symm
      (coinAssocInv_coinAssoc _ _) (coinAssoc_coinAssocInv _ _) (fun i => ?_) (fun s x => ?_) E
    · dsimp only [UcSim.wrap, UcSim.liftFrame, parFrame, coinAssoc]
      simp only [unpackPair_packPair]
    · cases x with
      | inl a =>
        dsimp only [UcSim.wrap, UcSim.liftFrame, parFrame]
        cases S.step s.1 a with
        | inl l => rfl
        | inr r => rfl
      | inr f => rfl
  exact sampleDist_tv_le_of_zero_left (ucExecDist_absorbFrame_tv_zero M₁ Frame E)
    (sampleDist_tv_le_of_zero_right (sampleDist_tv_zero_symm hlift)
      (sampleDist_tv_le_of_zero_right (sampleDist_tv_zero_symm (ucExecDist_absorbFrame_tv_zero (S.wrap M₂) Frame E))
        (h (E.absorbFrame Frame))))

/-! ## Two interfaces: the honest parties' and the adversary's -/

/-- A module with two interfaces: the honest parties' and the adversary's. Each input is answered on its own side. -/
structure UcModule2 (H HO A AO : Type) where
  State    : Type
  coins    : Nat
  coinsPos : 0 < coins
  init     : Fin coins → State
  honest   : State → H → State × HO
  adv      : State → A → State × AO

/-- The module as one interface: adversary inputs on the left, honest ones on the right. -/
def UcModule2.toModule {H HO A AO : Type} (M : UcModule2 H HO A AO) : UcModule (Sum A H) (Sum AO HO) where
  State    := M.State
  coins    := M.coins
  coinsPos := M.coinsPos
  init     := M.init
  step     := fun s x =>
    match x with
    | .inl a => ((M.adv s a).1, .inl (M.adv s a).2)
    | .inr h => ((M.honest s h).1, .inr (M.honest s h).2)

/-- The ideal module behind a simulator. Honest inputs go to the module as they are, their answers come back as they are, and
the simulator's state does not change. Adversary inputs go to the simulator, which answers them itself or asks the module's
adversary interface once. -/
def UcSim.wrap2 {H HO AR AOR AI AOI : Type} (S : UcSim AR AOR AI AOI) (M : UcModule2 H HO AI AOI) :
    UcModule2 H HO AR AOR where
  State    := S.SimState × M.State
  coins    := S.simCoins * M.coins
  coinsPos := Nat.mul_pos S.simCoinsPos M.coinsPos
  init     := fun idx => (S.initSim (unpackPair M.coinsPos idx).1, M.init (unpackPair M.coinsPos idx).2)
  honest   := fun s h => ((s.1, (M.honest s.2 h).1), (M.honest s.2 h).2)
  adv      := fun s a =>
    match S.step s.1 a with
    | .inl (sSt, out) => ((sSt, s.2), out)
    | .inr (b, cont) => (((cont (M.adv s.2 b).2).1, (M.adv s.2 b).1), (cont (M.adv s.2 b).2).2)

/-- `M₁` emulates `M₂` with the simulator `S` on the adversary's side alone: no environment that speaks on both interfaces
tells `M₁` from `M₂` behind `S` by more than `ε` of its turns. -/
def UcEmulatesOn {H HO AR AOR AI AOI : Type} (M₁ : UcModule2 H HO AR AOR) (M₂ : UcModule2 H HO AI AOI)
    (S : UcSim AR AOR AI AOI) (ε : Nat → QProb) : Prop :=
  ∀ E : UcEnv (Sum AR H) (Sum AOR HO),
    QProb.le (SampleDist.tv (ucExecDist M₁.toModule E) (ucExecDist (S.wrap2 M₂).toModule E)) (ε E.turns)

/-- The environment and the simulator on its adversary side run together until one of them addresses the module, for at most
the given number of turns. An answer from the side that was not asked does not occur, and leaves the state as it is. -/
def pullbackOnAdvance {H HO AR AOR AI AOI : Type} (E : UcEnv (Sum AR H) (Sum AOR HO)) (S : UcSim AR AOR AI AOI) :
    Nat → E.EnvState → S.SimState → Sum Bool (Sum AI H × (Sum AOI HO → Nat × E.EnvState × S.SimState))
  | 0, eSt, _ => .inl (E.decideBit eSt)
  | rem + 1, eSt, sSt =>
    match E.stepEnv eSt with
    | .inl b => .inl b
    | .inr (.inr h, eCont) =>
      .inr (.inr h, fun out =>
        match out with
        | .inr o => (rem, eCont (.inr o), sSt)
        | .inl _ => (rem, eSt, sSt))
    | .inr (.inl a, eCont) =>
      match S.step sSt a with
      | .inl (sSt', o) => pullbackOnAdvance E S rem (eCont (.inl o)) sSt'
      | .inr (b, sCont) =>
        .inr (.inl b, fun out =>
          match out with
          | .inl o => (rem, eCont (.inl (sCont o).2), (sCont o).1)
          | .inr _ => (rem, eSt, sSt))

/-- The environment with the simulator inside it on the adversary's side, an environment of the module behind the simulator. -/
def UcEnv.pullbackOn {H HO AR AOR AI AOI : Type} (E : UcEnv (Sum AR H) (Sum AOR HO)) (S : UcSim AR AOR AI AOI) :
    UcEnv (Sum AI H) (Sum AOI HO) where
  EnvState  := Nat × E.EnvState × S.SimState
  coins     := S.simCoins * E.coins
  coinsPos  := Nat.mul_pos S.simCoinsPos E.coinsPos
  initEnv   := fun idx =>
    (E.turns, E.initEnv (unpackPair E.coinsPos idx).2, S.initSim (unpackPair E.coinsPos idx).1)
  turns     := E.turns
  stepEnv   := fun (rem, eSt, sSt) => pullbackOnAdvance E S rem eSt sSt
  decideBit := fun (_, eSt, _) => E.decideBit eSt

private theorem runUcAux_pullbackOn {H HO AR AOR AI AOI : Type}
    (S : UcSim AR AOR AI AOI) (M : UcModule2 H HO AI AOI) (E : UcEnv (Sum AR H) (Sum AOR HO)) :
    (rem t : Nat) → rem ≤ t → (sSt : S.SimState) → (mSt : M.State) → (eSt : E.EnvState) →
    runUcAux (S.wrap2 M).toModule E rem (sSt, mSt) eSt =
      runUcAux M.toModule (E.pullbackOn S) t mSt (rem, eSt, sSt)
  | 0, 0, _, _, _, _ => rfl
  | 0, t' + 1, _, _, _, _ => rfl
  | rem' + 1, 0, hLe, _, _, _ => by cases hLe
  | rem' + 1, t' + 1, hLe, sSt, mSt, eSt => by
    have hLe' : rem' ≤ t' := Nat.le_of_succ_le_succ hLe
    have hLeFull : rem' ≤ t' + 1 := Nat.le_trans hLe' (Nat.le_succ t')
    simp only [runUcAux, UcEnv.pullbackOn, pullbackOnAdvance]
    cases E.stepEnv eSt with
    | inl b => rfl
    | inr p =>
      rcases p with ⟨inp, eCont⟩
      cases inp with
      | inr h =>
        exact runUcAux_pullbackOn S M E rem' t' hLe' sSt (M.honest mSt h).1 (eCont (.inr (M.honest mSt h).2))
      | inl a =>
        dsimp only [UcModule2.toModule, UcSim.wrap2]
        cases S.step sSt a with
        | inl l => exact runUcAux_pullbackOn S M E rem' (t' + 1) hLeFull l.1 mSt (eCont (.inl l.2))
        | inr r =>
          exact runUcAux_pullbackOn S M E rem' t' hLe' (r.2 (M.adv mSt r.1).2).1 (M.adv mSt r.1).1
            (eCont (.inl (r.2 (M.adv mSt r.1).2).2))

/-- An environment with the simulator in front of the module's adversary interface is the environment with the simulator
inside it. -/
theorem ucExecDist_pullbackOn_tv_zero {H HO AR AOR AI AOI : Type} (S : UcSim AR AOR AI AOI)
    (M : UcModule2 H HO AI AOI) (E : UcEnv (Sum AR H) (Sum AOR HO)) :
    (SampleDist.tv (ucExecDist (S.wrap2 M).toModule E) (ucExecDist M.toModule (E.pullbackOn S))).num = 0 :=
  tv_zero_of_coins_swap S.simCoinsPos M.coinsPos E.coinsPos (Nat.mul_pos (S.wrap2 M).coinsPos E.coinsPos)
    (Nat.mul_pos M.coinsPos (E.pullbackOn S).coinsPos)
    (fun i j k => runUcAux (S.wrap2 M).toModule E E.turns (S.initSim i, M.init j) (E.initEnv k))
    (fun i j k => runUcAux M.toModule (E.pullbackOn S) E.turns (M.init j) (E.turns, E.initEnv k, S.initSim i))
    (fun _ _ _ => (runUcAux_pullbackOn S M E E.turns E.turns (Nat.le_refl _) _ _ _).symm)

/-- Two simulators in front of each other on the adversary's side are their composition. -/
theorem ucExecDist_compOn_tv_zero {H HO AR AOR AB AOB AI AOI : Type} (S₁ : UcSim AR AOR AB AOB)
    (S₂ : UcSim AB AOB AI AOI) (F : UcModule2 H HO AI AOI) (E : UcEnv (Sum AR H) (Sum AOR HO)) :
    (SampleDist.tv (ucExecDist (S₁.wrap2 (S₂.wrap2 F)).toModule E)
      (ucExecDist ((S₁.comp S₂).wrap2 F).toModule E)).num = 0 := by
  refine ucExecDist_tv_zero_of_map (S₁.wrap2 (S₂.wrap2 F)).toModule ((S₁.comp S₂).wrap2 F).toModule
    (fun s => ((s.1, s.2.1), s.2.2))
    (coinAssoc S₂.simCoinsPos F.coinsPos) (coinAssocInv S₂.simCoinsPos F.coinsPos) (Nat.mul_assoc _ _ _).symm
    (coinAssocInv_coinAssoc _ _) (coinAssoc_coinAssocInv _ _) (fun i => ?_) (fun s x => ?_) E
  · dsimp only [UcSim.wrap2, UcModule2.toModule, UcSim.comp, coinAssoc]
    simp only [unpackPair_packPair]
  · cases x with
    | inr h => rfl
    | inl a =>
      dsimp only [UcSim.wrap2, UcModule2.toModule, UcSim.comp]
      cases S₁.step s.1 a with
      | inl l => rfl
      | inr r =>
        dsimp only
        cases S₂.step s.2.1 r.1 with
        | inl l => rfl
        | inr q => rfl

/-- Emulations chain: the simulators compose, and the bounds add up at each number of turns. -/
theorem ucEmulatesOn_trans {H HO AR AOR AB AOB AI AOI : Type}
    {M₁ : UcModule2 H HO AR AOR} {M₂ : UcModule2 H HO AB AOB} {F : UcModule2 H HO AI AOI}
    {S₁ : UcSim AR AOR AB AOB} {S₂ : UcSim AB AOB AI AOI} {ε₁ ε₂ : Nat → QProb}
    (h₁ : UcEmulatesOn M₁ M₂ S₁ ε₁) (h₂ : UcEmulatesOn M₂ F S₂ ε₂) :
    UcEmulatesOn M₁ F (S₁.comp S₂) (fun t => QProb.add (ε₁ t) (ε₂ t)) := fun E =>
  sampleDist_tv_le_of_zero_right (ucExecDist_compOn_tv_zero S₁ S₂ F E)
    (QProb.le_trans (sampleDistTv_triangle _ (ucExecDist (S₁.wrap2 M₂).toModule E) _)
      (QProb.add_le_add (h₁ E)
        (sampleDist_tv_le_of_zero_left (ucExecDist_pullbackOn_tv_zero S₁ M₂ E)
          (sampleDist_tv_le_of_zero_right (sampleDist_tv_zero_symm (ucExecDist_pullbackOn_tv_zero S₁ (S₂.wrap2 F) E))
            (h₂ (E.pullbackOn S₁))))))

/-- Two modules side by side, each with its own two interfaces and its own coins. -/
def par2 {H HO A AO H' HO' A' AO' : Type} (M : UcModule2 H HO A AO) (N : UcModule2 H' HO' A' AO') :
    UcModule2 (Sum H H') (Sum HO HO') (Sum A A') (Sum AO AO') where
  State    := M.State × N.State
  coins    := M.coins * N.coins
  coinsPos := Nat.mul_pos M.coinsPos N.coinsPos
  init     := fun idx => (M.init (unpackPair N.coinsPos idx).1, N.init (unpackPair N.coinsPos idx).2)
  honest   := fun s x =>
    match x with
    | .inl h => (((M.honest s.1 h).1, s.2), .inl (M.honest s.1 h).2)
    | .inr h => ((s.1, (N.honest s.2 h).1), .inr (N.honest s.2 h).2)
  adv      := fun s x =>
    match x with
    | .inl a => (((M.adv s.1 a).1, s.2), .inl (M.adv s.1 a).2)
    | .inr a => ((s.1, (N.adv s.2 a).1), .inr (N.adv s.2 a).2)

/-- Four interfaces grouped by side, or by module. -/
def sumSwap {A B C D : Type} : Sum (Sum A B) (Sum C D) → Sum (Sum A C) (Sum B D)
  | .inl (.inl a) => .inl (.inl a)
  | .inl (.inr b) => .inr (.inl b)
  | .inr (.inl c) => .inl (.inr c)
  | .inr (.inr d) => .inr (.inr d)

/-- An independent module beside both sides, with an adversary interface of its own, changes nothing in the bound. -/
theorem ucEmulatesOn_par {H HO AR AOR AI AOI H' HO' A' AO' : Type} [Inhabited AOR]
    {M₁ : UcModule2 H HO AR AOR} {M₂ : UcModule2 H HO AI AOI} {S : UcSim AR AOR AI AOI} {ε : Nat → QProb}
    (N : UcModule2 H' HO' A' AO') (h : UcEmulatesOn M₁ M₂ S ε) :
    UcEmulatesOn (par2 M₁ N) (par2 M₂ N) (S.liftFrame A' AO') ε := by
  intro E
  let E' := E.relabel sumSwap sumSwap
  have hreal : (SampleDist.tv (ucExecDist (par2 M₁ N).toModule E)
      (ucExecDist (parFrame M₁.toModule N.toModule) E')).num = 0 := by
    rw [← ucExecDist_relabel]
    refine ucExecDist_tv_zero_of_map (par2 M₁ N).toModule ((parFrame M₁.toModule N.toModule).relabel sumSwap sumSwap)
      (fun s => s) (fun i => i) (fun i => i) rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun s x => ?_) E
    rcases x with (a | a) | (b | b) <;> rfl
  have hideal : (SampleDist.tv (ucExecDist ((S.liftFrame A' AO').wrap2 (par2 M₂ N)).toModule E)
      (ucExecDist (parFrame (S.wrap2 M₂).toModule N.toModule) E')).num = 0 := by
    rw [← ucExecDist_relabel]
    refine ucExecDist_tv_zero_of_map ((S.liftFrame A' AO').wrap2 (par2 M₂ N)).toModule
      ((parFrame (S.wrap2 M₂).toModule N.toModule).relabel sumSwap sumSwap) (fun s => ((s.1, s.2.1), s.2.2))
      (coinAssoc M₂.coinsPos N.coinsPos) (coinAssocInv M₂.coinsPos N.coinsPos) (Nat.mul_assoc _ _ _).symm
      (coinAssocInv_coinAssoc _ _) (coinAssoc_coinAssocInv _ _) (fun i => ?_) (fun s x => ?_) E
    · dsimp only [UcSim.wrap2, UcSim.liftFrame, UcModule2.toModule, UcModule.relabel, parFrame, par2, coinAssoc]
      simp only [unpackPair_packPair]
    · rcases x with (a | a) | (b | b)
      · dsimp only [UcSim.wrap2, UcSim.liftFrame, UcModule2.toModule, UcModule.relabel, parFrame, par2, sumSwap]
        cases S.step s.1 a with
        | inl l => rfl
        | inr r => rfl
      · rfl
      · rfl
      · rfl
  exact sampleDist_tv_le_of_zero_left hreal
    (sampleDist_tv_le_of_zero_left (ucExecDist_absorbFrame_tv_zero M₁.toModule N.toModule E')
      (sampleDist_tv_le_of_zero_right (sampleDist_tv_zero_symm hideal)
        (sampleDist_tv_le_of_zero_right
          (sampleDist_tv_zero_symm (ucExecDist_absorbFrame_tv_zero (S.wrap2 M₂).toModule N.toModule E'))
          (h (E'.absorbFrame N.toModule)))))

/-! ## A wire in the clear, and a padded one

A sender's bit goes over a wire the adversary reads. The honest interface sends a bit and is answered with `()`; the
adversary's reads the wire. -/

/-- The wire shows the last bit sent, and `false` before any. -/
def clearChan : UcModule2 Bool Unit Unit Bool where
  State    := Bool
  coins    := 1
  coinsPos := Nat.zero_lt_one
  init     := fun _ => false
  honest   := fun _ b => (b, ())
  adv      := fun s _ => (s, s)

/-- The wire shows whether a bit was sent, and nothing of it. -/
def idealChan : UcModule2 Bool Unit Unit Bool where
  State    := Bool
  coins    := 1
  coinsPos := Nat.zero_lt_one
  init     := fun _ => false
  honest   := fun _ _ => (true, ())
  adv      := fun s _ => (s, s)

/-- The coin is a key bit. The wire shows `false` before any bit is sent, and from then on the exclusive or of the first bit
sent with the key; later bits change nothing. The state is the key and what the wire shows. -/
def padChan : UcModule2 Bool Unit Unit Bool where
  State    := Bool × Option Bool
  coins    := 2
  coinsPos := by decide
  init     := fun idx => (idx.val == 1, none)
  honest   := fun s b =>
    match s.2 with
    | none   => ((s.1, some (xor b s.1)), ())
    | some _ => (s, ())
  adv      := fun s _ => (s, s.2.getD false)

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

/-- Draws a bit, sends it, reads the wire, and says whether it read the bit. The state is the bit, whether it was sent, and
the answer. -/
def sendAndRead : UcEnv (Sum Unit Bool) (Sum Bool Unit) where
  EnvState  := Bool × Bool × Bool
  coins     := 2
  coinsPos  := by decide
  initEnv   := fun idx => (idx.val == 1, false, false)
  turns     := 2
  stepEnv   := fun e =>
    match e with
    | (b, false, _) => .inr (.inr b, fun _ => (b, true, false))
    | (b, true, _)  => .inr (.inl (), fun out =>
        match out with
        | .inl w => (b, true, w == b)
        | .inr _ => (b, true, false))
  decideBit := fun e => e.2.2

private theorem sendAndRead_clear (s b : Bool) :
    runUcAux clearChan.toModule sendAndRead 2 s (b, false, false) = true := by
  cases b <;> rfl

private theorem sendAndRead_ideal (S : UcSim Unit Bool Unit Bool) (s : S.SimState) (b : Bool) :
    runUcAux (S.wrap2 idealChan).toModule sendAndRead 2 (s, false) (b, false, false) =
      (((S.wrap2 idealChan).adv (s, true) ()).2 == b) := rfl

/-- Whatever the simulator, an environment of two turns is at distance exactly one half: it always reads its bit from the wire
in the clear, and a simulator that is not told the bit shows it half of the time. -/
theorem clear_channel_told_apart (S : UcSim Unit Bool Unit Bool) :
    ∃ E : UcEnv (Sum Unit Bool) (Sum Bool Unit), E.turns = 2 ∧
      (SampleDist.tv (ucExecDist clearChan.toModule E) (ucExecDist (S.wrap2 idealChan).toModule E)).num * 2 =
      (SampleDist.tv (ucExecDist clearChan.toModule E) (ucExecDist (S.wrap2 idealChan).toModule E)).den := by
  refine ⟨sendAndRead, rfl, sampleDist_tv_half _ _ (fun idx => ?_) ?_⟩
  · exact sendAndRead_clear false ((unpackPair sendAndRead.coinsPos idx).2.val == 1)
  · have hflip : ∀ (s : S.SimState) (i : Fin 2),
        runUcAux (S.wrap2 idealChan).toModule sendAndRead 2 (s, false) (sendAndRead.initEnv (flipFin2 true i)) =
          !runUcAux (S.wrap2 idealChan).toModule sendAndRead 2 (s, false) (sendAndRead.initEnv i) := by
      intro s i
      show runUcAux (S.wrap2 idealChan).toModule sendAndRead 2 (s, false) ((flipFin2 true i).val == 1, false, false) =
        !runUcAux (S.wrap2 idealChan).toModule sendAndRead 2 (s, false) (i.val == 1, false, false)
      rw [sendAndRead_ideal, sendAndRead_ideal, flipFin2_bit]
      cases ((S.wrap2 idealChan).adv (s, true) ()).2 <;> cases (i.val == 1) <;> rfl
    let f : Fin ((S.simCoins * 1) * 2) → Fin ((S.simCoins * 1) * 2) := fun idx =>
      packPair ((unpackPair (by decide : 0 < 2) idx).1, flipFin2 true (unpackPair (by decide : 0 < 2) idx).2)
    have hf : ∀ i, f (f i) = i := fun i => by
      simp only [f, unpackPair_packPair, flipFin2_invol, packPair_unpackPair_eta]
    let bit (m : Fin (S.simCoins * 1)) (i : Fin 2) : Bool :=
      runUcAux (S.wrap2 idealChan).toModule sendAndRead 2 (S.initSim (unpackPair Nat.zero_lt_one m).1, false)
        (sendAndRead.initEnv i)
    refine countIn_true_eq_false_of_flip (ucExecDist (S.wrap2 idealChan).toModule sendAndRead) f hf
      fun (idx : Fin ((S.simCoins * 1) * 2)) => ?_
    show bit (unpackPair (by decide : 0 < 2) (f idx)).1 (unpackPair (by decide : 0 < 2) (f idx)).2 =
      !bit (unpackPair (by decide : 0 < 2) idx).1 (unpackPair (by decide : 0 < 2) idx).2
    rw [show unpackPair (by decide : 0 < 2) (f idx) = _ from unpackPair_packPair _ _]
    exact hflip _ _

/-- A wire in the clear is not the ideal channel, whatever the simulator: the environment that sends a bit it drew and reads
it back sees to that. -/
theorem clear_channel_not_emulated :
    ¬ ∃ S : UcSim Unit Bool Unit Bool, UcEmulatesOn clearChan idealChan S (fun _ => QProb.zero) := by
  rintro ⟨S, hS⟩
  obtain ⟨E, _, hhalf⟩ := clear_channel_told_apart S
  have hle := hS E
  unfold QProb.le QProb.zero at hle
  have hden := (SampleDist.tv (ucExecDist clearChan.toModule E) (ucExecDist (S.wrap2 idealChan).toModule E)).denPos
  rw [← hhalf] at hden
  simp only [Nat.zero_mul, Nat.mul_one] at hle
  omega

/-- Asks whether a bit was sent, and shows the bit it drew if so, `false` if not. -/
def padSim : UcSim Unit Bool Unit Bool where
  SimState    := Bool
  simCoins    := 2
  simCoinsPos := by decide
  initSim     := fun idx => idx.val == 1
  step        := fun r _ => .inr ((), fun sent => (r, sent && r))

/-- The first bit the environment sends, when the wire shows `false` until then. -/
private def firstSent (E : UcEnv (Sum Unit Bool) (Sum Bool Unit)) : Nat → E.EnvState → Bool
  | 0, _ => false
  | t + 1, e =>
    match E.stepEnv e with
    | .inl _ => false
    | .inr (.inl _, cont) => firstSent E t (cont (.inl false))
    | .inr (.inr b, _) => b

private theorem runUcAux_pad_sent (E : UcEnv (Sum Unit Bool) (Sum Bool Unit)) (k w : Bool) :
    (t : Nat) → (e : E.EnvState) →
    runUcAux padChan.toModule E t (k, some w) e = runUcAux (padSim.wrap2 idealChan).toModule E t (w, true) e
  | 0, _ => rfl
  | t + 1, e => by
    simp only [runUcAux]
    cases E.stepEnv e with
    | inl b => rfl
    | inr p =>
      rcases p with ⟨inp, cont⟩
      cases inp with
      | inl u => exact runUcAux_pad_sent E k w t (cont (.inl w))
      | inr b => exact runUcAux_pad_sent E k w t (cont (.inr ()))

private theorem runUcAux_pad_fresh (E : UcEnv (Sum Unit Bool) (Sum Bool Unit)) (k : Bool) :
    (t : Nat) → (e : E.EnvState) →
    runUcAux padChan.toModule E t (k, none) e =
      runUcAux (padSim.wrap2 idealChan).toModule E t (xor (firstSent E t e) k, false) e
  | 0, _ => rfl
  | t + 1, e => by
    simp only [runUcAux, firstSent]
    cases E.stepEnv e with
    | inl b => rfl
    | inr p =>
      rcases p with ⟨inp, cont⟩
      cases inp with
      | inl u => exact runUcAux_pad_fresh E k t (cont (.inl false))
      | inr b => exact runUcAux_pad_sent E k (xor b k) t (cont (.inr ()))

/-- The padded wire is: the simulator asks whether a bit was sent and shows a bit of its own. -/
theorem pad_channel_emulated :
    ∃ S : UcSim Unit Bool Unit Bool, UcEmulatesOn padChan idealChan S (fun _ => QProb.zero) := by
  refine ⟨padSim, fun E => sampleDist_tv_zero_le ?_⟩
  let first (i : Fin E.coins) : Bool := firstSent E E.turns (E.initEnv i)
  let f : Fin (2 * E.coins) → Fin ((2 * 1) * E.coins) := fun idx =>
    packPair (packPair (flipFin2 (first (unpackPair E.coinsPos idx).2) (unpackPair E.coinsPos idx).1,
      (⟨0, Nat.zero_lt_one⟩ : Fin 1)), (unpackPair E.coinsPos idx).2)
  let g : Fin ((2 * 1) * E.coins) → Fin (2 * E.coins) := fun jdx =>
    packPair (flipFin2 (first (unpackPair E.coinsPos jdx).2)
      (unpackPair Nat.zero_lt_one (unpackPair E.coinsPos jdx).1).1, (unpackPair E.coinsPos jdx).2)
  have hgf : ∀ i, g (f i) = i := fun i => by
    simp only [f, g, unpackPair_packPair, flipFin2_invol, packPair_unpackPair_eta]
  have hfg : ∀ j, f (g j) = j := fun j => by
    have hunit : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = (unpackPair Nat.zero_lt_one (unpackPair E.coinsPos j).1).2 :=
      Subsingleton.elim _ _
    simp only [f, g, unpackPair_packPair, flipFin2_invol]
    rw [hunit, packPair_unpackPair_eta, packPair_unpackPair_eta]
  refine sampleDist_tv_zero_of_bijection (ucExecDist padChan.toModule E)
    (ucExecDist (padSim.wrap2 idealChan).toModule E) rfl f g hgf hfg fun idx => ?_
  dsimp only [ucExecDist, f, padChan, UcSim.wrap2, padSim, idealChan, UcModule2.toModule]
  simp only [unpackPair_packPair, flipFin2_bit]
  exact (runUcAux_pad_fresh E ((unpackPair E.coinsPos idx).1.val == 1) E.turns
    (E.initEnv (unpackPair E.coinsPos idx).2)).symm

end Dsig.Prelude.Emulation

#assert_std_axioms
  Dsig.Prelude.Emulation.ucExecDist_tv_zero_of_map
  Dsig.Prelude.Emulation.ucExecDist_relabel
  Dsig.Prelude.Emulation.ucExecDist_absorbFrame_tv_zero
  Dsig.Prelude.Emulation.ucExecDist_pullback_tv_zero
  Dsig.Prelude.Emulation.ucExecDist_comp_tv_zero
  Dsig.Prelude.Emulation.ucEmulatesWithin_trans
  Dsig.Prelude.Emulation.ucEmulatesWithin_bunched_frame
  Dsig.Prelude.Emulation.ucExecDist_pullbackOn_tv_zero
  Dsig.Prelude.Emulation.ucExecDist_compOn_tv_zero
  Dsig.Prelude.Emulation.ucEmulatesOn_trans
  Dsig.Prelude.Emulation.ucEmulatesOn_par
  Dsig.Prelude.Emulation.clear_channel_told_apart
  Dsig.Prelude.Emulation.clear_channel_not_emulated
  Dsig.Prelude.Emulation.pad_channel_emulated
