-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Sheetpan.OpeningSound
import Dsig.Sheetpan.RingCoeffsSound
import Dsig.Sheetpan.FinalValueSound
import PanZk.Zkvm.CycleSigma
import PanZk.Zkvm.CycleVerifiedStep
import Dsig.Sheetpan.ClaimGo

/-!
# The sum-check of a child's opening of one table

`Table` is the data of one opening of one table in a cycle key: the segments
and the cells its registration chose. `Table.Holds` says that the five pieces
hold there. `table_sumcheck` is what `BinPcsVerify.verifyAt` checks before its
query phase, at the coins in the table:

* the claimed value is the 64 lane evaluations against `eq` of the claim's six
  low coordinates (`colsOk`);
* the claim `sigma` of those lanes at alpha, taken through the rounds, is the
  weight `frobEval` at the coins times `finalEvalOf` of the final polynomial at
  the last nine (`sumcheckOk`), a round being `pcs::fold_challenge` or
  `pcs::sumcheck_challenge` (`OpeningSound.sent_foldC0`, `ForestSound.sent`).
-/

namespace PanZk.Zkvm.CycleSumcheck

open Dsig.BinField Dsig.Piop
open Dsig.Crypto.RingSwitchSubfield (ofLimb0 sigma rsum)
open Dsig.Spine (packedRow)
open Dsig.Spine.BinPcsVerify (frobEval frobCoeffs powersAlpha finalEvalOf)
open Dsig.Sheetpan
open Dsig.Sheetpan.FibersSound (E)
open Dsig.Sheetpan.ForestSound (sentAll sumTo X)
open Dsig.Sheetpan.OpeningSound (roundOf eqAt)
open Dsig.Sheetpan.WeightSound (at')
open PanZk.Zkvm.CycleSigma (laneAt table_sigma)
open PanZk.Zkvm.CyclePieces (reading reading_lawful)

set_option autoImplicit false

/-- One opened table. Cells count eight words of the data segment. -/
structure Table where
  data : Seg
  tape : Seg
  weight : Seg
  /-- The schedule, and the rounds and fold rounds it has. -/
  sel : Nat
  /-- Cells of the first lane evaluation, the claim's point and its value,
      alpha, and the first round coin, a coin every eight cells. -/
  lanes : Nat
  point : Nat
  value : Nat
  alpha : Nat
  coin : Nat
  /-- The first of the lanes that sum the packed words, the first own cell of
      the rounds and of the ring coefficients, the first lane of the final
      coefficients and of their folds. -/
  sums : Nat
  own : Nat
  ring : Nat
  final : Nat
  folds : Nat
  /-- Cells of the rounds' messages and coins (`Opening.rounds`). -/
  rounds : List Nat
  /-- Region sizes and tails, which the statement does not use. -/
  lv3 : Nat
  lv9 : Nat
  lvW : Nat
  eta : Nat
  top : Nat

namespace Table
variable (t : Table)

def dim : Nat := Weight.dim (.of t.sel)
def foldRounds : Nat := (Fibers.Sched.of t.sel).steps
def sigmaCell : Nat := (t.sums + 63) * 8 + 6
/-- The parameter words of `Opening.rounds`. -/
def roundParams : List Nat :=
  [t.lv9, t.dim, t.foldRounds, t.own, t.lanes, t.point, t.value, t.sigmaCell] ++ t.rounds

structure Holds : Prop where
  known : t.sel < 2
  /-- The rounds use the coins that the weight and the final value use. -/
  coins : ∀ i, i < t.dim → t.roundParams.getD (10 + 3 * i) 0 = t.coin + 8 * i
  sigma : (Sigma.sigma.piece [t.lv3, t.lanes * 8, t.sums, t.eta, t.alpha * 8, 1, t.top]).Holds reading
    fun i => if i = 1 then t.tape else t.data
  sigmaW : (Sigma.sigma.piece [t.lv3, t.lanes * 8, t.sums, t.eta, t.alpha * 8, 1, t.top]).WordsHold CycleWork.ops
    fun i => if i = 1 then t.tape else t.data
  opening : (Opening.rounds.piece t.roundParams).Holds reading fun _ => t.data
  ring : (RingCoeffs.coefficients.piece [t.lv9, t.alpha, t.ring]).Holds reading fun _ => t.data
  final : (FinalValue.value.piece [t.lv3, t.final, t.folds, t.coin * 8 + 64 * t.foldRounds]).Holds reading fun _ => t.data
  weight : (Weight.weight.piece [t.lvW, t.ring + RingCoeffs.coefficient 0, (t.point + 6) * 8, t.coin * 8, 1,
    Opening.claimOut t.dim t.sigmaCell t.own, (t.folds + 63) * 64, t.sel]).Holds reading
    fun i => if i = 0 then t.weight else t.data

/-- Whether the rows of a table hold on concrete words. -/
def check : Bool :=
  (decide (t.sel < 2)) &&
  ((List.range t.dim).all fun i => decide (t.roundParams.getD (10 + 3 * i) 0 = t.coin + 8 * i)) &&
  ((Sigma.sigma.piece [t.lv3, t.lanes * 8, t.sums, t.eta, t.alpha * 8, 1, t.top]).checkTrace reading (fun i => if i = 1 then t.tape else t.data)) &&
  (CycleVerifiedStep.Recording.checked (Sigma.sigma.piece [t.lv3, t.lanes * 8, t.sums, t.eta, t.alpha * 8, 1, t.top]) (fun i => if i = 1 then t.tape else t.data) (fun _ => 0)) &&
  ((Opening.rounds.piece t.roundParams).checkTrace reading (fun _ => t.data)) &&
  ((RingCoeffs.coefficients.piece [t.lv9, t.alpha, t.ring]).checkTrace reading (fun _ => t.data)) &&
  ((FinalValue.value.piece [t.lv3, t.final, t.folds, t.coin * 8 + 64 * t.foldRounds]).checkTrace reading (fun _ => t.data)) &&
  ((Weight.weight.piece [t.lvW, t.ring + RingCoeffs.coefficient 0, (t.point + 6) * 8, t.coin * 8, 1,
    Opening.claimOut t.dim t.sigmaCell t.own, (t.folds + 63) * 64, t.sel]).checkTrace reading (fun i => if i = 0 then t.weight else t.data))

theorem holds_of_check (h : t.check = true) : t.Holds := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact {
    known := of_decide_eq_true h0
    coins := fun i hi => of_decide_eq_true (List.all_eq_true.1 h1 i (List.mem_range.2 hi))
    sigma := Piece.holds_of_check h2
    sigmaW := (CycleVerifiedStep.Recording.checked_sound h3).1
    opening := Piece.holds_of_check h4
    ring := Piece.holds_of_check h5
    final := Piece.holds_of_check h6
    weight := Piece.holds_of_check h7 }

/-- Cell `i` of the data. -/
def cell (i : Nat) : E := at' t.data (i * 8)
def coinAt (i : Nat) : E := t.cell (t.coin + 8 * i)
def finals : List E := (List.range 512).map fun n => t.cell (t.final * 8 + n)

end Table

theorem X_eq (w : Seg) (i : Nat) : X reading w i = at' w (i * 8) := by
  show at' w ((i / 512 * 2 ^ 9 + i % 512) * 8) = _
  rw [show i / 512 * 2 ^ 9 + i % 512 = i by omega]

/-- **The sum-check of an opened table.** -/
theorem table_sumcheck (t : Table) (h : t.Holds) :
    t.cell t.value = sumTo (fun u => t.cell (t.lanes + u) * eqAt (fun j => t.cell (t.point + j)) 6 u) 64 ∧
    sentAll (sigma 320 (fun k => (ofLimb0 (packedRow (fun u => t.cell (t.lanes + u)) k) : E)) (t.cell t.alpha))
        ((List.range t.dim).map (roundOf reading t.data t.roundParams)) =
      frobEval (frobCoeffs (powersAlpha (t.cell t.alpha))) ((List.range t.dim).map t.coinAt)
          ((List.range t.dim).map fun j => t.cell (t.point + 6 + j)) 1 *
        finalEvalOf 9 t.finals ((List.range 9).map fun k => t.coinAt (t.foldRounds + k)) := by
  have value := OpeningSound.lanes_value_eq reading_lawful (fun _ => t.data) rfl h.opening
  have rounds := OpeningSound.rounds_claim reading_lawful (fun _ => t.data) rfl h.opening
  have sig := table_sigma h.sigma h.sigmaW
  have ring := RingCoeffsSound.coefficients_sound h.ring
  obtain ⟨fin, finCoins⟩ := FinalValueSound.value_sound h.final
  have w : at' t.data (Opening.claimOut t.dim t.sigmaCell t.own * 8) =
      (rsum 320 fun i => WeightSound.term (at' t.data ((t.ring + RingCoeffs.coefficient 0 + i) * 8))
        (fun j => at' t.data (t.coin * 8 + j * 64)) (fun j => at' t.data ((t.point + 6) * 8 + j * 8)) i t.dim) *
        at' t.data ((t.folds + 63) * 64) := (WeightSound.weight_sound h.known h.weight).2 (by decide)
  have p0 : ∀ k, (t.roundParams).getD k 0 = ([t.lv9, t.dim, t.foldRounds, t.own, t.lanes, t.point, t.value, t.sigmaCell] ++ t.rounds).getD k 0 :=
    fun _ => rfl
  refine ⟨?_, ?_⟩
  · have e6 : OpeningSound.cv reading t.data t.roundParams 6 = t.cell t.value := X_eq _ _
    have eL : ∀ u, OpeningSound.lanesF reading t.data t.roundParams u = t.cell (t.lanes + u) := fun u => X_eq _ _
    have eP : (OpeningSound.ptF reading t.data t.roundParams) = fun j => t.cell (t.point + j) := funext fun j => X_eq _ _
    rw [e6, eP] at value
    simp only [eL] at value
    exact value
  · have lanesEq : (laneAt t.data (t.lanes * 8)) = fun u => t.cell (t.lanes + u) := funext fun u => by
      show at' t.data (t.lanes * 8 + u * 8) = at' t.data ((t.lanes + u) * 8)
      rw [Nat.add_mul]
    have start : OpeningSound.cv reading t.data t.roundParams 7 =
        sigma 320 (fun k => (ofLimb0 (packedRow (fun u => t.cell (t.lanes + u)) k) : E)) (t.cell t.alpha) := by
      have sig : cell reading 3 t.data (t.sums + 63) 6 = sigma 320 (fun k => (ofLimb0 (packedRow (laneAt t.data (t.lanes * 8)) k) : E))
        (at' t.data (t.alpha * 8)) := sig
      rw [lanesEq] at sig
      refine (X_eq _ _).trans (Eq.trans ?_ sig)
      show at' t.data (((t.sums + 63) * 8 + 6) * 8) = at' t.data (((t.sums + 63) * 2 ^ 3 + 6) * 8)
      rfl
    rw [start] at rounds
    refine rounds.symm.trans ?_
    have out : X reading t.data (Opening.claimOut (ForestSound.g t.roundParams 1) (ForestSound.g t.roundParams 7) (ForestSound.g t.roundParams 3)) =
        at' t.data (Opening.claimOut t.dim t.sigmaCell t.own * 8) := X_eq _ _
    rw [out]
    rw [w]
    have cs : ∀ i, i < 320 → at' t.data ((t.ring + RingCoeffs.coefficient 0 + i) * 8) =
        Dsig.Spine.BinPcsVerifyEval.cAt (t.cell t.alpha) i := fun i hi => by
      have := ring i hi
      have a : RingCoeffsSound.cellAt t.data t.alpha = t.cell t.alpha := X_eq _ _
      have b : RingCoeffsSound.cellAt t.data (t.ring + RingCoeffs.coefficient i) = at' t.data ((t.ring + RingCoeffs.coefficient i) * 8) := X_eq _ _
      rw [a, b] at this
      rw [← this]; congr 2
      show t.ring + (283 + 0) + i = t.ring + (283 + i); omega
    have fw : (rsum 320 fun i => WeightSound.term (at' t.data ((t.ring + RingCoeffs.coefficient 0 + i) * 8))
          (fun j => at' t.data (t.coin * 8 + j * 64)) (fun j => at' t.data ((t.point + 6) * 8 + j * 8)) i t.dim) =
        frobEval (frobCoeffs (powersAlpha (t.cell t.alpha))) ((List.range t.dim).map fun j => at' t.data (t.coin * 8 + j * 64))
          ((List.range t.dim).map fun j => at' t.data ((t.point + 6) * 8 + j * 8)) 1 := WeightSound.weight_frobEval (t.cell t.alpha) (fun i => at' t.data ((t.ring + RingCoeffs.coefficient 0 + i) * 8))
      (fun j => at' t.data (t.coin * 8 + j * 64)) (fun j => at' t.data ((t.point + 6) * 8 + j * 8)) t.dim cs
    have cEq : (fun j => at' t.data (t.coin * 8 + j * 64)) = t.coinAt := funext fun j => by
      show _ = at' t.data ((t.coin + 8 * j) * 8); congr 1; omega
    have zEq : (fun j => at' t.data ((t.point + 6) * 8 + j * 8)) = fun j => t.cell (t.point + 6 + j) := funext fun j => by
      show _ = at' t.data ((t.point + 6 + j) * 8); congr 1; omega

    have fEq : at' t.data ((t.folds + 63) * 64) = finalEvalOf 9 t.finals ((List.range 9).map fun k => t.coinAt (t.foldRounds + k)) := by
      have l : cell reading 3 t.data (t.folds + 63) 0 = at' t.data ((t.folds + 63) * 64) := by
        show at' t.data (((t.folds + 63) * 2 ^ 3 + 0) * 8) = _; congr 1; omega
      rw [← l]
      refine Eq.trans fin ?_
      have f1 : ((List.range 512).map fun n => cell reading 3 t.data (t.final + n / 8) (n % 8)) = t.finals :=
        List.map_congr_left fun n _ => by
          show at' t.data (((t.final + n / 8) * 2 ^ 3 + n % 8) * 8) = at' t.data ((t.final * 8 + n) * 8); congr 1; omega
      have f2 : ((List.range FinalValue.vars).map (FinalValueSound.coinAt t.data t.folds)) =
          (List.range 9).map fun k => t.coinAt (t.foldRounds + k) :=
        List.map_congr_left fun k hk => by
          have hk : k < 9 := List.mem_range.1 hk
          have g : ∀ j, j < 5 → t.data (64 * (t.folds + 64) + k * 8 + j) = t.data (t.coin * 8 + 64 * t.foldRounds + k * 64 + j) := finCoins k hk
          have g0 := g 0 (by decide)
          simp only [Nat.add_zero] at g0
          show at' t.data (((t.folds + (64 + k / 8)) * 2 ^ 3 + k % 8) * 8) = at' t.data ((t.coin + 8 * (t.foldRounds + k)) * 8)
          rw [show ((t.folds + (64 + k / 8)) * 2 ^ 3 + k % 8) * 8 = 64 * (t.folds + 64) + k * 8 by omega,
            show (t.coin + 8 * (t.foldRounds + k)) * 8 = t.coin * 8 + 64 * t.foldRounds + k * 64 by omega]
          simp only [at', g0, g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide)]
      rw [← f1, ← f2]; rfl
    rw [fw, fEq, cEq, zEq]

/-! ## The verifier's `sumcheckOk` -/

set_option maxRecDepth 8000

theorem packBits_congr : ∀ (m : Nat) {f g : Nat → Bool}, (∀ u, u < m → f u = g u) →
    Dsig.Spine.packBits m f = Dsig.Spine.packBits m g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
    simp only [Dsig.Spine.packBits]
    rw [h 0 (by omega), packBits_congr m fun u hu => h (u + 1) (by omega)]

theorem packedRow_congr {s s' : Nat → E} (h : ∀ u, u < 64 → s u = s' u) (k : Nat) : packedRow s k = packedRow s' k := by
  have e : Dsig.Spine.packBits 64 (fun u => Dsig.Spine.extBit (s u) k) = Dsig.Spine.packBits 64 (fun u => Dsig.Spine.extBit (s' u) k) :=
    packBits_congr 64 fun u hu => by rw [h u hu]
  unfold packedRow
  simp only [e]

theorem drop_map_range {α : Type} (f : Nat → α) (a b : Nat) :
    ((List.range (a + b)).map f).drop a = (List.range b).map fun k => f (a + k) := by
  rw [List.range_add, List.map_append, List.drop_left' (by simp), List.map_map]
  rfl

/-- **The verifier's sum-check on a table.** A proof and coins that agree with
    the table's cells (`hsum`, `hterm`, `hcoin`, `hbeta`, `hlanes`, `halpha`,
    `hfin`, `hz`) pass `BinPcsVerify.sumcheckOk` at a row of the table's shape. -/
theorem table_sumcheckOk (t : Table) (h : t.Holds) (r : Dsig.ConcreteSecurity.BinPcsPlan.Row)
    (pf : Dsig.Spine.BinPcsVerify.Proof) (c : Dsig.Spine.BinPcsVerify.Coins) (z : List E) (v : E)
    (htf : Dsig.Spine.BinPcsVerify.totalFolds r = t.foldRounds) (hfv : r.finalVars = 9)
    (hlen : c.rs.length = t.dim)
    (hsum : ∀ i, i < t.dim → pf.sumcheck.getD i (CommRingOps.zero, CommRingOps.zero) =
      (t.cell (t.roundParams.getD (8 + 3 * i) 0), t.cell (t.roundParams.getD (9 + 3 * i) 0)))
    (hterm : ∀ i, i < t.foldRounds → pf.terms.getD i (CommRingOps.zero, CommRingOps.zero) =
      (t.cell (t.roundParams.getD (8 + 3 * t.dim + 3 * i) 0), t.cell (t.roundParams.getD (9 + 3 * t.dim + 3 * i) 0)))
    (hcoin : ∀ i, i < t.dim → (c.rs.getD i (CommRingOps.zero, CommRingOps.zero)).1 = t.coinAt i)
    (hbeta : ∀ i, i < t.foldRounds → (c.rs.getD i (CommRingOps.zero, CommRingOps.zero)).2 =
      t.cell (t.roundParams.getD (10 + 3 * t.dim + 3 * i) 0))
    (hlanes : ∀ u, u < 64 → Dsig.Spine.BinPcsVerify.laneEvalsOf pf 0 u = t.cell (t.lanes + u))
    (halpha : c.alpha = t.cell t.alpha) (hfin : pf.final.take 512 = t.finals)
    (hz : z.drop 6 = (List.range t.dim).map fun j => t.cell (t.point + 6 + j)) :
    Dsig.Spine.BinPcsVerify.sumcheckOk r [(z, v)] pf c = true := by
  obtain ⟨-, rounds⟩ := table_sumcheck t h
  have hd : t.dim = t.foldRounds + 9 := rfl
  have cv : ∀ k, OpeningSound.cv reading t.data t.roundParams k = t.cell (t.roundParams.getD k 0) := fun k => X_eq _ _
  -- The rounds.
  have hrounds : (c.rs.zipIdx 0).map (ClaimGo.round pf (Dsig.Spine.BinPcsVerify.totalFolds r)) =
      (List.range t.dim).map (roundOf reading t.data t.roundParams) := by
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    have hi : i < t.dim := by simpa using h2
    have hx : c.rs[i]'(by simpa [hlen] using hi) = c.rs.getD i (CommRingOps.zero, CommRingOps.zero) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, Nat.zero_add]
    simp only [ClaimGo.round, roundOf, htf, hsum i hi, hx, hcoin i hi, cv]
    have e1 : t.roundParams.getD 1 0 = t.dim := rfl
    have e2 : t.roundParams.getD 2 0 = t.foldRounds := rfl
    have ec : t.cell (t.roundParams.getD (10 + 3 * i) 0) = t.coinAt i := by
      rw [h.coins i hi]; rfl
    simp only [ForestSound.g, e1, e2, ec]
    by_cases hf : i < t.foldRounds
    · simp only [hf, ite_true, hterm i hf, hbeta i hf]
    · simp only [hf, ite_false]
  -- The coins as points.
  have hrp : c.rs.map Prod.fst = (List.range t.dim).map t.coinAt := by
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    have hi : i < t.dim := by simpa using h2
    rw [List.getElem_map, List.getElem_map, List.getElem_range, ← hcoin i hi, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem]; rfl
  -- One claim's sigma.
  have hsig : Dsig.Spine.BinPcsVerify.sigmaOf pf [(z, v)].length c.eta c.alpha =
      sigma 320 (fun k => (ofLimb0 (packedRow (fun u => t.cell (t.lanes + u)) k) : E)) (t.cell t.alpha) := by
    unfold Dsig.Spine.BinPcsVerify.sigmaOf
    rw [halpha, show 64 * Dsig.BinField.mExt.low.length = 320 from rfl]
    refine congrArg (fun F => sigma 320 F (t.cell t.alpha)) (funext fun k => congrArg ofLimb0 (packedRow_congr (fun u hu => ?_) k))
    simp only [List.length_singleton, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu,
      Option.map_some, Option.getD_some, Dsig.Spine.combinedProverLane, List.range_one, List.map_singleton,
      Dsig.Spine.rlc, UniPoly.evalCoeffs, hlanes u hu]
    show t.cell (t.lanes + u) + c.eta * 0 = _
    grind
  -- One claim's weight.
  have hw : Dsig.Spine.BinPcsVerify.wEvalOf [(z, v)] c.eta c.alpha (c.rs.map Prod.fst) =
      frobEval (frobCoeffs (powersAlpha (t.cell t.alpha))) ((List.range t.dim).map t.coinAt)
        ((List.range t.dim).map fun j => t.cell (t.point + 6 + j)) 1 := by
    have h1 : (1 : E) = CommRingOps.one := rfl
    simp only [Dsig.Spine.BinPcsVerify.wEvalOf, List.foldl_cons, List.foldl_nil, halpha, hrp, hz, h1]
    exact LawfulCommRing.zero_add _
  -- The final value.
  have hf : Dsig.Spine.BinPcsVerify.finalEvalOf r.finalVars pf.final
      ((c.rs.map Prod.fst).drop (Dsig.Spine.BinPcsVerify.totalFolds r)) =
      finalEvalOf 9 t.finals ((List.range 9).map fun k => t.coinAt (t.foldRounds + k)) := by
    have hX : (c.rs.map Prod.fst).drop (Dsig.Spine.BinPcsVerify.totalFolds r) =
        (List.range 9).map fun k => t.coinAt (t.foldRounds + k) := by
      rw [hrp, htf]
      exact drop_map_range t.coinAt t.foldRounds 9
    have hl : t.finals.length = 512 := by simp [Table.finals]
    have hT : pf.final.take (2 ^ 9) = t.finals.take (2 ^ 9) := by
      rw [show (2 : Nat) ^ 9 = 512 from rfl, hfin, List.take_of_length_le (Nat.le_of_eq hl)]
    rw [hfv, hX]
    exact congrArg (fun l => Dsig.Spine.BinPcsVerify.mleEval (Dsig.Spine.BinPcsVerify.hcTransform l)
      ((List.range 9).map fun k => t.coinAt (t.foldRounds + k))) hT
  unfold Dsig.Spine.BinPcsVerify.sumcheckOk
  refine decide_eq_true ?_
  rw [ClaimGo.claimGo_sentAll, hrounds, hsig, rounds, hw, hf]
  show _ = CommRingOps.mul _ _
  exact Lean.Grind.CommRing.mul_comm _ _

#assert_std_axioms Table.holds_of_check table_sumcheck table_sumcheckOk

end PanZk.Zkvm.CycleSumcheck
