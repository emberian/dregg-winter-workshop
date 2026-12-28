-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleRenewMaskRows
import PanZk.Zkvm.TransparentHidingOpeningSpec
import PanZk.Zkvm.TransparentOpeningPhaseTrue
import Dsig.Spine.BinPcsQueryRange
import Dsig.LastProof.K192Row
import Dsig.BinField.K192Field
import Dsig.Crypto.UniformMachineSpend

/-! # D12 Machine opening at a Cycle Base

Read the absorbed words, draws and CanopyPaths advice from the same segment.
The two trees use independent addresses but share each query draw. Reconstruct
the missing extension symbol before hashing the second leaf. The 129th
coefficient participates in the query equation only.

The hypotheses below are field equations and addressed hash equations.
Relating every emitted row and hash link to those equations is a separate
implementation obligation. Acceptance here is at these transcript coins.
Binding a root to a table and accounting for bad coins remain necessary.
-/

namespace PanZk.Zkvm.CycleRenewPcs

open Dsig.Sheetpan (Seg)
open Dsig.BinField Dsig.Piop
open Dsig.Spine (BinPcsShape binPcsVerifyAt withWord WordClaimOn)
open Dsig.Spine.BinPcsVerify (Bytes MerkleSuite le64 hashLeafGf twBases twiddle)
open Dsig.Spine.BinPcsPaths (canopyRoot climbPath queryOk)
open Dsig.Spine.BinPcsQueryGeneric
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Crypto.UniformMachineSpend (machineSpend)
open TransparentRun (extAt)
open TransparentOpeningClaim (ringClaim laneAt)
open TransparentOpeningRounds
open TransparentOpeningVerifier
open TransparentOpeningWeight (frobSum sVals tVals dualZ192)
open TransparentHidingOpeningSpec (codePointL codePointL_length verifyAt_of_rounds_withWord wTrueWithBank)
open CycleRenewMask (streams bankValue bankWeight bankTerms)

set_option autoImplicit false

local instance : Add bin192.E := ChallengeField.instAddE bin192
local instance : Mul bin192.E := ChallengeField.instMulE bin192
local instance (n : Nat) : OfNat bin192.E n := ChallengeField.instOfNatE bin192 n

def plan : BinPcsShape := machineSpend.shape
def form : Form := ⟨[6, 2], 4, 7⟩
def suite : MerkleSuite := .turboShake 32
def tws := twBases plan.d0 (plan.wordVars + 1)

theorem geometry : plan.bitVars = 21 ∧ plan.logInvRate = 5 ∧ plan.folds = [6,2] ∧
    plan.finalVars = 7 ∧ plan.queries = 45 ∧ plan.numFibers = 16384 ∧
    machineSpend.powBits = 20 ∧ bin192.words = 3 ∧
    TransparentOpeningWhole.lowOf bin192 form 738 = 1030 ∧
    tailOf bin192 form 738 = 1417 := by decide

def eta (w : Seg) : bin192.E := extAt (streams w) 1 (17*94)
def alpha (w : Seg) : bin192.E := extAt (streams w) 1 (17*94+3)
def coins (w : Seg) : List (bin192.E × bin192.E) := coinsOf (streams w) form 94
def folds (w : Seg) := (coins w).take plan.totalFolds
def finalCoeffs (w : Seg) : List bin192.E := finalOfS (streams w) form 738

/-- The grinding word comes first in the last three exposed blocks. -/
def index (w : Seg) (i : Nat) : Nat := (streams w 1 (17*110+1+i)).toNat % 2^14
def indices (w : Seg) := (List.range 45).map (index w)

theorem draw_address (w : Seg) (i : Nat) (hi : i < 45) :
    index w i = (w (CycleRenewLeaf.draw 110 1 + i)).toBitVec.toNat % 2^14 ∧
    17*110+1+i < 17*113 := by
  have addr : CycleRenewLeaf.draw ((17*110+1+i)/17) ((17*110+1+i)%17) =
      CycleRenewLeaf.draw 110 1 + i := by
    unfold CycleRenewLeaf.draw
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    omega
  unfold index streams
  rw [ite_eq_right (by decide), addr]
  exact ⟨rfl, by omega⟩

/-- The high bits of a draw determine the shared part of the first
stage twiddle. The within-row pair contributes the low bits. -/
theorem draw_twiddle (w : Seg) (i step k u : Nat) (hu : u < 2^k) :
    twiddle tws step (index w i * 2^k + u) =
      CommRingOps.add (twiddle tws step u)
        (Dsig.Verifier.BinPcsCFinalAt.twShift
          (tws.getD step (CommRingOps.zero, [])).2 k 14 (index w i)) :=
  Dsig.Verifier.BinPcsCFinalAt.twiddle_split tws step k 14 _ u hu
    (Nat.mod_lt _ (Nat.two_pow_pos _))

/-- Four consecutive little-endian words per digest. The two roots
are those absorbed in the header and between rounds five and six. -/
def root (w : Seg) (a : Nat) : Bytes :=
  (List.range 4).flatMap fun j => le64 (streams w 0 (a+j)).toNat

def digest (w : Seg) (slot : Nat) : Bytes :=
  (List.range 4).flatMap fun j => le64 (w (8*slot+j)).toNat

def canopy (w : Seg) (s : Nat) : List Bytes :=
  (List.range 64).map fun j => digest w (49*512 + 64*s + j)

def base (i : Nat) := (4+i)*512
def siblings (w : Seg) (i s : Nat) : List Bytes :=
  (List.range (8-2*s)).map fun j => digest w (base i + 273 + 8*s + j)

def packed (w : Seg) (i j : Nat) : GF2_64 :=
  GF2_64.ofNat (w (8*base i + 8*(j/5) + j%5)).toNat

def symbols (w : Seg) (i : Nat) := (List.range 64).map (packed w i)

def sent (w : Seg) (i j : Nat) : bin192.E :=
  K192.mk3 (packed w i (64+3*j)) (packed w i (65+3*j)) (packed w i (66+3*j))

/-- Both multiplexers in paths::insert, after evaluating the two bits. -/
def fill (q : Nat) (f a b c : bin192.E) : List bin192.E :=
  if q%4 < 2 then
    if q%2 = 0 then [f,a,b,c] else [a,f,b,c]
  else
    if q%2 = 0 then [a,b,f,c] else [a,b,c,f]

theorem fill_correct (q : Nat) (f a b c : bin192.E) :
    (fill q f a b c).getD (q%4) 0 = f ∧
    (fill q f a b c).eraseIdx (q%4) = [a,b,c] := by
  have h : q%4 = 0 ∨ q%4 = 1 ∨ q%4 = 2 ∨ q%4 = 3 := by omega
  rcases h with h | h | h | h
  · rw [fill, h, show q%2 = 0 by omega]; exact ⟨rfl,rfl⟩
  · rw [fill, h, show q%2 = 1 by omega]; exact ⟨rfl,rfl⟩
  · rw [fill, h, show q%2 = 0 by omega]; exact ⟨rfl,rfl⟩
  · rw [fill, h, show q%2 = 1 by omega]; exact ⟨rfl,rfl⟩

def first (w : Seg) (i : Nat) : bin192.E :=
  foldFiberG tws (folds w) (index w i) 6 0 ((symbols w i).map ofLimb0)

def fiber (w : Seg) (i : Nat) :=
  fill (index w i) (first w i) (sent w i 0) (sent w i 1) (sent w i 2)

def opening (w : Seg) (i : Nat) : QueryOpening bin192 :=
  ⟨symbols w i, [fiber w i], [siblings w i 0, siblings w i 1]⟩

def proof (w : Seg) : PathsProof bin192 :=
  ⟨[root w 1002], [canopy w 0, canopy w 1], (List.range 45).map (opening w)⟩

/-- The three scalar slots returned by paths::install to pcs::install. -/
def out (w : Seg) (i : Nat) : bin192.E :=
  K192.ofWords (w (8*(base i+270))).toNat (w (8*(base i+271))).toNat
    (w (8*(base i+272))).toNat

/-- The seven rounds of coefficient pairing use the surviving query
bits. The last addition uses the high coefficient at the eighth point. -/
def terminalAt (w : Seg) (pos : Nat) : bin192.E :=
  let fin := finalCoeffs w
  let xs : List bin192.E := (List.range 7).map fun j =>
    ofLimb0 (Dsig.Spine.BinPcsVerify.point tws (8+j) (pos / 2^j))
  TransparentOpeningWeight.sumE (monoAt xs (fin.take (2^7))) +
    mulGF (fin.getD (2^7) 0) (Dsig.Spine.BinPcsVerify.point tws 15 (pos / 2^7))

theorem terminal_eq (w : Seg) (pos : Nat) :
    terminalAt w pos = finalAtG tws 8 7 (finalCoeffs w) pos := by
  have len : ((finalCoeffs w).take (2^7)).length = 2^7 := by
    rw [List.length_take, finalCoeffs, length_finalOfS]
    decide
  unfold terminalAt finalAtG
  dsimp only
  rw [TransparentOpeningFinalTrue.monoAt_fcAtG tws 7 8 pos _ len]
  congr 1

structure PathRows (w : Seg) (i : Nat) : Prop where
  leaf : (canopy w 0)[index w i >>> 8]? = some (climbPath suite 0 0 (index w i)
    (hashLeafGf suite 0 (index w i) (symbols w i)) (siblings w i 0))
  inner : (canopy w 1)[(index w i / 4) >>> 6]? = some (climbPath suite 1 0 (index w i / 4)
    (hashLeafExtG suite 1 (index w i / 4) (fiber w i)) (siblings w i 1))
  output : out w i = foldFiberG tws (folds w) (index w i / 4) 2 6 (fiber w i)
  terminal : out w i = terminalAt w (index w i / 4)

structure Trees (w : Seg) : Prop where
  header : canopyRoot suite 0 8 6 (canopy w 0) = root w 98
  inner : canopyRoot suite 1 6 6 (canopy w 1) = root w 1002
  rows : ∀ i < 45, PathRows w i

private theorem paired_paths [Dsig.Emit.Duplex.Permutation] (q : Nat) (hq : q < 2^14)
    (bs : List GF2_64) (fs : List bin192.E) (c d u v : List Bytes)
    (hu : u.length = 8) (hv : v.length = 6)
    (leaf : c[q >>> 8]? = some (climbPath suite 0 0 q (hashLeafGf suite 0 q bs) u))
    (inner : d[(q / 4) >>> 6]? = some (climbPath suite 1 0 (q / 4)
      (hashLeafExtG suite 1 (q / 4) fs) v)) :
    queryPathsOk (F := bin192) suite plan 6 [c,d] q ⟨bs,[fs],[u,v]⟩ = true := by
  unfold queryPathsOk
  rw [List.all_eq_true]
  intro s hs
  change s ∈ List.range 2 at hs
  rw [List.mem_range] at hs
  rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
  · change queryOk suite 0 14 6 c (q / 1, hashLeafGf suite 0 (q / 1) bs, u) = true
    rw [Nat.div_one]
    simp only [queryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨hq, hu⟩, leaf⟩
  · change queryOk suite 1 12 6 d (q / 4, hashLeafExtG suite 1 (q / 4) fs, v) = true
    simp only [queryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨by omega, hv⟩, inner⟩

private theorem paths_ok {w : Seg} {i : Nat} (h : PathRows w i) :
    queryPathsOk suite plan 6 (proof w).canopies (index w i) (opening w i) = true :=
  paired_paths (index w i) (Nat.mod_lt _ (Nat.two_pow_pos _))
    (symbols w i) (fiber w i) (canopy w 0) (canopy w 1) (siblings w i 0) (siblings w i 1)
    (by simp [siblings]) (by simp [siblings]) h.leaf h.inner

private theorem folds_ok {w : Seg} {i : Nat} (h : PathRows w i) :
    queryFoldsOk plan tws (folds w) (finalCoeffs w) (index w i)
      (opening w i).base (opening w i).fibers = true := by
  have inserted : (fiber w i).getD (index w i % 4) 0 = first w i :=
    (fill_correct (index w i) (first w i) (sent w i 0) (sent w i 1) (sent w i 2)).1
  have next : laterFolds tws (folds w) [2] 6 (index w i) (first w i) [fiber w i] =
      some (index w i / 4, out w i) := by
    rw [laterFolds, ite_eq_left inserted, h.output] <;> rfl
  unfold queryFoldsOk
  rw [show laterFolds tws (folds w) plan.folds.tail (plan.folds.headD 0) (index w i)
        (foldFiberG tws (folds w) (index w i) (plan.folds.headD 0) 0 ((opening w i).base.map ofLimb0))
        (opening w i).fibers = some (index w i / 4, out w i) from next]
  exact decide_eq_true (h.terminal.trans (terminal_eq w _)).symm

private theorem roots_ok {w : Seg} (h : Trees w) :
    canopiesOk suite plan 6 (root w 98) (proof w) = true := by
  unfold canopiesOk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨rfl, fun s hs => ?_⟩
  change s < 2 at hs
  rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
  · exact ⟨⟨by decide, by change (canopy w 0).length = 64; simp [canopy]⟩, h.header⟩
  · exact ⟨⟨by decide, by change (canopy w 1).length = 64; simp [canopy]⟩, h.inner⟩

def acceptedQueries (w : Seg) : Prop :=
  baseFoldOfG suite plan 6 (root w 98) (proof w) (eta w) (alpha w)
    (folds w) (finalCoeffs w) (indices w) = true

/-- All 45 paired checks, including repeats, with no unpaired suffix. -/
theorem query_phase {w : Seg} (h : Trees w) : acceptedQueries w := by
  unfold acceptedQueries baseFoldOfG queryPhaseG
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨?_, ?_⟩, roots_ok h⟩, ?_⟩
  · rw [folds, List.length_take, coins, coinsOf, List.length_map, List.length_range]
    decide
  · simp [indices, proof]
  · change (((List.range 45).map (index w)).zip ((List.range 45).map (opening w))).all _ = true
    rw [TransparentOpeningPhaseTrue.zip_map_range, List.all_eq_true]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have r := h.rows i (List.mem_range.mp hi)
    exact Bool.and_eq_true_iff.mpr ⟨paths_ok r, folds_ok r⟩

/-- A changed final evaluation with the same folded symbol fails even if
all the siblings are unchanged. -/
theorem reject_terminal {w : Seg} {i : Nat} (hi : i < 45)
    (bad : out w i ≠ finalAtG tws 8 7 (finalCoeffs w) (index w i / 4)) :
    ¬ Trees w := fun h => bad ((h.rows i hi).terminal.trans (terminal_eq w _))

/-! ## The ring switch and terminal equation -/

open TransparentVmSumcheck (roundCh quadClaim)
open TransparentOpeningClaim (Transposed Pads givenWords start_ringClaim)

def z (w : Seg) : List bin192.E := codePointL 6 (CycleRenewMask.run.point (streams w))

theorem z_length (w : Seg) : (z w).length = 21 := by
  have n : (CycleRenewMask.run.point (streams w)).length = 21 := by
    change ((List.range 21).map (roundCh (F := bin192) (streams w) 72)).length = 21
    rw [List.length_map, List.length_range]
  rw [z, codePointL_length 6 (CycleRenewMask.run.point (streams w)) (by omega), n]

def lanes (w : Seg) : List bin192.E :=
  (List.range 64).map fun u => laneAt (streams w) 738 u

def value (w : Seg) : bin192.E := (lanesAt ((z w).take 6) (lanes w)).getD 0 0

/-- The three transposed columns of lane k are the words at 96..98.
View each as a scalar with two virtual zero limbs for Horner evaluation. -/
def columns (w : Seg) : TransparentRun.Streams := fun t i =>
  if t = 2 then
    if i % 3 = 0 then (w ((192 + (i/3)%64)*4096 + 96 + (i/3)/64)).toBitVec else 0#64
  else streams w t i

def sigma (w : Seg) : bin192.E :=
  UniPoly.evalCoeffs (givenWords bin192 (columns w) 2 0) (alpha w)

theorem sigma_correct {w : Seg} (h : Transposed bin192 (columns w) 738 2 0) :
    sigma w = ringClaim (laneAt (streams w) 738) (alpha w) := by
  have pad : ∀ j, j < bin192.bits → Pads bin192 (columns w) 2 (0 + bin192.words * j) := by
    intro j _ l hl
    change l < 2 at hl
    change columns w 2 (0 + 3*j + 1 + l) = 0#64
    rw [columns, ite_eq_left rfl, ite_eq_right (by omega)]
  exact start_ringClaim pad h (alpha w)

def wordClaim (w : Seg) : WordClaimOn bin192.E := (bankTerms w, bankValue w)

def weight (w : Seg) (v : bin192.E) :=
  wTrueWithBank (z w) v BankedSpendReceiver.bank (CycleRenewMask.coalesced w)

def frobWeight (w : Seg) : bin192.E :=
  frobSum (sVals (alpha w)) (tVals dualZ192 (alpha w)) (((z w).drop 6).zip (CycleRenewMask.rs w))

theorem weight_correct (w : Seg) (v : bin192.E) :
    withWord 1 (eta w) (frobWeight w) (some (bankWeight w)) =
      weight w v (eta w) (alpha w) ((coins w).map Prod.fst) := by
  have hrs : (coins w).map Prod.fst = CycleRenewMask.rs w :=
    LastProofVerifier.coins_fst (streams w) form 94
  have len : ((z w).drop 6).length = (CycleRenewMask.rs w).length := by
    rw [List.length_drop, z_length, CycleRenewMask.rs, List.length_map, List.length_range]
  rw [hrs, frobWeight, TransparentOpeningWeightTrue.weight_true192 _ (eta w) v _ _ len] <;> rfl

/-- Two stage runs separated by the four-word root, then seven ordinary
quadratics. Only the low 128 coefficients enter the scalar equation. -/
def lastClaim (w : Seg) (start : bin192.E) : bin192.E :=
  let s := streams w
  quadClaim s 1417 103 (foldClaim s 1006 101 (foldClaim s 930 95 start 6) 2) 7

def low (w : Seg) : bin192.E :=
  (monoAt ((List.range 7).map (roundCh (streams w) 103))
    ((List.range 128).map fun u => extAt (streams w) 0 (1030 + 3*u))).getD 0 0

structure checks (w : Seg) : Prop where
  trees : Trees w
  transpose : Transposed bin192 (columns w) 738 2 0
  equation : lastClaim w (withWord 1 (eta w) (sigma w) (some (bankValue w))) =
    low w * withWord 1 (eta w) (frobWeight w) (some (bankWeight w))

/-- Recompute the two addressed paths directly on the supplied segment.
Each index appears once per draw, including repeated indices. -/
def checkPath (w : Seg) (i : Nat) : Bool :=
  let q := index w i
  let a := hashLeafGf suite 0 q (symbols w i)
  let b := hashLeafExtG suite 1 (q/4) (fiber w i)
  (canopy w 0)[q >>> 8]? == some (climbPath suite 0 0 q a (siblings w i 0)) &&
    (canopy w 1)[(q/4) >>> 6]? == some (climbPath suite 1 0 (q/4) b (siblings w i 1)) &&
    decide (out w i = foldFiberG tws (folds w) (q/4) 2 6 (fiber w i)) &&
    decide (out w i = terminalAt w (q/4))

theorem path_checked (w : Seg) (i : Nat) (ok : checkPath w i = true) : PathRows w i := by
  simp only [checkPath, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1, ok.1.1.2, ok.1.2, ok.2⟩

def checkTrees (w : Seg) : Bool :=
  canopyRoot suite 0 8 6 (canopy w 0) == root w 98 &&
  canopyRoot suite 1 6 6 (canopy w 1) == root w 1002 &&
  (List.range 45).all (checkPath w)

theorem trees_checked (w : Seg) (ok : checkTrees w = true) : Trees w := by
  simp only [checkTrees, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at ok
  exact ⟨ok.1.1, ok.1.2, fun i hi => path_checked w i (ok.2 i hi)⟩

/-- Enumerate all 192 × 64 transposed bits. The source is the absorbed
lane, and the destination is column 12 of the corresponding PCS lane. -/
def checkColumns (w : Seg) : Bool :=
  (List.range 192).all fun k => (List.range 64).all fun u =>
    (columns w 2 (0 + 3*k)).toNat.testBit u ==
      (streams w 0 (738 + 3*u + k/64)).toNat.testBit (k%64)

theorem columns_checked (w : Seg) (ok : checkColumns w = true) :
    Transposed bin192 (columns w) 738 2 0 := by
  simp only [checkColumns, List.all_eq_true, List.mem_range, beq_iff_eq] at ok
  exact ok

/-- A finite checker on the segment at the field and hash boundary.
The Cycle caller checks the duplex, grinding and the column value. -/
def check (w : Seg) : Bool :=
  checkTrees w && checkColumns w &&
    decide (lastClaim w (withWord 1 (eta w) (sigma w) (some (bankValue w))) =
      low w * withWord 1 (eta w) (frobWeight w) (some (bankWeight w)))

theorem checked (w : Seg) (ok : check w = true) : checks w := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨trees_checked w ok.1.1, columns_checked w ok.1.2, ok.2⟩

theorem check_iff (w : Seg) : check w = true ↔ checks w := by
  refine ⟨checked w, fun h => ?_⟩
  simp only [check, checkTrees, checkColumns, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq]
  refine ⟨⟨⟨⟨h.trees.header, h.trees.inner⟩, ?_⟩, h.transpose⟩, h.equation⟩
  intro i hi
  have p := h.trees.rows i hi
  simp only [checkPath, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨⟨p.leaf, p.inner⟩, p.output⟩, p.terminal⟩

theorem wrong_column (w : Seg) (k u : Nat) (hk : k < 192) (hu : u < 64)
    (bad : (columns w 2 (0 + 3*k)).toNat.testBit u ≠
      (streams w 0 (738 + 3*u + k/64)).toNat.testBit (k%64)) :
    check w = false :=
  Bool.eq_false_iff.mpr fun ok => bad ((checked w ok).transpose k hk u hu)

#assert_std_axioms path_checked trees_checked columns_checked checked check_iff wrong_column

def accepts (w : Seg) (v : bin192.E) : Prop :=
  binPcsVerifyAt bin192 plan [(z w, v)] (some (wordClaim w))
    (fun _ u => laneAt (streams w) 738 u)
    (fun _ a => proverOf 8 (msgOf (streams w) form 738) (coinOf (streams w) form 94)
      (withWord 1 (eta w) (ringClaim (laneAt (streams w) 738) a) (some (bankValue w))))
    (fun _ _ _ => finalCoeffs w) (finalEvalM 7) (weight w v)
    (baseFoldOfG suite plan 6 (root w 98) (proof w))
    (eta w) (alpha w) (coins w) (indices w) = true

theorem verify (w : Seg) (h : checks w) : accepts w (value w) := by
  have eq := h.equation
  rw [sigma_correct h.transpose, weight_correct w (value w)] at eq
  have r : Rounds (streams w) form 738 94 (z w) (value w)
      (withWord 1 (eta w) (ringClaim (laneAt (streams w) 738) (alpha w)) (some (wordClaim w).2))
      (weight w (value w) (eta w) (alpha w) ((coins w).map Prod.fst)) :=
    ⟨rfl, eq⟩
  exact (verifyAt_of_rounds_withWord (streams w) form 738 94 (z w) (value w)
    (eta w) (alpha w) (wordClaim w) plan rfl rfl (by rw [z_length]; decide)
    (weight w (value w)) (baseFoldOfG suite plan 6 (root w 98) (proof w)) (indices w) r).trans
    (query_phase h.trees)

structure result (w : Seg) : Prop where
  verified : accepts w (value w)
  queries : acceptedQueries w
  count : (indices w).length = 45
  checked : ∀ q ∈ indices w, q < plan.numFibers ∧
    ∃ op ∈ (proof w).queries, queryPathsOk suite plan 6 (proof w).canopies q op = true ∧
      queryFoldsOk plan tws (folds w) (finalCoeffs w) q op.base op.fibers = true

theorem sound (w : Seg) (h : checks w) : result w := by
  have ok := query_phase h.trees
  refine ⟨verify w h, ok, by simp [indices], fun q hq => ?_⟩
  have facts := baseFoldOfG_checked_query (p := plan) (by decide) ok hq
  exact ⟨facts.1, facts.2.2⟩

#assert_std_axioms geometry draw_address draw_twiddle fill_correct terminal_eq query_phase reject_terminal
  sigma_correct weight_correct verify sound

/-! ## From scalar slots to the three-word column check -/

open CycleRenewLeaf (Triple lane challenge reduce slot cleanSlots triple)
open Dsig.Spine.BinPcsVerifyEval (ofLimb0_add ofLimb0_mul)

def separate (x : bin192.E) : Triple :=
  ⟨ofLimb0 (x.1.getD 0 CommRingOps.zero), ofLimb0 (x.1.getD 1 CommRingOps.zero),
    ofLimb0 (x.1.getD 2 CommRingOps.zero)⟩

private theorem separate_mk (a b c : GF2_64) :
    separate (K192.mk3 a b c) = ⟨ofLimb0 a, ofLimb0 b, ofLimb0 c⟩ := rfl

theorem separate_inj {x y : bin192.E} (h : separate x = separate y) : x = y := by
  obtain ⟨a,b,c,rfl⟩ := K192.ofW3_surj x
  obtain ⟨d,e,f,rfl⟩ := K192.ofW3_surj y
  simp only [K192.ofW3, K192.ofWords, separate_mk, Triple.mk.injEq] at h
  unfold K192.ofW3 K192.ofWords
  rw [Dsig.Spine.ofLimb0_inj h.1, Dsig.Spine.ofLimb0_inj h.2.1, Dsig.Spine.ofLimb0_inj h.2.2]

private theorem embAdd (a b : GF2_64) :
    (ofLimb0 (CommRingOps.add a b) : BinExt320) = ofLimb0 a + ofLimb0 b :=
  ofLimb0_add a b

private theorem embMul (a b : GF2_64) :
    (ofLimb0 (CommRingOps.mul a b) : BinExt320) = ofLimb0 a * ofLimb0 b :=
  ofLimb0_mul a b

/-- The six scalar products followed by the three XORs are the cubic
operation. Multiplication of two packed quintics would give another map. -/
theorem separate_fold (l h r : bin192.E) :
    CycleRenewLeaf.fold (separate l) (separate h) (separate r) =
      separate (l + r * (h + l)) := by
  obtain ⟨a,b,c,rfl⟩ := K192.ofW3_surj l
  obtain ⟨d,e,f,rfl⟩ := K192.ofW3_surj h
  obtain ⟨u,v,x,rfl⟩ := K192.ofW3_surj r
  change _ = separate (CommRingOps.add (K192.ofW3 a b c)
    (CommRingOps.mul (K192.ofW3 u v x) (CommRingOps.add (K192.ofW3 d e f) (K192.ofW3 a b c))))
  unfold K192.ofW3 K192.ofWords
  rw [Dsig.LastProof.mk3_add, Dsig.LastProof.mk3_mul, Dsig.LastProof.mk3_add]
  simp only [separate_mk, embAdd, embMul, CycleRenewLeaf.fold, Triple.mk.injEq]
  exact ⟨by grind, by grind, by grind⟩

private theorem separate_at (w : Seg) (t a s : Nat)
    (copy : ∀ j < 3, streams w t (a+j) = (w (8*(s+j))).toBitVec)
    (clean : ∀ j < 3, ∀ m, 1 ≤ m → m < 5 → w (8*(s+j)+m) = 0) :
    triple (slot w) s = separate (extAt (streams w) t a) := by
  have limb (j : Nat) (hj : j < 3) :
      slot w (s+j) = BinExt320.ofWords (streams w t (a+j)).toNat 0 0 0 0 := by
    rw [copy j hj, slot, CycleBase.ext5, clean j hj 1 (by decide) (by decide),
      clean j hj 2 (by decide) (by decide), clean j hj 3 (by decide) (by decide),
      clean j hj 4 (by decide) (by decide)] <;> rfl
  rw [TransparentRun.extAt_bin192, K192.ofWords, separate_mk]
  unfold triple
  congr 1
  · exact limb 0 (by decide)
  · exact limb 1 (by decide)
  · exact limb 2 (by decide)

private theorem lane_separate {w : Seg} (clean : cleanSlots w) (i : Nat) (hi : i < 64) :
    lane w i = separate (laneAt (streams w) 738 i) := by
  refine separate_at w 0 (738+3*i) (16*(i/2)+3*(i%2)) ?_ ?_
  · intro j hj
    change (w (CycleRenewLeaf.message (738 + 3*i+j))).toBitVec = _
    rw [CycleRenewLeaf.message, ite_eq_left (by omega)]
    exact congrArg (fun k => (w k).toBitVec) (by omega)
  · intro j hj m hm hn
    rw [Nat.add_assoc (16*(i/2))]
    exact clean.1 (i/2) (by omega) _ (by omega) m hm hn

def coord (w : Seg) (i : Nat) : bin192.E := roundCh (streams w) 72 i

private theorem coin_separate {w : Seg} (clean : cleanSlots w) (i : Nat) (hi : i < 6) :
    challenge w i = separate (coord w i) := by
  refine separate_at w 1 (17*(72+i)) (16*(32+i)) ?_ ?_
  · intro j hj
    change (w (CycleRenewLeaf.draw ((17*(72+i)+j)/17) ((17*(72+i)+j)%17))).toBitVec = _
    rw [CycleRenewLeaf.draw, ite_eq_left (by omega)]
    exact congrArg (fun k => (w k).toBitVec) (by omega)
  · exact clean.2.1 i hi

def layer (w : Seg) (n : Nat) := lanesAt ((List.range n).map (coord w)) (lanes w)

theorem layer_succ (w : Seg) (n : Nat) :
    layer w (n+1) = halve (coord w n) (layer w n) := by
  unfold layer lanesAt
  rw [List.range_succ, List.map_append, List.foldl_append] <;> rfl

theorem layer_length (w : Seg) (n : Nat) : (layer w n).length = 64 / 2^n := by
  induction n with
  | zero => simp [layer, lanesAt, lanes]
  | succ n ih => rw [layer_succ, halve_length, ih, Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem layer_eq (w : Seg) (clean : cleanSlots w) (n i : Nat) (hn : n ≤ 6)
    (hi : (i+1)*2^n ≤ 64) :
    reduce (lane w) (challenge w) n i = separate ((layer w n).getD i 0) := by
  induction n generalizing i with
  | zero =>
    have lt : i < 64 := by simp at hi; omega
    change lane w i = separate ((lanes w).getD i 0)
    simp only [lanes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt,
      Option.map_some, Option.getD_some]
    exact lane_separate clean i lt
  | succ n ih =>
    have bound : (2*i+1+1)*2^n ≤ 64 := by
      rw [show 2*i+1+1 = (i+1)*2 by omega, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.pow_succ]
      exact hi
    have lt : 2*i+1 < (layer w n).length := by
      rw [layer_length]
      exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr bound
    rw [reduce, ih _ (by omega) (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) bound),
      ih _ (by omega) bound, coin_separate clean n (by omega), layer_succ, halve_getD _ _ _ lt,
      separate_fold]

theorem received (w : Seg) (p : result w) (clean : cleanSlots w)
    (ring : reduce (lane w) (challenge w) 6 0 = triple (CycleRenewLeaf.Expanded.scalar w) 735) :
    accepts w (extAt (streams w) 0 735) := by
  have eq : separate (value w) = separate (extAt (streams w) 0 735) := by
    change separate ((layer w 6).getD 0 0) = _
    rw [← layer_eq w clean 6 0 (by decide) (by decide), ring] <;> rfl
  rw [← separate_inj eq]
  exact p.verified

#assert_std_axioms separate_inj separate_fold layer_eq received

end PanZk.Zkvm.CycleRenewPcs
