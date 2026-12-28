-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.BankedSpendReceiver
import Dsig.Spine.BinPcsQueryRange
import Dsig.Spine.ClaimBatch

/-! # The registered D12 opening on one fixed word table

Keep the actual query indices, paths, column, word claim and affine run.
The bounds count field tuples for fixed inputs. A commitment theorem must
supply the table at the input root and an honest reference for its folds.
Transferring any count to the Fiat–Shamir draws is separate.
-/

namespace PanZk.Zkvm.BankedSpendReceiver

open Dsig.BinField Dsig.Spine Dsig.Piop
open Dsig.Crypto.RingSwitchSubfield (ofLimb0 sigma query)
open Dsig.Spine.BinPcsVerify (Bytes twBases)
open Dsig.Spine.BinPcsQueryGeneric
open TransparentRun (Streams extAt)
open TransparentMachine (Child)
open TransparentHiding (Circuit)
open TransparentHidingOpeningSpec TransparentHidingSound
open TransparentOpeningPhaseTrue (qIdxOf pathsProofOf)
open TransparentOpeningVerifier (coinsOf coinOf msgOf finalOfS finalEvalM proverOf)
open TransparentOpeningTreesTrue (rootBytes)
open TransparentOpeningClaim (ringClaim)
open LastProofVerifier (formOf)

set_option autoImplicit false
attribute [local irreducible] programPrefixRun

variable {D : List W} {c : Circuit} {child : Child} {S : Streams} {stmt : List Nat}

def inputRoot (c : Circuit) (S : Streams) := rootBytes (hidingPlaces c) S 0
def places (c : Circuit) (S : Streams) := qIdxOf c.sh (hidingPlaces c) S
def paths (c : Circuit) (S : Streams) := pathsProofOf c.sh (hidingPlaces c) S
def affineCoins (c : Circuit) (S : Streams) :=
  coinsOf (F := bin192) S (formOf c.sh 4) (programPrefixRun c).2.cur.sblocks
def lastPoly (c : Circuit) (S : Streams) :=
  finalOfS (F := bin192) S (formOf c.sh 4) (programPrefixRun c).2.cur.apos

/-- The same input root and the same polynomial for every draw.
There can be repeated indices. -/
def Canopy (c : Circuit) (S : Streams) : Prop :=
  (places c S).length = 45 ∧ (affineCoins c S).length = 15 ∧
  (lastPoly c S).length = 129 ∧
  canopiesOk (.turboShake 32) plan 6 (inputRoot c S) (paths c S) = true ∧
  ∀ q ∈ places c S, q < 16384 ∧
    ∃ op ∈ (paths c S).queries, op.base.length = 64 ∧
      queryPathsOk (.turboShake 32) plan 6 (paths c S).canopies q op = true ∧
      queryFoldsOk plan (twBases plan.d0 16) ((affineCoins c S).take 8)
        (lastPoly c S) q op.base op.fibers = true

theorem Registered.canopy (reg : Registered D c child) (hv : HidingVerified c plan stmt S) :
    Canopy c S := by
  have ok := hv.pcs
  simp only [binPcsVerifyAt, Bool.and_eq_true, decide_eq_true_eq] at ok
  have n : (places c S).length = 45 := by simp [places, qIdxOf, reg.shape, opening]
  have count : (affineCoins c S).length = 15 := by
    simp [affineCoins, coinsOf, formOf, reg.shape, opening]
  have cap : c.sh.canopy = 6 := by rw [reg.shape]; rfl
  have queryOk := ok.2
  rw [cap] at queryOk
  have first := queryOk
  simp only [baseFoldOfG, queryPhaseG, Bool.and_eq_true] at first
  refine ⟨n, count, ok.1.2, first.1.2, ?_⟩
  intro q hq
  obtain ⟨lt, _, op, mem, path, fold⟩ := baseFoldOfG_checked_query (by decide) queryOk hq
  refine ⟨lt, op, mem, ?_, path, fold⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  simp [TransparentOpeningPhaseTrue.openingOf, TransparentOpeningPhaseTrue.baseOf, reg.shape, opening]

def bankClaim (c : Circuit) (S : Streams) : WordClaimOn E :=
  let pre := programPrefixRun c
  let q := hVal S pre.2 pre.1.2.2.1
  (bankTerms192 c.bank q.2, q.1)

def evaluation (c : Circuit) (S : Streams) : Claim E :=
  (openingPoint c S, (circuitRunAt c).value S c.wiring)

def draws (c : Circuit) (S : Streams) : E × E :=
  let i := 17 * (programPrefixRun c).2.cur.sblocks
  (extAt S 1 i, extAt S 1 (i + bin192.words))

def sentSum (c : Circuit) (S : Streams) (p : E × E) : E :=
  withWord 1 p.1 (sigma bin192.bits
    (fun k => ofLimb0 (packedRow (combinedProverLane 1 (fun _ => sentLane c S) p.1) k)) p.2)
    (some (bankClaim c S).2)

def trueSum (c : Circuit) (S : Streams) (t : TableWords) (p : E × E) : E :=
  withWord 1 p.1 (query bin192.bits (2 ^ plan.wordVars)
    (fun k y => extBit (combinedHiWeight plan.wordVars [evaluation c S] p.1 y) k)
    (fun y => ofLimb0 (t y)) p.2) (some (wordTrue t (bankClaim c S).1))

def switchHit (c : Circuit) (S : Streams) (t : TableWords) (p : E × E) : Bool :=
  decide (sentSum c S p = trueSum c S t p)

theorem Registered.width (reg : Registered D c child) (S : Streams) :
    (openingPoint c S).length = 21 := by
  have n : ((circuitRunAt c).point S).length = 21 := by
    simp [TransparentHidingSpec.RunAt.point, circuitRunAt, TransparentHidingSpec.runAt, reg.shape, opening]
  rw [openingPoint, codePointL_length _ _ (by rw [n, reg.shape]; decide), n]

/-- A dispute is visible either in the sparse pad equation or in one
of the 64 lanes of the column at the point actually opened. -/
theorem Registered.dispute (reg : Registered D c child) (hv : HidingVerified c plan stmt S)
    {t : TableWords} (bad : ¬ Opens c S t) :
    checkTable c S t = false ∧
    (evalTermsVal (padsOfTable c.bank t) 0
      (hVal S (programPrefixRun c).2 (programPrefixRun c).1.2.2.1).2 ≠ (bankClaim c S).2 ∨
      ∃ u < 64, sentLane c S u ≠ trueLane t ((openingPoint c S).drop 6) u) := by
  refine ⟨Bool.eq_false_iff.mpr fun h => bad (reg.opens hv h), ?_⟩
  apply Classical.or_iff_not_imp_left.mpr
  intro pad
  have word : wordTrue t (bankClaim c S).1 = (bankClaim c S).2 := by
    rw [bankClaim, wordTrue_bankTerms]
    exact Classical.byContradiction pad
  exact exists_bad_lane_of_false_claim t _ _ _ (by rw [reg.width]; decide)
    (column hv) (fun h => bad ⟨word, h⟩)

/-- Count the equality itself, keeping the actual word claim in the batch. -/
theorem Registered.switch_count (reg : Registered D c child) (hv : HidingVerified c plan stmt S)
    {t : TableWords} (bad : ¬ Opens c S t) :
    ((coinPairs bin192.elems bin192.elems).filter (switchHit c S t)).length ≤ 192 * 2^192 := by
  have cols := hv.pcs
  simp only [binPcsVerifyAt, Bool.and_eq_true] at cols
  have falseClaim : (∃ cl ∈ [evaluation c S], ¬ cl.Holds (committedBitTable t)) ∨
      ∃ w ∈ some (bankClaim c S), w.2 ≠ wordTrue t w.1 := by
    by_cases h : (evaluation c S).Holds (committedBitTable t)
    · exact .inr ⟨_, rfl, fun e => bad ⟨e.symm,h⟩⟩
    · exact .inl ⟨_, List.mem_cons_self, h⟩
  obtain ⟨f, count, ne⟩ := binPcs_ring_switch_bad_with bin192 plan.wordVars t [evaluation c S]
    (some (bankClaim c S)) (by intro x hx; rw [List.mem_singleton.mp hx]; exact reg.width S)
    (fun _ => sentLane c S) (fun a b => trueSum c S t (a,b)) (fun _ _ => rfl) cols.1.1.1 falseClaim
  refine Nat.le_trans (Twist.length_filter_mono _ _ f ?_) count
  intro p _ hp
  cases e : f p with
  | true => rfl
  | false => exact False.elim (ne p.1 p.2 e (of_decide_eq_true hp))

def tape (c : Circuit) (S : Streams) :=
  let cur := (programPrefixRun c).2.cur
  let o := formOf c.sh 4
  let p := draws c S
  proverOf (F := bin192) c.sh.folds.sum (msgOf S o cur.apos) (coinOf S o cur.sblocks)
    (withWord 1 p.1 (ringClaim (sentLane c S) p.2) (some (bankClaim c S).2))

def weight (c : Circuit) (S : Streams) :=
  let pre := programPrefixRun c
  wTrueWithBank (openingPoint c S) (evaluation c S).2 c.bank (hVal S pre.2 pre.1.2.2.1).2

def runAtCoins (c : Circuit) (S : Streams) (rs : List (E × E)) :=
  affRun (tape c S) plan.totalFolds [] (sentSum c S (draws c S)) rs

theorem affine_verified (hv : HidingVerified c plan stmt S) :
    runAtCoins c S (affineCoins c S) = some (CommRingOps.mul
      (finalEvalM (F := bin192) c.sh.final (lastPoly c S)
        (((affineCoins c S).map Prod.fst).drop plan.totalFolds))
      (weight c S (draws c S).1 (draws c S).2 ((affineCoins c S).map Prod.fst))) := by
  have h := hv.pcs
  simp only [binPcsVerifyAt, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

/-- The last polynomial disagrees with the reference fold, or the
actual affine transcript ends at the true value despite a false start.
The bound holds for any fixed prefix strategy, including this tape. -/
def AffineFault (c : Circuit) (S : Streams) (m : BinPcsMember bin192) : Prop :=
  let p := draws c S
  let rs := affineCoins c S
  let T := m.Tsum p.1 p.2
  let pairs := coinPairs bin192.elems bin192.elems
  lastPoly c S ≠ m.trueFinal (rs.take 8) ∨
    (runAtCoins c S rs = some (T rs) ∧ sentSum c S p ≠ T [] ∧
      ∀ P : List (E × E) → UniPoly E × UniPoly E,
      ((Twist.tuples pairs 15).filter fun r =>
        decide (affRun P 8 [] (sentSum c S p) r = some (T r))).length * pairs.length ≤
        15 * (2 * bin192.elems.length) * pairs.length ^ 15)

def OpeningFault (c : Circuit) (S : Streams) (t : TableWords) : Prop :=
  ¬ Opens c S t ∧ checkTable c S t = false ∧
    ((switchHit c S t (draws c S) = true ∧
      ((coinPairs bin192.elems bin192.elems).filter (switchHit c S t)).length ≤ 192 * 2^192) ∨
     (sentSum c S (draws c S) ≠ trueSum c S t (draws c S) ∧
      ∀ m : BinPcsMember bin192, m.wTable = t →
        m.Honest plan [evaluation c S] (some (bankClaim c S))
          (finalEvalM (F := bin192) c.sh.final) (weight c S) → AffineFault c S m))

theorem Registered.opening_or_fault (reg : Registered D c child) (hv : HidingVerified c plan stmt S)
    (t : TableWords) : Opens c S t ∨ OpeningFault c S t := by
  apply Classical.or_iff_not_imp_left.mpr
  intro bad
  refine ⟨bad, (reg.dispute hv bad).1, ?_⟩
  by_cases hit : sentSum c S (draws c S) = trueSum c S t (draws c S)
  · exact .inl ⟨by unfold switchHit; exact decide_eq_true hit, reg.switch_count hv bad⟩
  refine .inr ⟨hit, ?_⟩
  intro m ht honest
  obtain ⟨start, finish, hq, he, hsum, hstep, eval⟩ := honest
  let p := draws c S
  let rs := affineCoins c S
  have len : rs.length = plan.wordVars := (reg.canopy hv).2.1
  have ne : sentSum c S p ≠ m.Tsum p.1 p.2 [] := by
    rw [start, ht]; exact hit
  apply Classical.or_iff_not_imp_left.mpr
  intro same
  have eq : lastPoly c S = m.trueFinal (rs.take plan.totalFolds) := Classical.byContradiction same
  have run := affine_verified hv
  rw [eq, eval rs len, ← finish p.1 p.2 rs len] at run
  exact ⟨run, ne, fun P => affine_sumcheck_sound bin192.elems bin192.nodup_elems 15
    8 (m.Tsum p.1 p.2) _ _ (hq p.1 p.2) (he p.1 p.2) (hsum p.1 p.2) (hstep p.1 p.2) P (sentSum c S p) ne⟩


/-! ## Interactive opening count

The table for a single input root can be one of a list. Charge the
opening only if *all* members fail. A path response can depend on the
queries. The query theorem below must hold for that response strategy.
-/

abbrev OpeningDraw := (E × E) × List (E × E) × List Nat

structure Strategy where
  round : E → E → List (E × E) → UniPoly E × UniPoly E
  final : E → E → List (E × E) → List E
  response : E → E → List (E × E) → List E → List Nat → PathsProof bin192

def observed (c : Circuit) (S : Streams) : OpeningDraw :=
  (draws c S, affineCoins c S, places c S)

def replay (c : Circuit) (S : Streams) : Strategy :=
  let cur := (programPrefixRun c).2.cur
  let o := formOf c.sh 4
  ⟨fun _ α => proverOf (F := bin192) c.sh.folds.sum (msgOf S o cur.apos) (coinOf S o cur.sblocks)
    (withWord 1 (draws c S).1 (ringClaim (sentLane c S) α) (some (bankClaim c S).2)),
   fun _ _ _ => lastPoly c S, fun _ _ _ _ _ => paths c S⟩

def Strategy.queryOk (P : Strategy) (c : Circuit) (S : Streams) (η α : E)
    (r : List (E × E)) (fin : List E) (qs : List Nat) : Bool :=
  baseFoldOfG (.turboShake 32) plan c.sh.canopy (inputRoot c S)
    (P.response η α r fin qs) η α r fin qs

def Strategy.accepts (P : Strategy) (c : Circuit) (S : Streams) (x : OpeningDraw) : Bool :=
  binPcsVerifyAt bin192 plan [evaluation c S] (some (bankClaim c S)) (fun _ => sentLane c S)
    P.round P.final (finalEvalM (F := bin192) c.sh.final) (weight c S) (P.queryOk c S)
    x.1.1 x.1.2 x.2.1 x.2.2

open Dsig.ConcreteSecurity (Frac words)

noncomputable def drawSpace : List OpeningDraw :=
  let pairs := coinPairs bin192.elems bin192.elems
  coinPairs pairs (coinPairs (Twist.tuples pairs plan.wordVars) (words plan.numFibers plan.queries))

private theorem pair_mem {A B : Type} {l : List A} {r : List B} {x : A} {y : B}
    (hx : x ∈ l) (hy : y ∈ r) : (x,y) ∈ coinPairs l r :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

private theorem tuple_mem (xs : List (E × E)) :
    xs ∈ Twist.tuples (coinPairs bin192.elems bin192.elems) xs.length := by
  induction xs with
  | nil => exact List.mem_singleton_self _
  | cons x xs ih =>
    rw [List.length_cons, Twist.tuples]
    exact List.mem_flatMap.mpr ⟨x, pair_mem (bin192.mem_elems _) (bin192.mem_elems _),
      List.mem_map.mpr ⟨xs, ih, rfl⟩⟩

private theorem indices_mem {n : Nat} (xs : List Nat) (h : ∀ x ∈ xs, x < n) :
    xs ∈ words n xs.length := by
  induction xs with
  | nil => exact List.mem_singleton_self _
  | cons x xs ih =>
    rw [List.length_cons, words]
    exact List.mem_flatMap.mpr ⟨x, List.mem_range.mpr (h x List.mem_cons_self),
      List.mem_map.mpr ⟨xs, ih fun j hj => h j (List.mem_cons_of_mem _ hj), rfl⟩⟩

theorem Registered.observed_mem (reg : Registered D c child) (hv : HidingVerified c plan stmt S) :
    observed c S ∈ drawSpace.filter ((replay c S).accepts c S) := by
  obtain ⟨n, l, _, _, qs⟩ := reg.canopy hv
  refine List.mem_filter.mpr ⟨pair_mem (pair_mem (bin192.mem_elems _) (bin192.mem_elems _))
    (pair_mem ?_ ?_), hv.pcs⟩
  · have h := tuple_mem (affineCoins c S)
    rw [l] at h
    exact h
  · have h := indices_mem (places c S) (n := 16384) fun j hj => (qs j hj).1
    rw [n] at h
    exact h

def References (c : Circuit) (S : Streams) (ms : List (BinPcsMember bin192)) : Prop :=
  ∀ m ∈ ms, m.Honest plan [evaluation c S] (some (bankClaim c S))
    (finalEvalM (F := bin192) c.sh.final) (weight c S)

/-- Actual membership is for the observed tape. The count quantifies
over strategies, so it can also be applied to a separately supplied
prefix strategy. No independence of Fiat–Shamir draws is inferred. -/
def OpeningCount (c : Circuit) (S : Streams) : Prop :=
  observed c S ∈ drawSpace.filter ((replay c S).accepts c S) ∧
    ∀ ms : List (BinPcsMember bin192),
      (∃ m ∈ ms, Opens c S m.wTable) ∨
      ((∀ m ∈ ms, OpeningFault c S m.wTable) ∧
        ∀ (P : Strategy) (collision : Prop), References c S ms →
          (∀ η α, CWYZ26_AffineBaseFoldSound bin192 plan (P.queryOk c S η α)
            (ms.map BinPcsMember.trueFinal) collision) → ¬ collision →
          Frac.ofDiv (drawSpace.filter (P.accepts c S)).length drawSpace.length ≤
            binPcsSoundnessError 192 plan ms.length 2)

theorem Registered.opening_count (reg : Registered D c child) (hv : HidingVerified c plan stmt S) :
    OpeningCount c S := by
  refine ⟨reg.observed_mem hv, fun ms => Classical.or_iff_not_imp_left.mpr fun noneOpen => ?_⟩
  refine ⟨fun m hm => (reg.opening_or_fault hv m.wTable).resolve_left
    (fun op => noneOpen ⟨m,hm,op⟩), ?_⟩
  intro P collision refs query no
  have bad (m : BinPcsMember bin192) (hm : m ∈ ms) :
      (∃ cl ∈ [evaluation c S], ¬ cl.Holds (committedBitTable m.wTable)) ∨
      ∃ w ∈ some (bankClaim c S), w.2 ≠ wordTrue m.wTable w.1 := by
    by_cases h : (evaluation c S).Holds (committedBitTable m.wTable)
    · exact .inr ⟨_, rfl, fun e => noneOpen ⟨m,hm,e.symm,h⟩⟩
    · exact .inl ⟨_, List.mem_cons_self, h⟩
  exact binPcs_opening_sound bin192 plan [evaluation c S] (some (bankClaim c S))
    (by intro x hx; rw [List.mem_singleton.mp hx]; exact reg.width S)
    (fun _ => sentLane c S) P.round P.final (finalEvalM (F := bin192) c.sh.final) (weight c S)
    (P.queryOk c S) collision ms refs query bad no


section Reorder

open Dsig.Category (mle)
open Dsig.Spine.ClaimBatch (mle_add_fn mle_mul_left_fn mle_sub_fn mle_eq_twist)

private theorem commute_mle {F : Type} [LawfulIntegralDomain F] (u v : List F)
    (f : List Bool → List Bool → F) :
    mle u (fun a => mle v (f a)) = mle v (fun b => mle u (fun a => f a b)) := by
  induction u generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [mle, mle_add_fn, mle_mul_left_fn, mle_sub_fn,
      ih (fun a => f (false :: a)), ih (fun a => f (true :: a))]

private theorem code_parts {α : Type} {l m h : List α}
    (a : l.length = 6) (b : m.length = 9) (d : h.length = 6) :
    codePointL 6 (l ++ m ++ h) = l ++ h ++ m := by
  have k : (l ++ m).length = 15 := by simp [a,b]
  have p : (l ++ m ++ h).length = 21 := by simp [a,b,d]
  unfold codePointL
  rw [p, show 21 - 6 = 15 from rfl, show 15 - 6 = 9 from rfl,
    ← k, List.drop_left, List.append_assoc l m h, ← a, List.take_left, List.drop_left, ← b,
    List.take_left]

/-- Undo the code order on the table, preserving the six bit lanes.
The two word axes have nine and six coordinates respectively. -/
theorem code_mle (z : List E) (n : z.length = 21) (f : List Bool → E) :
    mle (codePointL 6 z) f = mle z (fun x => f (codePointL 6 x)) := by
  let l := z.take 6
  let m := (z.drop 6).take 9
  let h := (z.drop 6).drop 9
  have a : l.length = 6 := by simp [l,n]
  have b : m.length = 9 := by simp [m,n]
  have d : h.length = 6 := by simp [h,n]
  have split : z = l ++ m ++ h := by
    rw [List.append_assoc]
    simp only [l,m,h,List.take_append_drop]
  rw [split, code_parts a b d, List.append_assoc, List.append_assoc,
    mle_append_split, mle_append_split l (m ++ h)]
  apply mle_congr_len
  intro low hl
  rw [mle_append_split, mle_append_split m h, commute_mle h m]
  apply mle_congr_len
  intro mid hm
  apply mle_congr_len
  intro high hh
  simpa only [List.append_assoc] using congrArg f (code_parts (hl.trans a) (hm.trans b) (hh.trans d)).symm

theorem Registered.closing_value (reg : Registered D c child) {S : Streams} {t : TableWords}
    (op : Opens c S t) :
    let R := circuitRunAt c
    Twist.mle (fun i => committedBitTable t (codePointL 6 (lsbBits R.nc i))) (R.point S) =
      R.value S c.wiring := by
  let R := circuitRunAt c
  have n : (R.point S).length = 21 := by
    simp [R, TransparentHidingSpec.RunAt.point, circuitRunAt, TransparentHidingSpec.runAt, reg.shape, opening]
  have val : mle (codePointL 6 (R.point S)) (committedBitTable t) = R.value S c.wiring := by
    have first : c.sh.folds.headD 0 = 6 := by rw [reg.shape]; rfl
    rw [← first]
    exact op.2
  have len : (R.point S).length = R.nc := by simp [TransparentHidingSpec.RunAt.point]
  rw [code_mle _ n, mle_eq_twist, len] at val
  exact val

end Reorder

#tooth out_of_range :
    ∀ {c : Circuit} {S : Streams}, Canopy c S → ∀ q ∈ places c S, 16384 ≤ q → False := by
  intro c S ok q hq bad
  exact Nat.not_lt_of_ge bad (ok.2.2.2.2 q hq).1

#assert_std_axioms Registered.canopy Registered.width Registered.dispute Registered.switch_count
  affine_verified Registered.opening_or_fault Registered.observed_mem Registered.opening_count out_of_range
  code_mle Registered.closing_value

end PanZk.Zkvm.BankedSpendReceiver
