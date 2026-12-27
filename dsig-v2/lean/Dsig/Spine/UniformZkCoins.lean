import Dsig.Spine.UniformZkByteVerify
import Dsig.Spine.OpeningIop
import Dsig.ConcreteSecurity.TargetSum
import Dsig.Piop.PiopSoundGkr

/-!
# Which coins a ZKU1 replay actually draws

The public-coin experiment counts two fields at every round. The wire
draws only the first field in tail rounds. Treating the other field as
a point mass at zero would charge a factor 2^320 per tail round in a
comparison of fiber sizes. Instead, give each run all completions. The
query, both terminal evaluations and the claim are invariant under this
completion. The emitted grinding word is a UInt64.
-/

namespace Dsig.Spine.UniformZkCoins

set_option autoImplicit false

open Dsig.BinField Dsig.Piop Dsig.Piop.CommRingOps
open Dsig.Emit.Duplex (Permutation)
open Dsig.Spine.BinPcsVerify Dsig.Spine.UniformZkByteVerify
open Dsig.Spine.UniformZkVerifySound (QueryRelation Zku1OpenCoin zku1CoinSpace powWithQuery)
open Dsig.ConcreteSecurity (words mem_words)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

def completePairs : Nat → List (E × E) → List E → List (E × E)
  | _, [], _ => []
  | k + 1, x :: xs, ys => x :: completePairs k xs ys
  | 0, x :: xs, ys => (x.1, ys.headD zero) :: completePairs 0 xs ys.tail

theorem fst_complete (n : Nat) (xs : List (E × E)) (ys : List E) :
    (completePairs n xs ys).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing n ys with
  | nil => simp [completePairs]
  | cons x xs ih => cases n <;> simp only [completePairs, List.map_cons, ih]

theorem length_complete (n : Nat) (xs : List (E × E)) (ys : List E) :
    (completePairs n xs ys).length = xs.length := by
  simpa using congrArg List.length (fst_complete n xs ys)

theorem take_complete (n : Nat) (xs : List (E × E)) (ys : List E) :
    (completePairs n xs ys).take n = xs.take n := by
  induction xs generalizing n with
  | nil => simp [completePairs]
  | cons x xs ih => cases n <;> simp [completePairs, ih]

theorem claim_complete (pf : Proof) (tf : Nat) (xs : List (E × E)) (ys : List E)
    (i : Nat) (c : E) :
    claimGo pf tf i c (completePairs (tf - i) xs ys) = claimGo pf tf i c xs := by
  induction xs generalizing ys i c with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : i < tf
    · rw [show tf - i = tf - (i+1) + 1 by omega, completePairs, claimGo, claimGo, ih]
    · rw [show tf - i = 0 by omega, completePairs, claimGo, claimGo]
      simp only [affNext, h, decide_false, Bool.false_eq_true, ↓reduceIte]
      have e := ih ys.tail (i+1)
      rw [show tf - (i+1) = 0 by omega] at e
      exact e _

def completeOpen (r : Row) (c : Zku1OpenCoin) (ys : List E) : Zku1OpenCoin :=
  (c.1, c.2.1, completePairs (totalFolds r) c.2.2.1 ys, c.2.2.2)

/-- True for the folded bank word as well as the bit claims, and for any
query relation. Only the actual fold prefix is passed to that relation. -/
theorem pow_complete (r : Row) (query : QueryRelation) (claims : List (Claim E)) (pf : Proof)
    (wc : Option (WordClaimOn E)) (wEval : E → E → List E → E)
    (c : Zku1OpenCoin) (ys : List E) :
    powWithQuery r query claims pf wc wEval (completeOpen r c ys) =
      powWithQuery r query claims pf wc wEval c := by
  let sig := withWord claims.length c.2.1.1 (sigmaOf pf claims.length c.2.1.1 c.2.1.2)
    (wc.map Prod.snd)
  have run (rs : List (E × E)) :
      affRun (ringPOf r claims (wc.map Prod.snd) pf c.2.1.1 c.2.1.2) (totalFolds r) [] sig rs =
        some (claimGo pf (totalFolds r) 0 sig rs) := affRun_claimGo pf (totalFolds r) sig rs []
  have eq := claim_complete pf (totalFolds r) c.2.2.1 ys 0 sig
  rw [Nat.sub_zero] at eq
  apply Bool.eq_iff_iff.mpr
  simp only [powWithQuery, completeOpen, binPcsVerifyAt, Bool.and_eq_true, decide_eq_true_eq,
    show r.shape.totalFolds = totalFolds r from rfl]
  rw [← sigmaOf_eq pf claims.length c.2.1.1 c.2.1.2,
    take_complete (totalFolds r) c.2.2.1 ys, fst_complete (totalFolds r) c.2.2.1 ys]
  unfold sig at run eq
  rw [run (completePairs (totalFolds r) c.2.2.1 ys), run c.2.2.1, eq]

private theorem sample_mem [Permutation] (bits : Nat) (n : Nat) (t : Transcript) :
    (sampleQueries bits n t).1 ∈ words (2 ^ bits) n := by
  induction n generalizing t with
  | zero => simp [sampleQueries, words]
  | succ n ih =>
    have lt : (t.challengeIndex bits).1 < 2 ^ bits := by
      simp only [Transcript.challengeIndex]
      split
      · exact Nat.two_pow_pos _
      · exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have tail := ih (t.challengeIndex bits).2
    rw [sampleQueries]
    simp only [words, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨_, lt, _, tail, rfl⟩

private theorem words_of_bound [Permutation] (ms : MerkleSuite) (r : Row) (pf : Proof)
    (t : Transcript) :
    (coinsBound ms r pf t).powWord < 2 ^ 64 ∧
    (coinsBound ms r pf t).qIdx ∈ words r.shape.numFibers r.queries := by
  unfold coinsBound coinsFrom
  dsimp only
  exact ⟨UInt64.toNat_lt _, sample_mem _ _ _⟩

private theorem pair_mem {A B : Type} {X : List A} {Y : List B} {a : A} {b : B}
    (ha : a ∈ X) (hb : b ∈ Y) : (a, b) ∈ coinPairs X Y :=
  List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

private theorem tuple_mem (xs : List E) (n : Nat) (h : xs.length = n) :
    xs ∈ Twist.tuples BinExt320.elems n :=
  (Verifier.mem_tuples_iff _ _ _).mpr ⟨h, fun x _ => BinExt320.mem_elems x⟩

def grindCount (r : Row) : Nat := 2 ^ (64 - r.powBits)

/-- Every recorded pair of statement and opening coins lies in the comparison
space. The tail fill need not itself be supplied by the transcript. -/
theorem joint_mem [Permutation] (v : Zku1Verified) (rowVars : Nat) (bank : Nat → E)
    (shape : v.plan.row.shapeOk = true)
    (replay : ReplayChecks v.wire v.replay rowVars bank) (ys : List E) :
    (v.replay.coin, completeOpen v.plan.row
      (openingCoin v.plan.row v.wire.opening.pcs v.tPcs) ys) ∈
      zku1CoinSpace v.plan.row (grindCount v.plan.row) rowVars 0 0 := by
  let r := v.plan.row
  have hshape : r.shapeOk = true := shape
  unfold Row.shapeOk at hshape
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hpow : grindCount r * 2 ^ r.powBits = 2 ^ 64 := by
    rw [grindCount, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  let ms := MerkleSuite.turboShake r.target.digestBytes
  obtain ⟨hw, hq⟩ := words_of_bound ms r v.wire.opening.pcs v.tPcs
  have hnil := tuple_mem [] 0 rfl
  have h0 := pair_mem hnil hnil
  refine pair_mem (pair_mem (BinExt320.mem_elems _) (pair_mem
    (pair_mem (tuple_mem _ _ (replay.2.2.2.trans (Nat.add_comm ..)))
      (tuple_mem _ _ (replay.2.2.1.trans (Nat.add_comm ..)))) (pair_mem h0 h0)))
    (pair_mem (List.mem_range.mpr ?_) (pair_mem
      (pair_mem (BinExt320.mem_elems _) (BinExt320.mem_elems _)) (pair_mem ?_ hq)))
  · rw [hpow]; exact hw
  · apply (Verifier.mem_tuples_iff _ _ _).mpr
    refine ⟨?_, fun x _ => pair_mem (BinExt320.mem_elems x.1) (BinExt320.mem_elems x.2)⟩
    rw [length_complete]
    exact (OpeningIop.length_coinsBound_rs ms r v.wire.opening.pcs v.tPcs).trans hshape.1.1.2

#assert_std_axioms claim_complete pow_complete joint_mem
end Dsig.Spine.UniformZkCoins
