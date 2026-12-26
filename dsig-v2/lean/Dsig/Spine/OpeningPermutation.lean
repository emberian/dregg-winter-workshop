-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.LazyPermutation
import Dsig.Spine.OpeningFs
import Dsig.ConcreteSecurity.TargetSum

/-!
# Adaptive field-round flips in the opening's permutation game

At a fresh forward input, a parser of the prior log and input may name a
false opening, a dead prefix and a message. The first five (tail) or ten
(pair) lanes of the reply supply the field coins. Count all such flips
under `permFrac`, including strategies that also use inverse queries.

This prices the field-round term. The query round can span several blocks.
A full transform still needs to recover the indicated histories from the
duplex, account for the other exceptional calls and relate the extracted
oracles to the accepting transcript.
-/

namespace Dsig.Spine.OpeningFs
open Dsig.Emit Dsig.BinField Dsig.Piop CommRingOps Dsig.Crypto.RingSwitchSubfield
open Dsig.Spine Dsig.Spine.BinPcsVerify Dsig.Spine.FiatShamir Dsig.Spine.OpeningIop
open Dsig.ConcreteSecurity (Frac words mem_words length_words)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

set_option autoImplicit false
set_option exponentiation.threshold 2048

/-- The five limbs in `Transcript.challengeExt` order. -/
def fieldAt (s : KeccakState) (i : Nat) : BinExt320 :=
  BinExt320.ofWords (getLaneKs s i).toNat (getLaneKs s (i+1)).toNat
    (getLaneKs s (i+2)).toNat (getLaneKs s (i+3)).toNat (getLaneKs s (i+4)).toNat

private theorem of_limb_inj {x y : UInt64} (h : GF2_64.ofNat x.toNat = GF2_64.ofNat y.toNat) :
    x = y := by
  have he : x.toNat % 2^64 = y.toNat % 2^64 := congrArg GF2_64.val h
  rw [Nat.mod_eq_of_lt x.toNat_lt, Nat.mod_eq_of_lt y.toNat_lt] at he
  exact UInt64.toNat_inj.mp he

private theorem fieldAt_inj {s t : KeccakState} {i : Nat} (h : fieldAt s i = fieldAt t i)
    (j : Nat) (hj : i ≤ j) (hu : j < i + 5) : getLaneKs s j = getLaneKs t j := by
  have he := congrArg (fun a : BinExt320 => a.1) h
  simp only [fieldAt, BinExt320.ofWords, List.cons.injEq, and_true] at he
  rcases (show j = i ∨ j = i+1 ∨ j = i+2 ∨ j = i+3 ∨ j = i+4 by omega) with
    rfl | rfl | rfl | rfl | rfl
  · exact of_limb_inj he.1
  · exact of_limb_inj he.2.1
  · exact of_limb_inj he.2.2.1
  · exact of_limb_inj he.2.2.2.1
  · exact of_limb_inj he.2.2.2.2

def fieldCoin (r : Row) (i : Nat) (s : KeccakState) : OpCoin :=
  .pair (fieldAt s 0, if i ≤ totalFolds r then fieldAt s 5 else zero)

def lanesUsed (r : Row) (i : Nat) := if i ≤ totalFolds r then 10 else 5

def remainingLanes (k : Nat) (s : KeccakState) :=
  (List.range (25-k)).map fun j => (getLaneKs s (k+j)).toNat

private theorem split_inj (r : Row) (i : Nat) {s t : KeccakState}
    (h : (fieldCoin r i s, remainingLanes (lanesUsed r i) s) = (fieldCoin r i t, remainingLanes (lanesUsed r i) t)) :
    s = t := by
  have hc := Prod.mk.inj (OpCoin.pair.inj (Prod.mk.inj h).1)
  have ht := (Prod.mk.inj h).2
  apply state_ext
  intro n hn
  unfold stateBit
  suffices he : getLaneKs s (n / 64) = getLaneKs t (n / 64) by rw [he]
  by_cases low : n / 64 < 5
  · exact fieldAt_inj hc.1 _ (Nat.zero_le _) low
  by_cases hi : n / 64 < lanesUsed r i
  · have hp : i ≤ totalFolds r := by unfold lanesUsed at hi; split at hi <;> omega
    have he := hc.2
    simp only [hp, ↓reduceIte, lanesUsed] at he hi
    exact fieldAt_inj he _ (by omega) hi
  let j := n / 64 - lanesUsed r i
  have hj : j < 25 - lanesUsed r i := by unfold j; omega
  have eq := congrArg (fun xs : List Nat => xs[j]?) ht
  have idx : lanesUsed r i + j = n / 64 := by unfold j; omega
  simp only [remainingLanes, List.getElem?_map, List.getElem?_eq_getElem
    (show j < (List.range (25 - lanesUsed r i)).length by simpa), List.getElem_range, Option.map_some,
    Option.some.injEq, idx] at eq
  exact UInt64.toNat_inj.mp eq

private theorem field_mem (r : Row) (i : Nat) (hi : i ≤ wordVars r) (s : KeccakState) :
    fieldCoin r i s ∈ coinSet r i := by
  unfold coinSet fieldCoin
  split
  · exact List.mem_map.mpr ⟨(fieldAt s 0, fieldAt s 5), List.mem_flatMap.mpr
      ⟨fieldAt s 0, BinExt320.mem_elems _, List.mem_map.mpr ⟨fieldAt s 5, BinExt320.mem_elems _, rfl⟩⟩, rfl⟩
  · exact List.mem_map.mpr ⟨fieldAt s 0, BinExt320.mem_elems _, rfl⟩

private theorem rest_card (r : Row) (i : Nat) (hi : i ≤ wordVars r) :
    (coinSet r i).length * (words (2^64) (25 - lanesUsed r i)).length = 2^1600 := by
  -- Keep the field enumeration opaque to definitional equality.
  have size (xs : List BinExt320) (hx : xs.length = 2^320) (last : List OpCoin) :
      (if i ≤ totalFolds r then (coinPairs xs xs).map OpCoin.pair
       else if i ≤ wordVars r then xs.map fun a => OpCoin.pair (a, zero)
       else last).length * (2^64) ^ (25 - lanesUsed r i) = 2^1600 := by
    unfold lanesUsed
    by_cases h : i ≤ totalFolds r
    · simp only [h, ↓reduceIte, List.length_map, length_coinPairs, hx]
    · simp only [h, hi, ↓reduceIte, List.length_map, hx]
  rw [length_words]
  unfold coinSet
  exact size BinExt320.elems BinExt320.length_elems _

/-- Inject the tested states into the good field coins paired with the
unread lanes. No independence of previously exposed replies is assumed. -/
theorem field_count (r : Row) (i : Nat) (hi : i ≤ wordVars r) (f : OpCoin → Bool) :
    allStates.countP (fun s => f (fieldCoin r i s)) ≤
      ((coinSet r i).filter f).length * (words (2^64) (25 - lanesUsed r i)).length := by
  let g := fun s => (fieldCoin r i s, remainingLanes (lanesUsed r i) s)
  let xs := allStates.filter fun s => f (fieldCoin r i s)
  have nd : xs.Nodup := allStates_nodup.filter _
  have inj : (xs.map g).Nodup := nd.map _ fun _ _ ne he => ne (split_inj r i he)
  rw [List.countP_eq_length_filter, ← length_coinPairs, ← List.length_map (f := g)]
  apply inj.length_le_of_subset
  intro p hp
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
  refine List.mem_flatMap.mpr ⟨fieldCoin r i s,
    List.mem_filter.mpr ⟨field_mem r i hi s, (List.mem_filter.mp hs).2⟩,
    List.mem_map.mpr ⟨remainingLanes (lanesUsed r i) s, mem_words.mpr ⟨by simp [remainingLanes], ?_⟩, rfl⟩⟩
  intro v hv
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
  exact UInt64.toNat_lt _

/-- Round zero reads two field elements. Two states
with identical remaining lanes are distinguished by their pair. -/
theorem field_pair_zero (r : Row) (s t : KeccakState) (h : remainingLanes 10 s = remainingLanes 10 t) :
    fieldCoin r 0 s = fieldCoin r 0 t ↔ s = t := by
  refine ⟨fun he => split_inj r 0 (Prod.ext he ?_), fun e => e ▸ rfl⟩
  simpa [lanesUsed] using h

structure FieldTrial where
  x0 : Nat → GF2_64
  claims : List (Claim E)
  pref : OpTx
  msg : OpMsg

abbrev StateFn := (Nat → GF2_64) → List (Claim E) → OpTx → Bool

/-- A route is fixed by the previous edges and the next forward input. -/
abbrev Route := Lazy.Log → KeccakState → Option FieldTrial

open Classical in
noncomputable def fieldTest (r : Row) (St : StateFn) (route : Route) : Lazy.Test :=
  fun l b x s => if b then false else
    match route l x with
    | none => false
    | some t =>
      if FalseFor r t.x0 t.claims ∧ t.pref.length ≤ wordVars r ∧ St t.x0 t.claims t.pref = false then
        St t.x0 t.claims (t.pref ++ [(t.msg, fieldCoin r t.pref.length s)])
      else false

private theorem le_maxErr_at (err : Nat → Frac) {i n : Nat} (hi : i < n) :
    err i ≤ maxErr err n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [maxErr]
    have h := (Dsig.Tactics.SoundnessBound.Frac.max_le_iff.mp
      (Frac.le_refl (Frac.max (maxErr err n) (err n))))
    by_cases he : i = n
    · exact he ▸ h.2
    · exact Frac.le_trans (ih (by omega)) h.1

theorem fieldTest_count (r : Row) (St : StateFn) (err : Nat → Frac)
    (hr : RbrPremises r St err) (route : Route) (l : Lazy.Log) (b : Bool) (x : KeccakState) :
    let e := maxErr err (openRounds r)
    allStates.countP (fieldTest r St route l b x) ≤ e.num * 2^1600 / e.den := by
  intro e
  unfold fieldTest
  cases b
  case true => simp
  cases h : route l x with
  | none => simp
  | some t =>
    by_cases ok : FalseFor r t.x0 t.claims ∧ t.pref.length ≤ wordVars r ∧
        St t.x0 t.claims t.pref = false
    · have hi : t.pref.length < openRounds r := by unfold openRounds; have := ok.2.1; omega
      let f := fun c => St t.x0 t.claims (t.pref ++ [(t.msg, c)])
      have bound := Frac.le_trans (hr.2.2 _ _ ok.1 t.pref hi ok.2.2 t.msg) (le_maxErr_at err hi)
      have card := rest_card r _ ok.2.1
      have pos := List.length_pos_of_mem (field_mem r _ ok.2.1 {})
      rw [Frac.ofDiv, dite_eq_left pos] at bound
      have raw : ((coinSet r t.pref.length).filter f).length * e.den ≤
          e.num * (coinSet r t.pref.length).length := bound
      simp only [ok, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.le_div_iff_mul_le e.pos]
      apply Nat.le_trans (Nat.mul_le_mul_right e.den (field_count r _ ok.2.1 f))
      rw [Nat.mul_right_comm, ← card, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ raw
    · simp [ok]

/-- Field-round flips over the actual eager permutations, with no
hypothesis about the distribution of the query log. -/
theorem field_flip_bound {α : Type} (r : Row) (St : StateFn) (err : Nat → Frac)
    (hr : RbrPremises r St err) (route : Route) (Q : Nat) (A : Strategy α) (ha : A.Within Q) :
    let e := maxErr err (openRounds r)
    permFrac (fun p pinv => Lazy.hit (fieldTest r St route) p pinv A [] = true) ≤
      Frac.ofDiv (Q * (e.num * 2^1600 / e.den + Q)) (2^1600) := by
  intro e
  exact Lazy.permFrac_hit _ _ Q (fun l b x _ _ => fieldTest_count r St err hr route l b x) A ha

#assert_std_axioms field_count field_pair_zero fieldTest_count field_flip_bound
end Dsig.Spine.OpeningFs
