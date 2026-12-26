-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningPermutation
import Dsig.Spine.OpeningExtractHonest

/-!
# The field draws from a duplex block
Relate the byte-level `wordAt` and `Transcript.challengeExt` read by
the verifier to the lane projections counted in `field_count`.
-/
namespace Dsig.Spine.OpeningFs
open Dsig.Emit Dsig.Emit.Duplex Dsig.Spine.BinPcsVerify Dsig.Spine.OpeningIop
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.Piop CommRingOps
set_option autoImplicit false

private def packBytes (xs : List UInt8) : UInt64 :=
  xs.foldr (fun b acc => (acc <<< 8) ||| b.toUInt64) 0

private theorem pack_bit (xs : List UInt8) (i : Nat) (hi : i < 64) (hlen : i / 8 < xs.length) :
    (packBytes xs).toNat.testBit i = xs[i / 8].toNat.testBit (i % 8) := by
  induction xs generalizing i with
  | nil => simp at hlen
  | cons b xs ih =>
    change ((packBytes xs <<< 8) ||| b.toUInt64).toNat.testBit i = _
    rw [UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    have h8 : (8 : UInt64).toNat % 64 = 8 := rfl
    by_cases low : i < 8
    · simp [hi, show ¬ i ≥ 8 by omega, Nat.div_eq_of_lt low, Nat.mod_eq_of_lt low]
    · have ge : 8 ≤ i := by omega
      have hb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt
        (Nat.pow_le_pow_right (by decide : 0 < 2) ge))
      rw [h8, hb, decide_eq_true hi, decide_eq_true ge, Bool.true_and, Bool.true_and,
        Bool.or_false, ih (i-8) (by omega) (by rw [List.length_cons] at hlen; omega)]
      simp only [show i / 8 = (i-8) / 8 + 1 by omega, List.getElem_cons_succ,
        show (i-8) % 8 = i % 8 by omega]

/-- All seventeen word positions use little-endian lanes. -/
theorem wordAt_output_lane (s : KeccakState) (i : Nat) (hi : i < 17) :
    wordAt (output s) i = getLaneKs s i := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < 64
  · let xs := ((output s).drop (8*i)).take 8
    have hl : j / 8 < xs.length := by
      unfold xs
      rw [List.length_take, List.length_drop, OpeningExtractHonest.length_output]
      omega
    change (packBytes xs).toNat.testBit j = _
    rw [pack_bit xs j h hl]
    have he : xs[j / 8] = stateByte s (8*i + j / 8) := by
      simp only [xs, OpeningExtractHonest.output_eq, List.getElem_take, List.getElem_drop,
        List.getElem_map, List.getElem_range]
      rfl
    rw [he, stateByte_testBit _ _ _ (by omega), show 8 * (8*i + j/8) + j%8 = 64*i+j by omega]
    unfold stateBit
    rw [show (64*i+j)/64 = i by omega, show (64*i+j)%64 = j by omega]
    rfl
  · have high (v : UInt64) : v.toNat.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [high, high]

def atPos (d : Duplex) (i : Nat) : Transcript :=
  .duplex { d with squeezing := true, pos := i }

private theorem read_at [Permutation] (d : Duplex) (i : Nat) (hi : i < 17) :
    (atPos d i).drawWord = ((getLaneKs d.st i).toNat, atPos d (i+1)) := by
  simp only [atPos, Transcript.drawWord, Transcript.drawWord64, draw, drawCall,
    Bool.not_true, Bool.false_eq_true, rateWords, show i ≠ 17 by omega, ↓reduceIte,
    wordAt_output_lane d.st i hi]

theorem challenge_at [Permutation] (d : Duplex) (i : Nat) (hi : i + 5 ≤ 17) :
    (atPos d i).challengeExt = (fieldAt d.st i, atPos d (i + 5)) := by
  simp only [Transcript.challengeExt, read_at d i (by omega), read_at d (i+1) (by omega),
    read_at d (i+1+1) (by omega), read_at d (i+1+1+1) (by omega),
    read_at d (i+1+1+1+1) (by omega)] <;> rfl

/-- The first draw from an absorbing transcript calls the permutation once.
The next nine words come from the same state. -/
theorem pair_draw [Permutation] (d : Duplex) (hs : d.squeezing = false) :
    let t := Transcript.duplex d
    let s := call d.st d.pending
    (t.challengeExt.1, t.challengeExt.2.challengeExt.1) = (fieldAt s 0, fieldAt s 5) := by
  let e := d.doCall d.pending
  have first : (Transcript.duplex d).drawWord = ((getLaneKs e.st 0).toNat, atPos { e with pending := [] } 1) := by
    simp only [Transcript.drawWord, Transcript.drawWord64, draw, drawCall, hs, Bool.not_false,
      ↓reduceIte, wordAt_output_lane _ 0 (by decide)]
    rfl
  have ext : (Transcript.duplex d).challengeExt =
      (fieldAt e.st 0, atPos { e with pending := [] } 5) := by
    let b := { e with pending := [] }
    have eq : (Transcript.duplex d).drawWord = (atPos b 0).drawWord :=
      first.trans (read_at b 0 (by decide)).symm
    have five := challenge_at b 0 (by decide)
    unfold Transcript.challengeExt at five ⊢
    rw [eq]
    exact five
  dsimp only
  rw [ext]
  simp only [challenge_at _ 5 (by decide)]
  rfl

/-- The counted projection is exactly the verifier's pair at round zero. -/
theorem ring_draw [Permutation] (r : Row) (d : Duplex) (hs : d.squeezing = false) :
    let t := Transcript.duplex d
    OpCoin.pair (t.challengeExt.1, t.challengeExt.2.challengeExt.1) =
      fieldCoin r 0 (call d.st d.pending) := by
  dsimp only
  rw [pair_draw d hs]
  simp [fieldCoin]

#assert_std_axioms wordAt_output_lane challenge_at pair_draw ring_draw
end Dsig.Spine.OpeningFs
