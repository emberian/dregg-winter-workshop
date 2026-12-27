-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.DuplexStream
import Dsig.Spine.OpeningQueryCoins

/-!
# What the nonce draw and the subsequent query indices read

An absorbing transcript closes the pending block for the nonce word.
After sixteen indices it refills by permuting the empty padded block.
The equality holds for the verifier's `sampleQueries` at every length.
-/

namespace Dsig.Spine.OpeningFs.Query
open Dsig.Emit Dsig.Emit.Duplex Dsig.Spine.FiatShamir Dsig.Spine.OpeningIop
open Dsig.Spine.BinPcsVerify
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
set_option autoImplicit false

def input (d : Duplex) : KeccakState :=
  let (s, pos) := absorbByteList (wordsBytes d.pending) d.st 0
  xorByteKs (xorByteKs s pos domain) (keccakRate - 1) 0x80

def terminal (r : Row) (p : KeccakState → KeccakState) (x : KeccakState) : OpCoin :=
  coin r (Lazy.stream Lazy.padEmpty p (blocks r.queries) x)

private def unread (p : KeccakState → KeccakState) (s : KeccakState) (i k : Nat) :=
  (lanes 0 17 s).drop i ++ rates (Lazy.stream Lazy.padEmpty p k (Lazy.padEmpty s))

private theorem pop (s : KeccakState) (i : Nat) (hi : i < 17) :
    (lanes 0 17 s).drop i = (getLaneKs s i).toNat :: (lanes 0 17 s).drop (i+1) := by
  rw [List.drop_eq_getElem_cons (show i < (lanes 0 17 s).length by simpa [lanes])]
  simp only [lanes, List.getElem_map, List.getElem_range, Nat.zero_add]

private theorem next_word [H : Permutation] (d : Duplex) (i k : Nat)
    (hi : i ≤ 17) (more : i < 17 + 17*k) :
    ∃ (w : Nat) (e : Duplex) (j h : Nat),
      (atPos d i).drawWord = (w, atPos e j) ∧
      unread H.perm d.st i k = w :: unread H.perm e.st j h ∧
      j ≤ 17 ∧ 17 + 17*h - j + 1 = 17 + 17*k - i := by
  by_cases lt : i < 17
  · refine ⟨(getLaneKs d.st i).toNat, d, i+1, k, ?_, ?_, by omega, by omega⟩
    · simp only [atPos, Transcript.drawWord, Transcript.drawWord64, draw, drawCall,
        Bool.not_true, Bool.false_eq_true, rateWords, show i ≠ 17 by omega, ↓reduceIte,
        wordAt_output_lane d.st i lt]
    · rw [unread, pop _ i lt, List.cons_append]
      rfl
  have ei : i = 17 := by omega
  subst i
  cases k with
  | zero => omega
  | succ k =>
    let e := d.doCall []
    refine ⟨(getLaneKs e.st 0).toNat, e, 1, k, ?_, ?_, by decide, by omega⟩
    · simp only [atPos, Transcript.drawWord, Transcript.drawWord64, draw, drawCall,
        Bool.not_true, Bool.false_eq_true, rateWords, ↓reduceIte, wordAt_output_lane _ 0 (by decide)]
      rfl
    · rw [unread, List.drop_eq_nil_of_le (by simp [lanes]), List.nil_append, Lazy.stream]
      change lanes 0 17 e.st ++ rates (Lazy.stream Lazy.padEmpty H.perm k (Lazy.padEmpty e.st)) = _
      have hp := pop e.st 0 (by decide)
      rw [List.drop_zero] at hp
      rw [hp, List.cons_append]
      rfl

private theorem collect [H : Permutation] (b q : Nat) (d : Duplex) (i k : Nat)
    (hi : i ≤ 17) (fit : q + i ≤ 17 + 17*k) :
    (sampleQueries b q (atPos d i)).1 = indices q b (unread H.perm d.st i k) := by
  induction q generalizing d i k with
  | zero => simp [sampleQueries, indices]
  | succ q ih =>
    obtain ⟨w,e,j,h,hd,hu,hj,he⟩ := next_word d i k hi (by omega)
    have step : (atPos d i).challengeIndex b = (w % 2^b, atPos e j) := by
      simp only [Transcript.challengeIndex, hd]
      split
      · rename_i hz
        simp [hz, Nat.mod_one]
      · rfl
    have hh := ih e j h hj (by omega)
    simp only [sampleQueries, step, hh, hu, indices, List.take_succ_cons, List.map_cons]

/-- The actual grinding word and indices of the verifier, on every
permutation, with exactly `queries / 17 + 1` blocks. -/
theorem draw_terminal [H : Permutation] (r : Row) (d : Duplex) (hs : d.squeezing = false) :
    let (w, t) := (Transcript.duplex d).drawWord
    OpCoin.query w (sampleQueries (bits r) r.queries t).1 = terminal r H.perm (input d) := by
  let e := { d.doCall d.pending with pending := [] }
  have first : (Transcript.duplex d).drawWord = ((getLaneKs e.st 0).toNat, atPos e 1) := by
    simp only [Transcript.drawWord, Transcript.drawWord64, draw, drawCall, hs, Bool.not_false,
      ↓reduceIte, wordAt_output_lane _ 0 (by decide)]
    rfl
  have tail := collect (bits r) r.queries e 1 (r.queries / 17) (by decide) (by omega)
  have all : rates (Lazy.stream Lazy.padEmpty H.perm (blocks r.queries) (input d)) =
      (getLaneKs e.st 0).toNat :: unread H.perm e.st 1 (r.queries / 17) := by
    rw [blocks, Lazy.stream]
    change lanes 0 17 e.st ++ rates (Lazy.stream Lazy.padEmpty H.perm (r.queries / 17)
      (Lazy.padEmpty e.st)) = _
    have hp := pop e.st 0 (by decide)
    rw [List.drop_zero] at hp
    rw [hp, List.cons_append]
    rfl
  simp only [first, tail, terminal, coin, all, List.headD_cons, List.tail_cons]

/-- Absorbing the nonce puts a duplex into the required mode even if the
previous operation was a squeeze. -/
theorem nonce_terminal [H : Permutation] (r : Row) (d : Duplex) (nonce : Nat) :
    let (w, t) := ((Transcript.duplex d).absorbWord nonce).drawWord
    OpCoin.query w (sampleQueries (d0 r - r.folds.headD 0) r.queries t).1 =
      terminal r H.perm (input (absorb d (UInt64.ofNat nonce))) :=
  draw_terminal r _ (absorb_squeezing d _)

#assert_std_axioms draw_terminal nonce_terminal
end Dsig.Spine.OpeningFs.Query
