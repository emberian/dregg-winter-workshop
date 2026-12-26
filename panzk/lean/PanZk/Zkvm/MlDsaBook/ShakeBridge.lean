-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsaBook.Sponge
import Dsig.Tooth
import PanZk.Bushel.PqSmartWalletDecoded
import PanZk.Bushel.PqQuorumWalletBook

/-!
# SHAKE128 / SHAKE256 bridge for `MlDsaBook.Sponge`

Connects `SpongeRuns` (word-level 24-round `Dsig.Compiler.SlabKeccak.keccakF` over 25 `BitVec 64`
lanes in `Heap`) to FIPS 202 `Dsig.Emit.MlDsa.shake128` and `Dsig.Emit.MlDsa.shake256` over byte
lists, via `PanZk.Keccak.Keccak256Slab.keccakFArray_bridge`.
-/

namespace PanZk.Zkvm.MlDsaBook

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SolanaSquared.Book (Word w64)
open PanZk.Keccak.Keccak256Slab (keccakFArray_bridge)
open Dsig.Compiler.SlabKeccak (stateBits keccakF keccakFRounds_congr)
open Dsig.Emit.MlDsa (ofBits laneBit ofBits_size laneBit_ofBits ofBits_congr ofBits_laneBit
  xorStep xorStep_size xorBytes xorBytes_eq xorBytes_size laneBit_xorStep stateByte
  stateByte_testBit zeroState shakePad chunks shakeAbsorb shakeSqueeze shake shake128 shake256)

set_option autoImplicit false

/-! ## Word / byte conversion -/

/-- Byte `k` (`0 ≤ k < 8`) of a little-endian 64-bit word. -/
def wordByte (w : Word) (k : Nat) : UInt8 := UInt8.ofNat (w.toNat >>> (8 * k))

/-- `len` little-endian bytes stored in the word array at cell `p` (8 bytes per word, 2 words per cell). -/
def arrBytes (mem : Heap) (p : Word) (len : Nat) : List UInt8 :=
  (List.range len).map fun i => wordByte (wd mem p (i / 8)) (i % 8)

theorem arrBytes_length (mem : Heap) (p : Word) (len : Nat) :
    (arrBytes mem p len).length = len := by
  simp [arrBytes]

theorem arrBytes_getD (mem : Heap) (p : Word) (len i : Nat) (hi : i < len) :
    (arrBytes mem p len).getD i 0 = wordByte (wd mem p (i / 8)) (i % 8) := by
  simp [arrBytes, List.getD_eq_getElem?_getD, hi]

theorem wordByte_testBit (w : Word) (k b : Nat) :
    (wordByte w k).toNat.testBit b = (decide (b < 8) && w.getLsbD (8 * k + b)) := by
  unfold wordByte
  rw [UInt8.toNat_ofNat', Nat.testBit_mod_two_pow]
  by_cases hb : b < 8
  · simp only [hb, decide_true, Bool.true_and, Nat.testBit_shiftRight, BitVec.testBit_toNat]
  · simp [hb]

theorem wordByte_zero (k : Nat) : wordByte 0#64 k = 0 := by
  simp [wordByte]

theorem uint8_eq_of_testBit {a b : UInt8} (h : ∀ k, k < 8 → a.toNat.testBit k = b.toNat.testBit k) :
    a = b := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 8
  · exact h k hk
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem eq_wordByte_iff (w : Word) (k : Nat) (b : UInt8) :
    b = wordByte w k ↔ ∀ i, i < 8 → b.toNat.testBit i = w.getLsbD (8 * k + i) := by
  constructor
  · intro h i hi
    rw [h, wordByte_testBit, decide_eq_true hi, Bool.true_and]
  · intro h
    apply uint8_eq_of_testBit
    intro i hi
    rw [h i hi, wordByte_testBit, decide_eq_true hi, Bool.true_and]

/-! ## Word state ↔ FIPS 202 `Array UInt64` state -/

/-- The 25-lane FIPS 202 state corresponding to 25 `BitVec 64` words. -/
def stateWords (s : Nat → Word) : Array UInt64 := ofBits (stateBits s)

theorem stateWords_size (s : Nat → Word) : (stateWords s).size = 25 := ofBits_size _

theorem stateWords_congr {s t : Nat → Word} (h : ∀ j, j < 25 → s j = t j) :
    stateWords s = stateWords t := by
  apply ofBits_congr
  intro n hn
  simp only [stateBits, h (n / 64) (by omega)]

theorem stateWords_zero : stateWords (fun _ => 0#64) = zeroState := by
  rw [← ofBits_laneBit zeroState (by decide)]
  apply ofBits_congr
  intro n hn
  simp only [stateBits, BitVec.getLsbD_zero, laneBit, zeroState]
  have hlt : n / 64 < 25 := by omega
  simp [Array.getD, hlt, Nat.zero_testBit]

theorem stateWords_keccakF (s : Nat → Word) :
    Dsig.Emit.MlDsa.keccakF (stateWords s) = stateWords (keccakF s) :=
  keccakFArray_bridge s

/-- `k` iterations of FIPS 202 `keccakF`. -/
def iterK : Nat → Array UInt64 → Array UInt64
  | 0, st => st
  | k + 1, st => iterK k (Dsig.Emit.MlDsa.keccakF st)

theorem iterK_succ_right : ∀ k st, iterK (k + 1) st = Dsig.Emit.MlDsa.keccakF (iterK k st)
  | 0, _ => rfl
  | k + 1, st => iterK_succ_right k (Dsig.Emit.MlDsa.keccakF st)

/-- Absorbing at bit level for any block up to 200 bytes (covers both SHAKE256 rate 136 and
SHAKE128 rate 168). -/
theorem laneBit_xorBytes_le200 (st : Array UInt64) (hs : st.size = 25) (bs : List UInt8)
    (hb : bs.length ≤ 200) (n : Nat) (hn : n < 1600) :
    laneBit (xorBytes st bs) n =
      (laneBit st n ^^ (decide (n / 8 < bs.length) && (bs.getD (n / 8) 0).toNat.testBit (n % 8))) := by
  have key : ∀ k, k ≤ bs.length →
      ((bs.take k).zipIdx.foldl xorStep st).size = 25 ∧
      laneBit ((bs.take k).zipIdx.foldl xorStep st) n =
        (laneBit st n ^^ (decide (n / 8 < k) && (bs.getD (n / 8) 0).toNat.testBit (n % 8))) := by
    intro k
    induction k with
    | zero => intro _; simp [hs]
    | succ k ih =>
      intro hk
      obtain ⟨hsz, hbit⟩ := ih (by omega)
      have hget : bs[k]? = some (bs.getD k 0) := by
        simp [List.getD, List.getElem?_eq_getElem (show k < bs.length by omega)]
      rw [List.take_add_one, hget, Option.toList_some, List.zipIdx_append, List.foldl_append]
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add,
        List.length_take, show min k bs.length = k by omega]
      refine ⟨by rw [xorStep_size, hsz], ?_⟩
      rw [laneBit_xorStep _ hsz _ _ (by omega) n hn, hbit]
      by_cases hnk : n / 8 = k
      · simp only [hnk, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.xor_false, decide_true,
          Bool.true_and, show k < k + 1 by omega]
      · by_cases hlt : n / 8 < k
        · simp only [hnk, decide_false, Bool.false_and, Bool.xor_false, hlt, decide_true,
            show n / 8 < k + 1 by omega]
        · simp only [hnk, decide_false, Bool.false_and, Bool.xor_false, hlt,
            show ¬ n / 8 < k + 1 by omega]
  have := (key bs.length (Nat.le_refl _)).2
  rw [List.take_length] at this
  rw [xorBytes_eq]
  exact this

theorem stateByte_stateWords (s : Nat → Word) (i : Nat) (hi : i < 200) :
    stateByte (stateWords s) i = wordByte (s (i / 8)) (i % 8) := by
  apply uint8_eq_of_testBit
  intro b hb
  rw [stateByte_testBit, wordByte_testBit, decide_eq_true hb, Bool.true_and, Bool.true_and,
    stateWords, laneBit_ofBits _ _ (by omega)]
  unfold stateBits
  rw [show (8 * i + b) / 64 = i / 8 by omega, show (8 * i + b) % 64 = 8 * (i % 8) + b by omega]

theorem xorBytes_stateWords (s : Nat → Word) (blk : List UInt8) (w : Nat → Word)
    (hlen : blk.length ≤ 200)
    (hw : ∀ i, i < 200 → (if i < blk.length then blk.getD i 0 else 0) = wordByte (w (i / 8)) (i % 8)) :
    xorBytes (stateWords s) blk = stateWords (fun j => s j ^^^ w j) := by
  rw [← ofBits_laneBit (xorBytes (stateWords s) blk) (by rw [xorBytes_size, stateWords_size])]
  apply ofBits_congr
  intro n hn
  rw [laneBit_xorBytes_le200 _ (stateWords_size s) blk hlen n hn, stateWords,
    laneBit_ofBits _ n hn]
  unfold stateBits
  rw [BitVec.getLsbD_xor]
  congr 1
  have hbyte := hw (n / 8) (by omega)
  have hb : n % 8 < 8 := Nat.mod_lt _ (by decide)
  have hbit := congrArg (fun x : UInt8 => x.toNat.testBit (n % 8)) hbyte
  rw [wordByte_testBit, decide_eq_true hb, Bool.true_and,
    show n / 8 / 8 = n / 64 by omega, show 8 * (n / 8 % 8) + n % 8 = n % 64 by omega] at hbit
  by_cases hlt : n / 8 < blk.length
  · simp only [hlt, ite_true, decide_true, Bool.true_and] at hbit ⊢
    exact hbit
  · simp only [hlt, ite_false, decide_false, Bool.false_and] at hbit ⊢
    simpa [Nat.zero_testBit] using hbit

/-! ## `shakeSqueeze` and `chunks` helpers -/

theorem shakeSqueeze_length (rate : Nat) (st : Array UInt64) :
    ∀ n, (shakeSqueeze rate st n).length = rate * n
  | 0 => by simp [shakeSqueeze]
  | n + 1 => by
    simp only [shakeSqueeze, List.length_append, List.length_map, List.length_range,
      shakeSqueeze_length rate _ n, Nat.mul_succ]
    omega

theorem shakeSqueeze_getD (rate : Nat) :
    ∀ (n : Nat) (st : Array UInt64) (k j : Nat), k < n → j < rate →
      (shakeSqueeze rate st n).getD (rate * k + j) 0 =
        stateByte (iterK k st) j
  | 0, _, _, _, hk, _ => absurd hk (by omega)
  | n + 1, st, 0, j, _, hj => by
    simp only [shakeSqueeze, Nat.mul_zero, Nat.zero_add, iterK]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hj])]
    simp [hj]
  | n + 1, st, k + 1, j, hk, hj => by
    simp only [shakeSqueeze]
    have hlen : ((List.range rate).map (stateByte st)).length = rate := by simp
    have hge : ((List.range rate).map (stateByte st)).length ≤ rate * (k + 1) + j := by
      rw [hlen, Nat.mul_succ]; omega
    have hsub : rate * (k + 1) + j - rate = rate * k + j := by
      rw [Nat.mul_succ]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hlen, hsub,
      ← List.getD_eq_getElem?_getD,
      shakeSqueeze_getD rate n (Dsig.Emit.MlDsa.keccakF st) k j (by omega) hj]
    rfl

theorem shake_getD (rate : Nat) (msg : List UInt8) (outLen k j : Nat)
    (hr : 0 < rate) (hj : j < rate) (hidx : rate * k + j < outLen) :
    (shake rate msg outLen).getD (rate * k + j) 0 =
      stateByte (iterK k (shakeAbsorb rate msg)) j := by
  unfold shake
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hidx, ← List.getD_eq_getElem?_getD]
  have hk : k < (outLen + rate - 1) / rate := by
    rw [Nat.lt_div_iff_mul_lt hr, Nat.mul_comm]
    omega
  exact shakeSqueeze_getD rate _ _ k j hk hj

theorem shakePad_length (rate : Nat) (msg : List UInt8) (hr : 0 < rate) :
    (shakePad rate msg).length = rate * (msg.length / rate + 1) := by
  unfold shakePad
  have hmod := Nat.mod_lt msg.length hr
  have hdiv := Nat.div_add_mod msg.length rate
  rw [Nat.mul_succ]
  dsimp only
  split
  · simp only [List.length_append, List.length_singleton]; omega
  · simp only [List.length_append, List.length_singleton, List.length_replicate]; omega

theorem chunks_length {α : Type} (n : Nat) (xs : List α) : (chunks n xs).length = xs.length / n := by
  simp [chunks]

theorem chunks_getElem {α : Type} (n : Nat) (xs : List α) (k : Nat) (hk : k < xs.length / n) :
    (chunks n xs)[k]'(by rw [chunks_length]; exact hk) = (xs.drop (n * k)).take n := by
  simp [chunks]

theorem foldl_chunks_take {α β : Type} (f : β → List α → β) (init : β) (n : Nat) (xs : List α) :
    ∀ k, k ≤ xs.length / n →
      ((chunks n xs).take (k + 1)).foldl f init =
        if k < xs.length / n then f (((chunks n xs).take k).foldl f init) ((xs.drop (n * k)).take n)
        else ((chunks n xs).take k).foldl f init := by
  intro k hk
  by_cases hlt : k < xs.length / n
  · have hlt' : k < (chunks n xs).length := by rw [chunks_length]; exact hlt
    rw [ite_eq_left hlt, List.take_add_one, List.getElem?_eq_getElem hlt', Option.toList_some,
      List.foldl_append, List.foldl_cons, List.foldl_nil, chunks_getElem n xs k hlt]
  · rw [ite_eq_right hlt]
    have hge : (chunks n xs).length ≤ k := by rw [chunks_length]; omega
    rw [List.take_of_length_le (by omega), List.take_of_length_le hge]

/-! ## Multi-block SHAKE256 absorption (`has = true`) -/

/-- Multi-block SHAKE256 via `SpongeRuns mem n zero p false true o`:
when the `17 * n` words at `p` equal `shakePad 136 msg` byte-for-byte, the `n`-th state equals
`shakeAbsorb 136 msg` and the last output block at `o + 11 * (n - 1)` holds `shake256 msg outLen`
for any `outLen ≤ 136`. -/
theorem spongeRuns_shake256_absorb {mem : Heap} {p o : Word} {n : Nat} (hn : 0 < n)
    (hrun : SpongeRuns mem n (fun _ => 0#64) p false true o)
    (msg : List UInt8) (hblks : msg.length / 136 + 1 = n)
    (hpad : ∀ i, i < 136 * n → (shakePad 136 msg).getD i 0 = wordByte (wd mem p (i / 8)) (i % 8)) :
    (∃ s : Nat → Nat → Word, (∀ i, i < 25 → s 0 i = 0#64) ∧
      (∀ k, k < n →
        (∀ i, i < 25 → s (k + 1) i = keccakF (fun j => s k j ^^^ blockAt mem p false true k j) i) ∧
        ∀ i, i < 21 → wd mem (o + w64 (11 * k)) i = s (k + 1) i) ∧
      stateWords (s n) = shakeAbsorb 136 msg) ∧
    ∀ outLen, outLen ≤ 136 →
      shake256 msg outLen = arrBytes mem (o + w64 (11 * (n - 1))) outLen := by
  obtain ⟨s, hs0, hsk⟩ := hrun
  have hplen : (shakePad 136 msg).length = 136 * n := by
    rw [shakePad_length 136 msg (by decide), hblks]
  have hdiv : (shakePad 136 msg).length / 136 = n := by rw [hplen]; omega
  have hinv : ∀ k, k ≤ n →
      stateWords (s k) = ((chunks 136 (shakePad 136 msg)).take k).foldl
        (fun st blk => Dsig.Emit.MlDsa.keccakF (xorBytes st blk)) zeroState := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.take_zero, List.foldl_nil]
      exact (stateWords_congr hs0).trans stateWords_zero
    | succ k ih =>
      intro hk
      have hlt : k < (shakePad 136 msg).length / 136 := by omega
      rw [foldl_chunks_take _ _ 136 _ k (by omega), ite_eq_left hlt, ← ih (by omega)]
      obtain ⟨hstep, _⟩ := hsk k (by omega)
      have hblkLen : (((shakePad 136 msg).drop (136 * k)).take 136).length = 136 := by
        simp only [List.length_take, List.length_drop, hplen]; omega
      have hxor : xorBytes (stateWords (s k)) (((shakePad 136 msg).drop (136 * k)).take 136) =
          stateWords (fun j => s k j ^^^ blockAt mem p false true k j) := by
        refine xorBytes_stateWords (s k) _ (fun j => blockAt mem p false true k j)
          (by rw [hblkLen]; omega) fun i hi => ?_
        rw [hblkLen]
        unfold blockAt
        by_cases h136 : i < 136
        · have hj17 : i / 8 < 17 := by omega
          simp only [h136, ite_true, hj17, decide_true, Bool.and_true, Bool.false_eq_true, ite_false,
            Nat.zero_add]
          rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h136, List.getElem?_drop,
            ← List.getD_eq_getElem?_getD, hpad (136 * k + i) (by omega),
            show (136 * k + i) / 8 = 17 * k + i / 8 by omega,
            show (136 * k + i) % 8 = i % 8 by omega]
        · have hj17 : ¬ (i / 8 < 17) := by omega
          simp only [h136, ite_false, hj17, decide_false, Bool.and_false, Bool.false_eq_true,
            wordByte_zero]
      rw [hxor, stateWords_keccakF]
      exact stateWords_congr hstep
  have habs : stateWords (s n) = shakeAbsorb 136 msg := by
    have h := hinv n (Nat.le_refl n)
    rw [List.take_of_length_le (by rw [chunks_length]; omega)] at h
    exact h
  refine ⟨⟨s, hs0, hsk, habs⟩, ?_⟩
  intro outLen hout
  have hlenS : (shake256 msg outLen).length = outLen := by
    unfold shake256 shake
    rw [List.length_take, shakeSqueeze_length]
    exact Nat.min_eq_left (by omega)
  apply List.ext_getElem (by rw [hlenS, arrBytes_length])
  intro i hi1 hi2
  rw [arrBytes_length] at hi2
  have hgetL : (shake256 msg outLen)[i]'hi1 = (shake256 msg outLen).getD i 0 := by
    simp [List.getD_eq_getElem?_getD, hi1]
  have hgetR : (arrBytes mem (o + w64 (11 * (n - 1))) outLen)[i]'(by rw [arrBytes_length]; exact hi2) =
      (arrBytes mem (o + w64 (11 * (n - 1))) outLen).getD i 0 := by
    simp [List.getD_eq_getElem?_getD, arrBytes_length, hi2]
  rw [hgetL, hgetR, arrBytes_getD _ _ _ _ hi2]
  have hsh := shake_getD 136 msg outLen 0 i (by decide) (by omega) (by omega)
  simp only [Nat.mul_zero, Nat.zero_add, iterK] at hsh
  change (shake 136 msg outLen).getD i 0 = _
  rw [hsh, ← habs, stateByte_stateWords (s n) i (by omega)]
  obtain ⟨_, houtK⟩ := hsk (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at houtK
  rw [houtK (i / 8) (by omega)]

/-- Even the last internal lane is fixed by absorption, outside the output prefix. -/
#tooth tooth_shake256_last_lane : ∀ {mem : Heap} {p o : Word} {n : Nat}, 0 < n →
    ∀ (msg : List UInt8), msg.length / 136 + 1 = n →
    (∀ i, i < 136 * n → (shakePad 136 msg).getD i 0 = wordByte (wd mem p (i / 8)) (i % 8)) →
    (∀ s : Nat → Nat → Word, (∀ i, i < 25 → s 0 i = 0#64) →
      (∀ k, k < n →
        (∀ i, i < 25 → s (k + 1) i = keccakF (fun j => s k j ^^^ blockAt mem p false true k j) i) ∧
        ∀ i, i < 21 → wd mem (o + w64 (11 * k)) i = s (k + 1) i) →
      (stateWords (s n))[24]? ≠ (shakeAbsorb 136 msg)[24]?) →
    ¬ SpongeRuns mem n (fun _ => 0#64) p false true o := by
  intro mem p o n hn msg hlen hpad hbad hrun
  obtain ⟨s, h0, hs, he⟩ := (spongeRuns_shake256_absorb hn hrun msg hlen hpad).1
  exact hbad s h0 hs (by rw [he])

/-! ## Single-block SHAKE128 / SHAKE256 absorption + multi-block squeeze (`has = false`) -/

/-- Single-block SHAKE (rate `136` or `168`) with `n` squeezed output blocks via
`SpongeRuns mem n st p false false o`: when `st` holds the single padded block of `msg`
(words `0 ..< rate/8`, zeros above), output block `k < n` at `o + 11 * k` holds bytes
`rate * k ..< rate * (k + 1)` of `shake rate msg (rate * n)`. -/
theorem spongeRuns_oneBlock_squeeze {mem : Heap} {p o : Word} {n rate : Nat} {st : Nat → Word}
    (hrate : rate = 136 ∨ rate = 168)
    (hrun : SpongeRuns mem n st p false false o)
    (msg : List UInt8) (hmsg : msg.length < rate)
    (hpad : ∀ i, i < 200 →
      (if i < rate then (shakePad rate msg).getD i 0 else 0) = wordByte (st (i / 8)) (i % 8)) :
    ∀ k j, k < n → j < rate →
      (shake rate msg (rate * n)).getD (rate * k + j) 0 =
        wordByte (wd mem (o + w64 (11 * k)) (j / 8)) (j % 8) := by
  have hrpos : 0 < rate := by rcases hrate with rfl | rfl <;> decide
  have hplen : (shakePad rate msg).length = rate := by
    rw [shakePad_length rate msg hrpos, Nat.div_eq_of_lt hmsg]; omega
  have hchunks : chunks rate (shakePad rate msg) = [shakePad rate msg] := by
    unfold chunks
    rw [hplen, Nat.div_self hrpos]
    change [(shakePad rate msg).drop (rate * 0) |>.take rate] = [shakePad rate msg]
    rw [Nat.mul_zero, List.drop_zero]
    exact congrArg (fun x => [x]) (List.take_of_length_le (by omega))
  have habs0 : xorBytes zeroState (shakePad rate msg) = stateWords st := by
    rw [← stateWords_zero]
    refine (xorBytes_stateWords (fun _ => 0#64) (shakePad rate msg) st (by omega) ?_).trans ?_
    · intro i hi; rw [hplen]; exact hpad i hi
    · exact stateWords_congr fun j _ => BitVec.zero_xor (x := st j)
  have habs : shakeAbsorb rate msg = Dsig.Emit.MlDsa.keccakF (stateWords st) := by
    simp only [shakeAbsorb, hchunks, List.foldl_cons, List.foldl_nil, habs0]
  obtain ⟨s, hs0, hsk⟩ := hrun
  have hstate : ∀ k, k < n →
      stateWords (s (k + 1)) = iterK k (shakeAbsorb rate msg) := by
    intro k
    induction k with
    | zero =>
      intro hk
      obtain ⟨hstep, _⟩ := hsk 0 hk
      simp only [iterK, habs, stateWords_keccakF]
      refine stateWords_congr fun i hi => ?_
      rw [hstep i hi]
      refine keccakFRounds_congr (fun j hj => ?_) 24 i hi
      simp [blockAt, hs0 j hj]
    | succ k ih =>
      intro hk
      obtain ⟨hstep, _⟩ := hsk (k + 1) hk
      rw [iterK_succ_right, ← ih (by omega), stateWords_keccakF]
      refine stateWords_congr fun i hi => ?_
      rw [hstep i hi]
      refine keccakFRounds_congr (fun j hj => ?_) 24 i hi
      simp [blockAt]
  intro k j hk hj
  have hidx : rate * k + j < rate * n := by
    have := Nat.mul_le_mul_left rate (show k + 1 ≤ n by omega)
    rw [Nat.mul_succ] at this; omega
  rw [shake_getD rate msg (rate * n) k j hrpos hj hidx, ← hstate k hk,
    stateByte_stateWords (s (k + 1)) j (by rcases hrate with rfl | rfl <;> omega)]
  obtain ⟨_, hout⟩ := hsk k hk
  rw [hout (j / 8) (by rcases hrate with rfl | rfl <;> omega)]

/-- Special case `n = 1` of `spongeRuns_oneBlock_squeeze`: `shake rate msg outLen = arrBytes mem o outLen`. -/
theorem spongeRuns_oneBlock_eq {mem : Heap} {p o : Word} {rate : Nat} {st : Nat → Word}
    (hrate : rate = 136 ∨ rate = 168)
    (hrun : SpongeRuns mem 1 st p false false o)
    (msg : List UInt8) (hmsg : msg.length < rate)
    (hpad : ∀ i, i < 200 →
      (if i < rate then (shakePad rate msg).getD i 0 else 0) = wordByte (st (i / 8)) (i % 8))
    (outLen : Nat) (hout : outLen ≤ rate) :
    shake rate msg outLen = arrBytes mem o outLen := by
  have hsq := spongeRuns_oneBlock_squeeze hrate hrun msg hmsg hpad 0
  have hlenS : (shake rate msg outLen).length = outLen := by
    have hrpos : 0 < rate := by rcases hrate with rfl | rfl <;> decide
    unfold shake
    rw [List.length_take, shakeSqueeze_length]
    exact Nat.min_eq_left (by
      by_cases hz : outLen = 0
      · subst hz; omega
      · have h1 : 1 ≤ (outLen + rate - 1) / rate := by
          rw [Nat.le_div_iff_mul_le hrpos]; omega
        have := Nat.mul_le_mul_left rate h1; omega)
  apply List.ext_getElem (by rw [hlenS, arrBytes_length])
  intro i hi1 hi2
  rw [arrBytes_length] at hi2
  have hgetL : (shake rate msg outLen)[i]'hi1 = (shake rate msg outLen).getD i 0 := by
    simp [List.getD_eq_getElem?_getD, hi1]
  have hgetR : (arrBytes mem o outLen)[i]'(by rw [arrBytes_length]; exact hi2) =
      (arrBytes mem o outLen).getD i 0 := by
    simp [List.getD_eq_getElem?_getD, arrBytes_length, hi2]
  rw [hgetL, hgetR, arrBytes_getD _ _ _ _ hi2]
  have hrpos : 0 < rate := by rcases hrate with rfl | rfl <;> decide
  have h1 := shake_getD rate msg outLen 0 i hrpos (by omega) (by omega)
  have h2 := shake_getD rate msg (rate * 1) 0 i hrpos (by omega) (by omega)
  have h3 := hsq i (by decide) (by omega)
  simp only [Nat.mul_zero, Nat.zero_add, show w64 0 = 0#64 from rfl, BitVec.add_zero] at h1 h2 h3
  rw [h1, ← h2, h3]

/-! ## `le` and `dgB` agreement with `arrBytes` -/

theorem wordByte_le8 (w : Word) (k : Nat) (hk : k < 8) :
    (PanZk.Bushel.PqSmartWallet.le 8 w.toNat).getD k 0 = wordByte w k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [PanZk.Bushel.PqSmartWallet.le, List.getD_cons_zero, List.getD_cons_succ, wordByte,
      Nat.shiftRight_eq_div_pow]
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat']
    omega

private theorem num_append (a b : List UInt8) :
    PanZk.Bushel.GuardedWallet.num (a ++ b) =
      PanZk.Bushel.GuardedWallet.num a + 256 ^ a.length * PanZk.Bushel.GuardedWallet.num b := by
  induction a with
  | nil => simp [PanZk.Bushel.GuardedWallet.num]
  | cons x xs ih =>
    simp only [List.cons_append, PanZk.Bushel.GuardedWallet.num, ih, List.length_cons,
      Nat.pow_succ, Nat.mul_add]
    rw [Nat.mul_comm (256 ^ xs.length) 256, Nat.mul_assoc]
    omega

private theorem num_wordBytes (w : Word) :
    PanZk.Bushel.GuardedWallet.num ((List.range 8).map (wordByte w)) = w.toNat := by
  have hlt := w.isLt
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, PanZk.Bushel.GuardedWallet.num, wordByte,
    UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  omega

theorem num_arrBytes_32 (mem : Heap) (p : Word) :
    PanZk.Bushel.GuardedWallet.num (arrBytes mem p 32) =
      (wd mem p 0).toNat + 2 ^ 64 * ((wd mem p 1).toNat +
        2 ^ 64 * ((wd mem p 2).toNat + 2 ^ 64 * (wd mem p 3).toNat)) := by
  have hsplit : arrBytes mem p 32 =
      (List.range 8).map (wordByte (wd mem p 0)) ++
      (List.range 8).map (wordByte (wd mem p 1)) ++
      (List.range 8).map (wordByte (wd mem p 2)) ++
      (List.range 8).map (wordByte (wd mem p 3)) := by
    apply List.ext_getElem (by simp [arrBytes])
    intro i hi1 hi2
    have hi : i < 32 := by simpa [arrBytes] using hi1
    simp only [arrBytes, List.getElem_map, List.getElem_range]
    by_cases h8 : i < 8
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range, show i / 8 = 0 by omega, show i % 8 = i by omega]
    · by_cases h16 : i < 16
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range,
          show i / 8 = 1 by omega, show i % 8 = i - 8 by omega]
      · by_cases h24 : i < 24
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_map, List.length_range, List.getElem_map,
            List.getElem_range, show i / 8 = 2 by omega, show i % 8 = i - (8 + 8) by omega]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_map, List.length_range, List.getElem_map,
            List.getElem_range, show i / 8 = 3 by omega, show i % 8 = i - (8 + 8 + 8) by omega]
  rw [hsplit, num_append, num_append, num_append, num_wordBytes, num_wordBytes, num_wordBytes,
    num_wordBytes]
  simp only [List.length_append, List.length_map, List.length_range]
  have e8 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  have e16 : (256 : Nat) ^ (8 + 8) = 2 ^ 64 * 2 ^ 64 := by decide
  have e24 : (256 : Nat) ^ (8 + 8 + 8) = 2 ^ 64 * (2 ^ 64 * 2 ^ 64) := by decide
  rw [e8, e16, e24]
  omega

/-- The 32-byte digest `dgB (arrBytes mem p 32)` is simply the four words at `p`. -/
theorem dgB_arrBytes_32 (mem : Heap) (p : Word) :
    PanZk.Bushel.PqQuorumWallet.dgB (arrBytes mem p 32) =
      ⟨wd mem p 0, wd mem p 1, wd mem p 2, wd mem p 3⟩ := by
  unfold PanZk.Bushel.PqQuorumWallet.dgB PanZk.Bushel.PqQuorumWallet.dgN
  rw [num_arrBytes_32]
  have h0 := (wd mem p 0).isLt
  have h1 := (wd mem p 1).isLt
  have h2 := (wd mem p 2).isLt
  have h3 := (wd mem p 3).isLt
  simp only [PanZk.Zkvm.SolanaSquared.Book.Dg.mk.injEq, w64, ← BitVec.toNat_inj,
    BitVec.toNat_ofNat]
  refine ⟨by omega, by omega, by omega, by omega⟩

#assert_std_axioms spongeRuns_shake256_absorb tooth_shake256_last_lane spongeRuns_oneBlock_squeeze spongeRuns_oneBlock_eq
  dgB_arrBytes_32

end PanZk.Zkvm.MlDsaBook
