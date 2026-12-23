-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningQueryTrue
import Dsig.LastProof.KeccakSponge
import Dsig.Emit.SpongeBlocks

/-!
# The bytes of a sponge's digest in a stream, and the words of a value

The trees of a binary proof hash bytes (`BinPcsVerify.hashLeaf`, `hashNode`); the last proof's table holds words. Here, for the native
wire, what links them:

* `SpongeAt S len dom a`: the 17 words of stream 3 after the `len` words of a message at `a` are the output of `TurboSHAKE256` of the
  message's bytes under the domain byte `dom` (`LastProofSteps.SpongeIs` is this at the message's length);
* `sponge_digest`: then the bytes of the four words after the message (`digBytes`) are the 32 bytes of `TurboSHAKE256` of the message,
  the digest of `BinPcsVerify.hashLeaf` / `hashNode` in the suite `.turboShake 32`;
* `wordBytes_le64`: the bytes of a word are `BinPcsVerify.le64` of it, so a message of words is the bytes the verifier hashes;
* `extAt_words192`: a value of `GF(2^192)` read from three words determines the words.
-/

namespace PanZk.Zkvm.TransparentOpeningDigestBytes

open PanZk.Zkvm.TransparentRun
open Dsig.BinField Dsig.Piop
open Dsig.Emit (turboShake256List spongeWith_bytes stateByte blockSponge)
open Dsig.Emit.Duplex (wordsBytes wordBytes wordAt spongeWith_keccakP12)
open Dsig.Spine.BinPcsVerify (Bytes le64 gfBytes)
open Dsig.LastProof (foldr_bytes_bit wordBytes_bit wordsBytes_getD wordBytes_length uint8_testBit_ge)

set_option autoImplicit false

/-! ## Bytes -/

theorem uint8_ext (a b : UInt8) (h : ∀ i, i < 8 → a.toNat.testBit i = b.toNat.testBit i) : a = b := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · exact h i hi
  · rw [uint8_testBit_ge a i (by omega), uint8_testBit_ge b i (by omega)]

theorem ext_getD' {α : Type} (l m : List α) (d : α) (hl : l.length = m.length)
    (h : ∀ t, t < l.length → l.getD t d = m.getD t d) : l = m :=
  List.ext_getElem hl fun t h1 h2 => by
    have := h t h1
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2, Option.getD_some] at this

theorem length_wordsBytes (ws : List UInt64) : (wordsBytes ws).length = 8 * ws.length := Dsig.Emit.Duplex.wordsBytes_length ws

theorem wordsBytes_append : ∀ (ws vs : List UInt64), wordsBytes (ws ++ vs) = wordsBytes ws ++ wordsBytes vs
  | [], _ => rfl
  | w :: ws, vs => by
    show wordBytes w ++ wordsBytes (ws ++ vs) = (wordBytes w ++ wordsBytes ws) ++ wordsBytes vs
    rw [wordsBytes_append ws vs, List.append_assoc]

/-- **The words of the first `8 n` bytes, laid back as bytes, are the bytes.** -/
theorem wordsBytes_wordAt (bs : List UInt8) (n : Nat) (h : 8 * n ≤ bs.length) :
    wordsBytes ((List.range n).map (wordAt bs)) = bs.take (8 * n) := by
  apply ext_getD' _ _ 0 (by rw [length_wordsBytes, List.length_map, List.length_range, List.length_take]; omega)
  intro t h1
  rw [length_wordsBytes, List.length_map, List.length_range] at h1
  rw [List.getD_eq_getElem?_getD (l := bs.take _), List.getElem?_take_of_lt h1, ← List.getD_eq_getElem?_getD,
    show t = 8 * (t / 8) + t % 8 by omega,
    wordsBytes_getD _ _ _ (by rw [List.length_map, List.length_range]; omega) (Nat.mod_lt _ (by decide))]
  apply uint8_ext
  intro i hi
  rw [wordBytes_bit _ _ _ (Nat.mod_lt _ (by decide)) hi, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega), Option.map_some, Option.getD_some]
  show (wordAt bs (t / 8)).toNat.testBit (8 * (t % 8) + i) = _
  unfold wordAt
  rw [foldr_bytes_bit _ _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
    show 8 * (t / 8) + (8 * (t % 8) + i) / 8 = 8 * (t / 8) + t % 8 by omega, show (8 * (t % 8) + i) % 8 = i by omega,
    ← List.getD_eq_getElem?_getD]

/-- The first 32 bytes of `TurboSHAKE256`'s 136 are its 32. -/
theorem turboShake_take (msg : List UInt8) (dom : UInt8) :
    (turboShake256List msg dom 136).take 32 = turboShake256List msg dom 32 := by
  rw [← spongeWith_keccakP12, spongeWith_bytes _ _ _ 136 (by decide), spongeWith_bytes _ _ _ 32 (by decide), ← List.map_take,
    List.take_range, Nat.min_eq_left (by decide)]

/-! ## A sponge of a stream -/

/-- The `n` words of stream `st` from `o`. -/
def wordsAt (S : Streams) (st o n : Nat) : List UInt64 := (List.range n).map fun j => ⟨S st (o + j)⟩

/-- The 32 bytes of the four words of stream `st` from `o`: a digest. -/
def digBytes (S : Streams) (st o : Nat) : Bytes := wordsBytes (wordsAt S st o 4)

/-- **A sponge of stream 3**: the 17 words after the `len` words of the message at `a` are the output of `TurboSHAKE256` of the message's
bytes under the domain byte `dom`. -/
def SpongeAt (S : Streams) (len dom a : Nat) : Prop :=
  ∀ i, i < 17 → (⟨S 3 (a + len + i)⟩ : UInt64) = wordAt (turboShake256List (wordsBytes (wordsAt S 3 a len)) (UInt8.ofNat dom) 136) i

/-- **The digest after a sponge's message is `TurboSHAKE256` of the message, 32 bytes.** -/
theorem sponge_digest (S : Streams) (len dom a : Nat) (h : SpongeAt S len dom a) :
    digBytes S 3 (a + len) = turboShake256List (wordsBytes (wordsAt S 3 a len)) (UInt8.ofNat dom) 32 := by
  have hw : wordsAt S 3 (a + len) 4 =
      (List.range 4).map (wordAt (turboShake256List (wordsBytes (wordsAt S 3 a len)) (UInt8.ofNat dom) 136)) :=
    List.map_congr_left fun i hi => h i (by rw [List.mem_range] at hi; omega)
  have hl : (turboShake256List (wordsBytes (wordsAt S 3 a len)) (UInt8.ofNat dom) 136).length = 136 := by
    rw [← spongeWith_keccakP12, spongeWith_bytes _ _ _ 136 (by decide), List.length_map, List.length_range]
  unfold digBytes
  rw [hw, wordsBytes_wordAt _ 4 (by rw [hl]; decide), turboShake_take]

/-! ## Words as bytes -/

/-- The bytes of a word are `le64` of it. -/
theorem wordBytes_le64 (w : UInt64) : wordBytes w = le64 w.toNat := by
  refine ext_getD' (wordBytes w) (le64 w.toNat) 0 rfl ?_
  intro j h1
  have hj : j < 8 := h1
  apply uint8_ext
  intro i hi
  rw [wordBytes_bit _ _ _ hj hi]
  unfold le64
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  show w.toNat.testBit (8 * j + i) = (Nat.toUInt8 ((w.toNat >>> (8 * j)) % 256)).toNat.testBit i
  rw [Nat.toUInt8, UInt8.toNat_ofNat', show (256 : Nat) = 2 ^ 8 from rfl, Nat.mod_mod,
    Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftRight, Nat.add_comm]

theorem gfBytes_ofNat (w : UInt64) : gfBytes (GF2_64.ofNat w.toNat) = wordBytes w := by
  rw [wordBytes_le64]
  unfold gfBytes
  rw [show (GF2_64.ofNat w.toNat).val = w.toNat from Nat.mod_eq_of_lt w.toNat_lt]

theorem wordsAt_succ (S : Streams) (st o n : Nat) : wordsAt S st o (n + 1) = wordsAt S st o n ++ [⟨S st (o + n)⟩] := by
  unfold wordsAt
  rw [List.range_succ, List.map_append]
  rfl

theorem wordsAt_add (S : Streams) (st o : Nat) : ∀ m n, wordsAt S st o (m + n) = wordsAt S st o m ++ wordsAt S st (o + m) n
  | m, 0 => by simp [wordsAt]
  | m, n + 1 => by
    rw [← Nat.add_assoc, wordsAt_succ, wordsAt_add S st o m n, wordsAt_succ, List.append_assoc, Nat.add_assoc]

/-! ## The words of a value of `GF(2^192)` -/

theorem extAt_val192 (S : Streams) (st o l : Nat) (hl : l < 3) :
    ((extAt (F := bin192) S st o).1.getD l CommRingOps.zero).val = (S st (o + l)).toNat := by
  show (((List.range 3).map fun l' => GF2_64.ofNat ((((List.range 3).map fun l => (S st (o + l)).toNat)).getD l' 0)).getD l
    CommRingOps.zero).val = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl, Option.map_some, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl, Option.map_some, Option.getD_some]
  exact Nat.mod_eq_of_lt (S st (o + l)).isLt

/-- **A value of `GF(2^192)` read from three words determines them.** -/
theorem extAt_words192 (S : Streams) (st o st' o' : Nat) (h : (extAt (F := bin192) S st o) = extAt S st' o') (l : Nat) (hl : l < 3) :
    S st (o + l) = S st' (o' + l) := by
  have := extAt_val192 S st o l hl
  rw [h, extAt_val192 S st' o' l hl] at this
  exact BitVec.eq_of_toNat_eq this.symm

/-- Two digests of four words, each read as the two values of its words `0..2` and `1..3`, are equal where the values are. -/
theorem digBytes_of_vals (S : Streams) (st o st' o' : Nat) (h0 : (extAt (F := bin192) S st o) = extAt S st' o')
    (h1 : (extAt (F := bin192) S st (o + 1)) = extAt S st' (o' + 1)) : digBytes S st o = digBytes S st' o' := by
  have w : ∀ j, j < 4 → S st (o + j) = S st' (o' + j) := fun j hj => by
    match j, hj with
    | 0, _ => exact extAt_words192 S st o st' o' h0 0 (by decide)
    | 1, _ => exact extAt_words192 S st o st' o' h0 1 (by decide)
    | 2, _ => exact extAt_words192 S st o st' o' h0 2 (by decide)
    | 3, _ =>
      have := extAt_words192 S st (o + 1) st' (o' + 1) h1 2 (by decide)
      rwa [Nat.add_assoc, Nat.add_assoc] at this
  unfold digBytes wordsAt
  congr 1
  exact List.map_congr_left fun j hj => by rw [w j (by rw [List.mem_range] at hj; exact hj)]

#assert_std_axioms uint8_ext wordsBytes_wordAt turboShake_take sponge_digest wordBytes_le64 gfBytes_ofNat wordsAt_add extAt_words192
  digBytes_of_vals

end PanZk.Zkvm.TransparentOpeningDigestBytes
