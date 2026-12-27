-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Erc8551Screen
import PanZk.Solana.Blake3Slab

/-!
# The digest that names a batch of records

`batchAnchorDigest program genesis seq root bankHash`: one keyed BLAKE3 compression of the batch's root and bank hash, its
sequence number for the counter, under a key made of the program and the cluster's genesis hash. `V_solana_records_wprg`
(`SolanaRecordsWprg`) opens it in a circuit, and `WhirOrderGate` computes it on the chain when an anchor is registered.
-/

namespace Dreggference.Evm.SolanaRecordsWprg

open PanZk.Keccak.Keccak256Slab (bswap64 bswap64_bit bswap64_le8)
open PanZk.Passkey.Sha256Slab (u u_bit u_ofNat u32_ext)
open PanZk.Solana
open Dreggference.Evm.Erc8551.Verifier (digestWords)
open Dreggference.Evm.P3WideTimes (word)

set_option autoImplicit false

/-- Little-endian 64-bit limb `k ∈ {0, 1, 2, 3}` of a big-endian 256-bit word `x`. -/
def u256Limb (x k : Nat) : BitVec 64 :=
  match k with
  | 0 => bswap64 (BitVec.ofNat 64 (x / 2 ^ 192))
  | 1 => bswap64 (BitVec.ofNat 64 (x / 2 ^ 128))
  | 2 => bswap64 (BitVec.ofNat 64 (x / 2 ^ 64))
  | _ => bswap64 (BitVec.ofNat 64 x)

theorem digestWords_eq_limbs (x : Nat) :
    digestWords x = [u256Limb x 0, u256Limb x 1, u256Limb x 2, u256Limb x 3] := rfl

theorem bswap64_invol (x : BitVec 64) : bswap64 (bswap64 x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bswap64_bit _ i hi, bswap64_bit _ _ (by omega)]
  congr 1
  omega

/-- Reconstruct a `< 2^256` natural number from its 4 `digestWords` limbs. -/
def natOfDigestWords (w0 w1 w2 w3 : BitVec 64) : Nat :=
  (bswap64 w0).toNat * 2 ^ 192 + (bswap64 w1).toNat * 2 ^ 128 +
  (bswap64 w2).toNat * 2 ^ 64 + (bswap64 w3).toNat

theorem natOfDigestWords_lt (w0 w1 w2 w3 : BitVec 64) :
    natOfDigestWords w0 w1 w2 w3 < 2 ^ 256 := by
  have h0 := (bswap64 w0).isLt; have h1 := (bswap64 w1).isLt
  have h2 := (bswap64 w2).isLt; have h3 := (bswap64 w3).isLt
  unfold natOfDigestWords
  simp only [Nat.reducePow] at *
  omega

theorem digestWords_natOfDigestWords (w0 w1 w2 w3 : BitVec 64) :
    digestWords (natOfDigestWords w0 w1 w2 w3) = [w0, w1, w2, w3] := by
  have h0 := (bswap64 w0).isLt; have h1 := (bswap64 w1).isLt
  have h2 := (bswap64 w2).isLt; have h3 := (bswap64 w3).isLt
  have d0 : natOfDigestWords w0 w1 w2 w3 / 2 ^ 192 = (bswap64 w0).toNat := by
    unfold natOfDigestWords; simp only [Nat.reducePow] at *; omega
  have d1 : (natOfDigestWords w0 w1 w2 w3 / 2 ^ 128) % 2 ^ 64 = (bswap64 w1).toNat := by
    unfold natOfDigestWords; simp only [Nat.reducePow] at *; omega
  have d2 : (natOfDigestWords w0 w1 w2 w3 / 2 ^ 64) % 2 ^ 64 = (bswap64 w2).toNat := by
    unfold natOfDigestWords; simp only [Nat.reducePow] at *; omega
  have d3 : natOfDigestWords w0 w1 w2 w3 % 2 ^ 64 = (bswap64 w3).toNat := by
    unfold natOfDigestWords; simp only [Nat.reducePow] at *; omega
  have mk : ∀ (n : Nat) (y : BitVec 64), n % 2 ^ 64 = (bswap64 y).toNat →
      bswap64 (BitVec.ofNat 64 n) = y := fun n y hn => by
    have heq : BitVec.ofNat 64 n = bswap64 y := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact hn)
    rw [heq, bswap64_invol]
  simp only [digestWords]
  rw [mk _ w0 (by rw [d0]; exact Nat.mod_eq_of_lt h0), mk _ w1 d1, mk _ w2 d2, mk _ w3 d3]

theorem digestWords_inj {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256)
    (h : digestWords a = digestWords b) : a = b := by
  simp only [digestWords, List.cons.injEq, and_true] at h
  have ext : ∀ x y : Nat, bswap64 (BitVec.ofNat 64 x) = bswap64 (BitVec.ofNat 64 y) →
      x % 2 ^ 64 = y % 2 ^ 64 := fun x y he => by
    have h1 : BitVec.ofNat 64 x = BitVec.ofNat 64 y := by
      have := congrArg bswap64 he; rwa [bswap64_invol, bswap64_invol] at this
    simpa [BitVec.toNat_ofNat] using congrArg BitVec.toNat h1
  have h3 := ext _ _ h.1
  have h2 := ext _ _ h.2.1
  have h1 := ext _ _ h.2.2.1
  have h0 := ext _ _ h.2.2.2
  simp only [Nat.reducePow] at *
  omega

/-- Low and high 32-bit halves of a 64-bit witness word. -/
def lo32 (x : BitVec 64) : UInt32 := u x
def hi32 (x : BitVec 64) : UInt32 := u (x >>> 32)

theorem lo32_hi32_inj {x y : BitVec 64} (hlo : lo32 x = lo32 y) (hhi : hi32 x = hi32 y) :
    x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h32 : i < 32
  · have := congrArg (fun z : UInt32 => z.toBitVec.getLsbD i) hlo
    simpa [lo32, u_bit _ _ h32] using this
  · have hlt : i - 32 < 32 := by omega
    have := congrArg (fun z : UInt32 => z.toBitVec.getLsbD (i - 32)) hhi
    simp only [hi32, u_bit _ _ hlt, BitVec.getLsbD_ushiftRight] at this
    have e : 32 + (i - 32) = i := by omega
    rw [e] at this
    exact this

/-- Standard BLAKE3 `KEYED_HASH` domain flag (`16`). -/
def keyedHashFlag : UInt32 := 16

/-- BLAKE3 flags for a single-chunk root keyed compression (`CHUNK_START | CHUNK_END | ROOT | KEYED_HASH = 27`). -/
def batchCompressFlags : UInt32 :=
  Blake3.chunkStart ||| Blake3.chunkEnd ||| Blake3.rootFlag ||| keyedHashFlag

theorem batchCompressFlags_eq : batchCompressFlags = 27 := by decide

/-- 32-byte BLAKE3 domain key derived from `("DRGXC/SOLANA_RECORDS/v1", program, genesis)`. -/
def configBlake3Key (program genesis : Nat) : Blake3.W8 :=
  Blake3.first8 (Blake3.xofBlock ("DRGXC/SOLANA_RECORDS/v1".toUTF8.toList ++ word program ++ word genesis) 0)

/-- The 16 × 32-bit BLAKE3 message block `(root ‖ bankHash)` (64 bytes). -/
def batchMsgWords (root bankHash : Nat) : Blake3.W16 :=
  #v[lo32 (u256Limb root 0), hi32 (u256Limb root 0),
     lo32 (u256Limb root 1), hi32 (u256Limb root 1),
     lo32 (u256Limb root 2), hi32 (u256Limb root 2),
     lo32 (u256Limb root 3), hi32 (u256Limb root 3),
     lo32 (u256Limb bankHash 0), hi32 (u256Limb bankHash 0),
     lo32 (u256Limb bankHash 1), hi32 (u256Limb bankHash 1),
     lo32 (u256Limb bankHash 2), hi32 (u256Limb bankHash 2),
     lo32 (u256Limb bankHash 3), hi32 (u256Limb bankHash 3)]

theorem batchMsgWords_inj {r₁ r₂ b₁ b₂ : Nat}
    (hr₁ : r₁ < 2 ^ 256) (hr₂ : r₂ < 2 ^ 256) (hb₁ : b₁ < 2 ^ 256) (hb₂ : b₂ < 2 ^ 256)
    (h : batchMsgWords r₁ b₁ = batchMsgWords r₂ b₂) :
    r₁ = r₂ ∧ b₁ = b₂ := by
  have atIdx : ∀ i : Fin 16, (batchMsgWords r₁ b₁)[i] = (batchMsgWords r₂ b₂)[i] :=
    fun i => congrArg (fun v => v[i]) h
  have eR0 := lo32_hi32_inj (atIdx ⟨0, by decide⟩) (atIdx ⟨1, by decide⟩)
  have eR1 := lo32_hi32_inj (atIdx ⟨2, by decide⟩) (atIdx ⟨3, by decide⟩)
  have eR2 := lo32_hi32_inj (atIdx ⟨4, by decide⟩) (atIdx ⟨5, by decide⟩)
  have eR3 := lo32_hi32_inj (atIdx ⟨6, by decide⟩) (atIdx ⟨7, by decide⟩)
  have eB0 := lo32_hi32_inj (atIdx ⟨8, by decide⟩) (atIdx ⟨9, by decide⟩)
  have eB1 := lo32_hi32_inj (atIdx ⟨10, by decide⟩) (atIdx ⟨11, by decide⟩)
  have eB2 := lo32_hi32_inj (atIdx ⟨12, by decide⟩) (atIdx ⟨13, by decide⟩)
  have eB3 := lo32_hi32_inj (atIdx ⟨14, by decide⟩) (atIdx ⟨15, by decide⟩)
  refine ⟨digestWords_inj hr₁ hr₂ ?_, digestWords_inj hb₁ hb₂ ?_⟩
  · simp only [digestWords_eq_limbs, eR0, eR1, eR2, eR3]
  · simp only [digestWords_eq_limbs, eB0, eB1, eB2, eB3]

/-- Canonical 256-bit Solana-native BLAKE3 keyed commitment for one `(seq, root, bankHash)` batch. -/
def blake3BatchDigest (program genesis seq root bankHash : Nat) : Blake3.W8 :=
  Blake3.first8 (Blake3.compress (configBlake3Key program genesis)
    (batchMsgWords root bankHash) seq 64 batchCompressFlags)

/-- Pack two `UInt32` words into one 64-bit little-endian word (`lo` in bits `0..31`, `hi` in bits `32..63`). -/
def packPair (lo hi : UInt32) : BitVec 64 :=
  BitVec.ofNat 64 lo.toNat ^^^ (BitVec.ofNat 64 hi.toNat <<< 32)

/-- Pack a 256-bit `Blake3.W8` into 4 × 64-bit words. -/
def packW8 (d : Blake3.W8) : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  (packPair d[0] d[1], packPair d[2] d[3], packPair d[4] d[5], packPair d[6] d[7])

/-- Canonical 256-bit EVM `bytes32` encoding of a `Blake3.W8` digest such that
`digestWords (anchorNatOfW8 d) = [(packW8 d).1, (packW8 d).2.1, (packW8 d).2.2.1, (packW8 d).2.2.2]`. -/
def anchorNatOfW8 (d : Blake3.W8) : Nat :=
  let p := packW8 d
  natOfDigestWords p.1 p.2.1 p.2.2.1 p.2.2.2

theorem anchorNatOfW8_lt (d : Blake3.W8) : anchorNatOfW8 d < 2 ^ 256 :=
  natOfDigestWords_lt _ _ _ _

theorem digestWords_anchorNatOfW8 (d : Blake3.W8) :
    digestWords (anchorNatOfW8 d) =
      [(packW8 d).1, (packW8 d).2.1, (packW8 d).2.2.1, (packW8 d).2.2.2] :=
  digestWords_natOfDigestWords _ _ _ _

/-- Canonical 256-bit EVM anchor digest for one Solana `(seq, root, bankHash)` batch. -/
def batchAnchorDigest (program genesis seq root bankHash : Nat) : Nat :=
  anchorNatOfW8 (blake3BatchDigest program genesis seq root bankHash)

theorem batchAnchorDigest_lt (program genesis seq root bankHash : Nat) :
    batchAnchorDigest program genesis seq root bankHash < 2 ^ 256 :=
  anchorNatOfW8_lt _

end Dreggference.Evm.SolanaRecordsWprg
