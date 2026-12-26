-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.ShieldedIntentOnboarding
import PanZk.Solana.Account
import Dreggference.Evm.Erc8551Screen
import Dreggference.Evm.KeccakSlabVerifier
import PanZk.Solana.Blake3Slab
import Solana.SlotReceipt
import PanZk.Zkvm.SolanaSquaredBook.OrderFill

/-!
# `V_solana_records_wprg`: a single immutable circuit verifying any dynamically anchored Solana batch

A format-3 `SolanaKeccakSlab` circuit in `WPRG` encoding (AND rows alone, no multiplication, no table)
whose public words are those that `WhirOrderGate` hashes: the statement
`keccak256("DRGXC/RECORDS/v1" ‖ program ‖ genesis ‖ seq ‖ root ‖ anchorDigest)`, the program, the
genesis hash, `seq`, `root`, the L1-authorized `anchorDigest`, and the verdict.

**Successive batches under one immutable verifying key.** Unlike a circuit that bakes fixed batch
hashes into its verifying key, `RecordsConfig` fixes only `(program, genesis, minSlot)` and binds
the per-batch `anchorDigest` through public words `17..20`. On Ethereum, `WhirOrderGate` verifies
that `anchorDigest ≠ 0` was registered by `p.anchorAuthority` (`setAnchor`). One deployed gate
can reuse `vkDigest cfg` for successive batches with `cfg.minSlot ≤ seq < 2^63`.

**What a trace with verdict 1 says.** `(seq, root)` and the private `bankHash` hash, by one keyed
BLAKE3 compression under a key made of `program` and `genesis`, to the public non-zero `anchorDigest`
(`solanaRecordsCircuit_opens`). When `anchorDigest` is the commitment of an authorized batch `b`,
either `(seq, root) = (b.seq, b.root)` or the trace's private `bankHash` gives a BLAKE3 collision
(`records_member_or_second_opening`, `tooth_madeRoot_second_opening`, `madeRoot_unsat`).

## Layout

* Words `0 .. 20`, public: the statement (4), the program (4), the genesis hash (4), `seq` (1),
  `root` (4), `anchorDigest` (4). Words `21 .. 24`, private: `bankHash`.
* `894` rows, each defining the next word: 23 that unpack halves and hold constants, 800 of
  `PanZk.Solana.Blake3Slab.compressRows`, 12 that pack the digest, 6 that compare it against the
  public `anchorDigest`, 43 for the program, the genesis hash, `minSlot ≤ seq < 2^63`, `root`
  neither zero nor `emptyRoot16`, and `stmt`, `bankHash`, `anchorDigest` all non-zero, 10 for the
  conjunction and the public verdict (word `918`, public).
* `919 = 25 + 894` words for every config, as `dsig_solana_wire::prover::solve_lean_wprg_trace` expects.

`sat_of_traceCheck`: a run of `traceCheck` that says yes is a trace.
-/

namespace Dreggference.Evm.SolanaRecordsWprg

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Keccak.Keccak256Slab (andRow_sat_iff bswap64 bswap64_bit bswap64_le8)
open PanZk.Zkvm.WithdrawalScreen (Opd defW addW andW linW leW maskOf signOf
  defW_sound defW_pubIoRev addW_sound andW_sound linW_sound eval_signOf sar63)
open PanZk.Passkey.Sha256Slab (u u_bit u_ofNat u32_ext)
open PanZk.Solana
open Dreggference.Evm.Wp (keccakNat abi)
open Dreggference.Evm.Erc8551.Verifier (digestWords blockBytes rootOf vkPayload)
open Dreggference.Evm.P3WideTimes (word)
open Dreggference.Evm.WhirOrderGate (Params statement depth node climbs)

set_option autoImplicit false

/-! ## 1. `BLAKE3` The digest of a pinned batch & `RecordsConfig` -/

/-- Root of an empty Keccak-256 Merkle tree of `k` levels (matching `WhirOrderGate.Run.empty`). -/
def emptyRoot : Nat → Nat
  | 0 => 0
  | k + 1 => let z := emptyRoot k; node z z

/-- The root of an empty depth-16 record tree. -/
def emptyRoot16 : Nat := emptyRoot depth

theorem emptyRoot16_lt : emptyRoot16 < 2 ^ 256 := by
  unfold emptyRoot16 depth emptyRoot node
  exact Jaune.U256.toNat_lt _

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

/-- Domain parameters baked into the immutable `V_solana_records_wprg` verifying key.
Per-batch `anchorDigest` values are bound dynamically via public statement words (`17..20`) and
authorized on-chain by `WhirOrderGate.Params.anchorAuthority`, so ONE immutable `vkDigest cfg`
serves every `cfg.minSlot ≤ seq < 2^63`. -/
structure RecordsConfig where
  program : Nat
  genesis : Nat
  minSlot : Nat := 1
  small : program < 2 ^ 256 ∧ genesis < 2 ^ 256 ∧ minSlot < 2 ^ 63

/-- Build a `RecordsConfig` directly from a deployed `WhirOrderGate.Params`. -/
def RecordsConfig.ofGate (p : Params) (minSlot : Nat := 1) (hm : minSlot < 2 ^ 63 := by decide) : RecordsConfig :=
  ⟨p.program, p.genesis, minSlot, ⟨p.small.2.2.1, p.small.2.2.2.1, hm⟩⟩

/-- Canonical `DRGXC/RECORDS/v1` statement hash for `(cfg, seq, root, anchorDigest)`. -/
def configStatement (cfg : RecordsConfig) (seq root anchor : Nat) : Nat :=
  keccakNat (abi [WhirOrderGate.recordsTag, cfg.program, cfg.genesis, seq, root, anchor])

theorem configStatement_ofGate (p : Params) (minSlot : Nat) (hm : minSlot < 2 ^ 63) (seq root anchor : Nat) :
    configStatement (RecordsConfig.ofGate p minSlot hm) seq root anchor = statement p seq root anchor := rfl

/-! ## 2. Exact `defW` Bitwise Gadgets & Sequential `BLAKE3` Compression Wrapper -/

/-- Four consecutive 64-bit wires representing a 256-bit word. -/
structure W4 where
  w0 : WWord
  w1 : WWord
  w2 : WWord
  w3 : WWord

def W4.vals (v : W4) (w : Nat → BitVec 64) : List (BitVec 64) :=
  [v.w0.val w, v.w1.val w, v.w2.val w, v.w3.val w]

def allocPubW4 : SlabM W4 := do
  let w0 ← allocPubWord
  let w1 ← allocPubWord
  let w2 ← allocPubWord
  let w3 ← allocPubWord
  return ⟨w0, w1, w2, w3⟩

def allocPrivW4 : SlabM W4 := do
  let w0 ← allocPrivWord
  let w1 ← allocPrivWord
  let w2 ← allocPrivWord
  let w3 ← allocPrivWord
  return ⟨w0, w1, w2, w3⟩

theorem bit63_eq_decide_ge (v : BitVec 64) : v.getLsbD 63 = decide (2 ^ 63 ≤ v.toNat) := by
  rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hlt := v.isLt
  by_cases h : 2 ^ 63 ≤ v.toNat
  · have hq : v.toNat / 2 ^ 63 = 1 := by omega
    simp [h, hq]
  · have hq : v.toNat / 2 ^ 63 = 0 := by omega
    simp [h, hq]

/-- Core total zero-test bit identity over all `2^64` values of `BitVec 64`:
`bit 63` of `~~~v &&& ~~~(-v)` is `1` iff `v = 0#64`. -/
theorem not_and_not_neg_bit63 (v : BitVec 64) :
    (~~~v &&& ~~~(-v)).getLsbD 63 = decide (v = 0#64) := by
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_not]
  simp only [show (63 : Nat) < 64 by decide, decide_true, Bool.true_and]
  rw [bit63_eq_decide_ge v, bit63_eq_decide_ge (-v)]
  by_cases hz : v = 0#64
  · subst hz; decide
  · have hne : v.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
    have hlt := v.isLt
    have hneg : (-v).toNat = 2 ^ 64 - v.toNat := by
      rw [BitVec.toNat_neg]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hneg, decide_eq_false hz]
    by_cases hhi : 2 ^ 63 ≤ v.toNat
    · simp [hhi]
    · have hnhi : 2 ^ 63 ≤ 2 ^ 64 - v.toNat := by omega
      simp [hhi, hnhi]

theorem neg_eq_not_add_one (v : BitVec 64) : ~~~v + 1#64 = -v := by
  rw [BitVec.neg_eq_not_add]

theorem maskOf_not (b : Bool) : ~~~(maskOf b) = maskOf (!b) := by
  cases b <;> decide

theorem maskOf_and_maskOf (a b : Bool) : maskOf a &&& maskOf b = maskOf (a && b) := by
  cases a <;> cases b <;> decide

/-- `maskOf (decide (x = 0#64))` in 2 `defW` rows (total over all `2^64` inputs). -/
def isZeroMaskW (x : WWord) : SlabM SlabLin := do
  let neg ← addW (Opd.word x).not (Opd.const 1#64)
  let both ← andW x.lin.not neg.lin.not
  return signOf both

theorem isZeroMaskW_sound (w : Nat → BitVec 64) (x : WWord) :
    SlabSound w (isZeroMaskW x) (fun m => m.eval w = maskOf (decide (x.val w = 0#64))) := by
  unfold isZeroMaskW
  apply (addW_sound w _ _).step; intro neg hneg
  apply (andW_sound w _ _).step; intro both hboth
  refine .pure w _ ?_
  rw [eval_signOf, hboth, eval_not, eval_not, WWord.eval_lin, WWord.eval_lin, hneg,
    Opd.val_not, Opd.val_word, Opd.val_const, Fin.val_zero, BitVec.shiftLeft_zero,
    neg_eq_not_add_one, not_and_not_neg_bit63]

/-- De Morgan bitwise OR identity for 4 words: `~~~(~~~d0 &&& ~~~d1 &&& ~~~d2 &&& ~~~d3) = 0 ↔ d0 = d1 = d2 = d3 = 0`. -/
theorem deMorgan4_eq_zero_iff (d0 d1 d2 d3 : BitVec 64) :
    ~~~((~~~d0 &&& ~~~d1) &&& (~~~d2 &&& ~~~d3)) = 0#64 ↔
      d0 = 0#64 ∧ d1 = 0#64 ∧ d2 = 0#64 ∧ d3 = 0#64 := by
  constructor
  · intro h
    have hbit : ∀ i, i < 64 → (d0.getLsbD i = false ∧ d1.getLsbD i = false ∧
        d2.getLsbD i = false ∧ d3.getLsbD i = false) := fun i hi => by
      have := congrArg (fun v : BitVec 64 => v.getLsbD i) h
      simp only [BitVec.getLsbD_not, BitVec.getLsbD_and, BitVec.getLsbD_zero,
        decide_eq_true hi, Bool.true_and] at this
      cases h0 : d0.getLsbD i <;> cases h1 : d1.getLsbD i <;>
        cases h2 : d2.getLsbD i <;> cases h3 : d3.getLsbD i <;> simp_all
    refine ⟨BitVec.eq_of_getLsbD_eq fun i hi => by simpa using (hbit i hi).1,
            BitVec.eq_of_getLsbD_eq fun i hi => by simpa using (hbit i hi).2.1,
            BitVec.eq_of_getLsbD_eq fun i hi => by simpa using (hbit i hi).2.2.1,
            BitVec.eq_of_getLsbD_eq fun i hi => by simpa using (hbit i hi).2.2.2⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; decide

/-- `maskOf (decide (x.vals w = [c0, c1, c2, c3]))` in 6 `defW` rows. -/
def eqW4ConstMaskW (x : W4) (c0 c1 c2 c3 : BitVec 64) : SlabM SlabLin := do
  let a01 ← andW (x.w0.lin.xor (.const c0)).not (x.w1.lin.xor (.const c1)).not
  let a23 ← andW (x.w2.lin.xor (.const c2)).not (x.w3.lin.xor (.const c3)).not
  let a0123 ← andW a01.lin a23.lin
  let orAll ← linW a0123.lin.not
  isZeroMaskW orAll

theorem eqW4ConstMaskW_sound (w : Nat → BitVec 64) (x : W4) (c0 c1 c2 c3 : BitVec 64) :
    SlabSound w (eqW4ConstMaskW x c0 c1 c2 c3)
      (fun m => m.eval w = maskOf (decide (x.vals w = [c0, c1, c2, c3]))) := by
  unfold eqW4ConstMaskW
  apply (andW_sound w _ _).step; intro a01 ha01
  apply (andW_sound w _ _).step; intro a23 ha23
  apply (andW_sound w _ _).step; intro a0123 ha0123
  apply (linW_sound w _).step; intro orAll horAll
  refine (isZeroMaskW_sound w orAll).weaken fun m hm => ?_
  rw [hm, horAll, eval_not, WWord.eval_lin, ha0123, WWord.eval_lin, WWord.eval_lin, ha01, ha23]
  simp only [eval_not, eval_xor, WWord.eval_lin, eval_const]
  congr 1
  refine decide_eq_decide.mpr ?_
  rw [deMorgan4_eq_zero_iff]
  simp only [BitVec.xor_eq_zero_iff, W4.vals, List.cons.injEq, and_true]

/-- `maskOf (decide (x.vals w = y.vals w))` in 6 `defW` rows. -/
def eqW4MaskW (x y : W4) : SlabM SlabLin := do
  let a01 ← andW (x.w0.lin.xor y.w0.lin).not (x.w1.lin.xor y.w1.lin).not
  let a23 ← andW (x.w2.lin.xor y.w2.lin).not (x.w3.lin.xor y.w3.lin).not
  let a0123 ← andW a01.lin a23.lin
  let orAll ← linW a0123.lin.not
  isZeroMaskW orAll

theorem eqW4MaskW_sound (w : Nat → BitVec 64) (x y : W4) :
    SlabSound w (eqW4MaskW x y)
      (fun m => m.eval w = maskOf (decide (x.vals w = y.vals w))) := by
  unfold eqW4MaskW
  apply (andW_sound w _ _).step; intro a01 ha01
  apply (andW_sound w _ _).step; intro a23 ha23
  apply (andW_sound w _ _).step; intro a0123 ha0123
  apply (linW_sound w _).step; intro orAll horAll
  refine (isZeroMaskW_sound w orAll).weaken fun m hm => ?_
  rw [hm, horAll, eval_not, WWord.eval_lin, ha0123, WWord.eval_lin, WWord.eval_lin, ha01, ha23]
  simp only [eval_not, eval_xor, WWord.eval_lin]
  congr 1
  refine decide_eq_decide.mpr ?_
  rw [deMorgan4_eq_zero_iff]
  simp only [BitVec.xor_eq_zero_iff, W4.vals, List.cons.injEq, and_true]

/-- Boolean OR of two `maskOf` linear forms in 1 `defW` row (`~~~(~~~a &&& ~~~b)`). -/
def orMaskW (a b : SlabLin) : SlabM SlabLin := do
  let t ← andW a.not b.not
  return t.lin.not

theorem orMaskW_sound (w : Nat → BitVec 64) (a b : SlabLin) (ba bb : Bool)
    (ha : a.eval w = maskOf ba) (hb : b.eval w = maskOf bb) :
    SlabSound w (orMaskW a b) (fun m => m.eval w = maskOf (ba || bb)) := by
  unfold orMaskW
  apply (andW_sound w _ _).step; intro t ht
  refine .pure w _ ?_
  rw [eval_not, WWord.eval_lin, ht, eval_not, eval_not, ha, hb,
    maskOf_not, maskOf_not, maskOf_and_maskOf, maskOf_not]
  cases ba <;> cases bb <;> rfl

/-- `maskOf (decide (x.val w < 2^63))` in 0 rows (`(signOf x).not`). -/
def lt2p63Mask (x : WWord) : SlabLin := (signOf x).not

theorem eval_lt2p63Mask (x : WWord) (w : Nat → BitVec 64) :
    (lt2p63Mask x).eval w = maskOf (decide ((x.val w).toNat < 2 ^ 63)) := by
  unfold lt2p63Mask
  rw [eval_not, eval_signOf, bit63_eq_decide_ge, maskOf_not]
  congr 1
  by_cases h : (x.val w).toNat < 2 ^ 63
  · have hge : ¬ (2 ^ 63 ≤ (x.val w).toNat) := by omega
    simp [h, hge]
  · have hge : 2 ^ 63 ≤ (x.val w).toNat := by omega
    simp [h, hge]

/-- Low 32-bit mask `0x00000000FFFFFFFF#64`. -/
def maskLo32 : BitVec 64 := 0x00000000FFFFFFFF#64

theorem maskLo32_bit (i : Nat) (hi : i < 64) : maskLo32.getLsbD i = decide (i < 32) := by
  have h : ∀ j : Fin 64, maskLo32.getLsbD j.val = decide (j.val < 32) := by decide
  exact h ⟨i, hi⟩

theorem ofNat_u32_bit (a : UInt32) (i : Nat) (hi : i < 64) :
    (BitVec.ofNat 64 a.toNat).getLsbD i =
      if i < 32 then a.toBitVec.getLsbD i else false := by
  by_cases h32 : i < 32
  · simp only [h32, ↓reduceIte, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
    rfl
  · simp only [h32, ↓reduceIte, BitVec.getLsbD_ofNat]
    have ha : a.toNat < 2 ^ 32 := a.toNat_lt
    have hp : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega)]
    simp

/-- Packing two low-32 masked witness words matches `packPair a b` iff their low 32-bit values equal `(a, b)`. -/
theorem packPair_eq_iff (x y : BitVec 64) (a b : UInt32) :
    (x &&& maskLo32) ^^^ ((y &&& maskLo32) <<< 32) = packPair a b ↔ u x = a ∧ u y = b := by
  constructor
  · intro h
    constructor
    · apply u32_ext; intro i hi
      have hb := congrArg (fun v : BitVec 64 => v.getLsbD i) h
      simp only [packPair, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        maskLo32_bit i (by omega), ofNat_u32_bit a i (by omega),
        hi, decide_true, Bool.not_true, Bool.and_false, Bool.false_and,
        Bool.and_true, Bool.xor_false, ↓reduceIte] at hb
      rw [u_bit _ _ hi]; exact hb
    · apply u32_ext; intro i hi
      have hb := congrArg (fun v : BitVec 64 => v.getLsbD (32 + i)) h
      simp only [packPair, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        maskLo32_bit (32 + i) (by omega), maskLo32_bit i (by omega),
        ofNat_u32_bit a (32 + i) (by omega), ofNat_u32_bit b i (by omega),
        show ¬ (32 + i < 32) by omega, show 32 ≤ 32 + i by omega, show 32 + i < 64 by omega,
        show 32 + i - 32 = i by omega, decide_eq_true hi, decide_true, decide_false,
        hi, Bool.not_false, Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_xor, ↓reduceIte] at hb
      rw [u_bit _ _ hi]; exact hb
  · rintro ⟨rfl, rfl⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h32 : i < 32
    · simp only [packPair, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        maskLo32_bit i hi, ofNat_u32_bit (u x) i hi, u_bit _ _ h32,
        h32, decide_true, Bool.not_true, Bool.and_false, Bool.false_and,
        Bool.and_true, Bool.xor_false, ↓reduceIte]
    · have hlt : i - 32 < 32 := by omega
      simp only [packPair, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        maskLo32_bit i hi, maskLo32_bit (i - 32) (by omega),
        ofNat_u32_bit (u x) i hi, ofNat_u32_bit (u y) (i - 32) (by omega), u_bit _ _ hlt,
        h32, show 32 ≤ i by omega, decide_eq_true hlt, decide_true, decide_false,
        decide_eq_true hi, hlt, Bool.not_false, Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_xor, ↓reduceIte]

theorem packPair_inj {a₁ b₁ a₂ b₂ : UInt32} (h : packPair a₁ b₁ = packPair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hx : ∀ x : UInt32, BitVec.ofNat 64 x.toNat &&& maskLo32 = BitVec.ofNat 64 x.toNat := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, maskLo32_bit i hi, ofNat_u32_bit x i hi]
    by_cases h32 : i < 32 <;> simp [h32]
  have h' : (BitVec.ofNat 64 a₁.toNat &&& maskLo32) ^^^ ((BitVec.ofNat 64 b₁.toNat &&& maskLo32) <<< 32) =
      packPair a₂ b₂ := by
    rw [hx a₁, hx b₁]; exact h
  obtain ⟨ha, hb⟩ := (packPair_eq_iff _ _ a₂ b₂).1 h'
  rw [u_ofNat, UInt32.ofNat_toNat] at ha hb
  exact ⟨ha, hb⟩

theorem anchorNatOfW8_inj {d₁ d₂ : Blake3.W8} (h : anchorNatOfW8 d₁ = anchorNatOfW8 d₂) : d₁ = d₂ := by
  have hd := congrArg digestWords h
  rw [digestWords_anchorNatOfW8, digestWords_anchorNatOfW8] at hd
  simp only [packW8, List.cons.injEq, and_true] at hd
  obtain ⟨e01, e23, e45, e67⟩ := hd
  obtain ⟨e0, e1⟩ := packPair_inj e01
  obtain ⟨e2, e3⟩ := packPair_inj e23
  obtain ⟨e4, e5⟩ := packPair_inj e45
  obtain ⟨e6, e7⟩ := packPair_inj e67
  apply Vector.ext; intro idx hidx
  rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Allocate `Blake3Slab.freshWords = 800` fresh sequential words and emit the 800 `BLAKE3` compression rows. -/
def allocBlake3Compress (inp : Blake3Slab.Inputs) : SlabM Nat :=
  ⟨fun s =>
    let base := s.nextWord
    let rows := Blake3Slab.compressRows inp base
    (base, { s with nextWord := base + Blake3Slab.freshWords,
                    rowsRev := rows.reverse ++ s.rowsRev }),
   fun _ => ⟨by dsimp only; omega, fun _ h => List.mem_append_right _ h, ⟨[], by simp⟩, fun _ h => h⟩⟩

theorem allocBlake3Compress_sound (w : Nat → BitVec 64) (inp : Blake3Slab.Inputs) :
    SlabSound w (allocBlake3Compress inp)
      (fun base => ∀ r ∈ Blake3Slab.compressRows inp base, r.Sat w) := ⟨by
  intro s hsat r hr
  exact hsat.1 r (List.mem_append_left _ (List.mem_reverse.mpr hr))⟩

/-- `srl 32` evaluated via `SlabShiftOp.eval` is `x >>> 32`. -/
theorem eval_srl32 (x : BitVec 64) : (SlabShiftOp.srl 32).eval x = x >>> 32 := by
  show (if (32 : UInt8).toNat ≥ 64 then 0#64 else x >>> (32 : UInt8).toNat) = x >>> 32
  rfl

/-- `sll 32` evaluated via `SlabShiftOp.eval` is `x <<< 32`. -/
theorem eval_sll32 (x : BitVec 64) : (SlabShiftOp.sll 32).eval x = x <<< 32 := by
  show (if (32 : UInt8).toNat ≥ 64 then 0#64 else x <<< (32 : UInt8).toNat) = x <<< 32
  rfl

theorem u_ofNat_shiftRight32 (seq : Nat) (hs : seq < 2 ^ 64) :
    u ((BitVec.ofNat 64 seq) >>> 32) = UInt32.ofNat (seq / 2 ^ 32) := by
  have heq : (BitVec.ofNat 64 seq) >>> 32 = BitVec.ofNat 64 (seq / 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  rw [heq, u_ofNat]

/-! ## 3. `V_solana_records_wprg` Circuit Construction & Shape -/

/-- Public inputs of `V_solana_records_wprg` (21 words, `0..20`). -/
structure RecordsPub where
  stmt : W4
  program : W4
  genesis : W4
  seq : WWord
  root : W4
  anchor : W4

def allocRecordsPub : SlabM RecordsPub := do
  let stmt ← allocPubW4
  let program ← allocPubW4
  let genesis ← allocPubW4
  let seq ← allocPubWord
  let root ← allocPubW4
  let anchor ← allocPubW4
  return ⟨stmt, program, genesis, seq, root, anchor⟩

/-- Complete body of `V_solana_records_wprg` returning the final verdict mask `SlabLin`
(all rows are sequential `defW` / `Blake3Slab.compressRows` rows defining words `25 .. 917`). -/
def recordsCheckW (cfg : RecordsConfig) (pub : RecordsPub) (bankHash : W4) : SlabM SlabLin := do
  let key := configBlake3Key cfg.program cfg.genesis
  -- Step A: unpack `root`, `bankHash`, `seq` high halves and pin BLAKE3 key/IV/params (23 rows, words 25..47)
  let rHi0 ← linW (pub.root.w0.shift (.srl 32))
  let rHi1 ← linW (pub.root.w1.shift (.srl 32))
  let rHi2 ← linW (pub.root.w2.shift (.srl 32))
  let rHi3 ← linW (pub.root.w3.shift (.srl 32))
  let bHi0 ← linW (bankHash.w0.shift (.srl 32))
  let bHi1 ← linW (bankHash.w1.shift (.srl 32))
  let bHi2 ← linW (bankHash.w2.shift (.srl 32))
  let bHi3 ← linW (bankHash.w3.shift (.srl 32))
  let seqHi ← linW (pub.seq.shift (.srl 32))
  let cv0 ← linW (.const (BitVec.ofNat 64 key[0].toNat))
  let cv1 ← linW (.const (BitVec.ofNat 64 key[1].toNat))
  let cv2 ← linW (.const (BitVec.ofNat 64 key[2].toNat))
  let cv3 ← linW (.const (BitVec.ofNat 64 key[3].toNat))
  let cv4 ← linW (.const (BitVec.ofNat 64 key[4].toNat))
  let cv5 ← linW (.const (BitVec.ofNat 64 key[5].toNat))
  let cv6 ← linW (.const (BitVec.ofNat 64 key[6].toNat))
  let cv7 ← linW (.const (BitVec.ofNat 64 key[7].toNat))
  let iv0 ← linW (.const (BitVec.ofNat 64 Blake3.iv[0].toNat))
  let iv1 ← linW (.const (BitVec.ofNat 64 Blake3.iv[1].toNat))
  let iv2 ← linW (.const (BitVec.ofNat 64 Blake3.iv[2].toNat))
  let iv3 ← linW (.const (BitVec.ofNat 64 Blake3.iv[3].toNat))
  let lenW ← linW (.const 64#64)
  let flagsW ← linW (.const (BitVec.ofNat 64 batchCompressFlags.toNat))
  let cvVec : Vector Nat 8 := #v[cv0.idx, cv1.idx, cv2.idx, cv3.idx, cv4.idx, cv5.idx, cv6.idx, cv7.idx]
  let msgVec : Vector Nat 16 :=
    #v[pub.root.w0.idx, rHi0.idx, pub.root.w1.idx, rHi1.idx,
       pub.root.w2.idx, rHi2.idx, pub.root.w3.idx, rHi3.idx,
       bankHash.w0.idx, bHi0.idx, bankHash.w1.idx, bHi1.idx,
       bankHash.w2.idx, bHi2.idx, bankHash.w3.idx, bHi3.idx]
  let paramVec : Vector Nat 4 := #v[pub.seq.idx, seqHi.idx, lenW.idx, flagsW.idx]
  let ivVec : Vector Nat 4 := #v[iv0.idx, iv1.idx, iv2.idx, iv3.idx]
  let inp : Blake3Slab.Inputs := ⟨fun i => cvVec[i], fun i => msgVec[i], fun i => paramVec[i], fun i => ivVec[i]⟩
  -- Step B: full 7-round Solana BLAKE3 keyed compression (800 rows, words 48..847)
  let base ← allocBlake3Compress inp
  let outBase := base + 784
  -- Step C: mask low 32 bits of BLAKE3 output and pack into 4 × 64-bit words (12 rows, words 848..859)
  let lo0 ← andW (SlabLin.word (outBase + 0)) (.const maskLo32)
  let lo1 ← andW (SlabLin.word (outBase + 1)) (.const maskLo32)
  let lo2 ← andW (SlabLin.word (outBase + 2)) (.const maskLo32)
  let lo3 ← andW (SlabLin.word (outBase + 3)) (.const maskLo32)
  let lo4 ← andW (SlabLin.word (outBase + 4)) (.const maskLo32)
  let lo5 ← andW (SlabLin.word (outBase + 5)) (.const maskLo32)
  let lo6 ← andW (SlabLin.word (outBase + 6)) (.const maskLo32)
  let lo7 ← andW (SlabLin.word (outBase + 7)) (.const maskLo32)
  let pk0 ← linW (lo0.lin.xor (lo1.shift (.sll 32)))
  let pk1 ← linW (lo2.lin.xor (lo3.shift (.sll 32)))
  let pk2 ← linW (lo4.lin.xor (lo5.shift (.sll 32)))
  let pk3 ← linW (lo6.lin.xor (lo7.shift (.sll 32)))
  let outPack : W4 := ⟨pk0, pk1, pk2, pk3⟩
  -- Step D: check computed BLAKE3 digest against the dynamic public `anchorDigest` (6 rows, words 860..865)
  let anchorOk ← eqW4MaskW outPack pub.anchor
  -- Step E: domain & non-triviality checks (43 rows, words 866..908)
  let progOk ← eqW4ConstMaskW pub.program
    (u256Limb cfg.program 0) (u256Limb cfg.program 1) (u256Limb cfg.program 2) (u256Limb cfg.program 3)
  let genOk ← eqW4ConstMaskW pub.genesis
    (u256Limb cfg.genesis 0) (u256Limb cfg.genesis 1) (u256Limb cfg.genesis 2) (u256Limb cfg.genesis 3)
  let seqLoOk ← leW (.const (BitVec.ofNat 64 cfg.minSlot)) (.word pub.seq)
  let seqHiOk := lt2p63Mask pub.seq
  let rootZero ← eqW4ConstMaskW pub.root 0#64 0#64 0#64 0#64
  let rootEmpty ← eqW4ConstMaskW pub.root
    (u256Limb emptyRoot16 0) (u256Limb emptyRoot16 1) (u256Limb emptyRoot16 2) (u256Limb emptyRoot16 3)
  let stmtZero ← eqW4ConstMaskW pub.stmt 0#64 0#64 0#64 0#64
  let bankZero ← eqW4ConstMaskW bankHash 0#64 0#64 0#64 0#64
  let anchorZero ← eqW4ConstMaskW pub.anchor 0#64 0#64 0#64 0#64
  -- Step F: combine all 10 checks into one mask (9 rows, words 909..917)
  let c0 ← andW anchorOk progOk
  let c1 ← andW c0.lin genOk
  let c2 ← andW c1.lin seqLoOk
  let c3 ← andW c2.lin seqHiOk
  let c4 ← andW c3.lin rootZero.not
  let c5 ← andW c4.lin rootEmpty.not
  let c6 ← andW c5.lin stmtZero.not
  let c7 ← andW c6.lin bankZero.not
  let c8 ← andW c7.lin anchorZero.not
  return c8.lin

/-- Public verdict output word: `verdict = allOk &&& 1#64` (1 row, word `918`, marked public). -/
def recordsVerdictW (allOk : SlabLin) : SlabM WWord := do
  let v ← allocPubWord
  emitRow ⟨allOk, .const 1#64, v.lin⟩
  return v

/-- Complete `SlabM` program of `V_solana_records_wprg`. -/
def solanaRecordsProg (cfg : RecordsConfig) : SlabM (RecordsPub × W4 × WWord) := do
  let pub ← allocRecordsPub
  let bankHash ← allocPrivW4
  let allOk ← recordsCheckW cfg pub bankHash
  let v ← recordsVerdictW allOk
  return (pub, bankHash, v)

/-- The canonical outer `WPRG` finality circuit `V_solana_records_wprg` for `cfg`. -/
def solanaRecordsCircuit (cfg : RecordsConfig) : SlabCircuit :=
  SlabM.build (solanaRecordsProg cfg)

/-- Exact fixed dimensions of `V_solana_records_wprg` (independent of `cfg`). -/
def recordsInputWords : Nat := 25
def recordsNumWords : Nat := 919
def recordsNumRows : Nat := 894
def recordsVerdictWord : Nat := 918

theorem recordsVerdictWord_eq : recordsVerdictWord = WhirOrderGate.recordsVerdictWord := rfl

/-! ### Structural Shape Proofs (Uniform Over Every `RecordsConfig`) -/

/-- State delta of a `SlabM` computation that adds `dw` words, `dr` AND rows, `0` mul rows, and no public I/O. -/
private structure StepShape {α : Type} (m : SlabM α) (dw dr : Nat) : Prop where
  nw : ∀ s, (m.run s).2.nextWord = s.nextWord + dw
  nr : ∀ s, (m.run s).2.rowsRev.length = s.rowsRev.length + dr
  nm : ∀ s, (m.run s).2.mulRowsRev = s.mulRowsRev
  np : ∀ s, (m.run s).2.pubIoRev = s.pubIoRev

private theorem stepShape_bind {α β : Type} {m : SlabM α} {f : α → SlabM β} {dw1 dr1 dw2 dr2 : Nat}
    (hm : StepShape m dw1 dr1) (hf : ∀ a, StepShape (f a) dw2 dr2) :
    StepShape (m >>= f) (dw1 + dw2) (dr1 + dr2) :=
  ⟨fun s => by simp only [SlabM.run_bind]; rw [(hf _).nw, hm.nw]; omega,
   fun s => by simp only [SlabM.run_bind]; rw [(hf _).nr, hm.nr]; omega,
   fun s => by simp only [SlabM.run_bind]; rw [(hf _).nm, hm.nm],
   fun s => by simp only [SlabM.run_bind]; rw [(hf _).np, hm.np]⟩

private theorem stepShape_pure {α : Type} (a : α) : StepShape (pure a) 0 0 :=
  ⟨fun _ => by simp, fun _ => by simp, fun _ => rfl, fun _ => rfl⟩

private theorem stepShape_defW (row : WWord → SlabAndRow) : StepShape (defW row) 1 1 :=
  ⟨fun _ => rfl, fun _ => by simp [defW, allocPrivWord, emitRow, SlabM.run_bind, SlabM.run_pure],
   fun _ => rfl, fun _ => rfl⟩

private theorem stepShape_linW (l : SlabLin) : StepShape (linW l) 1 1 := stepShape_defW _
private theorem stepShape_andW (a b : SlabLin) : StepShape (andW a b) 1 1 := stepShape_defW _
private theorem stepShape_addW (a b : Opd) : StepShape (addW a b) 1 1 := stepShape_defW _
private theorem stepShape_leW (a b : Opd) : StepShape (leW a b) 1 1 :=
  stepShape_bind (stepShape_addW _ _) (fun _ => stepShape_pure _)
private theorem stepShape_isZero (x : WWord) : StepShape (isZeroMaskW x) 2 2 :=
  stepShape_bind (stepShape_addW _ _) fun _ => stepShape_bind (stepShape_andW _ _) fun _ => stepShape_pure _
private theorem stepShape_eqW4 (x : W4) (c0 c1 c2 c3 : BitVec 64) :
    StepShape (eqW4ConstMaskW x c0 c1 c2 c3) 6 6 :=
  stepShape_bind (stepShape_andW _ _) fun _ =>
  stepShape_bind (stepShape_andW _ _) fun _ =>
  stepShape_bind (stepShape_andW _ _) fun _ =>
  stepShape_bind (stepShape_linW _) fun _ => stepShape_isZero _
private theorem stepShape_eqW4Mask (x y : W4) :
    StepShape (eqW4MaskW x y) 6 6 :=
  stepShape_bind (stepShape_andW _ _) fun _ =>
  stepShape_bind (stepShape_andW _ _) fun _ =>
  stepShape_bind (stepShape_andW _ _) fun _ =>
  stepShape_bind (stepShape_linW _) fun _ => stepShape_isZero _
private theorem stepShape_orMask (a b : SlabLin) : StepShape (orMaskW a b) 1 1 :=
  stepShape_bind (stepShape_andW _ _) fun _ => stepShape_pure _
private theorem stepShape_blake3 (inp : Blake3Slab.Inputs) :
    StepShape (allocBlake3Compress inp) 800 800 :=
  ⟨fun _ => rfl,
   fun s => by
     show ((Blake3Slab.compressRows inp s.nextWord).reverse ++ s.rowsRev).length = s.rowsRev.length + 800
     rw [List.length_append, List.length_reverse, Blake3Slab.compressRows_length]; omega,
   fun _ => rfl, fun _ => rfl⟩

private theorem stepShape_eq {α : Type} {m : SlabM α} {dw dr dw' dr' : Nat}
    (h : StepShape m dw dr) (h1 : dw = dw') (h2 : dr = dr') : StepShape m dw' dr' :=
  h1 ▸ h2 ▸ h

private theorem stepShape_recordsCheckW (cfg : RecordsConfig) (pub : RecordsPub) (bh : W4) :
    StepShape (recordsCheckW cfg pub bh) 893 893 := by
  unfold recordsCheckW
  refine stepShape_eq ?_ rfl rfl
  refine stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_blake3 _) fun _ =>
    stepShape_bind (stepShape_andW _ _) fun _ =>
    stepShape_bind (stepShape_andW _ _) fun _ =>
    stepShape_bind (stepShape_andW _ _) fun _ =>
    stepShape_bind (stepShape_andW _ _) fun _ =>
    stepShape_bind (stepShape_andW _ _) fun _ =>
    stepShape_bind (stepShape_andW _ _) fun _ =>
    stepShape_bind (stepShape_andW _ _) fun _ =>
    stepShape_bind (stepShape_andW _ _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_linW _) fun _ =>
    stepShape_bind (stepShape_eqW4Mask _ _) fun _ =>
    stepShape_bind (stepShape_eqW4 _ _ _ _ _) fun _ =>
    stepShape_bind (stepShape_eqW4 _ _ _ _ _) fun _ =>
    stepShape_bind (stepShape_leW _ _) fun _ =>
    stepShape_bind (stepShape_eqW4 _ _ _ _ _) fun _ =>
    stepShape_bind (stepShape_eqW4 _ _ _ _ _) fun _ =>
    stepShape_bind (stepShape_eqW4 _ _ _ _ _) fun _ =>
    stepShape_bind (stepShape_eqW4 _ _ _ _ _) fun _ =>
    stepShape_bind (stepShape_eqW4 _ _ _ _ _) fun _ =>
    stepShape_bind (stepShape_andW _ _) fun _ =>
    stepShape_bind (stepShape_andW _ _) fun _ =>
    stepShape_bind (stepShape_andW _ _) fun _ =>
    stepShape_bind (stepShape_andW _ _) fun _ =>
    stepShape_bind (stepShape_andW _ _) fun _ =>
    stepShape_bind (stepShape_andW _ _) fun _ =>
    stepShape_bind (stepShape_andW _ _) fun _ =>
    stepShape_bind (stepShape_andW _ _) fun _ =>
    stepShape_bind (stepShape_andW _ _) fun _ => stepShape_pure _

/-- **Uniform structural shape of `V_solana_records_wprg`**: for EVERY `RecordsConfig`, the circuit has
exactly `919` words (`< 2^10 ≤ 2^14`), `894 = 919 - 25` pure AND rows, `0` multiplication rows,
and `22` public words `[0, ..., 20, 918]`. -/
theorem solanaRecordsCircuit_shape (cfg : RecordsConfig) :
    (solanaRecordsCircuit cfg).numWords = recordsNumWords ∧
    (solanaRecordsCircuit cfg).andRows.length = recordsNumRows ∧
    (solanaRecordsCircuit cfg).mulRows = [] ∧
    (solanaRecordsCircuit cfg).pubIoWords = List.range 21 ++ [recordsVerdictWord] := by
  unfold solanaRecordsCircuit SlabM.build solanaRecordsProg
  simp only [SlabM.run_bind, SlabM.run_pure, SlabSt.toCircuit]
  have chk := stepShape_recordsCheckW cfg (allocRecordsPub.run SlabSt.empty).1 (allocPrivW4.run (allocRecordsPub.run SlabSt.empty).2).1
  have n := chk.nw (allocPrivW4.run (allocRecordsPub.run SlabSt.empty).2).2
  have r := chk.nr (allocPrivW4.run (allocRecordsPub.run SlabSt.empty).2).2
  have m := chk.nm (allocPrivW4.run (allocRecordsPub.run SlabSt.empty).2).2
  have p := chk.np (allocPrivW4.run (allocRecordsPub.run SlabSt.empty).2).2
  generalize (recordsCheckW cfg (allocRecordsPub.run SlabSt.empty).1 (allocPrivW4.run (allocRecordsPub.run SlabSt.empty).2).1).run
    (allocPrivW4.run (allocRecordsPub.run SlabSt.empty).2).2 = c at n r m p ⊢
  have n : c.2.nextWord = 918 := n.trans (by decide)
  have r : c.2.rowsRev.length = 893 := r.trans (by decide)
  have m : c.2.mulRowsRev = [] := m.trans rfl
  have p : c.2.pubIoRev = (List.range 21).reverse := p.trans (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show c.2.nextWord + 1 = 919; omega
  · rw [List.length_reverse]; show c.2.rowsRev.length + 1 = 894; omega
  · show c.2.mulRowsRev.reverse = []; rw [m]; rfl
  · show (c.2.nextWord :: c.2.pubIoRev).reverse = List.range 21 ++ [918]
    rw [n, p, List.reverse_cons, List.reverse_reverse]

/-- Exact `WPRG` solvability invariant (`numWords = inputWords + andRows.length`). -/
theorem solanaRecordsCircuit_solvable_shape (cfg : RecordsConfig) :
    (solanaRecordsCircuit cfg).numWords =
      recordsInputWords + (solanaRecordsCircuit cfg).andRows.length := by
  obtain ⟨hw, hr, _, _⟩ := solanaRecordsCircuit_shape cfg
  rw [hw, hr]; rfl

/-! ## 4. Format-3 `WPRG` Key, Public Words & `WhirOrderGate` Parity -/

/-- Format-3 `WPRG` binary encoding of `V_solana_records_wprg` (`inputWords = 25`,
`outputOffset = 918`, `outputWords = 1`). -/
def recordsWprg (cfg : RecordsConfig) : ByteArray :=
  PanZk.Pool.PoolSpend.encodeSlabCircuitWprg (solanaRecordsCircuit cfg)
    recordsInputWords recordsVerdictWord 1

/-- Unrepeated (`k = 0`) `SolanaKeccakSlab` VK payload for `V_solana_records_wprg`. -/
def recordsVkPayload (cfg : RecordsConfig) : List UInt8 :=
  vkPayload (recordsWprg cfg) 0

/-- Canonical `vkDigest` pinned in `WhirOrderGate.Params.vk`. -/
def vkDigest (cfg : RecordsConfig) : Nat :=
  keccakNat (recordsVkPayload cfg)

theorem vkDigest_lt (cfg : RecordsConfig) : vkDigest cfg < 2 ^ 256 :=
  Erc8551.Verifier.keccak_lt _

/-- Public `(wordIndex, u64)` pairs of `V_solana_records_wprg` for `(cfg, seq, root, anchor, verdict)`. -/
def recordsPublicPairs (cfg : RecordsConfig) (seq root anchor : Nat) (verdict : BitVec 64 := 1#64) :
    List (Nat × BitVec 64) :=
  WhirOrderGate.word4Pairs 0 (configStatement cfg seq root anchor) ++
  WhirOrderGate.word4Pairs 4 cfg.program ++
  WhirOrderGate.word4Pairs 8 cfg.genesis ++
  [(12, BitVec.ofNat 64 seq)] ++
  WhirOrderGate.word4Pairs 13 root ++
  WhirOrderGate.word4Pairs 17 anchor ++
  [(recordsVerdictWord, verdict)]

/-- Public word values in `pubIoWords` order. -/
def recordsPublicWords (cfg : RecordsConfig) (seq root anchor : Nat) (verdict : BitVec 64 := 1#64) :
    List (BitVec 64) :=
  digestWords (configStatement cfg seq root anchor) ++
  digestWords cfg.program ++
  digestWords cfg.genesis ++
  [BitVec.ofNat 64 seq] ++
  digestWords root ++
  digestWords anchor ++
  [verdict]

theorem recordsPublicPairs_values (cfg : RecordsConfig) (seq root anchor : Nat) (verdict : BitVec 64) :
    (recordsPublicPairs cfg seq root anchor verdict).map (·.2) = recordsPublicWords cfg seq root anchor verdict := by
  simp [recordsPublicPairs, recordsPublicWords, WhirOrderGate.word4Pairs, digestWords]

theorem recordsPublicPairs_indices (cfg : RecordsConfig) (seq root anchor : Nat) (verdict : BitVec 64) :
    (recordsPublicPairs cfg seq root anchor verdict).map (·.1) = (solanaRecordsCircuit cfg).pubIoWords := by
  rw [(solanaRecordsCircuit_shape cfg).2.2.2]
  simp [recordsPublicPairs, WhirOrderGate.word4Pairs]
  decide

/-- The `SolanaKeccakSlab` statements root (`keccak256(0x0100 ‖ keccak256(blockBytes))`) for `(cfg, seq, root, anchor)`. -/
def recordsStatementsRoot (cfg : RecordsConfig) (seq root anchor : Nat) : Nat :=
  rootOf (blockBytes (recordsPublicPairs cfg seq root anchor 1#64))

/-- Exact parity between `SolanaRecordsWprg.recordsPublicPairs` and `WhirOrderGate.recordsPairs`. -/
theorem recordsPublicPairs_eq_gate {cfg : RecordsConfig} {p : Params}
    (hp : cfg.program = p.program) (hg : cfg.genesis = p.genesis) (seq root anchor : Nat) :
    recordsPublicPairs cfg seq root anchor 1#64 = WhirOrderGate.recordsPairs p seq root anchor := by
  simp [recordsPublicPairs, WhirOrderGate.recordsPairs, configStatement, statement,
    recordsVerdictWord_eq, hp, hg]

/-- Exact parity between `SolanaRecordsWprg.recordsStatementsRoot` and `WhirOrderGate.statementsRoot`. -/
theorem recordsStatementsRoot_eq_gate {cfg : RecordsConfig} {p : Params}
    (hp : cfg.program = p.program) (hg : cfg.genesis = p.genesis) (seq root anchor : Nat) :
    recordsStatementsRoot cfg seq root anchor = WhirOrderGate.statementsRoot p seq root anchor := by
  unfold recordsStatementsRoot WhirOrderGate.statementsRoot
  rw [recordsPublicPairs_eq_gate hp hg]

/-! ## 5. Circuit Soundness (`RecordsStatementOk`) -/

/-- What every trace of `V_solana_records_wprg` with verdict `1#64` says of `(program, genesis, seq, root, anchor)`. -/
structure RecordsStatementOk (cfg : RecordsConfig) (program genesis seq root anchor : Nat) : Prop where
  programEq : program = cfg.program
  genesisEq : genesis = cfg.genesis
  seqMin : cfg.minSlot ≤ seq
  seqSmall : seq < 2 ^ 63
  rootNonZero : root ≠ 0
  rootNonEmpty : root ≠ emptyRoot16
  stmtNonZero : configStatement cfg seq root anchor ≠ 0
  anchorNonZero : anchor ≠ 0
  anchored : ∃ bankHash : Nat, bankHash < 2 ^ 256 ∧ bankHash ≠ 0 ∧
    batchAnchorDigest cfg.program cfg.genesis seq root bankHash = anchor

theorem solanaRecordsProg_pub (cfg : RecordsConfig) (w : Nat → BitVec 64) (s : SlabSt) :
    let q := (solanaRecordsProg cfg).run s
    q.2.pubIoRev.reverse.map w =
      s.pubIoRev.reverse.map w ++
      (q.1.1.stmt.vals w ++ q.1.1.program.vals w ++ q.1.1.genesis.vals w ++
       [q.1.1.seq.val w] ++ q.1.1.root.vals w ++ q.1.1.anchor.vals w ++ [q.1.2.2.val w]) := by
  unfold solanaRecordsProg
  simp only [SlabM.run_bind, SlabM.run_pure]
  have hv : ∀ (m : SlabLin) (t : SlabSt),
      ((recordsVerdictW m).run t).2.pubIoRev = ((recordsVerdictW m).run t).1.idx :: t.pubIoRev :=
    fun _ _ => rfl
  have hchk := fun pub bh => (stepShape_recordsCheckW cfg pub bh).np
  rw [hv, hchk]
  simp [allocRecordsPub, allocPubW4, allocPrivW4, allocPubWord, allocPrivWord,
    W4.vals, WWord.val, List.append_assoc]

private theorem leW_any_sound (w : Nat → BitVec 64) (a b : Opd) :
    SlabSound w (leW a b) (fun m => ∃ bo : Bool, m.eval w = maskOf bo ∧
      ((a.val w).toNat < 2 ^ 63 → (b.val w).toNat < 2 ^ 63 →
        bo = decide ((a.val w).toNat ≤ (b.val w).toNat))) := by
  unfold leW
  apply (addW_sound w _ _).step; intro d hd
  refine .pure w _ ⟨(d.val w).getLsbD 63, eval_signOf d w, fun ha hb => ?_⟩
  rw [hd, Opd.val_not]
  have int : ∀ x : BitVec 64, ∃ n : Nat, x.toNat = n ∧ x = BitVec.ofInt 64 (n : Int) := fun x =>
    ⟨_, rfl, by rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
  obtain ⟨m, m1, m2⟩ := int (a.val w)
  obtain ⟨n, n1, n2⟩ := int (b.val w)
  rw [m1] at ha ⊢
  rw [n1] at hb ⊢
  rw [m2, n2, PanZk.Zkvm.WithdrawalScreen.not_ofInt, ← BitVec.ofInt_add,
    PanZk.Zkvm.WithdrawalScreen.sign_ofInt (by omega) (by omega)]
  exact decide_eq_decide.mpr (by omega)

private theorem maskOf_verdict_eq_one {b : Bool} (h : maskOf b &&& 1#64 = 1#64) : b = true := by
  cases b
  · simp [maskOf] at h
  · rfl

private theorem recordsVerdictW_sound (w : Nat → BitVec 64) (m : SlabLin) :
    SlabSound w (recordsVerdictW m) (fun v => v.val w = m.eval w &&& 1#64) := by
  unfold recordsVerdictW
  apply (allocPubWord_sound w).step; intro v _
  apply (emitRow_sound w _).step; intro _ row
  have sat := (andRow_sat_iff w m (.const 1#64) v.lin).1 row
  rw [WWord.eval_lin, eval_const] at sat
  exact .pure w _ sat

/-- What the rows of the check say of the words that they are given. -/
theorem recordsCheckW_sound (w : Nat → BitVec 64) {cfg : RecordsConfig} {program genesis seq root anchor : Nat}
    (hp : program < 2 ^ 256) (hg : genesis < 2 ^ 256) (hs : seq < 2 ^ 64) (hr : root < 2 ^ 256)
    (ha : anchor < 2 ^ 256) (pub : RecordsPub) (bhW : W4) :
    SlabSound w (recordsCheckW cfg pub bhW) (fun ok =>
      1#64 = ok.eval w &&& 1#64 →
      pub.stmt.vals w = digestWords (configStatement cfg seq root anchor) →
      pub.program.vals w = digestWords program →
      pub.genesis.vals w = digestWords genesis →
      pub.seq.val w = BitVec.ofNat 64 seq →
      pub.root.vals w = digestWords root →
      pub.anchor.vals w = digestWords anchor →
      RecordsStatementOk cfg program genesis seq root anchor ∧
        natOfDigestWords (pub.root.w0.val w) (pub.root.w1.val w) (pub.root.w2.val w) (pub.root.w3.val w) = root ∧
        natOfDigestWords (bhW.w0.val w) (bhW.w1.val w) (bhW.w2.val w) (bhW.w3.val w) < 2 ^ 256 ∧
        batchAnchorDigest cfg.program cfg.genesis seq root
          (natOfDigestWords (bhW.w0.val w) (bhW.w1.val w) (bhW.w2.val w) (bhW.w3.val w)) = anchor) := by
  unfold recordsCheckW
  dsimp only
  -- Step A: 23 linW rows
  apply (linW_sound w _).step; intro rHi0 hrHi0
  apply (linW_sound w _).step; intro rHi1 hrHi1
  apply (linW_sound w _).step; intro rHi2 hrHi2
  apply (linW_sound w _).step; intro rHi3 hrHi3
  apply (linW_sound w _).step; intro bHi0 hbHi0
  apply (linW_sound w _).step; intro bHi1 hbHi1
  apply (linW_sound w _).step; intro bHi2 hbHi2
  apply (linW_sound w _).step; intro bHi3 hbHi3
  apply (linW_sound w _).step; intro seqHi hseqHi
  apply (linW_sound w _).step; intro cv0 hcv0
  apply (linW_sound w _).step; intro cv1 hcv1
  apply (linW_sound w _).step; intro cv2 hcv2
  apply (linW_sound w _).step; intro cv3 hcv3
  apply (linW_sound w _).step; intro cv4 hcv4
  apply (linW_sound w _).step; intro cv5 hcv5
  apply (linW_sound w _).step; intro cv6 hcv6
  apply (linW_sound w _).step; intro cv7 hcv7
  apply (linW_sound w _).step; intro iv0 hiv0
  apply (linW_sound w _).step; intro iv1 hiv1
  apply (linW_sound w _).step; intro iv2 hiv2
  apply (linW_sound w _).step; intro iv3 hiv3
  apply (linW_sound w _).step; intro lenW hlenW
  apply (linW_sound w _).step; intro flagsW hflagsW
  -- Step B: 800 BLAKE3 compression rows
  apply (allocBlake3Compress_sound w _).step; intro base hB3Rows
  -- Step C: 8 low-32 mask rows + 4 pack rows
  apply (andW_sound w _ _).step; intro lo0 hlo0
  apply (andW_sound w _ _).step; intro lo1 hlo1
  apply (andW_sound w _ _).step; intro lo2 hlo2
  apply (andW_sound w _ _).step; intro lo3 hlo3
  apply (andW_sound w _ _).step; intro lo4 hlo4
  apply (andW_sound w _ _).step; intro lo5 hlo5
  apply (andW_sound w _ _).step; intro lo6 hlo6
  apply (andW_sound w _ _).step; intro lo7 hlo7
  apply (linW_sound w _).step; intro pk0 hpk0
  apply (linW_sound w _).step; intro pk1 hpk1
  apply (linW_sound w _).step; intro pk2 hpk2
  apply (linW_sound w _).step; intro pk3 hpk3
  -- Step D: dynamic public anchor comparison (6 rows)
  apply (eqW4MaskW_sound w _ _).step; intro anchorOk hAnchorOk
  -- Step E: domain & non-triviality checks
  apply (eqW4ConstMaskW_sound w _ _ _ _ _).step; intro progOk hProgOk
  apply (eqW4ConstMaskW_sound w _ _ _ _ _).step; intro genOk hGenOk
  apply (leW_any_sound w _ _).step; intro seqLoOk ⟨bSeqLo, hSeqLoM, hSeqLoImpl⟩
  apply (eqW4ConstMaskW_sound w _ _ _ _ _).step; intro rootZero hRootZero
  apply (eqW4ConstMaskW_sound w _ _ _ _ _).step; intro rootEmpty hRootEmpty
  apply (eqW4ConstMaskW_sound w _ _ _ _ _).step; intro stmtZero hStmtZero
  apply (eqW4ConstMaskW_sound w _ _ _ _ _).step; intro bankZero hBankZero
  apply (eqW4ConstMaskW_sound w _ _ _ _ _).step; intro anchorZero hAnchorZero
  -- Step F: 9 conjunction rows + verdict output
  apply (andW_sound w _ _).step; intro c0 hc0
  apply (andW_sound w _ _).step; intro c1 hc1
  apply (andW_sound w _ _).step; intro c2 hc2
  apply (andW_sound w _ _).step; intro c3 hc3
  apply (andW_sound w _ _).step; intro c4 hc4
  apply (andW_sound w _ _).step; intro c5 hc5
  apply (andW_sound w _ _).step; intro c6 hc6
  apply (andW_sound w _ _).step; intro c7 hc7
  apply (andW_sound w _ _).step; intro c8 hc8
  refine .pure w _ fun hvSat hSt hPr hGn hSq hRt hAn => ?_
  have hc8M : c8.val w =
      maskOf (((((((((decide (W4.vals ⟨pk0, pk1, pk2, pk3⟩ w = pub.anchor.vals w) &&
        decide (pub.program.vals w = [u256Limb cfg.program 0, u256Limb cfg.program 1, u256Limb cfg.program 2, u256Limb cfg.program 3])) &&
        decide (pub.genesis.vals w = [u256Limb cfg.genesis 0, u256Limb cfg.genesis 1, u256Limb cfg.genesis 2, u256Limb cfg.genesis 3])) &&
        bSeqLo) &&
        decide ((pub.seq.val w).toNat < 2 ^ 63)) &&
        !decide (pub.root.vals w = [0#64, 0#64, 0#64, 0#64])) &&
        !decide (pub.root.vals w = [u256Limb emptyRoot16 0, u256Limb emptyRoot16 1, u256Limb emptyRoot16 2, u256Limb emptyRoot16 3])) &&
        !decide (pub.stmt.vals w = [0#64, 0#64, 0#64, 0#64])) &&
        !decide (bhW.vals w = [0#64, 0#64, 0#64, 0#64])) &&
        !decide (pub.anchor.vals w = [0#64, 0#64, 0#64, 0#64])) := by
    rw [hc8, WWord.eval_lin, hc7, WWord.eval_lin, hc6, WWord.eval_lin, hc5, WWord.eval_lin,
      hc4, WWord.eval_lin, hc3, WWord.eval_lin, hc2, WWord.eval_lin, hc1, WWord.eval_lin, hc0,
      hAnchorOk, hProgOk, hGenOk, hSeqLoM, eval_lt2p63Mask,
      eval_not, hRootZero, eval_not, hRootEmpty, eval_not, hStmtZero, eval_not, hBankZero,
      eval_not, hAnchorZero,
      maskOf_not, maskOf_not, maskOf_not, maskOf_not, maskOf_not]
    simp only [maskOf_and_maskOf]
  rw [WWord.eval_lin, hc8M] at hvSat
  have hAllT := maskOf_verdict_eq_one hvSat.symm
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hAllT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hAncEqW, hProgEqW⟩, hGenEqW⟩, hSeqLoB⟩, hSeq63⟩, hRootNzW⟩, hRootEmpW⟩, hStmtNzW⟩, hBankNzW⟩, hAnchorNzW⟩ := hAllT
  -- 1. Program & Genesis match cfg
  rw [← digestWords_eq_limbs, hPr] at hProgEqW
  rw [← digestWords_eq_limbs, hGn] at hGenEqW
  have hProgEq : program = cfg.program := digestWords_inj hp cfg.small.1 hProgEqW
  have hGenEq : genesis = cfg.genesis := digestWords_inj hg cfg.small.2.1 hGenEqW
  -- 2. Seq bounds
  have hSeqNat : (pub.seq.val w).toNat = seq := by
    rw [hSq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
  have hSeqLt63 : seq < 2 ^ 63 := by omega
  have hSeqMin : cfg.minSlot ≤ seq := by
    have h1 := hSeqLoImpl
      (by rw [Opd.val_const, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := cfg.small.2.2; omega)]; exact cfg.small.2.2)
      (by rw [Opd.val_word, Fin.val_zero, BitVec.shiftLeft_zero]; exact hSeq63)
    rw [hSeqLoB] at h1
    have h2 := of_decide_eq_true h1.symm
    rw [Opd.val_const, Opd.val_word, Fin.val_zero, BitVec.shiftLeft_zero, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := cfg.small.2.2; omega), hSeqNat] at h2
    exact h2
  -- 3. Non-triviality checks
  have hRootNz : root ≠ 0 := fun e => hRootNzW (by rw [hRt, e]; decide)
  have hRootEmp : root ≠ emptyRoot16 := fun e => hRootEmpW (by rw [hRt, e, digestWords_eq_limbs])
  have hStmtNz : configStatement cfg seq root anchor ≠ 0 := fun e => hStmtNzW (by rw [hSt, e]; decide)
  have hAncNz : anchor ≠ 0 := fun e => hAnchorNzW (by rw [hAn, e]; decide)
  -- 4. Reconstruct private witness `bankHash : Nat` (< 2^256) and invoke `Blake3Slab.compressRows_sound`
  let bh := natOfDigestWords (bhW.w0.val w) (bhW.w1.val w) (bhW.w2.val w) (bhW.w3.val w)
  have hbhLt : bh < 2 ^ 256 := natOfDigestWords_lt _ _ _ _
  have hbhDig : digestWords bh = bhW.vals w := digestWords_natOfDigestWords _ _ _ _
  have hbhNz : bh ≠ 0 := fun e => hBankNzW (by rw [← hbhDig, e]; decide)
  have rootEq : natOfDigestWords (pub.root.w0.val w) (pub.root.w1.val w)
      (pub.root.w2.val w) (pub.root.w3.val w) = root :=
    digestWords_inj (natOfDigestWords_lt _ _ _ _) hr ((digestWords_natOfDigestWords _ _ _ _).trans hRt)
  -- Extract each word equality from `hRt` and `hbhDig`
  have hRtW : pub.root.w0.val w = u256Limb root 0 ∧ pub.root.w1.val w = u256Limb root 1 ∧
      pub.root.w2.val w = u256Limb root 2 ∧ pub.root.w3.val w = u256Limb root 3 := by
    simpa [W4.vals, digestWords_eq_limbs] using hRt
  have hBhW' : bhW.w0.val w = u256Limb bh 0 ∧ bhW.w1.val w = u256Limb bh 1 ∧
      bhW.w2.val w = u256Limb bh 2 ∧ bhW.w3.val w = u256Limb bh 3 := by
    simpa [W4.vals, digestWords_eq_limbs] using hbhDig.symm
  -- Invoke `Blake3Slab.compressRows_sound`
  have hB3Out := Blake3Slab.compressRows_sound _ base w
    (configBlake3Key cfg.program cfg.genesis) (batchMsgWords root bh) seq 64 batchCompressFlags
    hB3Rows
    (fun ⟨i, hi⟩ => by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show u (cv0.val w) = _; rw [hcv0, eval_const, u_ofNat, UInt32.ofNat_toNat]; rfl
      · show u (cv1.val w) = _; rw [hcv1, eval_const, u_ofNat, UInt32.ofNat_toNat]; rfl
      · show u (cv2.val w) = _; rw [hcv2, eval_const, u_ofNat, UInt32.ofNat_toNat]; rfl
      · show u (cv3.val w) = _; rw [hcv3, eval_const, u_ofNat, UInt32.ofNat_toNat]; rfl
      · show u (cv4.val w) = _; rw [hcv4, eval_const, u_ofNat, UInt32.ofNat_toNat]; rfl
      · show u (cv5.val w) = _; rw [hcv5, eval_const, u_ofNat, UInt32.ofNat_toNat]; rfl
      · show u (cv6.val w) = _; rw [hcv6, eval_const, u_ofNat, UInt32.ofNat_toNat]; rfl
      · show u (cv7.val w) = _; rw [hcv7, eval_const, u_ofNat, UInt32.ofNat_toNat]; rfl)
    (fun ⟨i, hi⟩ => by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
          i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show u (pub.root.w0.val w) = _; rw [hRtW.1]; rfl
      · show u (rHi0.val w) = _; rw [hrHi0, WWord.eval_shift, eval_srl32, hRtW.1]; rfl
      · show u (pub.root.w1.val w) = _; rw [hRtW.2.1]; rfl
      · show u (rHi1.val w) = _; rw [hrHi1, WWord.eval_shift, eval_srl32, hRtW.2.1]; rfl
      · show u (pub.root.w2.val w) = _; rw [hRtW.2.2.1]; rfl
      · show u (rHi2.val w) = _; rw [hrHi2, WWord.eval_shift, eval_srl32, hRtW.2.2.1]; rfl
      · show u (pub.root.w3.val w) = _; rw [hRtW.2.2.2]; rfl
      · show u (rHi3.val w) = _; rw [hrHi3, WWord.eval_shift, eval_srl32, hRtW.2.2.2]; rfl
      · show u (bhW.w0.val w) = _; rw [hBhW'.1]; rfl
      · show u (bHi0.val w) = _; rw [hbHi0, WWord.eval_shift, eval_srl32, hBhW'.1]; rfl
      · show u (bhW.w1.val w) = _; rw [hBhW'.2.1]; rfl
      · show u (bHi1.val w) = _; rw [hbHi1, WWord.eval_shift, eval_srl32, hBhW'.2.1]; rfl
      · show u (bhW.w2.val w) = _; rw [hBhW'.2.2.1]; rfl
      · show u (bHi2.val w) = _; rw [hbHi2, WWord.eval_shift, eval_srl32, hBhW'.2.2.1]; rfl
      · show u (bhW.w3.val w) = _; rw [hBhW'.2.2.2]; rfl
      · show u (bHi3.val w) = _; rw [hbHi3, WWord.eval_shift, eval_srl32, hBhW'.2.2.2]; rfl)
    (fun ⟨k, hk⟩ => by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
      · show u (iv0.val w) = _; rw [hiv0, eval_const, u_ofNat, UInt32.ofNat_toNat]; rfl
      · show u (iv1.val w) = _; rw [hiv1, eval_const, u_ofNat, UInt32.ofNat_toNat]; rfl
      · show u (iv2.val w) = _; rw [hiv2, eval_const, u_ofNat, UInt32.ofNat_toNat]; rfl
      · show u (iv3.val w) = _; rw [hiv3, eval_const, u_ofNat, UInt32.ofNat_toNat]; rfl)
    (by show u (pub.seq.val w) = _; rw [hSq, u_ofNat])
    (by show u (seqHi.val w) = _; rw [hseqHi, WWord.eval_shift, eval_srl32, hSq, u_ofNat_shiftRight32 seq hs])
    (by show u (lenW.val w) = _; rw [hlenW, eval_const, u_ofNat]; rfl)
    (by show u (flagsW.val w) = _; rw [hflagsW, eval_const, u_ofNat, UInt32.ofNat_toNat])
  -- Show packed BLAKE3 output equals `digestWords (batchAnchorDigest cfg.program cfg.genesis seq root bh)`
  have hPackOut : W4.vals ⟨pk0, pk1, pk2, pk3⟩ w =
      digestWords (batchAnchorDigest cfg.program cfg.genesis seq root bh) := by
    rw [batchAnchorDigest, digestWords_anchorNatOfW8]
    have hl : ∀ (x : WWord) (k : Nat),
        x.val w = (SlabLin.word (base + 784 + k)).eval w &&& (SlabLin.const maskLo32).eval w →
        x.val w = w (base + 784 + k) &&& maskLo32 := fun x k h => by simpa [eval_word, eval_const] using h
    have hp' : ∀ (pk a b : WWord),
        pk.val w = (a.lin.xor (b.shift (.sll 32))).eval w →
        pk.val w = a.val w ^^^ (b.val w <<< 32) := fun pk a b h => by
      simpa [eval_xor, WWord.eval_lin, WWord.eval_shift, eval_sll32] using h
    have pairEq : ∀ (loA loB pk : WWord) (i j : Nat) (hi : i < 8) (hj : j < 8)
        (hA : loA.val w = w (base + 784 + i) &&& maskLo32)
        (hB : loB.val w = w (base + 784 + j) &&& maskLo32)
        (hPk : pk.val w = loA.val w ^^^ (loB.val w <<< 32)),
        pk.val w = packPair (blake3BatchDigest cfg.program cfg.genesis seq root bh)[i]
          (blake3BatchDigest cfg.program cfg.genesis seq root bh)[j] := by
      intro loA loB pk i j hi hj hA hB hPk
      rw [hPk, hA, hB]
      refine (packPair_eq_iff _ _ _ _).2 ⟨?_, ?_⟩
      · have oi := hB3Out ⟨i, by omega⟩
        simp only [blake3BatchDigest, Blake3.first8, Vector.getElem_ofFn, Fin.getElem_fin] at oi ⊢
        exact oi
      · have oj := hB3Out ⟨j, by omega⟩
        simp only [blake3BatchDigest, Blake3.first8, Vector.getElem_ofFn, Fin.getElem_fin] at oj ⊢
        exact oj
    simp only [W4.vals, packW8, List.cons.injEq, and_true]
    exact ⟨pairEq lo0 lo1 pk0 0 1 (by decide) (by decide) (hl lo0 0 hlo0) (hl lo1 1 hlo1) (hp' pk0 lo0 lo1 hpk0),
           pairEq lo2 lo3 pk1 2 3 (by decide) (by decide) (hl lo2 2 hlo2) (hl lo3 3 hlo3) (hp' pk1 lo2 lo3 hpk1),
           pairEq lo4 lo5 pk2 4 5 (by decide) (by decide) (hl lo4 4 hlo4) (hl lo5 5 hlo5) (hp' pk2 lo4 lo5 hpk2),
           pairEq lo6 lo7 pk3 6 7 (by decide) (by decide) (hl lo6 6 hlo6) (hl lo7 7 hlo7) (hp' pk3 lo6 lo7 hpk3)⟩
  have hAnchorEq : batchAnchorDigest cfg.program cfg.genesis seq root bh = anchor :=
    digestWords_inj (batchAnchorDigest_lt _ _ _ _ _) ha (hPackOut.symm.trans (hAncEqW.trans hAn))
  exact ⟨⟨hProgEq, hGenEq, hSeqMin, hSeqLt63, hRootNz, hRootEmp, hStmtNz, hAncNz,
    ⟨bh, hbhLt, hbhNz, hAnchorEq⟩⟩, rootEq, hbhLt, hAnchorEq⟩

/-- The records root decoded from the public input words of the trace. -/
def recordsRootOf (w : Nat → BitVec 64) : Nat := natOfDigestWords (w 13) (w 14) (w 15) (w 16)

theorem solanaRecordsProg_root (cfg : RecordsConfig) :
    ((solanaRecordsProg cfg).run SlabSt.empty).1.1.root = ⟨⟨13⟩, ⟨14⟩, ⟨15⟩, ⟨16⟩⟩ := by
  unfold solanaRecordsProg
  simp only [SlabM.run_bind, SlabM.run_pure]
  rfl

/-- The bank hash that a trace holds in its four private words (`21..24`). -/
def bankHashOf (w : Nat → BitVec 64) : Nat := natOfDigestWords (w 21) (w 22) (w 23) (w 24)

theorem solanaRecordsProg_bank (cfg : RecordsConfig) :
    ((solanaRecordsProg cfg).run SlabSt.empty).1.2.1 = ⟨⟨21⟩, ⟨22⟩, ⟨23⟩, ⟨24⟩⟩ := by
  unfold solanaRecordsProg
  simp only [SlabM.run_bind, SlabM.run_pure]
  rfl

/-- **What a trace with verdict `1#64` says**: every claim of `RecordsStatementOk`, and that the
public words decode to the exact `root`. The bank hash in the trace's private words
opens the public `anchorDigest` with the same `seq` and `root`. -/
theorem solanaRecordsCircuit_opens {cfg : RecordsConfig} {program genesis seq root anchor : Nat}
    (hp : program < 2 ^ 256) (hg : genesis < 2 ^ 256) (hs : seq < 2 ^ 64) (hr : root < 2 ^ 256)
    (ha : anchor < 2 ^ 256) {w : Nat → BitVec 64}
    (h : (solanaRecordsCircuit cfg).Sat
      (digestWords (configStatement cfg seq root anchor) ++ digestWords program ++ digestWords genesis ++
       [BitVec.ofNat 64 seq] ++ digestWords root ++ digestWords anchor ++ [1#64]) w) :
    RecordsStatementOk cfg program genesis seq root anchor ∧ recordsRootOf w = root ∧ bankHashOf w < 2 ^ 256 ∧
      batchAnchorDigest cfg.program cfg.genesis seq root (bankHashOf w) = anchor := by
  obtain ⟨hio, hand, hmul, -⟩ := (sat_iff_pubIo _ _ w).1 h
  have hrows : ((solanaRecordsProg cfg).run SlabSt.empty).2.RowsSat w :=
    (toCircuit_rows_iff w _).1 ⟨hand, hmul⟩
  have hpub := solanaRecordsProg_pub cfg w SlabSt.empty
  dsimp only at hpub
  rw [show SlabSt.empty.pubIoRev.reverse.map w = [] from rfl, List.nil_append] at hpub
  obtain ⟨q, hq⟩ : ∃ q, q = (solanaRecordsProg cfg).run SlabSt.empty := ⟨_, rfl⟩
  have words : (solanaRecordsCircuit cfg).pubIoWords = q.2.pubIoRev.reverse := by rw [hq]; rfl
  rw [words] at hio
  rw [← hq] at hpub hrows
  have hio' := hio.trans hpub
  have hlen21 : (digestWords (configStatement cfg seq root anchor) ++ digestWords program ++
      digestWords genesis ++ [BitVec.ofNat 64 seq] ++ digestWords root ++ digestWords anchor).length =
      (q.1.1.stmt.vals w ++ q.1.1.program.vals w ++ q.1.1.genesis.vals w ++
       [q.1.1.seq.val w] ++ q.1.1.root.vals w ++ q.1.1.anchor.vals w).length := by
    simp [digestWords, W4.vals]
  obtain ⟨hpre, hverd⟩ := List.append_inj hio' hlen21
  have hv1 : q.1.2.2.val w = 1#64 := (List.cons.inj hverd).1.symm
  obtain ⟨hpre0, hanc⟩ := List.append_inj hpre (by simp [digestWords, W4.vals])
  obtain ⟨hpre1, hroot⟩ := List.append_inj hpre0 (by simp [digestWords, W4.vals])
  obtain ⟨hpre2, hseq⟩ := List.append_inj hpre1 (by simp [digestWords, W4.vals])
  obtain ⟨hpre3, hgen⟩ := List.append_inj hpre2 (by simp [digestWords, W4.vals])
  obtain ⟨hstmt, hprog⟩ := List.append_inj hpre3 (by simp [digestWords, W4.vals])
  have hseqW : q.1.1.seq.val w = BitVec.ofNat 64 seq := (List.cons.inj hseq).1.symm
  have hsound : SlabSound w (solanaRecordsProg cfg) (fun res =>
      res.2.2.val w = 1#64 →
      res.1.stmt.vals w = digestWords (configStatement cfg seq root anchor) →
      res.1.program.vals w = digestWords program →
      res.1.genesis.vals w = digestWords genesis →
      res.1.seq.val w = BitVec.ofNat 64 seq →
      res.1.root.vals w = digestWords root →
      res.1.anchor.vals w = digestWords anchor →
      RecordsStatementOk cfg program genesis seq root anchor ∧
        natOfDigestWords (res.1.root.w0.val w) (res.1.root.w1.val w) (res.1.root.w2.val w) (res.1.root.w3.val w) = root ∧
        natOfDigestWords (res.2.1.w0.val w) (res.2.1.w1.val w) (res.2.1.w2.val w) (res.2.1.w3.val w) < 2 ^ 256 ∧
        batchAnchorDigest cfg.program cfg.genesis seq root
          (natOfDigestWords (res.2.1.w0.val w) (res.2.1.w1.val w) (res.2.1.w2.val w) (res.2.1.w3.val w)) = anchor) := by
    unfold solanaRecordsProg
    apply SlabSound.step (P := fun _ => True) ⟨fun _ _ => trivial⟩; intro pub _
    apply SlabSound.step (P := fun _ => True) ⟨fun _ _ => trivial⟩; intro bhW _
    apply (recordsCheckW_sound w hp hg hs hr ha pub bhW).step; intro ok hok
    apply (recordsVerdictW_sound w ok).step; intro v hv
    exact .pure w _ fun one => hok (one.symm.trans hv)
  have out := hsound.hold SlabSt.empty
  rw [← hq] at out
  have out := out hrows hv1 hstmt.symm hprog.symm hgen.symm hseqW hroot.symm hanc.symm
  rw [hq, solanaRecordsProg_root cfg, solanaRecordsProg_bank cfg] at out
  exact out

theorem solanaRecordsCircuit_sound {cfg : RecordsConfig} {program genesis seq root anchor : Nat}
    (hp : program < 2 ^ 256) (hg : genesis < 2 ^ 256) (hs : seq < 2 ^ 64) (hr : root < 2 ^ 256)
    (ha : anchor < 2 ^ 256) {w : Nat → BitVec 64}
    (h : (solanaRecordsCircuit cfg).Sat
      (digestWords (configStatement cfg seq root anchor) ++ digestWords program ++ digestWords genesis ++
       [BitVec.ofNat 64 seq] ++ digestWords root ++ digestWords anchor ++ [1#64]) w) :
    RecordsStatementOk cfg program genesis seq root anchor := (solanaRecordsCircuit_opens hp hg hs hr ha h).1

/-! ## 6. A trace opens an authorized batch, or holds a second opening of one -/

/-- These two blocks, at these two counters, are different and have one digest under `key`. -/
def Blake3Collides (key : Blake3.W8) (m₁ : Blake3.W16) (t₁ : Nat) (m₂ : Blake3.W16) (t₂ : Nat) : Prop :=
  (m₁ ≠ m₂ ∨ t₁ ≠ t₂) ∧ t₁ < 2 ^ 64 ∧ t₂ < 2 ^ 64 ∧
    Blake3.first8 (Blake3.compress key m₁ t₁ 64 batchCompressFlags) =
    Blake3.first8 (Blake3.compress key m₂ t₂ 64 batchCompressFlags)

/-- A Solana batch `(seq, root, bankHash)` with a 64-bit sequence number.
Its anchor digest may be registered on Ethereum via `WhirOrderGate.setAnchor`. -/
structure AnchoredBatch where
  seq : Nat
  root : Nat
  bankHash : Nat
  bounds : seq < 2 ^ 64 ∧ root < 2 ^ 256 ∧ bankHash < 2 ^ 256

/-- Every authorized anchor digest in `B` is the `BLAKE3` commitment of an authentic batch in `batches`. -/
def AnchorsBackedBy (cfg : RecordsConfig) (B : Nat → Prop) (batches : List AnchoredBatch) : Prop :=
  ∀ anchor, B anchor →
    ∃ b ∈ batches, anchor = batchAnchorDigest cfg.program cfg.genesis b.seq b.root b.bankHash

/-- `(seq, root, bankHash)` opens the digest of a batch in `batches` that is another one. -/
def SecondOpening (cfg : RecordsConfig) (batches : List AnchoredBatch) (seq root bankHash : Nat) : Prop :=
  ∃ b ∈ batches, Blake3Collides (configBlake3Key cfg.program cfg.genesis)
    (batchMsgWords root bankHash) seq (batchMsgWords b.root b.bankHash) b.seq

/-- **Whatever opens an authorized anchor digest is that authentic batch, or a second opening of one.** -/
theorem records_member_or_second_opening {cfg : RecordsConfig} {B : Nat → Prop} {batches : List AnchoredBatch}
    (hAnc : AnchorsBackedBy cfg B batches) {seq root anchor bh : Nat}
    (hs : seq < 2 ^ 64) (hr : root < 2 ^ 256) (hbhLt : bh < 2 ^ 256)
    (hB : B anchor) (hEq : batchAnchorDigest cfg.program cfg.genesis seq root bh = anchor) :
    (∃ b ∈ batches, b.seq = seq ∧ b.root = root) ∨ SecondOpening cfg batches seq root bh := by
  obtain ⟨b, hbIn, hbEq⟩ := hAnc anchor hB
  have hW8 : blake3BatchDigest cfg.program cfg.genesis seq root bh =
      blake3BatchDigest cfg.program cfg.genesis b.seq b.root b.bankHash :=
    anchorNatOfW8_inj (hEq.trans hbEq)
  by_cases hSame : b.seq = seq ∧ b.root = root
  · exact .inl ⟨b, hbIn, hSame.1, hSame.2⟩
  · right
    refine ⟨b, hbIn, ?_, hs, b.bounds.1, hW8⟩
    by_cases hSeq : seq = b.seq
    · left
      intro hMsg
      have ⟨hR, _⟩ := batchMsgWords_inj hr b.bounds.2.1 hbhLt b.bounds.2.2 hMsg
      exact hSame ⟨hSeq.symm, hR.symm⟩
    · exact .inr hSeq

/-- **A trace for a root that is not among the authorized batches holds a second opening of an
authorized anchor digest**, in its public words and its four private words (`bankHashOf w`). -/
#tooth tooth_madeRoot_second_opening :
    ∀ {cfg : RecordsConfig} {B : Nat → Prop} {batches : List AnchoredBatch} (_ : AnchorsBackedBy cfg B batches)
      {seq madeRoot anchor : Nat} (_ : seq < 2 ^ 64) (_ : madeRoot < 2 ^ 256) (_ : anchor < 2 ^ 256)
      (_ : B anchor) (_ : ∀ b ∈ batches, b.seq ≠ seq ∨ b.root ≠ madeRoot)
      (w : Nat → BitVec 64),
      (solanaRecordsCircuit cfg).Sat
        (digestWords (configStatement cfg seq madeRoot anchor) ++
         digestWords cfg.program ++ digestWords cfg.genesis ++
         [BitVec.ofNat 64 seq] ++ digestWords madeRoot ++ digestWords anchor ++ [1#64]) w →
      SecondOpening cfg batches seq madeRoot (bankHashOf w) := by
  intro cfg B batches hAnc seq madeRoot anchor hs hr ha hB hNotIn w hSat
  obtain ⟨-, -, hlt, heq⟩ := solanaRecordsCircuit_opens cfg.small.1 cfg.small.2.1 hs hr ha hSat
  rcases records_member_or_second_opening hAnc hs hr hlt hB heq with ⟨b, hbIn, hSeq, hRt⟩ | hCol
  · rcases hNotIn b hbIn with hNeS | hNeR
    · exact absurd hSeq hNeS
    · exact absurd hRt hNeR
  · exact hCol

/-- **No trace for an unanchored `madeRoot`**, when no bank hash collides with an authorized anchor. -/
theorem madeRoot_unsat {cfg : RecordsConfig} {B : Nat → Prop} {batches : List AnchoredBatch}
    (hAnc : AnchorsBackedBy cfg B batches) {seq madeRoot anchor : Nat}
    (hs : seq < 2 ^ 64) (hr : madeRoot < 2 ^ 256) (ha : anchor < 2 ^ 256) (hB : B anchor)
    (out : ∀ b ∈ batches, b.seq ≠ seq ∨ b.root ≠ madeRoot)
    (hard : ∀ bankHash, bankHash < 2 ^ 256 → ¬ SecondOpening cfg batches seq madeRoot bankHash) (w : Nat → BitVec 64) :
    ¬ (solanaRecordsCircuit cfg).Sat (recordsPublicWords cfg seq madeRoot anchor 1#64) w := fun sat =>
  hard _ (natOfDigestWords_lt _ _ _ _) (tooth_madeRoot_second_opening hAnc hs hr ha hB out w sat)

/-- Sample configuration and batch sequence (`seq = 1..5`) settled under ONE immutable VK. -/
def sampleHonestRoot : Nat := 0xdeadbeef12345678
def sampleHonestBank : Nat := 0xabcdef0123456789
def sampleMadeRoot : Nat := 0xbadf00d0deadbeef

def sampleConfig : RecordsConfig := ⟨0x3333, 0x4444, 1, by decide⟩

def sampleAnchor (seq root bank : Nat) : Nat :=
  batchAnchorDigest sampleConfig.program sampleConfig.genesis seq root bank

/-- **Tooth: wrong Solana program** has no satisfying trace with verdict `1#64`. -/
#tooth tooth_wprg_wrong_program_unsat :
    ∀ (seq root anchor : Nat), seq < 2 ^ 64 → root < 2 ^ 256 → anchor < 2 ^ 256 →
      ∀ w, ¬ (solanaRecordsCircuit sampleConfig).Sat
        (digestWords (configStatement sampleConfig seq root anchor) ++
         digestWords (sampleConfig.program ^^^ 1) ++ digestWords sampleConfig.genesis ++
         [BitVec.ofNat 64 seq] ++ digestWords root ++ digestWords anchor ++ [1#64]) w := by
  intro seq root anchor hs hr ha w hsat
  have hok := solanaRecordsCircuit_sound
    (Nat.xor_lt_two_pow sampleConfig.small.1 (by decide)) sampleConfig.small.2.1 hs hr ha hsat
  have hne : sampleConfig.program ^^^ 1 ≠ sampleConfig.program := by simp [sampleConfig]
  exact hne hok.programEq

/-- **Tooth: wrong cluster genesis** has no satisfying trace with verdict `1#64`. -/
#tooth tooth_wprg_wrong_genesis_unsat :
    ∀ (seq root anchor : Nat), seq < 2 ^ 64 → root < 2 ^ 256 → anchor < 2 ^ 256 →
      ∀ w, ¬ (solanaRecordsCircuit sampleConfig).Sat
        (digestWords (configStatement sampleConfig seq root anchor) ++
         digestWords sampleConfig.program ++ digestWords (sampleConfig.genesis ^^^ 1) ++
         [BitVec.ofNat 64 seq] ++ digestWords root ++ digestWords anchor ++ [1#64]) w := by
  intro seq root anchor hs hr ha w hsat
  have hok := solanaRecordsCircuit_sound
    sampleConfig.small.1 (Nat.xor_lt_two_pow sampleConfig.small.2.1 (by decide)) hs hr ha hsat
  have hne : sampleConfig.genesis ^^^ 1 ≠ sampleConfig.genesis := by simp [sampleConfig]
  exact hne hok.genesisEq

/-- **Tooth: empty depth-16 record tree (`emptyRoot16`)** has no satisfying trace with verdict `1#64`. -/
#tooth tooth_wprg_empty_root_unsat :
    ∀ (seq anchor : Nat), seq < 2 ^ 64 → anchor < 2 ^ 256 →
      ∀ w, ¬ (solanaRecordsCircuit sampleConfig).Sat
        (digestWords (configStatement sampleConfig seq emptyRoot16 anchor) ++
         digestWords sampleConfig.program ++ digestWords sampleConfig.genesis ++
         [BitVec.ofNat 64 seq] ++ digestWords emptyRoot16 ++ digestWords anchor ++ [1#64]) w := by
  intro seq anchor hs ha w hsat
  have hok := solanaRecordsCircuit_sound
    sampleConfig.small.1 sampleConfig.small.2.1 hs emptyRoot16_lt ha hsat
  exact hok.rootNonEmpty rfl

/-- **Tooth: sequence number `0` (below `minSlot = 1`)** has no satisfying trace with verdict `1#64`. -/
#tooth tooth_wprg_zero_seq_unsat :
    ∀ (root anchor : Nat), root < 2 ^ 256 → anchor < 2 ^ 256 →
      ∀ w, ¬ (solanaRecordsCircuit sampleConfig).Sat
        (digestWords (configStatement sampleConfig 0 root anchor) ++
         digestWords sampleConfig.program ++ digestWords sampleConfig.genesis ++
         [0#64] ++ digestWords root ++ digestWords anchor ++ [1#64]) w := by
  intro root anchor hr ha w hsat
  have hok := solanaRecordsCircuit_sound
    sampleConfig.small.1 sampleConfig.small.2.1 (by decide) hr ha hsat
  have := hok.seqMin
  simp [sampleConfig] at this

/-- **Tooth: zero anchor digest (`anchor = 0`)** has no satisfying trace with verdict `1#64`. -/
#tooth tooth_wprg_zero_anchor_unsat :
    ∀ (seq root : Nat), seq < 2 ^ 64 → root < 2 ^ 256 →
      ∀ w, ¬ (solanaRecordsCircuit sampleConfig).Sat
        (digestWords (configStatement sampleConfig seq root 0) ++
         digestWords sampleConfig.program ++ digestWords sampleConfig.genesis ++
         [BitVec.ofNat 64 seq] ++ digestWords root ++ digestWords 0 ++ [1#64]) w := by
  intro seq root hs hr w hsat
  have hok := solanaRecordsCircuit_sound
    sampleConfig.small.1 sampleConfig.small.2.1 hs hr (by decide) hsat
  exact hok.anchorNonZero rfl

/-! ## 7. Executable `WPRG` Trace Solver (Exact Mirror of `solve_lean_wprg_trace`) -/

/-- Solve one `SlabAndRow` defining `target` (exact Lean mirror of `dsig_solana_wire::prover::solve_lean_wprg_trace`). -/
def solveRowBitwise (w : Array (BitVec 64)) (r : SlabAndRow) (target : Nat) : Array (BitVec 64) :=
  let residual (candidate : BitVec 64) : BitVec 64 :=
    let read (i : Nat) : BitVec 64 := if i == target then candidate else w.getD i 0#64
    (r.a.eval read &&& r.b.eval read) ^^^ r.c.eval read
  let value :=
    if r.a.terms.any (·.1 == target) || r.b.terms.any (·.1 == target) then
      (List.range 64).foldl (fun acc bit =>
        if (residual acc).getLsbD bit then acc ||| (1#64 <<< bit) else acc) 0#64
    else
      residual 0#64
  w.set! target value

/-- Deterministic witness solver matching `dsig_solana_wire::prover::solve_lean_wprg_trace`. -/
def solveRecordsTrace (cfg : RecordsConfig) (inputs : List (BitVec 64)) : Array (BitVec 64) :=
  let c := solanaRecordsCircuit cfg
  let init : Array (BitVec 64) :=
    (inputs ++ List.replicate (c.numWords - inputs.length) 0#64).toArray
  c.andRows.zipIdx.foldl (fun arr (r, i) => solveRowBitwise arr r (recordsInputWords + i)) init

/-- Build the 25 input words `(stmt[4], program[4], genesis[4], seq, root[4], anchor[4], bankHash[4])`
for `solveRecordsTrace` and `dsig_solana_wire::prover::solve_lean_wprg_trace`. -/
def recordsWitnessInputs (cfg : RecordsConfig) (seq root anchor bankHash : Nat) : List (BitVec 64) :=
  digestWords (configStatement cfg seq root anchor) ++
  digestWords cfg.program ++
  digestWords cfg.genesis ++
  [BitVec.ofNat 64 seq] ++
  digestWords root ++
  digestWords anchor ++
  digestWords bankHash

/-- Solve the circuit on `inputs` and check that every row holds and that the public words are those of `inputs`, with `expectedVerdict`. -/
def traceCheck (cfg : RecordsConfig) (inputs : List (BitVec 64)) (expectedVerdict : BitVec 64) : Bool :=
  let c := solanaRecordsCircuit cfg
  let arr := solveRecordsTrace cfg inputs
  let w : Nat → BitVec 64 := fun i => arr.getD i 0#64
  (c.andRows.all fun r => (r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w == 0#64) &&
  (inputs.take 21 ++ [expectedVerdict] == c.pubIoWords.map w)

/-- **A yes of `traceCheck` is a trace**: the circuit holds on the public words of `(cfg, seq, root, anchor)` and that verdict. -/
theorem sat_of_traceCheck {cfg : RecordsConfig} {seq root anchor bankHash : Nat} {verdict : BitVec 64}
    (h : traceCheck cfg (recordsWitnessInputs cfg seq root anchor bankHash) verdict = true) :
    ∃ w, (solanaRecordsCircuit cfg).Sat (recordsPublicWords cfg seq root anchor verdict) w := by
  unfold traceCheck at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  refine ⟨_, (sat_iff_pubIo _ _ _).2 ⟨h.2, fun r hr => h.1 r ?_, fun r hr => ?_, fun r hr => ?_⟩⟩
  · simpa [solanaRecordsCircuit, SlabM.build, SlabSt.toCircuit, SlabCircuit.allAndRows] using hr
  · rw [(solanaRecordsCircuit_shape cfg).2.2.1] at hr; cases hr
  · simp [solanaRecordsCircuit, SlabM.build, SlabSt.toCircuit, SlabCircuit.allShoutReads] at hr

-- ONE immutable `sampleConfig` (one `vkDigest`) accepts unbounded sequential batches `seq = 1..5`,
-- while deterministically giving verdict `0` for `madeRoot`, wrong `seq`, wrong `bankHash`, or `anchor = 0`.
#guard [1, 2, 3, 4, 5].all fun seq =>
  let r := sampleHonestRoot + seq * 0x101
  let b := sampleHonestBank + seq * 0x203
  let anc := sampleAnchor seq r b
  traceCheck sampleConfig (recordsWitnessInputs sampleConfig seq r anc b) 1#64
#guard traceCheck sampleConfig
  (recordsWitnessInputs sampleConfig 1 sampleMadeRoot (sampleAnchor 1 sampleHonestRoot sampleHonestBank) sampleHonestBank) 0#64
#guard traceCheck sampleConfig
  (recordsWitnessInputs sampleConfig 2 sampleHonestRoot (sampleAnchor 1 sampleHonestRoot sampleHonestBank) sampleHonestBank) 0#64
#guard traceCheck sampleConfig
  (recordsWitnessInputs sampleConfig 1 sampleHonestRoot (sampleAnchor 1 sampleHonestRoot sampleHonestBank) (sampleHonestBank ^^^ 1)) 0#64
#guard traceCheck sampleConfig
  (recordsWitnessInputs sampleConfig 1 sampleHonestRoot 0 sampleHonestBank) 0#64

/-! ## 8. Upstream `Solana.SlotReceipt` & `OrderFill` Finality Bridge -/

/-- A `JSP2REV1/ACCOUNT/v1` record leaf hashed identically to `OrderEscrow.leaf`. -/
def recordLeaf (record : List UInt8) : Nat :=
  keccakNat ("JSP2REV1/ACCOUNT/v1".toUTF8.toList ++ record)

/-- A selected live outcome account. Its 101 data bytes are the bytes after
the program, genesis and account address in the escrow's record. -/
structure SlotRecord where
  address : Vector UInt8 32
  lamports : UInt64
  data : Vector UInt8 101

def SlotRecord.bytes (p : Params) (a : SlotRecord) : List UInt8 :=
  word p.program ++ word p.genesis ++ a.address.toList ++ a.data.toList

/-- The SIMD-0215 post-image uses the same address and data as the gate leaf.
Its owner must be the configured program and the account must be non-executable. -/
def SlotRecord.bankRoot (p : Params) (a : SlotRecord) : Solana.Root.Root :=
  Solana.Root.rootOf (image a.address.toList ⟨a.lamports, a.data.toList, false, word p.program⟩)

/-- The outcome accounts selected for a batch need not exhaust the slot's changes.
Each one must open a changed live image in this particular bank step. -/
structure SlotRecord.InBank (p : Params) (block : Solana.Root.Block) (a : SlotRecord) : Prop where
  live : 0 < a.lamports.toNat
  outcome : a.data.toList.take 8 = "JSP2REV1".toUTF8.toList
  post : a.bankRoot p ∈ block.delta.post

open Dreggference.Evm.ShieldedIntentOnboarding (above)

/-- The gate's fixed-depth tree pads vacant leaves with zero. -/
def slotLeaves (p : Params) (records : List SlotRecord) (i : Nat) : Nat :=
  (records[i]?).elim 0 fun a => recordLeaf (a.bytes p)

/-- Siblings come from the same tree at every height. -/
def slotSiblings (leaves : Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n + 1, k, i =>
    above leaves k (if i % 2 = 1 then 2 * (i / 2) else 2 * (i / 2) + 1) ::
      slotSiblings leaves n (k + 1) (i / 2)

theorem slotSiblings_climb (leaves : Nat → Nat) (n k i : Nat) :
    (slotSiblings leaves n k i).length = n ∧
    climbs (above leaves k i) i (slotSiblings leaves n k i) =
      above leaves (k + n) (i / 2 ^ n) := by
  induction n generalizing k i with
  | zero => simp [slotSiblings, climbs]
  | succ n ih =>
    obtain ⟨len, path⟩ := ih (k + 1) (i / 2)
    rw [WhirOrderGate.half_pow, show k + 1 + n = k + (n + 1) by omega] at path
    rw [slotSiblings, List.length_cons, len, climbs, ← path]
    refine ⟨rfl, ?_⟩
    rw [above]
    split
    · rw [show 2 * (i / 2) + 1 = i by omega]
    · rw [show 2 * (i / 2) = i by omega]

/-- What the authorizer checks in addition to the WPRG statement. The receiver,
the certificate, the bank trace and the post-images are indexed by the same
receipt and statement. Record bytes come from changed live accounts.
The authority commits to one ordered tree over those distinct accounts. -/
structure FinalizedRecords (cfg : RecordsConfig) (p : Params) (seq root anchor : Nat)
    (h : Solana.SlotReceipt.Held) (r : Solana.SlotReceipt.SlotReceipt)
    (st : Solana.SlotReceipt.Statement) (s : PanZk.Solana.BankOpen.Shape)
    (wb : Nat → BitVec 64) (records : List SlotRecord) : Prop where
  stmtOk : RecordsStatementOk cfg p.program p.genesis seq root anchor
  received : Solana.SlotReceipt.receive h r = some st
  slot : st.target.slot = seq
  digest : batchAnchorDigest cfg.program cfg.genesis seq root st.target.bank = anchor
  slotFinalized :
    Solana.Votor.receive (Solana.AlpenglowBlock.runChecks r.opening) h.schedule [] r.cert ⟨st.target, 0⟩ = some st.target
  shape : s.Ok
  closed : s.reads = 0
  trace : (PanZk.Solana.BankOpen.stepCircuit s).Sat st.pubIo wb
  chain : Solana.Root.Chain (Solana.Step.parentState wb) [Solana.OpenStep.blockOf wb s] (Solana.OpenStep.childState wb s)
  bank : (Solana.OpenStep.childState wb s).hash = PanZk.Passkey.beBytes 32 st.target.bank
  poh : PanZk.Solana.Poh.Gives .alpenglow h.parentLast st.poh (Solana.OpenStep.blockOf wb s).last
    (Solana.OpenStep.blockOf wb s).signatures
  size : 0 < records.length ∧ records.length ≤ 2 ^ depth
  distinct : (records.map SlotRecord.address).Nodup
  accounts : ∀ a ∈ records, a.InBank p (Solana.OpenStep.blockOf wb s)
  tree : above (slotLeaves p records) depth 0 = root

section
variable {cfg : RecordsConfig} {p : Params} {seq root anchor : Nat}
    {h : Solana.SlotReceipt.Held} {r : Solana.SlotReceipt.SlotReceipt}
    {st : Solana.SlotReceipt.Statement} {s : PanZk.Solana.BankOpen.Shape}
    {wb : Nat → BitVec 64} {records : List SlotRecord}

/-- The finalized bank's signature count and last hash are those of the
entries read from this receipt. Each selected leaf opens in that bank and
has a path computed from the entire selected list. -/
theorem FinalizedRecords.recordsBound
    (f : FinalizedRecords cfg p seq root anchor h r st s wb records) :
    ∃ read : List (PanZk.Solana.Poh.Entry × List Solana.SlotReceipt.Signed),
      r.entries.mapM Solana.SlotReceipt.EntryRec.read = some read ∧
      st.items = (read.flatMap (·.2)).flatMap Solana.SlotReceipt.Signed.items ∧
      PanZk.Solana.Poh.Gives .alpenglow h.parentLast (read.map (·.1))
        (Solana.OpenStep.blockOf wb s).last (Solana.OpenStep.blockOf wb s).signatures ∧
      ∀ (i : Nat) (a : SlotRecord), records[i]? = some a →
        a.InBank p (Solana.OpenStep.blockOf wb s) ∧ i < 2 ^ depth ∧
        (slotSiblings (slotLeaves p records) depth 0 i).length = depth ∧
        climbs (recordLeaf (a.bytes p)) i (slotSiblings (slotLeaves p records) depth 0 i) = root := by
  obtain ⟨read, _, _, _, entries, poh, items, _⟩ := Solana.SlotReceipt.receive_some f.received
  refine ⟨read, entries, items, poh ▸ f.poh, ?_⟩
  intro i a atIndex
  have bound := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp atIndex).1 f.size.2
  obtain ⟨len, path⟩ := slotSiblings_climb (slotLeaves p records) depth 0 i
  have leaf : above (slotLeaves p records) 0 i = recordLeaf (a.bytes p) := by
    rw [above, slotLeaves, atIndex]; rfl
  rw [leaf, Nat.zero_add, Nat.div_eq_of_lt bound, f.tree] at path
  exact ⟨f.accounts a (List.mem_of_getElem? atIndex), bound, len, path⟩

open Dreggference.Evm.ShieldedIntentOnboarding (Clash climbs_tree pathBlocks treeBlocks) in
/-- Conversely, an in-range path under the authorized root selects a record
in that bank, unless an empty leaf was used or the indicated calls clash.
Neither the proof path nor its siblings are assumed to be canonical. -/
theorem FinalizedRecords.provedLeaf
    (f : FinalizedRecords cfg p seq root anchor h r st s wb records)
    {leaf i : Nat} {sibs : List Nat} (small : leaf < 2 ^ 256)
    (bound : i < 2 ^ depth) (len : sibs.length = depth) (path : climbs leaf i sibs = root) :
    (∃ a : SlotRecord, records[i]? = some a ∧ a.InBank p (Solana.OpenStep.blockOf wb s) ∧
      leaf = recordLeaf (a.bytes p)) ∨ leaf = 0 ∨
    Clash (pathBlocks leaf i sibs) (treeBlocks (slotLeaves p records) 0 sibs.length i) := by
  have sizes : ∀ j, above (slotLeaves p records) 0 j < 2 ^ 256 := by
    intro j
    rw [above, slotLeaves]
    cases records[j]? with
    | none => exact Nat.pow_pos (by decide)
    | some a => exact Jaune.U256.toNat_lt _
  have rootAt : climbs leaf i sibs =
      above (slotLeaves p records) (0 + sibs.length) (i / 2 ^ sibs.length) := by
    rw [Nat.zero_add, len, Nat.div_eq_of_lt bound, f.tree, path]
  rcases climbs_tree _ sibs 0 leaf i small sizes rootAt with eq | clash
  · rw [above, slotLeaves] at eq
    cases atIndex : records[i]? with
    | none =>
      rw [atIndex] at eq
      exact .inr (.inl eq)
    | some a =>
      rw [atIndex] at eq
      exact .inl ⟨a, rfl, f.accounts a (List.mem_of_getElem? atIndex), eq⟩
  · exact .inr (.inr clash)

/-- A receipt with unreadable entries cannot stand in for the recorded slot,
even if all the fields of the supplied statement are left unchanged. -/
#tooth tooth_unreadable_slot_records :
    r.entries.mapM Solana.SlotReceipt.EntryRec.read = none →
    ¬ FinalizedRecords cfg p seq root anchor h r st s wb records := by
  intro bad f
  obtain ⟨_, read, _⟩ := f.recordsBound
  rw [bad] at read
  cases read

/-- Replacing a leaf by a record absent from this bank fails even if the
authority supplies an entirely new tree and anchor for that list. -/
#tooth tooth_foreign_record_rejected :
    ∀ (i : Nat) (a : SlotRecord), records[i]? = some a → a.bankRoot p ∉ (Solana.OpenStep.blockOf wb s).delta.post →
    ¬ FinalizedRecords cfg p seq root anchor h r st s wb records := by
  intro i a found foreign f
  exact foreign (f.accounts a (List.mem_of_getElem? found)).post

/-- Receipt acceptance and the bank proof supply finality. The authority
opens the selected records in that trace and recomputes one tree for them. -/
theorem finalizedRecords_of_slotReceipt
    (hStmt : RecordsStatementOk cfg p.program p.genesis seq root anchor)
    (hE : Dsig.Bls12381.EndoG1)
    (hslot : st.target.slot = seq)
    (hdig : batchAnchorDigest cfg.program cfg.genesis seq root st.target.bank = anchor)
    (ok : Solana.SlotReceipt.receive h r = some st)
    (cert : Dsig.Sidecar.Bls.Received st.payload
      (Solana.Consensus.keyTable (Solana.Votor.ranks h.schedule) r.cert.notar.bits) st.signature)
    (hs : s.Ok) (hr : s.reads = 0) (bank : (PanZk.Solana.BankOpen.stepCircuit s).Sat st.pubIo wb)
    (hpos : 0 < records.length) (hlen : records.length ≤ 2 ^ depth)
    (hdistinct : (records.map SlotRecord.address).Nodup)
    (hbankRecords : ∀ a ∈ records, a.InBank p (Solana.OpenStep.blockOf wb s))
    (htree : above (slotLeaves p records) depth 0 = root) :
    FinalizedRecords cfg p seq root anchor h r st s wb records := by
  obtain ⟨hvotor, _, hchain, hbank, hpoh⟩ :=
    Solana.SlotReceipt.receive_sound hE ok cert hs hr bank
  exact ⟨hStmt, ok, hslot, hdig, hvotor, hs, hr, bank, hchain, hbank, hpoh,
    ⟨hpos, hlen⟩, hdistinct, hbankRecords, htree⟩

open Dreggference.Evm.ShieldedIntentOnboarding (Clash pathBlocks treeBlocks) in
/-- Authorizing a path with both proofs in hand. The WPRG trace must contain
the bank hash named by the received statement. Its root words and the gate's
selected leaf then refer to the tree over that bank's opened accounts. -/
theorem provedLeaf_of_verified_slot
    {w : Nat → BitVec 64} (hsq : seq < 2 ^ 64) (hr : root < 2 ^ 256) (ha : anchor < 2 ^ 256)
    (sat : (solanaRecordsCircuit cfg).Sat
      (digestWords (configStatement cfg seq root anchor) ++ digestWords p.program ++ digestWords p.genesis ++
       [BitVec.ofNat 64 seq] ++ digestWords root ++ digestWords anchor ++ [1#64]) w)
    (pin : bankHashOf w = st.target.bank)
    (hE : Dsig.Bls12381.EndoG1) (hslot : st.target.slot = seq)
    (ok : Solana.SlotReceipt.receive h r = some st)
    (cert : Dsig.Sidecar.Bls.Received st.payload
      (Solana.Consensus.keyTable (Solana.Votor.ranks h.schedule) r.cert.notar.bits) st.signature)
    (hs : s.Ok) (closed : s.reads = 0) (bank : (PanZk.Solana.BankOpen.stepCircuit s).Sat st.pubIo wb)
    (hpos : 0 < records.length) (hlen : records.length ≤ 2 ^ depth)
    (hdistinct : (records.map SlotRecord.address).Nodup)
    (accounts : ∀ a ∈ records, a.InBank p (Solana.OpenStep.blockOf wb s))
    (tree : above (slotLeaves p records) depth 0 = root)
    {leaf i : Nat} {sibs : List Nat} (small : leaf < 2 ^ 256)
    (bound : i < 2 ^ depth) (len : sibs.length = depth) (path : climbs leaf i sibs = root) :
    recordsRootOf w = root ∧ FinalizedRecords cfg p seq root anchor h r st s wb records ∧
    ((∃ a : SlotRecord, records[i]? = some a ∧ a.InBank p (Solana.OpenStep.blockOf wb s) ∧
      leaf = recordLeaf (a.bytes p)) ∨ leaf = 0 ∨
    Clash (pathBlocks leaf i sibs) (treeBlocks (slotLeaves p records) 0 sibs.length i)) := by
  obtain ⟨stmt, decoded, _, digest⟩ :=
    solanaRecordsCircuit_opens p.small.2.2.1 p.small.2.2.2.1 hsq hr ha sat
  rw [pin] at digest
  have finalized := finalizedRecords_of_slotReceipt stmt hE hslot digest ok cert hs closed bank
    hpos hlen hdistinct accounts tree
  exact ⟨decoded, finalized, finalized.provedLeaf small bound len path⟩

/-- Reconcile the registered digests against the authority's receipt journal.
The coverage check is on digests alone. Each digest must have a finalized
receipt for the exact batch and bank hash in its journal row. -/
theorem anchorsBackedBy_of_finalized {B : Nat → Prop}
    (journal : List (Nat × AnchoredBatch))
    (covered : ∀ a, B a → a ∈ journal.map Prod.fst)
    (checked : ∀ x ∈ journal, ∃ (held : Solana.SlotReceipt.Held) (receipt : Solana.SlotReceipt.SlotReceipt)
      (statement : Solana.SlotReceipt.Statement) (shape : PanZk.Solana.BankOpen.Shape)
      (trace : Nat → BitVec 64) (accounts : List SlotRecord),
      statement.target.bank = x.2.bankHash ∧
      FinalizedRecords cfg p x.2.seq x.2.root x.1 held receipt statement shape trace accounts) :
    AnchorsBackedBy cfg B (journal.map Prod.snd) := by
  intro a registered
  obtain ⟨x, mem, eq⟩ := List.mem_map.mp (covered a registered)
  obtain ⟨_, _, _, _, _, _, bank, f⟩ := checked x mem
  refine ⟨x.2, List.mem_map.mpr ⟨x, mem, rfl⟩, ?_⟩
  rw [← bank, f.digest, eq]

open Dreggference.Evm.ShieldedIntentOnboarding (Bank Means Entry entryBytes leafOf)
open Dreggference.Evm.OrderEscrow (at_)
open Dreggference.Evm.WhirOrderGate (isAnchor Accepted)

/-- A decoded bank covers exactly the live accounts selected for this
receipt, in their committed order. Check the serialized account bytes,
the payer width and the corresponding vault record at each position. -/
def Decodes (p : Params) (pe : OrderEscrow.Params)
    (kept : List (PanZk.Zkvm.SolanaSquared.Book.Dg × PanZk.Zkvm.SolanaSquared.Book.Outcome))
    (records : List SlotRecord) (bank : Nat → Option Entry) : Prop :=
  ∃ rows : List Entry, bank = (fun i => rows[i]?) ∧
    rows.map (entryBytes pe) = records.map (fun a => "JSP2REV1/ACCOUNT/v1".toUTF8.toList ++ a.bytes p) ∧
    ∀ e ∈ rows, e.payer.length = 32 ∧ (e.id, e.outcome) ∈ kept

/-- Compare the full serialization at each position before accepting a
decoded bank. The statement's root alone cannot check the payer widths
or whether each outcome is present in the vault journal. -/
def checkDecoded (p : Params) (pe : OrderEscrow.Params)
    (kept : List (PanZk.Zkvm.SolanaSquared.Book.Dg × PanZk.Zkvm.SolanaSquared.Book.Outcome))
    (records : List SlotRecord) (rows : List Entry) : Bool :=
  decide (rows.map (entryBytes pe) =
    records.map (fun a => "JSP2REV1/ACCOUNT/v1".toUTF8.toList ++ a.bytes p)) &&
  rows.all fun e => decide (e.payer.length = 32 ∧ (e.id, e.outcome) ∈ kept)

section
variable {pe : OrderEscrow.Params}
    {kept : List (PanZk.Zkvm.SolanaSquared.Book.Dg × PanZk.Zkvm.SolanaSquared.Book.Outcome)}
    {rows : List Entry}

theorem decodes_of_checkDecoded (ok : checkDecoded p pe kept records rows = true) :
    Decodes p pe kept records (fun i => rows[i]?) := by
  simp only [checkDecoded, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  exact ⟨rows, rfl, ok.1, ok.2⟩

/-- Omitting a recorded account cannot pass even if all remaining entries
are valid and the whole vault journal is available. -/
#tooth omitted_record_refused :
    rows.length < records.length → checkDecoded p pe kept records rows ≠ true := by
  intro shorter ok
  simp only [checkDecoded, Bool.and_eq_true, decide_eq_true_eq] at ok
  have eq := congrArg List.length ok.1
  simp only [List.length_map] at eq
  exact (Nat.ne_of_lt shorter) eq

/-- Even matching serialized bytes do not authorize a different vault outcome. -/
#tooth unrecorded_outcome_refused :
    ∀ e ∈ rows, (e.id, e.outcome) ∉ kept → checkDecoded p pe kept records rows ≠ true := by
  intro e mem missing ok
  simp only [checkDecoded, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  exact missing (ok.2 e mem).2

#assert_std_axioms decodes_of_checkDecoded omitted_record_refused unrecorded_outcome_refused
end

/-- Authorizing a batch discharges the onboarding bank interpretation once
the caller has matched the decoded vault outcomes to the received account
images. No sibling paths or bank-root equation are supplied by the decoder. -/
theorem FinalizedRecords.bank_of_decode {pe : OrderEscrow.Params}
    {kept : List (PanZk.Zkvm.SolanaSquared.Book.Dg × PanZk.Zkvm.SolanaSquared.Book.Outcome)}
    {bank : Nat → Option Entry}
    (f : FinalizedRecords cfg p seq root anchor h r st s wb records)
    (parsed : Decodes p pe kept records bank) : Bank pe kept bank root := by
  obtain ⟨rows, rfl, bytes, keptRows⟩ := parsed
  have eq : (fun i => leafOf pe rows[i]?) = slotLeaves p records := by
    funext i
    have atIndex := congrArg (fun l => l[i]?) bytes
    simp only [List.getElem?_map] at atIndex
    unfold slotLeaves
    cases a : rows[i]? <;> cases b : records[i]? <;> rw [a, b] at atIndex
    · rfl
    · cases atIndex
    · cases atIndex
    · exact congrArg Wp.keccakNat (Option.some.inj atIndex)
  refine ⟨by rw [eq]; exact f.tree, fun _ e found => keptRows e (List.mem_of_getElem? found)⟩

/-- Any logged gate admission covered by a received slot and a byte-checked
decoding of its records has the bank meaning used by the escrow theorems. -/
theorem means_of_finalized {pe : OrderEscrow.Params}
    {kept : List (PanZk.Zkvm.SolanaSquared.Book.Dg × PanZk.Zkvm.SolanaSquared.Book.Outcome)}
    {bank : Nat → Nat → Option Entry}
    {log : List Jaune.CallContext}
    (authorized : ∀ x ∈ log, ∀ ctx w seq anchor, isAnchor ctx w anchor →
      Accepted p ctx w seq (at_ x 4) anchor →
      ∃ h r st s wb records, FinalizedRecords cfg p seq (at_ x 4) anchor h r st s wb records ∧
        Decodes p pe kept records (bank (at_ x 4))) :
    Means p pe kept bank log := by
  rintro x mem ⟨ctx, w, seq, anchor, registered, admitted⟩
  obtain ⟨_, _, _, _, _, _, batch, parsed⟩ :=
    authorized x mem ctx w seq anchor registered admitted
  exact batch.bank_of_decode parsed

#assert_std_axioms FinalizedRecords.bank_of_decode means_of_finalized
end

#assert_std_axioms digestWords_eq_limbs batchCompressFlags_eq bit63_eq_decide_ge not_and_not_neg_bit63
  neg_eq_not_add_one maskOf_not maskOf_and_maskOf deMorgan4_eq_zero_iff maskLo32_bit ofNat_u32_bit
  eval_srl32 eval_sll32 u_ofNat_shiftRight32 stepShape_bind stepShape_pure stepShape_defW stepShape_linW
  stepShape_andW stepShape_addW stepShape_leW stepShape_isZero stepShape_eqW4 stepShape_eqW4Mask
  stepShape_orMask stepShape_blake3 stepShape_eq stepShape_recordsCheckW vkDigest_lt
  solanaRecordsProg_pub leW_any_sound maskOf_verdict_eq_one recordsVerdictW_sound

#assert_std_axioms
  emptyRoot16_lt bswap64_invol natOfDigestWords_lt digestWords_natOfDigestWords digestWords_inj
  lo32_hi32_inj batchMsgWords_inj anchorNatOfW8_lt digestWords_anchorNatOfW8 batchAnchorDigest_lt
  packPair_inj anchorNatOfW8_inj configStatement_ofGate recordsVerdictWord_eq
  isZeroMaskW_sound eqW4ConstMaskW_sound eqW4MaskW_sound orMaskW_sound eval_lt2p63Mask
  packPair_eq_iff allocBlake3Compress_sound
  solanaRecordsCircuit_shape solanaRecordsCircuit_solvable_shape
  recordsPublicPairs_values recordsPublicPairs_indices
  recordsPublicPairs_eq_gate recordsStatementsRoot_eq_gate
  recordsCheckW_sound solanaRecordsProg_root solanaRecordsProg_bank solanaRecordsCircuit_opens solanaRecordsCircuit_sound
  records_member_or_second_opening tooth_madeRoot_second_opening madeRoot_unsat sat_of_traceCheck
  tooth_wprg_wrong_program_unsat tooth_wprg_wrong_genesis_unsat
  tooth_wprg_empty_root_unsat tooth_wprg_zero_seq_unsat tooth_wprg_zero_anchor_unsat
  slotSiblings_climb FinalizedRecords.recordsBound FinalizedRecords.provedLeaf
  tooth_unreadable_slot_records tooth_foreign_record_rejected finalizedRecords_of_slotReceipt
  provedLeaf_of_verified_slot anchorsBackedBy_of_finalized

end Dreggference.Evm.SolanaRecordsWprg
