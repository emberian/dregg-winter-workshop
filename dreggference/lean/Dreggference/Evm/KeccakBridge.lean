import Jaune.KeccakSpec
import PanZk.Keccak.Keccak256Slab

/-!
# The circuit's Keccak-256 is Jaune's

The EVM lifter evaluates `KECCAK256` with Jaune's `Bytes.keccak : Bytes → Hash32` (32 bytes
read big-endian into a `U256`). The proof system's gadget constrains
`PanZk.Keccak.Keccak256Slab.keccak256Words : List UInt8 → List (BitVec 64)` (the same 32 bytes as
four little-endian limbs). `keccak256Words_eq_jaune` says they are the same digest bytes for every
message.

Both sides meet at FIPS 202 as transcribed in `Jaune.KeccakSpec`, whose
`Bytes.keccak_eq_fips` already identifies Jaune's kernel with `KECCAK[512](h2b M, 256)`:

* `ofLimbs` reads the circuit's 25 limbs as the 1600-bit state string (bit `64 l + z` is bit `z`
  of limb `l`, the layout of `SlabKeccak.stateBits`); `round_ofLimbs` takes one
  `keccakRoundBV` round to FIPS `Rnd` through `theta_ofLimbs` and `rhoPi_ofLimbs`, and
  `keccakF_ofLimbs` takes the 24 rounds to `keccakP 24`.
* `paddedBits_getD`: FIPS `h2b msg ‖ pad10*1` at rate 1088 and the circuit's byte padding
  `k256Pad` (`0x01` at byte `msg.length`, `0x80` XORed into byte 135 of the last block, one byte
  `0x81` when `msg.length ≡ 135 mod 136`) have the same bits.
* `absorb_paddedBits`: the circuit's `spongeState` after its `k256Blocks` blocks is FIPS's
  absorbed state.
* `toBytes_words` and `digest_getD_bit` match the squeezed bytes to `U256.toBytes`.
-/

namespace Dreggference.Evm.KeccakBridge

open Jaune Jaune.Keccak.FIPS
open Dsig.Compiler.SlabKeccak (keccakRoundBV keccakRoundBV_bit stateBits)
open Dsig.Emit.MlDsa (kn piSrc rhoSrc parB dB thB eB roundB keccakRC keccakRho)
open PanZk.Keccak.Keccak256Slab (keccakF keccakFRounds keccakFRounds_succ)

set_option autoImplicit false

/-! ## The permutation -/

/-- The FIPS 202 state string of 25 limbs: bit `n` is bit `n mod 64` of limb `n / 64`. -/
def ofLimbs (s : Nat → BitVec 64) : State := Vector.ofFn fun n => stateBits s n.val

theorem ofLimbs_getElem (s : Nat → BitVec 64) (n : Nat) (hn : n < 1600) :
    (ofLimbs s)[n] = stateBits s n := by
  simp [ofLimbs]

theorem A_ofLimbs (s : Nat → BitVec 64) (x y : Fin 5) (z : Fin 64) :
    A (ofLimbs s) x y z = stateBits s (kn (x.val + 5 * y.val) z.val) := by
  simp only [A, ofLimbs, Vector.getElem_ofFn, w]
  congr 1
  unfold kn
  omega

theorem ofLimbs_eq_toState (t : Nat → BitVec 64) (g : Fin 5 → Fin 5 → Fin 64 → Bool)
    (h : ∀ x y z, (t (x.val + 5 * y.val)).getLsbD z.val = g x y z) :
    ofLimbs t = toState g := by
  apply Vector.ext
  intro n hn
  simp only [ofLimbs, toState, Vector.getElem_ofFn]
  rw [← h]
  unfold stateBits
  congr 2
  simp only
  omega

theorem fin5_sub_one (x : Fin 5) : (x - 1).val = (x.val + 4) % 5 := by
  rw [Fin.sub_def]
  simp only [Fin.val_one]
  omega

theorem fin5_add_one (x : Fin 5) : (x + 1).val = (x.val + 1) % 5 := by
  rw [Fin.val_add]
  rfl

theorem fin5_add_two (x : Fin 5) : (x + 2).val = (x.val + 2) % 5 := by
  rw [Fin.val_add]
  rfl

theorem fin64_sub_one (z : Fin 64) : (z - 1).val = (z.val + 63) % 64 := by
  rw [Fin.sub_def]
  simp only [Fin.val_one]
  omega

theorem fin5_val_lits : (0 : Fin 5).val = 0 ∧ (1 : Fin 5).val = 1 ∧ (2 : Fin 5).val = 2 ∧
    (3 : Fin 5).val = 3 ∧ (4 : Fin 5).val = 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem theta_ofLimbs (s : Nat → BitVec 64) (x y : Fin 5) (z : Fin 64) :
    A (theta (ofLimbs s)) x y z = thB (stateBits s) (x.val + 5 * y.val) z.val := by
  simp only [theta, A_toState, A_ofLimbs, fin5_sub_one, fin5_add_one, fin64_sub_one, thB, dB,
    parB, kn, fin5_val_lits]
  repeat' (first | omega | congr 1)

theorem rhoOffset_val : ∀ x y : Fin 5,
    (rhoOffset x y).val = (keccakRho.getD (x.val + 5 * y.val) 0).toNat % 64 := by
  decide +kernel

theorem rhoPi_ofLimbs (s : Nat → BitVec 64) (x y : Fin 5) (z : Fin 64) :
    A (pi (rho (theta (ofLimbs s)))) x y z = eB (stateBits s) (x.val + 5 * y.val) z.val := by
  rw [pi, A_toState, rho_eq, A_toState, theta_ofLimbs]
  have hp : (x + 3 * y).val + 5 * x.val = piSrc (x.val + 5 * y.val) := by
    simp only [Fin.val_add, Fin.val_mul, piSrc]
    have h3 : (3 : Fin 5).val = 3 := rfl
    rw [h3]
    omega
  have hz : (z - rhoOffset (x + 3 * y) x).val = rhoSrc (piSrc (x.val + 5 * y.val)) z.val := by
    rw [Fin.sub_def]
    simp only
    rw [rhoOffset_val, hp]
    unfold rhoSrc
    generalize (keccakRho.getD (piSrc (x.val + 5 * y.val)) 0).toNat = r
    omega
  rw [eB, hp, hz]

/-- The 24 round constants of the circuit's table are the kernel's. -/
theorem roundConstants_eq : ∀ r : Fin 24,
    KECCAK.roundConstants[r.val] = keccakRC.getD r.val 0 := by
  decide +kernel

theorem rc_bit (r : Nat) (h : r < 24) (z : Fin 64) :
    (RC r).getD z.val false = (keccakRC.getD r 0).toNat.testBit z.val := by
  rw [RC_getD r h z]
  have := roundConstants_eq ⟨r, h⟩
  simp only at this
  rw [this, BitVec.getElem_eq_testBit_toNat]
  rfl

/-- One circuit round on limbs is FIPS 202's `Rnd` on the state string. -/
theorem round_ofLimbs (s : Nat → BitVec 64) (r : Nat) (h : r < 24) :
    ofLimbs (keccakRoundBV (keccakRC.getD r 0).toBitVec s) = Rnd (ofLimbs s) r := by
  rw [Rnd, iota]
  apply ofLimbs_eq_toState
  intro x y z
  rw [keccakRoundBV_bit _ _ _ _ z.isLt]
  simp only [chi, A_toState, rhoPi_ofLimbs, fin5_add_one, fin5_add_two, rc_bit r h, roundB]
  have hi : kn (x.val + 5 * y.val) z.val / 64 = x.val + 5 * y.val := by unfold kn; omega
  have hz : kn (x.val + 5 * y.val) z.val % 64 = z.val := by unfold kn; omega
  have h1 : (x.val + 5 * y.val + 1) % 5 + 5 * ((x.val + 5 * y.val) / 5) =
      (x.val + 1) % 5 + 5 * y.val := by omega
  have h2 : (x.val + 5 * y.val + 2) % 5 + 5 * ((x.val + 5 * y.val) / 5) =
      (x.val + 2) % 5 + 5 * y.val := by omega
  simp only [hi, hz, h1, h2, Bool.xor_true]
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    rfl
  · have hne : x.val + 5 * y.val ≠ 0 := by
      intro h0; apply hxy; constructor <;> ext <;> simp <;> omega
    simp only [hne, hxy, ↓reduceIte]

theorem rounds_ofLimbs (s : Nat → BitVec 64) :
    ∀ n, n ≤ 24 → ofLimbs (keccakFRounds n s) = (List.range n).foldl Rnd (ofLimbs s)
  | 0, _ => rfl
  | n + 1, h => by
    rw [keccakFRounds_succ, List.range_succ, List.foldl_append, ← rounds_ofLimbs s n (by omega)]
    exact round_ofLimbs _ n (by omega)

/-- **The circuit's `Keccak-f[1600]` is FIPS 202's `Keccak-p[1600, 24]`** on the state string
of its 25 limbs. -/
theorem keccakF_ofLimbs (s : Nat → BitVec 64) :
    ofLimbs (PanZk.Keccak.Keccak256Slab.keccakF s) = keccakP 24 (ofLimbs s) := by
  rw [PanZk.Keccak.Keccak256Slab.keccakF, rounds_ofLimbs s 24 (Nat.le_refl _), keccakP,
    List.range_eq_range']
  rfl

/-! ## Padding -/

open Dsig.Compiler.SlabKeccak (le8 byteOf byteOf_bit limbOfBytes limbOfBytes_bit blockBit byteAt)
open PanZk.Keccak.Keccak256Slab (padAt k256Pad k256Last k256Blocks absorbLimbs spongeState
  keccak256Words)

/-- The bit string FIPS 202 absorbs for Keccak-256 of `msg`: `h2b(msg) ‖ pad10*1`. -/
def paddedBits (msg : List UInt8) : List Bool := h2b msg ++ pad101 1088 (8 * msg.length)

theorem pad101_len (len : Nat) :
    pad101 1088 (8 * len) = true :: List.replicate (1086 - 8 * (len % 136)) false ++ [true] := by
  simp only [pad101]
  congr 3
  omega

theorem byteAt_eq_getD : ∀ (l : List UInt8) (p : Nat), byteAt l p = l.getD p 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, p + 1 => byteAt_eq_getD l p

/-- **The two paddings agree bit for bit.** FIPS 202's `h2b(msg) ‖ pad10*1` at rate 1088 and
the circuit's byte padding (`0x01` at byte `msg.length`, `0x80` XORed into the last byte of the
last block, which is the same byte when `msg.length ≡ 135 mod 136`) have the same bit `p`, for
every `p` (both are zero past the last block). -/
theorem paddedBits_getD (msg : List UInt8) (p : Nat) :
    (paddedBits msg).getD p false = blockBit (k256Pad msg) p := by
  unfold paddedBits k256Pad padAt blockBit k256Last
  rw [getD_append', length_h2b, h2b_getD, pad101_len, pad_getD]
  simp only [byteAt_eq_getD, UInt8.toNat_xor, Nat.testBit_xor]
  by_cases hp : p < 8 * msg.length
  · have h1 : ¬ p / 8 = msg.length := by omega
    have h2 : ¬ p / 8 = 136 * (msg.length / 136) + 135 := by omega
    simp [hp, h1, h2, byteStringBit]
  · have hz : msg.getD (p / 8) 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : msg.length ≤ p / 8)]
    rw [ite_eq_right hp, hz]
    have hd : ∀ t, t < 8 → (1 : UInt8).toNat.testBit t = decide (t = 0) := by decide
    have he : ∀ t, t < 8 → (0x80 : UInt8).toNat.testBit t = decide (t = 7) := by decide
    have ht := Nat.mod_lt p (by decide : 8 > 0)
    split <;> rename_i ha <;> split <;> rename_i hb <;>
      simp only [hd _ ht, he _ ht, UInt8.toNat_zero, Nat.zero_testBit] <;>
      by_cases c0 : p % 8 = 0 <;> by_cases c7 : p % 8 = 7 <;> simp [c0, c7] <;> omega

theorem paddedBits_length (msg : List UInt8) :
    (paddedBits msg).length = 1088 * k256Blocks msg.length := by
  simp only [paddedBits, List.length_append, length_h2b, pad101_len, List.length_cons,
    List.length_replicate, List.length_nil, k256Blocks]
  omega

/-! ## The sponge -/

/-- Rate block `k` of the padded bits (FIPS 202 Algorithm 8, step 4). -/
def blk (msg : List UInt8) (k : Nat) : List Bool := ((paddedBits msg).drop (k * 1088)).take 1088

/-- One absorb step at rate 1088 (FIPS 202 Algorithm 8, step 6). -/
def absorbStep (S : State) (Pi : List Bool) : State :=
  keccakP 24 (xorState S (Pi ++ List.replicate 512 false))

theorem blk_getD (msg : List UInt8) (k n : Nat) :
    (blk msg k).getD n false = (decide (n < 1088) && blockBit (k256Pad msg) (k * 1088 + n)) := by
  unfold blk
  rw [List.getD_eq_getElem?_getD, List.getElem?_take]
  by_cases hn : n < 1088
  · rw [ite_eq_left hn, List.getElem?_drop, ← List.getD_eq_getElem?_getD, paddedBits_getD]
    simp [hn]
  · rw [ite_eq_right hn]
    simp [hn]

theorem absorbLimbs_ofLimbs (st : Nat → BitVec 64) (msg : List UInt8) (k : Nat) :
    ofLimbs (absorbLimbs st (k256Pad msg) k) = xorState (ofLimbs st) (blk msg k) := by
  apply Vector.ext
  intro n hn
  rw [xorState_getElem _ _ _ hn, ofLimbs_getElem _ _ hn, ofLimbs_getElem _ _ hn, blk_getD]
  unfold stateBits absorbLimbs
  by_cases h : n < 1088
  · have h17 : n / 64 < 17 := by omega
    rw [ite_eq_left h17, BitVec.getLsbD_xor, limbOfBytes_bit _ _ _ (Nat.mod_lt _ (by decide)),
      show 64 * (17 * k + n / 64) + n % 64 = k * 1088 + n by omega]
    simp [h]
  · have h17 : ¬ n / 64 < 17 := by omega
    rw [ite_eq_right h17]
    simp [h]

theorem spongeState_ofLimbs (msg : List UInt8) : ∀ k,
    ofLimbs (spongeState (k256Pad msg) k) =
      ((List.range k).map (blk msg)).foldl absorbStep (Vector.replicate 1600 false)
  | 0 => by
    apply Vector.ext
    intro n hn
    simp [ofLimbs_getElem _ _ hn, stateBits, spongeState]
  | k + 1 => by
    rw [spongeState, keccakF_ofLimbs, absorbLimbs_ofLimbs, spongeState_ofLimbs msg k,
      List.range_succ, List.map_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, absorbStep,
      xorState_append_replicate]

/-- The circuit's sponge state after its last block is FIPS 202's absorbed state. -/
theorem absorb_paddedBits (msg : List UInt8) :
    absorb (Vector.replicate 1600 false) (paddedBits msg) =
      ofLimbs (spongeState (k256Pad msg) (k256Blocks msg.length)) := by
  rw [spongeState_ofLimbs, absorb, paddedBits_length, Nat.mul_div_cancel_left _ (by decide)]
  rfl

/-! ## Squeezing and the byte order -/

theorem digest_getD_bit (T : State) (i j : Nat) (hi : i < 32) (hj : j < 8) :
    ((b2h (T.toList.take 256)).getD i 0).toNat.testBit j = T[8 * i + j]'(by omega) := by
  rw [b2h_getD _ _ (by simp; omega), byte_testBit _ _ hj]
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), Vector.getElem?_toList,
    Vector.getElem?_eq_getElem (by omega), Option.getD_some]

theorem u8_hi (x : UInt8) (k : Nat) (hk : 8 ≤ k) : x.toNat.testBit k = false := by
  have h1 := x.toNat_lt
  have hp : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  exact Nat.testBit_lt_two_pow (by omega)

theorem u8_ext (a b : UInt8) (h : ∀ u, u < 8 → a.toNat.testBit u = b.toNat.testBit u) :
    a = b := by
  apply UInt8.toNat_inj.1
  apply Nat.eq_of_testBit_eq
  intro u
  by_cases hu : u < 8
  · exact h u hu
  · rw [u8_hi _ _ (by omega), u8_hi _ _ (by omega)]

/-- Jaune's big-endian `UInt64.toBytes` undoes its big-endian `UInt64.ofBytes`. -/
theorem toBytes_ofBytes (a b c d e f g h : UInt8) :
    UInt64.toBytes (UInt64.ofBytes a b c d e f g h) = [a, b, c, d, e, f, g, h] := by
  have m64 : ∀ x i, (x % 18446744073709551616).testBit i = (decide (i < 64) && x.testBit i) :=
    fun x i => Nat.testBit_mod_two_pow x 64 i
  have m32 : ∀ x i, (x % 4294967296).testBit i = (decide (i < 32) && x.testBit i) :=
    fun x i => Nat.testBit_mod_two_pow x 32 i
  have m16 : ∀ x i, (x % 65536).testBit i = (decide (i < 16) && x.testBit i) :=
    fun x i => Nat.testBit_mod_two_pow x 16 i
  have m8 : ∀ x i, (x % 256).testBit i = (decide (i < 8) && x.testBit i) :=
    fun x i => Nat.testBit_mod_two_pow x 8 i
  simp only [UInt64.toBytes, UInt32.toBytes, UInt16.toBytes, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply u8_ext <;> intro u hu <;>
    simp (disch := omega) [m64, m32, m16, m8, UInt64.ofBytes, Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft, Nat.testBit_or, u8_hi, hu, decide_eq_true, decide_eq_false] <;>
    congr 1 <;> omega

/-- The 32 bytes of Jaune's digest word are the digest bytes it was read from. -/
theorem toBytes_words (d : Bytes) :
    U256.toBytes ⟨⟨word d 0, word d 1⟩, ⟨word d 2, word d 3⟩⟩ =
      (List.range 32).map fun j => d.getD j 0 := by
  simp only [U256.toBytes, U128.toBytes, word, toBytes_ofBytes]
  rfl

theorem flatMap_le8_four (s : Nat → BitVec 64) :
    [s 0, s 1, s 2, s 3].flatMap le8 = (List.range 32).map fun i => byteOf (s (i / 8)) (i % 8) :=
  rfl

/-! ## Keccak-256 -/

/-- **The circuit's Keccak-256 digest is Jaune's, for every message.** The 32 bytes of the four
little-endian words `PanZk.Keccak.Keccak256Slab.keccak256Words msg` (the digest the `KECCAK256`
circuit gadgets constrain) are the 32 big-endian bytes of Jaune's `Bytes.keccak msg` (the hash
Jaune's EVM evaluates `KECCAK256` with). -/
theorem keccak256Words_eq_jaune (msg : List UInt8) :
    (keccak256Words msg).flatMap le8 = (Jaune.Bytes.keccak msg).toBytes := by
  rw [Bytes.keccak_eq_fips]
  simp only [Keccak.FIPS.keccak256, keccak256Digest, KECCAK_512_256, length_h2b]
  rw [show h2b msg ++ pad101 1088 (8 * msg.length) = paddedBits msg from rfl, absorb_paddedBits,
    toBytes_words]
  unfold keccak256Words
  rw [flatMap_le8_four]
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.1 hi
  apply u8_ext
  intro u hu
  rw [byteOf_bit _ _ _ hu, digest_getD_bit _ _ _ hi hu, ofLimbs_getElem]
  unfold stateBits
  rw [show (8 * i + u) / 64 = i / 8 by omega, show (8 * i + u) % 64 = 8 * (i % 8) + u by omega]

/-- The form the EVM lowering hashes: Keccak-256 of 32-byte big-endian words laid end to end. -/
theorem keccak256Words_u256 (xs : List U256) :
    (keccak256Words (xs.map U256.toBytes).flatten).flatMap le8 =
      (Jaune.Bytes.keccak (xs.map U256.toBytes).flatten).toBytes :=
  keccak256Words_eq_jaune _

#assert_std_axioms keccakF_ofLimbs paddedBits_getD absorb_paddedBits keccak256Words_eq_jaune
  keccak256Words_u256

end Dreggference.Evm.KeccakBridge
