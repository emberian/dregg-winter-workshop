import Dsig.Digest50
import Dsig.Compiler.SlabGadgets
import Dsig.Emit.MlDsa.KeccakBits

/-!
# `Dsig.Compiler.SlabKeccak` — one-block `TurboSHAKE256` (`Keccak-p[1600, 12]`) as `SlabAndRow`s

* `keccakRoundBV` / `keccakP12`: the Keccak round and its 12-round permutation on 25 limbs of
  `BitVec 64`. `keccakRound_bridge` identifies `keccakRoundBV` with the FIPS 202 reference
  `Dsig.Emit.MlDsa.keccakRound`.
* `emitTurboShake12OneBlock base`: 300 chi rows over the 13 consecutive 25-limb states at words
  `base ..< base + 325`. `turboShake12OneBlock_sat_iff` says the rows hold exactly when every
  state is the round function of the previous one.
* `emitTurboShake12Commit base pfx msgWords domain`: additionally pins state 0 to the padded block
  of the message `pfx ++ LE bytes of the words msgWords` and defines the tail word
  `w (base + 325) = w (base + 306) &&& 0xFFFF`. `turboShake12Commit_sound` says the seven words
  `commitPubWords base` are then the 50-byte digest `turboShake256Block50` of that message.

The padded block is defined from bytes (`padBlockByte`, `limbOfBytes`). For messages of at most
135 bytes it is the single rate block of `TurboSHAKE256` (rate 136 bytes, RFC 9861).
-/

namespace Dsig.Compiler.SlabKeccak

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
open Dsig.Emit.MlDsa (keccakRC keccakRho piSrc rhoSrc parB dB thB eB roundB kn natOfBits)

set_option autoImplicit false

/-! ## Rotations -/

theorem rotl_bit (x : BitVec 64) (r i : Nat) (hi : i < 64) :
    (x.rotateLeft r).getLsbD i = x.getLsbD ((i + 64 - r % 64) % 64) := by
  rw [BitVec.getLsbD_rotateLeft]
  split
  · congr 1
    omega
  · have e : i - r % 64 = (i + 64 - r % 64) % 64 := by omega
    rw [decide_eq_true hi, e]
    rfl

theorem rotr_bit (x : BitVec 64) (r i : Nat) (hi : i < 64) :
    (x.rotateRight r).getLsbD i = x.getLsbD ((i + r % 64) % 64) := by
  rw [BitVec.getLsbD_rotateRight]
  split
  · congr 1
    omega
  · have e : i - (64 - r % 64) = (i + r % 64) % 64 := by omega
    rw [decide_eq_true hi, e]
    rfl

theorem rotl1_bit (x : BitVec 64) (i : Nat) (hi : i < 64) :
    (x.rotateLeft 1).getLsbD i = x.getLsbD ((i + 63) % 64) := by
  rw [rotl_bit _ _ _ hi]
  congr 1

theorem rotl_xor (x y : BitVec 64) (r : Nat) :
    (x ^^^ y).rotateLeft r = x.rotateLeft r ^^^ y.rotateLeft r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, rotl_bit x r i hi, rotl_bit y r i hi, rotl_bit (x ^^^ y) r i hi,
    BitVec.getLsbD_xor]

theorem rotl_rotl1 (x : BitVec 64) (k : Nat) :
    (x.rotateLeft 1).rotateLeft k = x.rotateLeft (k + 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rotl_bit _ k i hi, rotl_bit x 1 _ (Nat.mod_lt _ (by decide)), rotl_bit x (k + 1) i hi]
  congr 1
  omega

/-- Left rotation by `k` as a slab shift op (`Id` when `k % 64 = 0`, else `Rotr64 (64 - k % 64)`). -/
def rotOp (k : Nat) : SlabShiftOp :=
  if k % 64 = 0 then .id else .rotr64 (UInt8.ofNat (64 - k % 64))

theorem u8_toNat_ofNat (k : Nat) (hk : k < 256) : (UInt8.ofNat k).toNat = k := by
  show (BitVec.ofNat 8 k).toNat = k
  rw [BitVec.toNat_ofNat]
  omega

theorem rotOp_eval (k : Nat) (x : BitVec 64) : (rotOp k).eval x = x.rotateLeft k := by
  unfold rotOp
  split
  · rename_i h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [rotl_bit _ _ _ hi, h]
    show x.getLsbD i = _
    congr 1
    omega
  · rename_i h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [eval_rotr64, u8_toNat_ofNat _ (by omega), rotr_bit _ _ _ hi, rotl_bit _ _ _ hi]
    congr 1
    omega

/-! ## The round function on limbs -/

/-- `rho` rotation offset of limb `l = x + 5 y`. -/
def rhoOff (l : Nat) : Nat := (keccakRho.getD l 0).toNat

/-- Parity of column `x`. -/
def colParity (s : Nat → BitVec 64) (x : Nat) : BitVec 64 :=
  s x ^^^ s (x + 5) ^^^ s (x + 10) ^^^ s (x + 15) ^^^ s (x + 20)

/-- Limb `l` after `theta`. -/
def thetaLimb (s : Nat → BitVec 64) (l : Nat) : BitVec 64 :=
  s l ^^^ (colParity s ((l % 5 + 4) % 5) ^^^ (colParity s ((l % 5 + 1) % 5)).rotateLeft 1)

/-- Limb `i` after `pi ∘ rho ∘ theta`. -/
def rhoPiLimb (s : Nat → BitVec 64) (i : Nat) : BitVec 64 :=
  (thetaLimb s (piSrc i)).rotateLeft (rhoOff (piSrc i))

/-- One Keccak round `iota ∘ chi ∘ pi ∘ rho ∘ theta` with round constant `rc`, limb `i = x + 5 y`. -/
def keccakRoundBV (rc : BitVec 64) (s : Nat → BitVec 64) (i : Nat) : BitVec 64 :=
  (rhoPiLimb s i ^^^
      (~~~ rhoPiLimb s ((i + 1) % 5 + 5 * (i / 5)) &&& rhoPiLimb s ((i + 2) % 5 + 5 * (i / 5)))) ^^^
    (if i = 0 then rc else 0#64)

/-- Round constant of round `k` of `Keccak-p[1600, 12]`: the last 12 of the 24 of `Keccak-f`. -/
def rc12 (k : Nat) : BitVec 64 := (keccakRC.getD (12 + k) 0).toBitVec

/-- The first `n` rounds of `Keccak-p[1600, 12]`. -/
def keccakRounds (n : Nat) (s : Nat → BitVec 64) : Nat → BitVec 64 :=
  (List.range n).foldl (fun st k => keccakRoundBV (rc12 k) st) s

/-- `Keccak-p[1600, 12]` on 25 limbs. -/
def keccakP12 (s : Nat → BitVec 64) : Nat → BitVec 64 := keccakRounds 12 s

theorem keccakRounds_succ (n : Nat) (s : Nat → BitVec 64) :
    keccakRounds (n + 1) s = keccakRoundBV (rc12 n) (keccakRounds n s) := by
  unfold keccakRounds
  rw [List.range_succ, List.foldl_append]
  rfl

/-! ### Agreement with the FIPS 202 reference round -/

/-- The 1600 state bits of 25 limbs (bit `64 l + z` is bit `z` of limb `l`). -/
def stateBits (s : Nat → BitVec 64) (n : Nat) : Bool := (s (n / 64)).getLsbD (n % 64)

theorem stateBits_kn (s : Nat → BitVec 64) (l z : Nat) (hz : z < 64) :
    stateBits s (kn l z) = (s l).getLsbD z := by
  unfold stateBits kn
  rw [show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega]

theorem colParity_bit (s : Nat → BitVec 64) (x z : Nat) (hz : z < 64) :
    (colParity s x).getLsbD z = parB (stateBits s) x z := by
  unfold colParity parB
  simp only [BitVec.getLsbD_xor, stateBits_kn s _ z hz]

theorem thetaLimb_bit (s : Nat → BitVec 64) (l z : Nat) (hz : z < 64) :
    (thetaLimb s l).getLsbD z = thB (stateBits s) l z := by
  have hz' : (z + 63) % 64 < 64 := Nat.mod_lt _ (by decide)
  unfold thetaLimb thB dB
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, rotl1_bit _ _ hz, colParity_bit s _ z hz,
    colParity_bit s _ _ hz', stateBits_kn s l z hz]

theorem thetaLimb_bit_mod (s : Nat → BitVec 64) (l a : Nat) :
    (thetaLimb s l).getLsbD (a % 64) = thB (stateBits s) l (a % 64) :=
  thetaLimb_bit s l _ (Nat.mod_lt _ (by decide))

theorem rhoPiLimb_bit (s : Nat → BitVec 64) (i z : Nat) (hz : z < 64) :
    (rhoPiLimb s i).getLsbD z = eB (stateBits s) i z := by
  unfold rhoPiLimb eB rhoSrc rhoOff
  rw [rotl_bit _ _ _ hz, thetaLimb_bit_mod]

theorem keccakRoundBV_bit (rc : UInt64) (s : Nat → BitVec 64) (i z : Nat) (hz : z < 64) :
    (keccakRoundBV rc.toBitVec s i).getLsbD z = roundB (stateBits s) rc (kn i z) := by
  unfold keccakRoundBV roundB kn
  simp only [show (64 * i + z) / 64 = i by omega, show (64 * i + z) % 64 = z by omega,
    BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, rhoPiLimb_bit s _ z hz, hz,
    decide_true, Bool.true_and]
  by_cases h0 : i = 0
  · simp only [h0, ite_true]
    rfl
  · simp only [h0, ite_false, BitVec.getLsbD_zero, Bool.xor_false]

/-- `keccakRoundBV` is the FIPS 202 round `Dsig.Emit.MlDsa.keccakRound` on the same 1600 bits. -/
theorem keccakRound_bridge (s : Nat → BitVec 64) (rc : UInt64) :
    Dsig.Emit.MlDsa.keccakRound (Dsig.Emit.MlDsa.ofBits (stateBits s)) rc =
      Dsig.Emit.MlDsa.ofBits (stateBits (keccakRoundBV rc.toBitVec s)) := by
  rw [Dsig.Emit.MlDsa.keccakRound_ofBits]
  apply Dsig.Emit.MlDsa.ofBits_congr
  intro n _
  have h := keccakRoundBV_bit rc s (n / 64) (n % 64) (Nat.mod_lt _ (by decide))
  unfold kn at h
  rw [show 64 * (n / 64) + n % 64 = n by omega] at h
  exact h.symm

/-! ### The round only reads limbs `0 ..< 25` -/

theorem piSrc_lt (i : Nat) : piSrc i < 25 := by
  unfold piSrc
  omega

theorem colParity_congr {s t : Nat → BitVec 64} (h : ∀ j, j < 25 → s j = t j) (x : Nat)
    (hx : x < 5) : colParity s x = colParity t x := by
  unfold colParity
  rw [h x (by omega), h (x + 5) (by omega), h (x + 10) (by omega), h (x + 15) (by omega),
    h (x + 20) (by omega)]

theorem thetaLimb_congr {s t : Nat → BitVec 64} (h : ∀ j, j < 25 → s j = t j) (l : Nat)
    (hl : l < 25) : thetaLimb s l = thetaLimb t l := by
  have h4 : (l % 5 + 4) % 5 < 5 := Nat.mod_lt _ (by decide)
  have h1 : (l % 5 + 1) % 5 < 5 := Nat.mod_lt _ (by decide)
  unfold thetaLimb
  rw [h l hl, colParity_congr h _ h4, colParity_congr h _ h1]

theorem rhoPiLimb_congr {s t : Nat → BitVec 64} (h : ∀ j, j < 25 → s j = t j) (i : Nat) :
    rhoPiLimb s i = rhoPiLimb t i := by
  unfold rhoPiLimb
  rw [thetaLimb_congr h _ (piSrc_lt i)]

theorem keccakRoundBV_congr (rc : BitVec 64) {s t : Nat → BitVec 64}
    (h : ∀ j, j < 25 → s j = t j) (i : Nat) : keccakRoundBV rc s i = keccakRoundBV rc t i := by
  unfold keccakRoundBV
  rw [rhoPiLimb_congr h i, rhoPiLimb_congr h ((i + 1) % 5 + 5 * (i / 5)),
    rhoPiLimb_congr h ((i + 2) % 5 + 5 * (i / 5))]

theorem keccakRounds_congr {s t : Nat → BitVec 64} (h : ∀ j, j < 25 → s j = t j) :
    ∀ n i, i < 25 → keccakRounds n s i = keccakRounds n t i
  | 0, i, hi => h i hi
  | n + 1, i, _ => by
    rw [keccakRounds_succ, keccakRounds_succ]
    exact keccakRoundBV_congr _ (fun j hj => keccakRounds_congr h n j hj) i

/-- Round constant `k` of `Keccak-f[1600]`. -/
def rcF (k : Nat) : BitVec 64 := (keccakRC.getD k 0).toBitVec

/-- The first `n` rounds of `Keccak-f[1600]`. -/
def keccakFRounds (n : Nat) (s : Nat → BitVec 64) : Nat → BitVec 64 :=
  (List.range n).foldl (fun st k => keccakRoundBV (rcF k) st) s

/-- `Keccak-f[1600]` on 25 limbs (`PanZk.Keccak.Keccak256Slab.keccakFArray_bridge` identifies it
with the FIPS 202 reference `Dsig.Emit.MlDsa.keccakF`). -/
def keccakF (s : Nat → BitVec 64) : Nat → BitVec 64 := keccakFRounds 24 s

theorem keccakFRounds_succ (n : Nat) (s : Nat → BitVec 64) :
    keccakFRounds (n + 1) s = keccakRoundBV (rcF n) (keccakFRounds n s) := by
  unfold keccakFRounds
  rw [List.range_succ, List.foldl_append]
  rfl

theorem keccakFRounds_congr {s t : Nat → BitVec 64} (h : ∀ j, j < 25 → s j = t j) :
    ∀ n i, i < 25 → keccakFRounds n s i = keccakFRounds n t i
  | 0, i, hi => h i hi
  | n + 1, i, _ => by
    rw [keccakFRounds_succ, keccakFRounds_succ]
    exact keccakRoundBV_congr _ (fun j hj => keccakFRounds_congr h n j hj) i

/-! ## The chi rows -/

/-- `(colParity (w (b + ·)) x).rotateLeft k` as a linear form. -/
def colLin (b x k : Nat) : SlabLin :=
  ⟨0#64, [(b + x, rotOp k), (b + (x + 5), rotOp k), (b + (x + 10), rotOp k),
    (b + (x + 15), rotOp k), (b + (x + 20), rotOp k)]⟩

theorem colLin_eval (w : Nat → BitVec 64) (b x k : Nat) :
    (colLin b x k).eval w = (colParity (fun j => w (b + j)) x).rotateLeft k := by
  rw [eval_eq]
  simp only [colLin, termsXor_cons, termsXor_nil, rotOp_eval, colParity, rotl_xor,
    BitVec.zero_xor, BitVec.xor_zero, BitVec.xor_assoc]

/-- `(thetaLimb (w (b + ·)) l).rotateLeft k` as a linear form (11 rotated words). -/
def thetaLin (b l k : Nat) : SlabLin :=
  (SlabLin.shift (b + l) (rotOp k)).xor
    ((colLin b ((l % 5 + 4) % 5) k).xor (colLin b ((l % 5 + 1) % 5) (k + 1)))

theorem thetaLin_eval (w : Nat → BitVec 64) (b l k : Nat) :
    (thetaLin b l k).eval w = (thetaLimb (fun j => w (b + j)) l).rotateLeft k := by
  unfold thetaLin thetaLimb
  rw [eval_xor, eval_xor, eval_shift, rotOp_eval, colLin_eval, colLin_eval, rotl_xor, rotl_xor,
    rotl_rotl1]

/-- `rhoPiLimb (w (b + ·)) i` as a linear form. -/
def bLin (b i : Nat) : SlabLin := thetaLin b (piSrc i) (rhoOff (piSrc i))

theorem bLin_eval (w : Nat → BitVec 64) (b i : Nat) :
    (bLin b i).eval w = rhoPiLimb (fun j => w (b + j)) i :=
  thetaLin_eval w b (piSrc i) (rhoOff (piSrc i))

/-- The chi row of limb `i`: state at words `b ..< b + 25`, next state at `b + 25 ..< b + 50`. -/
def chiRow (b : Nat) (rc : BitVec 64) (i : Nat) : SlabAndRow :=
  ⟨(bLin b ((i + 1) % 5 + 5 * (i / 5))).not, bLin b ((i + 2) % 5 + 5 * (i / 5)),
    ((SlabLin.word (b + 25 + i)).xor (bLin b i)).xor (SlabLin.const (if i = 0 then rc else 0#64))⟩

theorem chi_alg (P n B c : BitVec 64) : P ^^^ ((n ^^^ B) ^^^ c) = 0#64 ↔ n = (B ^^^ P) ^^^ c := by
  rw [BitVec.xor_eq_zero_iff]
  constructor
  · intro h
    rw [h]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor]
    cases n.getLsbD i <;> cases B.getLsbD i <;> cases c.getLsbD i <;> rfl
  · intro h
    rw [h]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor]
    cases P.getLsbD i <;> cases B.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem chiRow_sat_iff (w : Nat → BitVec 64) (b : Nat) (rc : BitVec 64) (i : Nat) :
    (chiRow b rc i).Sat w ↔ w (b + 25 + i) = keccakRoundBV rc (fun j => w (b + j)) i := by
  unfold SlabAndRow.Sat chiRow keccakRoundBV
  simp only [eval_not, eval_xor, eval_word, eval_const, bLin_eval]
  exact chi_alg _ _ _ _

/-- The 25 chi rows of one round. -/
def roundRows (b : Nat) (rc : BitVec 64) : List SlabAndRow := (List.range 25).map (chiRow b rc)

/-- 300 rows: the 12 rounds of `Keccak-p[1600, 12]` over the 13 states at `base ..< base + 325`. -/
def emitTurboShake12OneBlock (base : Nat) : List SlabAndRow :=
  (List.range 12).flatMap fun k => roundRows (base + 25 * k) (rc12 k)

/-- **The chi rows hold exactly when each state is the round function of the previous one.** -/
theorem turboShake12OneBlock_sat_iff (base : Nat) (w : Nat → BitVec 64) :
    (∀ r ∈ emitTurboShake12OneBlock base, r.Sat w) ↔
      ∀ k, k < 12 → ∀ i, i < 25 →
        w (base + 25 * (k + 1) + i) = keccakRoundBV (rc12 k) (fun j => w (base + 25 * k + j)) i := by
  constructor
  · intro h k hk i hi
    have e : base + 25 * (k + 1) + i = base + 25 * k + 25 + i := by omega
    rw [e]
    exact (chiRow_sat_iff w _ _ i).1
      (h _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk,
        List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩))
  · intro h r hr
    obtain ⟨k, hk, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    have e : base + 25 * (k + 1) + i = base + 25 * k + 25 + i := by omega
    have h' := h k (List.mem_range.1 hk) i (List.mem_range.1 hi)
    rw [e] at h'
    exact (chiRow_sat_iff w _ _ i).2 h'

theorem rounds_of_rel (base : Nat) (w : Nat → BitVec 64)
    (hr : ∀ k, k < 12 → ∀ i, i < 25 →
      w (base + 25 * (k + 1) + i) = keccakRoundBV (rc12 k) (fun j => w (base + 25 * k + j)) i) :
    ∀ n, n ≤ 12 → ∀ i, i < 25 →
      w (base + 25 * n + i) = keccakRounds n (fun j => w (base + j)) i
  | 0, _, i, _ => by
    show w (base + 25 * 0 + i) = w (base + i)
    rw [Nat.mul_zero, Nat.add_zero]
  | n + 1, hn, i, hi => by
    rw [keccakRounds_succ, hr n (by omega) i hi]
    exact keccakRoundBV_congr _ (fun j hj => rounds_of_rel base w hr n (by omega) j hj) i

/-- The last state is `keccakP12` of the first. -/
theorem turboShake12OneBlock_out (base : Nat) (w : Nat → BitVec 64)
    (h : ∀ r ∈ emitTurboShake12OneBlock base, r.Sat w) :
    ∀ i, i < 25 → w (base + 300 + i) = keccakP12 (fun j => w (base + j)) i := by
  intro i hi
  exact rounds_of_rel base w ((turboShake12OneBlock_sat_iff base w).1 h) 12 (Nat.le_refl _) i hi

/-! ## Bytes, the padded block and its limbs -/

/-- Byte `t` of a word, little-endian. -/
def byteOf (v : BitVec 64) (t : Nat) : UInt8 := UInt8.ofNat (v.toNat / 2 ^ (8 * t))

/-- The 8 little-endian bytes of a word. -/
def le8 (v : BitVec 64) : List UInt8 :=
  [byteOf v 0, byteOf v 1, byteOf v 2, byteOf v 3, byteOf v 4, byteOf v 5, byteOf v 6, byteOf v 7]

/-- Byte `n` of a byte string, `0` beyond its end. -/
def byteAt : List UInt8 → Nat → UInt8
  | [], _ => 0
  | b :: _, 0 => b
  | _ :: bs, n + 1 => byteAt bs n

/-- Byte `p` of the padded 200-byte block of `msg`: the message, the domain byte XORed in at
position `msg.length`, `0x80` XORed in at position `135` (the last rate byte), zero elsewhere. -/
def padBlockByte (msg : List UInt8) (domain : UInt8) (p : Nat) : UInt8 :=
  byteAt msg p ^^^ (if p = msg.length then domain else 0) ^^^ (if p = 135 then 0x80 else 0)

/-- Bit `n` of a block of bytes (bit `n % 8` of byte `n / 8`). -/
def blockBit (blk : Nat → UInt8) (n : Nat) : Bool := (blk (n / 8)).toNat.testBit (n % 8)

/-- Limb `j` of a block of bytes: its bytes `8 j ..< 8 j + 8`, little-endian. -/
def limbOfBytes (blk : Nat → UInt8) (j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (natOfBits (fun i => blockBit blk (64 * j + i)) 64)

theorem limbOfBytes_bit (blk : Nat → UInt8) (j i : Nat) (hi : i < 64) :
    (limbOfBytes blk j).getLsbD i = blockBit blk (64 * j + i) := by
  unfold limbOfBytes
  rw [BitVec.getLsbD_ofNat, Dsig.Emit.MlDsa.natOfBits_testBit, decide_eq_true hi]
  rfl

theorem byteOf_bit (v : BitVec 64) (t u : Nat) (hu : u < 8) :
    (byteOf v t).toNat.testBit u = v.getLsbD (8 * t + u) := by
  show (BitVec.ofNat 8 (v.toNat / 2 ^ (8 * t))).toNat.testBit u = v.toNat.testBit (8 * t + u)
  rw [BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm u,
    decide_eq_true hu]
  rfl

theorem byteAt_append (l r : List UInt8) (x : Nat) :
    byteAt (l ++ r) x = if x < l.length then byteAt l x else byteAt r (x - l.length) := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    cases x with
    | zero => simp [byteAt]
    | succ x => simp [byteAt, ih]

theorem byteAt_le8 (v : BitVec 64) (x : Nat) (hx : x < 8) : byteAt (le8 v) x = byteOf v x := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | x
  all_goals first | rfl | omega

/-- Bit `c` of the concatenated words (`64` bits each, first word lowest). -/
def wordsBit : List (BitVec 64) → Nat → Bool
  | [], _ => false
  | v :: vs, c => if c < 64 then v.getLsbD c else wordsBit vs (c - 64)

theorem bytes_bit (vs : List (BitVec 64)) :
    ∀ x u, u < 8 → (byteAt (vs.flatMap le8) x).toNat.testBit u = wordsBit vs (8 * x + u) := by
  induction vs with
  | nil =>
    intro x u _
    simp [byteAt, wordsBit]
  | cons v vs ih =>
    intro x u hu
    have hl : (le8 v).length = 8 := rfl
    rw [List.flatMap_cons, byteAt_append, hl]
    by_cases hx : x < 8
    · rw [ite_eq_left hx, byteAt_le8 v x hx, byteOf_bit v x u hu]
      simp only [wordsBit]
      rw [ite_eq_left (by omega)]
    · rw [ite_eq_right hx, ih (x - 8) u hu]
      simp only [wordsBit]
      rw [ite_eq_right (by omega)]
      congr 1
      omega

theorem wordsBit_zeros (n c : Nat) : wordsBit (List.replicate n 0#64) c = false := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, wordsBit]
    split
    · simp
    · exact ih _

theorem flatMap_le8_length (vs : List (BitVec 64)) : (vs.flatMap le8).length = 8 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    show 8 + 8 * vs.length = 8 * (vs.length + 1)
    omega

theorem bool_xor3 (a d e : Bool) : (a ^^ d ^^ e) = ((false ^^ d ^^ e) ^^ (true && a)) := by
  cases a <;> cases d <;> cases e <;> rfl

/-- The block of a message `pfx ++ words` differs from the block of `pfx ++ zero words` exactly by
the word bits, placed from bit `8 * pfx.length` on. -/
theorem blockBit_msg (pfx : List UInt8) (vs : List (BitVec 64)) (d : UInt8) (n : Nat) :
    blockBit (padBlockByte (pfx ++ vs.flatMap le8) d) n =
      (blockBit (padBlockByte (pfx ++ (List.replicate vs.length 0#64).flatMap le8) d) n ^^
        (decide (8 * pfx.length ≤ n) && wordsBit vs (n - 8 * pfx.length))) := by
  have hlen : (pfx ++ vs.flatMap le8).length =
      (pfx ++ (List.replicate vs.length 0#64).flatMap le8).length := by
    rw [List.length_append, List.length_append, flatMap_le8_length, flatMap_le8_length,
      List.length_replicate]
  unfold blockBit padBlockByte
  rw [hlen]
  simp only [UInt8.toNat_xor, Nat.testBit_xor, byteAt_append]
  by_cases hp : n / 8 < pfx.length
  · have h1 : ¬ 8 * pfx.length ≤ n := by omega
    simp [hp, h1]
  · have h1 : 8 * pfx.length ≤ n := by omega
    have hu : n % 8 < 8 := Nat.mod_lt _ (by decide)
    rw [ite_eq_right hp, ite_eq_right hp, bytes_bit vs _ _ hu, bytes_bit (List.replicate vs.length 0#64) _ _ hu,
      wordsBit_zeros, show 8 * (n / 8 - pfx.length) + n % 8 = n - 8 * pfx.length by omega,
      decide_eq_true h1]
    exact bool_xor3 _ _ _

/-! ## Absorbing message words into state 0 -/

/-- `x <<< k` as a slab shift op. -/
def shlOp (k : Nat) : SlabShiftOp := if k = 0 then .id else .sll (UInt8.ofNat k)

/-- `x >>> k` as a slab shift op. -/
def shrOp (k : Nat) : SlabShiftOp := .srl (UInt8.ofNat k)

theorem shlOp_eval (k : Nat) (hk : k < 64) (x : BitVec 64) : (shlOp k).eval x = x <<< k := by
  unfold shlOp
  split
  · rename_i h
    rw [h, BitVec.shiftLeft_zero]
    rfl
  · rw [eval_sll _ _ (by rw [u8_toNat_ofNat _ (by omega)]; exact hk), u8_toNat_ofNat _ (by omega)]

theorem shrOp_eval (k : Nat) (hk : k < 64) (x : BitVec 64) : (shrOp k).eval x = x >>> k := by
  unfold shrOp
  rw [eval_srl _ _ (by rw [u8_toNat_ofNat _ (by omega)]; exact hk), u8_toNat_ofNat _ (by omega)]

/-- The terms of limb `j` contributed by the message word `m` stored from byte `p` of the block:
its low part shifted up in limb `p / 8`, and, when `p` is not limb-aligned, its high part shifted
down in limb `p / 8 + 1`. -/
def wordTerms (j p m : Nat) : List (Nat × SlabShiftOp) :=
  (if j = p / 8 then [(m, shlOp (8 * (p % 8)))] else []) ++
    (if p % 8 ≠ 0 ∧ j = p / 8 + 1 then [(m, shrOp (64 - 8 * (p % 8)))] else [])

/-- The terms of limb `j` contributed by the message words `ms` stored from byte `p` on. -/
def absorbTerms (j : Nat) : Nat → List Nat → List (Nat × SlabShiftOp)
  | _, [] => []
  | p, m :: ms => wordTerms j p m ++ absorbTerms j (p + 8) ms

theorem wordTerms_bit (w : Nat → BitVec 64) (j p m i : Nat) (hi : i < 64) :
    (termsXor w (wordTerms j p m)).getLsbD i =
      (decide (8 * p ≤ 64 * j + i ∧ 64 * j + i < 8 * p + 64) &&
        (w m).getLsbD (64 * j + i - 8 * p)) := by
  unfold wordTerms
  have hr : p % 8 < 8 := Nat.mod_lt _ (by decide)
  by_cases h1 : j = p / 8
  · have h2 : ¬ (p % 8 ≠ 0 ∧ j = p / 8 + 1) := by omega
    rw [ite_eq_left h1, ite_eq_right h2, List.append_nil, termsXor_cons, termsXor_nil, BitVec.xor_zero,
      shlOp_eval _ (by omega), BitVec.getLsbD_shiftLeft]
    by_cases hc : i < 8 * (p % 8)
    · have h3 : ¬ (8 * p ≤ 64 * j + i ∧ 64 * j + i < 8 * p + 64) := by omega
      rw [decide_eq_false h3, decide_eq_true hi, decide_eq_true hc]
      rfl
    · have h3 : 8 * p ≤ 64 * j + i ∧ 64 * j + i < 8 * p + 64 := by omega
      have e : 64 * j + i - 8 * p = i - 8 * (p % 8) := by omega
      rw [decide_eq_true h3, e, decide_eq_true hi, decide_eq_false hc]
      rfl
  · by_cases h2 : p % 8 ≠ 0 ∧ j = p / 8 + 1
    · rw [ite_eq_right h1, ite_eq_left h2, List.nil_append, termsXor_cons, termsXor_nil, BitVec.xor_zero,
        shrOp_eval _ (by omega), BitVec.getLsbD_ushiftRight]
      by_cases hc : i < 8 * (p % 8)
      · have h3 : 8 * p ≤ 64 * j + i ∧ 64 * j + i < 8 * p + 64 := by omega
        have e : 64 * j + i - 8 * p = 64 - 8 * (p % 8) + i := by omega
        rw [decide_eq_true h3, e]
        rfl
      · have h3 : ¬ (8 * p ≤ 64 * j + i ∧ 64 * j + i < 8 * p + 64) := by omega
        rw [decide_eq_false h3, BitVec.getLsbD_of_ge _ _ (by omega)]
        rfl
    · have h3 : ¬ (8 * p ≤ 64 * j + i ∧ 64 * j + i < 8 * p + 64) := by omega
      rw [ite_eq_right h1, ite_eq_right h2, decide_eq_false h3]
      simp [termsXor_nil]

theorem absorbTerms_bit (w : Nat → BitVec 64) (j i : Nat) (hi : i < 64) :
    ∀ (ms : List Nat) (p : Nat),
      (termsXor w (absorbTerms j p ms)).getLsbD i =
        (decide (8 * p ≤ 64 * j + i) && wordsBit (ms.map w) (64 * j + i - 8 * p))
  | [], p => by simp [absorbTerms, termsXor_nil, wordsBit]
  | m :: ms, p => by
    simp only [absorbTerms, List.map_cons, wordsBit]
    rw [termsXor_append, BitVec.getLsbD_xor, wordTerms_bit w j p m i hi,
      absorbTerms_bit w j i hi ms (p + 8)]
    by_cases h1 : 8 * p ≤ 64 * j + i
    · by_cases h2 : 64 * j + i - 8 * p < 64
      · have h3 : 8 * p ≤ 64 * j + i ∧ 64 * j + i < 8 * p + 64 := by omega
        have h4 : ¬ 8 * (p + 8) ≤ 64 * j + i := by omega
        rw [decide_eq_true h3, decide_eq_false h4, decide_eq_true h1, ite_eq_left h2]
        simp
      · have h3 : ¬ (8 * p ≤ 64 * j + i ∧ 64 * j + i < 8 * p + 64) := by omega
        have h4 : 8 * (p + 8) ≤ 64 * j + i := by omega
        have e : 64 * j + i - 8 * (p + 8) = 64 * j + i - 8 * p - 64 := by omega
        rw [decide_eq_false h3, decide_eq_true h4, decide_eq_true h1, ite_eq_right h2, e]
        simp
    · have h3 : ¬ (8 * p ≤ 64 * j + i ∧ 64 * j + i < 8 * p + 64) := by omega
      have h4 : ¬ 8 * (p + 8) ≤ 64 * j + i := by omega
      rw [decide_eq_false h3, decide_eq_false h4, decide_eq_false h1]
      simp

/-- Limb `j` of the padded block of `pfx` followed by `nWords` zero words. -/
def constLimb (pfx : List UInt8) (nWords : Nat) (domain : UInt8) (j : Nat) : BitVec 64 :=
  limbOfBytes (padBlockByte (pfx ++ (List.replicate nWords 0#64).flatMap le8) domain) j

/-- Limb `j` of the padded block of `pfx ++ LE bytes of the words msgWords`, as a linear form. -/
def absorbLin (pfx : List UInt8) (msgWords : List Nat) (domain : UInt8) (j : Nat) : SlabLin :=
  ⟨constLimb pfx msgWords.length domain j, absorbTerms j pfx.length msgWords⟩

theorem absorbLin_eval (w : Nat → BitVec 64) (pfx : List UInt8) (msgWords : List Nat)
    (domain : UInt8) (j : Nat) :
    (absorbLin pfx msgWords domain j).eval w =
      limbOfBytes (padBlockByte (pfx ++ (msgWords.map w).flatMap le8) domain) j := by
  rw [eval_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  show (constLimb pfx msgWords.length domain j ^^^
    termsXor w (absorbTerms j pfx.length msgWords)).getLsbD i = _
  rw [BitVec.getLsbD_xor, absorbTerms_bit w j i hi, limbOfBytes_bit _ _ _ hi, blockBit_msg,
    List.length_map]
  unfold constLimb
  rw [limbOfBytes_bit _ _ _ hi]

/-- Row pinning word `base + j` to limb `j` of the padded message block. -/
def absorbRow (base : Nat) (pfx : List UInt8) (msgWords : List Nat) (domain : UInt8) (j : Nat) :
    SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.word (base + j)) (absorbLin pfx msgWords domain j)

theorem absorbRow_sat_iff (w : Nat → BitVec 64) (base : Nat) (pfx : List UInt8)
    (msgWords : List Nat) (domain : UInt8) (j : Nat) :
    (absorbRow base pfx msgWords domain j).Sat w ↔
      w (base + j) = limbOfBytes (padBlockByte (pfx ++ (msgWords.map w).flatMap le8) domain) j := by
  unfold absorbRow
  rw [eqLin_sat_iff, eval_word, absorbLin_eval]

/-- Row defining the tail word `w (base + 325) = w (base + 306) &&& 0xFFFF`. -/
def tailRow (base : Nat) : SlabAndRow :=
  ⟨SlabLin.word (base + 306), SlabLin.const 0xFFFF#64, SlabLin.word (base + 325)⟩

theorem tailRow_sat_iff (w : Nat → BitVec 64) (base : Nat) :
    (tailRow base).Sat w ↔ w (base + 325) = w (base + 306) &&& 0xFFFF#64 := by
  unfold SlabAndRow.Sat tailRow
  simp only [eval_word, eval_const]
  rw [BitVec.xor_eq_zero_iff]
  exact eq_comm

/-! ## The one-block commitment gadget -/

/-- 326 rows over words `base ..< base + 326`: state 0 pinned to the padded block of
`pfx ++ LE bytes of the words msgWords`, the 12 rounds, and the 16-bit tail word. -/
def emitTurboShake12Commit (base : Nat) (pfx : List UInt8) (msgWords : List Nat)
    (domain : UInt8) : List SlabAndRow :=
  (List.range 25).map (absorbRow base pfx msgWords domain) ++
    (emitTurboShake12OneBlock base ++ [tailRow base])

/-- The 7 words holding the 50-byte digest: 6 full limbs and the 16-bit tail. -/
def commitPubWords (base : Nat) : List Nat :=
  [base + 300, base + 301, base + 302, base + 303, base + 304, base + 305, base + 325]

/-- The state after absorbing the single padded block of `msg` and permuting. -/
def turboShakeOut (msg : List UInt8) (domain : UInt8) : Nat → BitVec 64 :=
  keccakP12 (limbOfBytes (padBlockByte msg domain))

/-- The first 50 bytes of one-block `TurboSHAKE256(msg, domain)` as 7 little-endian words (the
seventh holds the last 2 bytes). -/
def turboShake256Block50 (msg : List UInt8) (domain : UInt8) : List (BitVec 64) :=
  [turboShakeOut msg domain 0, turboShakeOut msg domain 1, turboShakeOut msg domain 2,
    turboShakeOut msg domain 3, turboShakeOut msg domain 4, turboShakeOut msg domain 5,
    turboShakeOut msg domain 6 &&& 0xFFFF#64]

/-- The same one-block `TurboSHAKE256(msg, domain)` output packed into canonical `Dsig.Digest50`. -/
def turboShake256Block50Digest (msg : List UInt8) (domain : UInt8) : Dsig.Digest50 :=
  Dsig.Digest50.ofWords
    (turboShakeOut msg domain 0) (turboShakeOut msg domain 1) (turboShakeOut msg domain 2)
    (turboShakeOut msg domain 3) (turboShakeOut msg domain 4) (turboShakeOut msg domain 5)
    (turboShakeOut msg domain 6)

theorem turboShake256Block50Digest_toWords (msg : List UInt8) (domain : UInt8) :
    (turboShake256Block50Digest msg domain).toWords = turboShake256Block50 msg domain :=
  Dsig.Digest50.toWords_ofWords _ _ _ _ _ _ _

/-- **The commitment rows hold exactly on an honest trace.** -/
theorem turboShake12Commit_sat_iff (base : Nat) (pfx : List UInt8) (msgWords : List Nat)
    (domain : UInt8) (w : Nat → BitVec 64) :
    (∀ r ∈ emitTurboShake12Commit base pfx msgWords domain, r.Sat w) ↔
      (∀ j, j < 25 →
        w (base + j) =
          limbOfBytes (padBlockByte (pfx ++ (msgWords.map w).flatMap le8) domain) j) ∧
      (∀ k, k < 12 → ∀ i, i < 25 →
        w (base + 25 * (k + 1) + i) =
          keccakRoundBV (rc12 k) (fun j => w (base + 25 * k + j)) i) ∧
      w (base + 325) = w (base + 306) &&& 0xFFFF#64 := by
  unfold emitTurboShake12Commit
  rw [forall_mem_append', forall_mem_append', forall_mem_map_range, forall_mem_singleton',
    turboShake12OneBlock_sat_iff, tailRow_sat_iff]
  simp only [absorbRow_sat_iff]

/-- **Soundness of the commitment gadget**: the 7 public words are the 50-byte digest of the
message `pfx ++ LE bytes of the committed words`. -/
theorem turboShake12Commit_sound (base : Nat) (pfx : List UInt8) (msgWords : List Nat)
    (domain : UInt8) (w : Nat → BitVec 64)
    (h : ∀ r ∈ emitTurboShake12Commit base pfx msgWords domain, r.Sat w) :
    (commitPubWords base).map w =
      turboShake256Block50 (pfx ++ (msgWords.map w).flatMap le8) domain := by
  obtain ⟨h0, hr, ht⟩ := (turboShake12Commit_sat_iff base pfx msgWords domain w).1 h
  have hout : ∀ m, 300 ≤ m → m < 325 →
      w (base + m) =
        turboShakeOut (pfx ++ (msgWords.map w).flatMap le8) domain (m - 300) := by
    intro m h1 h2
    have h3 := rounds_of_rel base w hr 12 (Nat.le_refl _) (m - 300) (by omega)
    rw [show base + 25 * 12 + (m - 300) = base + m by omega] at h3
    rw [h3]
    exact keccakRounds_congr h0 12 _ (by omega)
  have e0 : w (base + 300) = turboShakeOut (pfx ++ (msgWords.map w).flatMap le8) domain 0 :=
    hout 300 (by decide) (by decide)
  have e1 : w (base + 301) = turboShakeOut (pfx ++ (msgWords.map w).flatMap le8) domain 1 :=
    hout 301 (by decide) (by decide)
  have e2 : w (base + 302) = turboShakeOut (pfx ++ (msgWords.map w).flatMap le8) domain 2 :=
    hout 302 (by decide) (by decide)
  have e3 : w (base + 303) = turboShakeOut (pfx ++ (msgWords.map w).flatMap le8) domain 3 :=
    hout 303 (by decide) (by decide)
  have e4 : w (base + 304) = turboShakeOut (pfx ++ (msgWords.map w).flatMap le8) domain 4 :=
    hout 304 (by decide) (by decide)
  have e5 : w (base + 305) = turboShakeOut (pfx ++ (msgWords.map w).flatMap le8) domain 5 :=
    hout 305 (by decide) (by decide)
  have e6 : w (base + 306) = turboShakeOut (pfx ++ (msgWords.map w).flatMap le8) domain 6 :=
    hout 306 (by decide) (by decide)
  unfold commitPubWords turboShake256Block50
  simp only [List.map_cons, List.map_nil]
  rw [ht, e0, e1, e2, e3, e4, e5, e6]

/-! ## Word bounds -/

theorem colLin_bounded {b x k n : Nat} (hx : x < 5) (h : b + 25 ≤ n) : (colLin b x k).Bounded n := by
  intro t ht
  simp [colLin] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)

theorem thetaLin_bounded {b l k n : Nat} (hl : l < 25) (h : b + 25 ≤ n) :
    (thetaLin b l k).Bounded n :=
  bounded_xor (bounded_shift (by omega) _)
    (bounded_xor (colLin_bounded (Nat.mod_lt _ (by decide)) h)
      (colLin_bounded (Nat.mod_lt _ (by decide)) h))

theorem bLin_bounded {b n : Nat} (i : Nat) (h : b + 25 ≤ n) : (bLin b i).Bounded n :=
  thetaLin_bounded (piSrc_lt i) h

theorem chiRow_bounded {b n i : Nat} (rc : BitVec 64) (hi : i < 25) (h : b + 50 ≤ n) :
    (chiRow b rc i).Bounded n :=
  ⟨bounded_not (bLin_bounded _ (by omega)), bLin_bounded _ (by omega),
    bounded_xor (bounded_xor (bounded_word (by omega)) (bLin_bounded _ (by omega)))
      (bounded_const _ _)⟩

theorem emitTurboShake12OneBlock_bounded {base n : Nat} (h : base + 325 ≤ n) :
    ∀ r ∈ emitTurboShake12OneBlock base, r.Bounded n := by
  intro r hr
  obtain ⟨k, hk, hr⟩ := List.mem_flatMap.1 hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
  have hk' := List.mem_range.1 hk
  exact chiRow_bounded _ (List.mem_range.1 hi) (by omega)

theorem wordTerms_fst {j p m : Nat} {t : Nat × SlabShiftOp} (ht : t ∈ wordTerms j p m) :
    t.1 = m := by
  unfold wordTerms at ht
  rcases List.mem_append.1 ht with h | h
  · split at h
    · rw [List.mem_singleton.1 h]
    · simp at h
  · split at h
    · rw [List.mem_singleton.1 h]
    · simp at h

theorem absorbTerms_fst (j : Nat) :
    ∀ (ms : List Nat) (p : Nat) (t : Nat × SlabShiftOp), t ∈ absorbTerms j p ms → t.1 ∈ ms
  | [], _, _, h => by simp [absorbTerms] at h
  | m :: ms, p, t, h => by
    simp only [absorbTerms] at h
    rcases List.mem_append.1 h with h | h
    · rw [wordTerms_fst h]
      simp
    · exact List.mem_cons_of_mem _ (absorbTerms_fst j ms (p + 8) t h)

/-- Every row of the commitment gadget only mentions words below `n`. -/
theorem emitTurboShake12Commit_bounded {base n : Nat} {pfx : List UInt8} {msgWords : List Nat}
    {domain : UInt8} (h : base + 326 ≤ n) (hm : ∀ i ∈ msgWords, i < n) :
    ∀ r ∈ emitTurboShake12Commit base pfx msgWords domain, r.Bounded n := by
  unfold emitTurboShake12Commit
  rw [forall_mem_append', forall_mem_append', forall_mem_map_range, forall_mem_singleton']
  refine ⟨?_, emitTurboShake12OneBlock_bounded (by omega), ?_⟩
  · intro j hj
    exact ⟨bounded_zero n, bounded_zero n,
      bounded_xor (bounded_word (by omega)) (fun t ht => hm _ (absorbTerms_fst j _ _ t ht))⟩
  · exact ⟨bounded_word (by omega), bounded_const _ _, bounded_word (by omega)⟩

end Dsig.Compiler.SlabKeccak
