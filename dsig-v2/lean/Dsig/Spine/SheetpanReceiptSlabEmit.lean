import Dsig.Compiler.SlabKeccak

/-!
# `Dsig.Spine.SheetpanReceiptSlabEmit` — the 400-bit `Digest50` receipt circuits of `dsig-sheetpan`

A `BushelReceipt` binds four full 400-bit (`50`-byte) `Dsig.Digest50` commitments (`vkDigest`,
`prevCommit`, `postCommit`, `nullifier` — eliminating the 64-bit / `2^32` birthday collision
truncation) alongside the seven 64-bit scalar fields (`bushelId`, `instanceId`, `assetId`, `amtIn`,
`amtOut`, `era`, `stepProofTag`). Each `Digest50` is represented as `7` canonical little-endian
`u64` limbs (`6` full 64-bit limbs + a 16-bit tail limb constrained `< 2^16` via `hiZero16Row`).

A receipt chain state `ReceiptChainState` holds a 256-bit rolling digest `root` (`4` limbs), the
400-bit `lastNullifier : Dsig.Digest50` absorbed, and `net`, the running burned-fee balance.

## What is checked

For each receipt, against the chain state it extends:

* canonical `Digest50` representation (`limb 6 < 2^16`, top 48 bits zero) on `lastNullifier`,
  `nullifier`, `vkDigest`, `prevCommit`, and `postCommit`;
* strict 400-bit lexicographic / unsigned nullifier ascent: `lastNullifier.toNat < nullifier.toNat`
  (proved via a 7-limb ripple-carry `next + ~~~prev = gap + 2^448` circuit in 14 AND rows);
* one asset: `assetId` is the step's asset;
* the era bound: `anchorEra ≤ era`;
* exact running conservation: `net + amtIn = netNext + amtOut` over the naturals, with
  `net + amtIn < 2 ^ 64`, so `netNext` never wraps and never goes negative. Along a step,
  `prev.net + Σ amtIn = post.net + Σ amtOut` (`receiptStepOk_conservation`);
* binding of all 40 words (`320` bytes = `3` `TurboSHAKE256` blocks, domain byte `0x2C`) of
  `root ‖ nullifier(7) ‖ assetId ‖ amtIn ‖ amtOut ‖ era ‖ netNext ‖ bushelId ‖ vkDigest(7) ‖
  instanceId ‖ prevCommit(7) ‖ postCommit(7) ‖ stepProofTag` into the next 256-bit rolling digest.

## The slot circuit (`sheetpan_receipt_slot.slbc`)

`sheetpanReceiptSlotCircuit` has `64` words (`2^6`), no public words, and `22` AND rows (`≤ 2^5`):
* `0..6`: `prevNullifier` (7 canonical limbs, limb `6 < 2^16`);
* `7..13`: `nullifier` (7 canonical limbs, limb `13 < 2^16`);
* `14`: `anchorEra`, `15`: `era`, `16`: `net`, `17`: `amtIn`, `18`: `amtOut`, `19`: `netNext`,
  `20`: `asset`;
* `21..27`: 7 limbs of `nullifier - prevNullifier - 1`;
* `28..33`: 6 ripple carries `c_1..c_6 ∈ {0, 1}` of `nullifier + ~~~prevNullifier`;
* `34`: `era - anchorEra`, `35`: `net + amtIn`, `36..63`: unconstrained padding.

## The batch circuit (`sheetpan_bushel_receipt_step.slbc`)

`sheetpanReceiptBatchCircuit n` has `68 + 1063 * n` words and `26` public words (`prev` root(4) +
lastNullifier(7) + net(1), `post` root(4) + lastNullifier(7) + net(1), `asset`, `anchorEra`).
Block `k < n` is the `1063` words from `4 + 1063 * k`:
* offsets `0..63`: the 64-word receipt slot;
* offsets `64..87`: the 24 opaque receipt words (`bushelId`, `vkDigest(7)`, `instanceId`,
  `prevCommit(7)`, `postCommit(7)`, `stepProofTag`), with canonical `< 2^16` rows on limbs
  `71`, `79`, `86`;
* offsets `88..1062`: the 3-block (`975`-word) `TurboSHAKE256` sponge trace, whose 4 output root
  limbs sit at offsets `1038..1041`.
-/

namespace Dsig.Spine.SheetpanReceiptSlabEmit

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabKeccak

set_option autoImplicit false

/-! ## Canonical 16-bit tail limb check -/

/-- Row enforcing `w x >>> 16 = 0`, i.e. `(w x).toNat < 2 ^ 16` (canonical `Digest50` limb 6). -/
def hiZero16Row (x : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.shift x (.srl 16)) SlabLin.zero

theorem hiZero16Row_sat_iff (w : Nat → BitVec 64) (x : Nat) :
    (hiZero16Row x).Sat w ↔ (w x).toNat < 2 ^ 16 := by
  rw [hiZero16Row, eqLin_sat_iff, eval_shift, eval_zero, eval_srl 16 _ (by decide)]
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hn
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hn
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos 16)).1 hn
  · intro hlt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod]
    exact Nat.div_eq_of_lt hlt

theorem hiZero16Row_bounded {x n : Nat} (hx : x < n) : (hiZero16Row x).Bounded n :=
  ⟨bounded_zero n, bounded_zero n, bounded_xor (bounded_shift hx _) (bounded_zero n)⟩

theorem and_0xFFFF_eq_of_lt {x : BitVec 64} (h : x.toNat < 2 ^ 16) : x &&& 0xFFFF#64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  by_cases h16 : i < 16
  · have hM : (0xFFFF#64 : BitVec 64).getLsbD i = true := by
      rw [BitVec.getLsbD_ofNat]
      simp only [hi, decide_true, Bool.true_and]
      have : (0xFFFF : Nat) = 2 ^ 16 - 1 := by decide
      rw [this, Nat.testBit_two_pow_sub_one]
      simp [h16]
    simp [hM]
  · have hX : x.getLsbD i = false := by
      show x.toNat.testBit i = false
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hX]

/-! ## 64-bit addition with explicit carry-in and carry-out -/

/-- `c` is the carry out of bit `63` of `x + y (+ cin)`, given wrapping sum `s`. -/
def carryOutEq (x y s c : BitVec 64) : Prop :=
  ((y >>> 63 ^^^ s >>> 63) &&& (x >>> 63 ^^^ s >>> 63)) ^^^
    (((x >>> 63 ^^^ y >>> 63) ^^^ s >>> 63) ^^^ c) = 0#64

/-- Row defining the carry word `c` of `a + b (+ cin) = sum`. -/
def carryOutRow (a b sum c : Nat) : SlabAndRow :=
  ⟨(sr63 b).xor (sr63 sum), (sr63 a).xor (sr63 sum),
    (((sr63 a).xor (sr63 b)).xor (sr63 sum)).xor (SlabLin.word c)⟩

theorem carryOutRow_sat_iff (w : Nat → BitVec 64) (a b sum c : Nat) :
    (carryOutRow a b sum c).Sat w ↔ carryOutEq (w a) (w b) (w sum) (w c) := by
  simp only [SlabAndRow.Sat, carryOutRow, eval_xor, eval_sr63, eval_word, carryOutEq]

/-- Carry-chain equation for `x + y + cin = s (mod 2^64)` when `cin ∈ {0, 1}`. -/
def carryInEq (x y cin s : BitVec 64) : Prop :=
  ((y <<< 1 ^^^ s <<< 1) &&& (x <<< 1 ^^^ s <<< 1)) ^^^
    ((((x <<< 1 ^^^ y <<< 1) ^^^ s <<< 1) ^^^ cin) ^^^ ((x ^^^ y) ^^^ s)) = 0#64

theorem carryInEq_zero_iff (x y s : BitVec 64) : carryInEq x y 0#64 s ↔ carryEq x y s := by
  unfold carryInEq carryEq
  rw [BitVec.xor_zero]

theorem carryIn_true {x y : BitVec 64} {ci : Bool} (h : 2 ^ 64 ≤ x.toNat + y.toNat + ci.toNat) :
    BitVec.carry (63 + 1) x y ci = true := by
  show decide (x.toNat % 2 ^ 64 + y.toNat % 2 ^ 64 + ci.toNat ≥ 2 ^ 64) = true
  apply decide_eq_true
  have hx := x.isLt
  have hy := y.isLt
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  omega

theorem carryIn_false {x y : BitVec 64} {ci : Bool} (h : x.toNat + y.toNat + ci.toNat < 2 ^ 64) :
    BitVec.carry (63 + 1) x y ci = false := by
  show decide (x.toNat % 2 ^ 64 + y.toNat % 2 ^ 64 + ci.toNat ≥ 2 ^ 64) = false
  apply decide_eq_false
  have hx := x.isLt
  have hy := y.isLt
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  omega

theorem one_bit_succ : ∀ i, i < 63 → (1#64).getLsbD (i + 1) = false := by decide

theorem low_bit_hi_zero {c : BitVec 64} (hc : c.toNat ≤ 1) (i : Nat) :
    c.getLsbD (i + 1) = false := by
  show c.toNat.testBit (i + 1) = false
  have hlt : c.toNat < 2 ^ (i + 1) :=
    Nat.lt_of_le_of_lt hc (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  exact Nat.testBit_lt_two_pow hlt

theorem low_bit_toNat {c : BitVec 64} (hc : c.toNat ≤ 1) :
    (c.getLsbD 0).toNat = c.toNat := by
  show (c.toNat.testBit 0).toNat = c.toNat
  rw [Nat.testBit_zero]
  rcases (by omega : c.toNat = 0 ∨ c.toNat = 1) with h0 | h1
  · simp [h0]
  · simp [h1]

theorem carryInEq_carry {x y cin s : BitVec 64} (hci : cin.toNat ≤ 1) (h : carryInEq x y cin s) :
    ∀ i, i < 64 →
      (x.getLsbD i ^^ y.getLsbD i ^^ s.getLsbD i) = BitVec.carry i x y (cin.getLsbD 0)
  | 0, _ => by
    unfold carryInEq at h
    have hb := congrArg (fun v => v.getLsbD 0) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shl1_bit_zero, BitVec.getLsbD_zero] at hb
    rw [BitVec.carry_zero]
    revert hb
    cases x.getLsbD 0 <;> cases y.getLsbD 0 <;> cases s.getLsbD 0 <;> cases cin.getLsbD 0 <;> decide
  | i + 1, hi => by
    have ih := carryInEq_carry hci h i (by omega)
    unfold carryInEq at h
    have hb := congrArg (fun v => v.getLsbD (i + 1)) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shl1_bit_succ _ _ hi,
      low_bit_hi_zero hci i, BitVec.getLsbD_zero] at hb
    rw [BitVec.carry_succ, ← ih]
    revert hb
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases s.getLsbD i <;>
      cases x.getLsbD (i + 1) <;> cases y.getLsbD (i + 1) <;> cases s.getLsbD (i + 1) <;> decide

private theorem mod_pow_succ_getLsbD (v : BitVec 64) (i : Nat) (_hi : i < 64) :
    v.toNat % 2 ^ (i + 1) = (v.getLsbD i).toNat * 2 ^ i + v.toNat % 2 ^ i := by
  have h1 := Nat.div_add_mod (v.toNat % 2 ^ (i + 1)) (2 ^ i)
  have hpow : 2 ^ (i + 1) = 2 ^ i * 2 := by rw [Nat.pow_succ]
  have hmod : (v.toNat % 2 ^ (i + 1)) % 2 ^ i = v.toNat % 2 ^ i := by
    rw [hpow, Nat.mod_mul_right_mod]
  have hdiv : (v.toNat % 2 ^ (i + 1)) / 2 ^ i = (v.getLsbD i).toNat := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hq : (v.toNat % (2 ^ i * 2)) / 2 ^ i = (v.toNat / 2 ^ i) % 2 := by
      rw [Nat.mod_mul_right_div_self]
    rw [hpow, hq]
    have hlt : (v.toNat / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hmod2 : 1 &&& (v.toNat / 2 ^ i) = (v.toNat / 2 ^ i) % 2 := by
      rw [Nat.and_comm, Nat.and_one_is_mod]
    rw [hmod2]
    rcases (show (v.toNat / 2 ^ i) % 2 = 0 ∨ (v.toNat / 2 ^ i) % 2 = 1 by omega) with hz | ho
    · simp [hz]
    · simp [ho]
  rw [hmod, hdiv] at h1
  have hcomm : 2 ^ i * (v.getLsbD i).toNat = (v.getLsbD i).toNat * 2 ^ i := Nat.mul_comm _ _
  omega

private theorem carry_eq_div_pow (x y cin : BitVec 64) (hci : cin.toNat ≤ 1) :
    ∀ i, i ≤ 64 →
      (x.toNat % 2 ^ i + y.toNat % 2 ^ i + cin.toNat) / 2 ^ i =
        (BitVec.carry i x y (cin.getLsbD 0)).toNat
  | 0, _ => by
    simp only [Nat.pow_zero, Nat.mod_one, Nat.zero_add, Nat.div_one, BitVec.carry_zero]
    exact (low_bit_toNat hci).symm
  | i + 1, hi => by
    have ih := carry_eq_div_pow x y cin hci i (by omega)
    have hx := mod_pow_succ_getLsbD x i (by omega)
    have hy := mod_pow_succ_getLsbD y i (by omega)
    have hpow : 2 ^ (i + 1) = 2 ^ i * 2 := by rw [Nat.pow_succ]
    have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
    have hsum :
        x.toNat % 2 ^ (i + 1) + y.toNat % 2 ^ (i + 1) + cin.toNat =
          2 ^ i * ((x.getLsbD i).toNat + (y.getLsbD i).toNat) +
            (x.toNat % 2 ^ i + y.toNat % 2 ^ i + cin.toNat) := by
      rw [hx, hy, Nat.mul_add, Nat.mul_comm (2 ^ i), Nat.mul_comm (2 ^ i)]; omega
    have hstep :
        (x.toNat % 2 ^ (i + 1) + y.toNat % 2 ^ (i + 1) + cin.toNat) / 2 ^ (i + 1) =
          ((x.getLsbD i).toNat + (y.getLsbD i).toNat +
            (x.toNat % 2 ^ i + y.toNat % 2 ^ i + cin.toNat) / 2 ^ i) / 2 := by
      rw [hsum, hpow, ← Nat.div_div_eq_div_mul, Nat.mul_add_div hpos]
    rw [hstep, ih, BitVec.carry_succ]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x y (cin.getLsbD 0) <;> decide

theorem bit_add_cin (x y cin : BitVec 64) (hci : cin.toNat ≤ 1) (i : Nat) (hi : i < 64) :
    (x + y + cin).getLsbD i =
      (x.getLsbD i ^^ y.getLsbD i ^^ BitVec.carry i x y (cin.getLsbD 0)) := by
  have hcar := carry_eq_div_pow x y cin hci i (by omega)
  have hsumMod : (x + y + cin).toNat % 2 ^ (i + 1) =
      (x.toNat + y.toNat + cin.toNat) % 2 ^ (i + 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_add]
    have hdiv : 2 ^ (i + 1) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
    rw [Nat.mod_mod_of_dvd _ hdiv, Nat.add_mod, Nat.mod_mod_of_dvd _ hdiv, ← Nat.add_mod]
  have hbit : ((x + y + cin).getLsbD i).toNat =
      ((x.toNat + y.toNat + cin.toNat) % 2 ^ (i + 1)) / 2 ^ i := by
    have hm := mod_pow_succ_getLsbD (x + y + cin) i hi
    have hlt : (x + y + cin).toNat % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
    have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
    rw [← hsumMod, hm, Nat.mul_comm _ (2 ^ i), Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt,
      Nat.add_zero]
  have hpow : 2 ^ (i + 1) = 2 ^ i * 2 := by rw [Nat.pow_succ]
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  have hx := mod_pow_succ_getLsbD x i hi
  have hy := mod_pow_succ_getLsbD y i hi
  have hcinMod : cin.toNat % 2 ^ (i + 1) = cin.toNat := by
    apply Nat.mod_eq_of_lt
    have h2 : 2 ≤ 2 ^ (i + 1) := by
      rw [Nat.pow_succ]
      have := Nat.two_pow_pos i
      omega
    omega
  have hmodSum : (x.toNat + y.toNat + cin.toNat) % 2 ^ (i + 1) =
      (x.toNat % 2 ^ (i + 1) + y.toNat % 2 ^ (i + 1) + cin.toNat) % 2 ^ (i + 1) := by
    have hL : (x.toNat + y.toNat + cin.toNat) % 2 ^ (i + 1) =
        ((x.toNat % 2 ^ (i + 1) + y.toNat % 2 ^ (i + 1)) % 2 ^ (i + 1) + cin.toNat % 2 ^ (i + 1)) % 2 ^ (i + 1) := by
      rw [Nat.add_mod (x.toNat + y.toNat), Nat.add_mod x.toNat]
    have hR : (x.toNat % 2 ^ (i + 1) + y.toNat % 2 ^ (i + 1) + cin.toNat) % 2 ^ (i + 1) =
        ((x.toNat % 2 ^ (i + 1) + y.toNat % 2 ^ (i + 1)) % 2 ^ (i + 1) + cin.toNat % 2 ^ (i + 1)) % 2 ^ (i + 1) := by
      rw [Nat.add_mod]
    rw [hL, hR]
  have hdivEq :
      ((x.toNat + y.toNat + cin.toNat) % 2 ^ (i + 1)) / 2 ^ i =
        ((x.getLsbD i).toNat + (y.getLsbD i).toNat +
          (x.toNat % 2 ^ i + y.toNat % 2 ^ i + cin.toNat) / 2 ^ i) % 2 := by
    have hsum :
        x.toNat % 2 ^ (i + 1) + y.toNat % 2 ^ (i + 1) + cin.toNat =
          2 ^ i * ((x.getLsbD i).toNat + (y.getLsbD i).toNat) +
            (x.toNat % 2 ^ i + y.toNat % 2 ^ i + cin.toNat) := by
      rw [hx, hy, Nat.mul_add, Nat.mul_comm (2 ^ i), Nat.mul_comm (2 ^ i)]; omega
    rw [hmodSum, hsum, hpow, Nat.mod_mul_right_div_self, Nat.mul_add_div hpos]
  rw [hdivEq, hcar] at hbit
  revert hbit
  cases (x + y + cin).getLsbD i <;>
    cases x.getLsbD i <;> cases y.getLsbD i <;>
    cases BitVec.carry i x y (cin.getLsbD 0) <;> decide

theorem carryInEq_sum {x y cin s : BitVec 64} (hci : cin.toNat ≤ 1) (h : carryInEq x y cin s) :
    s = x + y + cin := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hc := carryInEq_carry hci h i hi
  rw [bit_add_cin x y cin hci i hi, ← hc]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases s.getLsbD i <;> rfl

theorem carryOutEq_bit_zero_cin {x y cin s c : BitVec 64} (hci : cin.toNat ≤ 1)
    (h1 : carryInEq x y cin s) (h2 : carryOutEq x y s c) :
    c.getLsbD 0 = BitVec.carry (63 + 1) x y (cin.getLsbD 0) := by
  have hc63 := carryInEq_carry hci h1 63 (by decide)
  unfold carryOutEq at h2
  have hb := congrArg (fun v => v.getLsbD 0) h2
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shr63_bit_zero, BitVec.getLsbD_zero] at hb
  rw [BitVec.carry_succ, ← hc63]
  revert hb
  cases x.getLsbD 63 <;> cases y.getLsbD 63 <;> cases s.getLsbD 63 <;> cases c.getLsbD 0 <;>
    decide

theorem carryOutEq_bit_succ {x y s c : BitVec 64} (h2 : carryOutEq x y s c) (i : Nat) :
    c.getLsbD (i + 1) = false := by
  unfold carryOutEq at h2
  have hb := congrArg (fun v => v.getLsbD (i + 1)) h2
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shr63_bit_succ, BitVec.getLsbD_zero] at hb
  revert hb
  cases c.getLsbD (i + 1) <;> decide

/-- A word whose bits above bit `0` are all clear is `0` or `1`, according to bit `0`. -/
theorem toNat_of_low_bit {c : BitVec 64} {b : Bool} (h0 : c.getLsbD 0 = b)
    (hs : ∀ i, c.getLsbD (i + 1) = false) : c.toNat = b.toNat := by
  have hlt : c.toNat < 2 ^ 1 := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact hs j
  have h0' : c.toNat.testBit 0 = b := h0
  rw [Nat.testBit_zero] at h0'
  cases b with
  | false =>
    have h := of_decide_eq_false h0'
    show c.toNat = 0
    omega
  | true =>
    have h := of_decide_eq_true h0'
    show c.toNat = 1
    omega

theorem add_carryIn_sound {x y cin s c : BitVec 64} (hci : cin.toNat ≤ 1)
    (h1 : carryInEq x y cin s) (h2 : carryOutEq x y s c) :
    x.toNat + y.toNat + cin.toNat = s.toNat + 2 ^ 64 * c.toNat ∧ c.toNat ≤ 1 := by
  have hs := carryInEq_sum hci h1
  have hc := toNat_of_low_bit (carryOutEq_bit_zero_cin hci h1 h2) (carryOutEq_bit_succ h2)
  have hsn : s.toNat = (x.toNat + y.toNat + cin.toNat) % 2 ^ 64 := by
    rw [hs, BitVec.toNat_add, BitVec.toNat_add, Nat.mod_add_mod]
  have hx := x.isLt
  have hy := y.isLt
  have hciNat := low_bit_toNat hci
  by_cases hov : 2 ^ 64 ≤ x.toNat + y.toNat + cin.toNat
  · rw [carryIn_true (by omega : 2 ^ 64 ≤ x.toNat + y.toNat + (cin.getLsbD 0).toNat)] at hc
    have hc1 : c.toNat = 1 := hc
    omega
  · rw [carryIn_false (by omega : x.toNat + y.toNat + (cin.getLsbD 0).toNat < 2 ^ 64)] at hc
    have hc0 : c.toNat = 0 := hc
    omega

theorem carryInEq_add (x y cin : BitVec 64) (hci : cin.toNat ≤ 1) :
    carryInEq x y cin (x + y + cin) := by
  unfold carryInEq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero =>
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shl1_bit_zero, BitVec.getLsbD_zero]
    rw [bit_add_cin x y cin hci 0 (by decide), BitVec.carry_zero]
    cases x.getLsbD 0 <;> cases y.getLsbD 0 <;> cases cin.getLsbD 0 <;> rfl
  | succ i =>
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shl1_bit_succ _ _ hi,
      low_bit_hi_zero hci i, BitVec.getLsbD_zero]
    rw [bit_add_cin x y cin hci (i + 1) hi, bit_add_cin x y cin hci i (by omega), BitVec.carry_succ]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x y (cin.getLsbD 0) <;>
      cases x.getLsbD (i + 1) <;> cases y.getLsbD (i + 1) <;> rfl

theorem add_carryIn_complete {x y cin s c : BitVec 64} (hci : cin.toNat ≤ 1)
    (h : x.toNat + y.toNat + cin.toNat = s.toNat + 2 ^ 64 * c.toNat) (hc : c.toNat ≤ 1) :
    carryInEq x y cin s ∧ carryOutEq x y s c := by
  have hx := x.isLt
  have hy := y.isLt
  have hsl := s.isLt
  have hciNat := low_bit_toNat hci
  have hs : s = x + y + cin := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, Nat.mod_add_mod]
    omega
  subst hs
  have hc0 : c.getLsbD 0 = BitVec.carry (63 + 1) x y (cin.getLsbD 0) := by
    show c.toNat.testBit 0 = _
    rw [Nat.testBit_zero]
    by_cases hov : 2 ^ 64 ≤ x.toNat + y.toNat + cin.toNat
    · rw [carryIn_true (by omega : 2 ^ 64 ≤ x.toNat + y.toNat + (cin.getLsbD 0).toNat)]
      exact decide_eq_true (by omega)
    · rw [carryIn_false (by omega : x.toNat + y.toNat + (cin.getLsbD 0).toNat < 2 ^ 64)]
      exact decide_eq_false (by omega)
  refine ⟨carryInEq_add x y cin hci, ?_⟩
  unfold carryOutEq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero =>
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shr63_bit_zero, BitVec.getLsbD_zero]
    rw [hc0, BitVec.carry_succ, bit_add_cin x y cin hci 63 (by decide)]
    cases x.getLsbD 63 <;> cases y.getLsbD 63 <;> cases BitVec.carry 63 x y (cin.getLsbD 0) <;> rfl
  | succ i =>
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shr63_bit_succ, BitVec.getLsbD_zero]
    rw [low_bit_hi_zero hc i]
    rfl

/-! ## Linear forms of a complemented word -/

theorem not_shl1 (x : BitVec 64) :
    (~~~ x) <<< 1 = (BitVec.allOnes 64 <<< 1) ^^^ (x <<< 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero =>
    have h1 := shl1_bit_zero (~~~ x)
    have h2 := shl1_bit_zero (BitVec.allOnes 64)
    have h3 := shl1_bit_zero x
    rw [BitVec.getLsbD_xor, h1, h2, h3]
    all_goals rfl
  | succ i =>
    have h1 := shl1_bit_succ (~~~ x) i hi
    have h2 := shl1_bit_succ (BitVec.allOnes 64) i hi
    have h3 := shl1_bit_succ x i hi
    rw [BitVec.getLsbD_xor, h1, h2, h3, BitVec.getLsbD_not, BitVec.getLsbD_allOnes,
      decide_eq_true (by omega : i < 64)]
    all_goals (cases x.getLsbD i <;> rfl)

theorem not_shr63 (x : BitVec 64) : (~~~ x) >>> 63 = 1#64 ^^^ (x >>> 63) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero =>
    have h1 := shr63_bit_zero (~~~ x)
    have h3 := shr63_bit_zero x
    rw [BitVec.getLsbD_xor, h1, h3, BitVec.getLsbD_not]
    all_goals (cases x.getLsbD 63 <;> decide)
  | succ i =>
    have h1 := shr63_bit_succ (~~~ x) i
    have h3 := shr63_bit_succ x i
    rw [BitVec.getLsbD_xor, h1, h3, one_bit_succ i (by omega)]
    all_goals rfl

/-- `(~~~ w i) <<< 1` as a linear form. -/
def notSl1 (i : Nat) : SlabLin := ⟨BitVec.allOnes 64 <<< 1, [(i, .sll 1)]⟩

/-- `(~~~ w i) >>> 63` as a linear form. -/
def notSr63 (i : Nat) : SlabLin := ⟨1#64, [(i, .srl 63)]⟩

theorem eval_notSl1 (w : Nat → BitVec 64) (i : Nat) :
    (notSl1 i).eval w = (~~~ (w i)) <<< 1 := by
  rw [eval_eq]
  show (BitVec.allOnes 64 <<< 1) ^^^ termsXor w [(i, .sll 1)] = _
  rw [termsXor_cons, termsXor_nil, BitVec.xor_zero, eval_sll _ _ (by decide)]
  exact (not_shl1 (w i)).symm

theorem eval_notSr63 (w : Nat → BitVec 64) (i : Nat) :
    (notSr63 i).eval w = (~~~ (w i)) >>> 63 := by
  rw [eval_eq]
  show 1#64 ^^^ termsXor w [(i, .srl 63)] = _
  rw [termsXor_cons, termsXor_nil, BitVec.xor_zero, eval_srl _ _ (by decide)]
  exact (not_shr63 (w i)).symm

theorem bounded_notSl1 {n i : Nat} (h : i < n) : (notSl1 i).Bounded n := by
  intro t ht
  rw [List.mem_singleton.1 ht]
  exact h

theorem bounded_notSr63 {n i : Nat} (h : i < n) : (notSr63 i).Bounded n := by
  intro t ht
  rw [List.mem_singleton.1 ht]
  exact h

/-! ## Multi-limb 400-bit strict ascent rows -/

/-- Carry-chain row of `w n + ~~~ (w p) = w g` (carry-in `0`). -/
def ascentCarryRow0 (n p g : Nat) : SlabAndRow :=
  ⟨(notSl1 p).xor (sl1 g), (sl1 n).xor (sl1 g),
    (((sl1 n).xor (notSl1 p)).xor (sl1 g)).xor
      (((SlabLin.word n).xor (SlabLin.word p).not).xor (SlabLin.word g))⟩

/-- Carry-chain row of `w n + ~~~ (w p) + w cin = w g` (with explicit carry-in word `cin`). -/
def ascentCarryInRow (n p g cin : Nat) : SlabAndRow :=
  ⟨(notSl1 p).xor (sl1 g), (sl1 n).xor (sl1 g),
    ((((sl1 n).xor (notSl1 p)).xor (sl1 g)).xor (SlabLin.word cin)).xor
      (((SlabLin.word n).xor (SlabLin.word p).not).xor (SlabLin.word g))⟩

/-- Carry-out row of `w n + ~~~ (w p) (+ cin)` stored in word `cout`. -/
def ascentCarryOutRow (n p g cout : Nat) : SlabAndRow :=
  ⟨(notSr63 p).xor (sr63 g), (sr63 n).xor (sr63 g),
    (((sr63 n).xor (notSr63 p)).xor (sr63 g)).xor (SlabLin.word cout)⟩

/-- Top-limb carry-out row fixing the final carry out of `w n + ~~~ (w p) + w cin` to `1`. -/
def ascentTopRow (n p g : Nat) : SlabAndRow :=
  ⟨(notSr63 p).xor (sr63 g), (sr63 n).xor (sr63 g),
    (((sr63 n).xor (notSr63 p)).xor (sr63 g)).xor (SlabLin.const 1#64)⟩

theorem ascentCarryRow0_sat_iff (w : Nat → BitVec 64) (n p g : Nat) :
    (ascentCarryRow0 n p g).Sat w ↔ carryInEq (w n) (~~~ (w p)) 0#64 (w g) := by
  rw [carryInEq_zero_iff]
  simp only [SlabAndRow.Sat, ascentCarryRow0, eval_xor, eval_word, eval_sl1, eval_notSl1, eval_not,
    carryEq]

theorem ascentCarryInRow_sat_iff (w : Nat → BitVec 64) (n p g cin : Nat) :
    (ascentCarryInRow n p g cin).Sat w ↔ carryInEq (w n) (~~~ (w p)) (w cin) (w g) := by
  simp only [SlabAndRow.Sat, ascentCarryInRow, eval_xor, eval_word, eval_sl1, eval_notSl1, eval_not,
    carryInEq]

theorem ascentCarryOutRow_sat_iff (w : Nat → BitVec 64) (n p g cout : Nat) :
    (ascentCarryOutRow n p g cout).Sat w ↔ carryOutEq (w n) (~~~ (w p)) (w g) (w cout) := by
  simp only [SlabAndRow.Sat, ascentCarryOutRow, eval_xor, eval_sr63, eval_notSr63, eval_word,
    carryOutEq]

theorem ascentTopRow_sat_iff (w : Nat → BitVec 64) (n p g : Nat) :
    (ascentTopRow n p g).Sat w ↔ carryOutEq (w n) (~~~ (w p)) (w g) 1#64 := by
  simp only [SlabAndRow.Sat, ascentTopRow, eval_xor, eval_sr63, eval_notSr63, eval_const,
    carryOutEq]

theorem ascentCarryRow0_bounded {n p g m : Nat} (hn : n < m) (hp : p < m) (hg : g < m) :
    (ascentCarryRow0 n p g).Bounded m := by
  have ln : (sl1 n).Bounded m := bounded_shift hn _
  have lp : (notSl1 p).Bounded m := bounded_notSl1 hp
  have lg : (sl1 g).Bounded m := bounded_shift hg _
  exact ⟨bounded_xor lp lg, bounded_xor ln lg,
    bounded_xor (bounded_xor (bounded_xor ln lp) lg)
      (bounded_xor (bounded_xor (bounded_word hn) (bounded_not (bounded_word hp)))
        (bounded_word hg))⟩

theorem ascentCarryInRow_bounded {n p g cin m : Nat} (hn : n < m) (hp : p < m) (hg : g < m)
    (hc : cin < m) : (ascentCarryInRow n p g cin).Bounded m := by
  have ln : (sl1 n).Bounded m := bounded_shift hn _
  have lp : (notSl1 p).Bounded m := bounded_notSl1 hp
  have lg : (sl1 g).Bounded m := bounded_shift hg _
  exact ⟨bounded_xor lp lg, bounded_xor ln lg,
    bounded_xor (bounded_xor (bounded_xor (bounded_xor ln lp) lg) (bounded_word hc))
      (bounded_xor (bounded_xor (bounded_word hn) (bounded_not (bounded_word hp)))
        (bounded_word hg))⟩

theorem ascentCarryOutRow_bounded {n p g cout m : Nat} (hn : n < m) (hp : p < m) (hg : g < m)
    (hc : cout < m) : (ascentCarryOutRow n p g cout).Bounded m := by
  have rn : (sr63 n).Bounded m := bounded_shift hn _
  have rp : (notSr63 p).Bounded m := bounded_notSr63 hp
  have rg : (sr63 g).Bounded m := bounded_shift hg _
  exact ⟨bounded_xor rp rg, bounded_xor rn rg,
    bounded_xor (bounded_xor (bounded_xor rn rp) rg) (bounded_word hc)⟩

theorem ascentTopRow_bounded {n p g m : Nat} (hn : n < m) (hp : p < m) (hg : g < m) :
    (ascentTopRow n p g).Bounded m := by
  have rn : (sr63 n).Bounded m := bounded_shift hn _
  have rp : (notSr63 p).Bounded m := bounded_notSr63 hp
  have rg : (sr63 g).Bounded m := bounded_shift hg _
  exact ⟨bounded_xor rp rg, bounded_xor rn rg,
    bounded_xor (bounded_xor (bounded_xor rn rp) rg) (bounded_const _ _)⟩

theorem eqLin_bounded {n : Nat} {l r : SlabLin} (hl : l.Bounded n) (hr : r.Bounded n) :
    (SlabAndRow.eqLin l r).Bounded n :=
  ⟨bounded_zero n, bounded_zero n, bounded_xor hl hr⟩

/-- Limb-wise 7-word subtraction equation `n + ~~~p + cin = g + 2^64 * cout`. -/
def AscentLimbEq (n p cin g cout : BitVec 64) : Prop :=
  n.toNat + (2 ^ 64 - 1 - p.toNat) + cin.toNat = g.toNat + 2 ^ 64 * cout.toNat ∧ cout.toNat ≤ 1

theorem ascentLimb_iff {n p cin g cout : BitVec 64} (hci : cin.toNat ≤ 1) :
    (carryInEq n (~~~ p) cin g ∧ carryOutEq n (~~~ p) g cout) ↔ AscentLimbEq n p cin g cout := by
  have hnot : (~~~ p).toNat = 2 ^ 64 - 1 - p.toNat := BitVec.toNat_not
  constructor
  · rintro ⟨h1, h2⟩
    have hs := add_carryIn_sound hci h1 h2
    rwa [hnot] at hs
  · rintro ⟨hEq, hLe⟩
    exact add_carryIn_complete hci (by rwa [hnot]) hLe

/-- Read a canonical 400-bit `Dsig.Digest50` from 7 consecutive trace words `b ..< b + 7`. -/
def digestAt (w : Nat → BitVec 64) (b : Nat) : Dsig.Digest50 :=
  Dsig.Digest50.ofWords (w b) (w (b + 1)) (w (b + 2)) (w (b + 3)) (w (b + 4)) (w (b + 5)) (w (b + 6))

theorem digestAt_toNat_of_canon {w : Nat → BitVec 64} {b : Nat} (hc : (w (b + 6)).toNat < 2 ^ 16) :
    (digestAt w b).toNat =
      (w b).toNat + 2 ^ 64 * (w (b + 1)).toNat + 2 ^ 128 * (w (b + 2)).toNat +
      2 ^ 192 * (w (b + 3)).toNat + 2 ^ 256 * (w (b + 4)).toNat +
      2 ^ 320 * (w (b + 5)).toNat + 2 ^ 384 * (w (b + 6)).toNat := by
  unfold digestAt Dsig.Digest50.ofWords
  rw [and_0xFFFF_eq_of_lt hc, BitVec.toNat_ofNat]
  have h0 := (w b).isLt; have h1 := (w (b + 1)).isLt; have h2 := (w (b + 2)).isLt
  have h3 := (w (b + 3)).isLt; have h4 := (w (b + 4)).isLt; have h5 := (w (b + 5)).isLt
  exact Nat.mod_eq_of_lt (by omega)

theorem digestAt_toWords_of_canon {w : Nat → BitVec 64} {b : Nat} (hc : (w (b + 6)).toNat < 2 ^ 16) :
    (digestAt w b).toWords = [w b, w (b + 1), w (b + 2), w (b + 3), w (b + 4), w (b + 5), w (b + 6)] := by
  unfold digestAt
  rw [Dsig.Digest50.toWords_ofWords, and_0xFFFF_eq_of_lt hc]

theorem digestAt_ext {w : Nat → BitVec 64} {b₁ b₂ : Nat}
    (h0 : w b₁ = w b₂) (h1 : w (b₁ + 1) = w (b₂ + 1)) (h2 : w (b₁ + 2) = w (b₂ + 2))
    (h3 : w (b₁ + 3) = w (b₂ + 3)) (h4 : w (b₁ + 4) = w (b₂ + 4)) (h5 : w (b₁ + 5) = w (b₂ + 5))
    (h6 : w (b₁ + 6) = w (b₂ + 6)) :
    digestAt w b₁ = digestAt w b₂ := by
  unfold digestAt
  rw [h0, h1, h2, h3, h4, h5, h6]

/-- The 14 AND rows enforcing 400-bit strict ascent `prev < next` across words
`p..p+7`, `n..n+7`, gap `g..g+7`, and intermediate carries `c..c+6`. -/
def ascent400Rows (n p g c : Nat) : List SlabAndRow :=
  [ ascentCarryRow0 (n + 0) (p + 0) (g + 0), ascentCarryOutRow (n + 0) (p + 0) (g + 0) (c + 0),
    ascentCarryInRow (n + 1) (p + 1) (g + 1) (c + 0), ascentCarryOutRow (n + 1) (p + 1) (g + 1) (c + 1),
    ascentCarryInRow (n + 2) (p + 2) (g + 2) (c + 1), ascentCarryOutRow (n + 2) (p + 2) (g + 2) (c + 2),
    ascentCarryInRow (n + 3) (p + 3) (g + 3) (c + 2), ascentCarryOutRow (n + 3) (p + 3) (g + 3) (c + 3),
    ascentCarryInRow (n + 4) (p + 4) (g + 4) (c + 3), ascentCarryOutRow (n + 4) (p + 4) (g + 4) (c + 4),
    ascentCarryInRow (n + 5) (p + 5) (g + 5) (c + 4), ascentCarryOutRow (n + 5) (p + 5) (g + 5) (c + 5),
    ascentCarryInRow (n + 6) (p + 6) (g + 6) (c + 5), ascentTopRow (n + 6) (p + 6) (g + 6) ]

/-- Limb-wise trace condition for the 14 400-bit strict ascent rows. -/
def Ascent400Trace (n p g c : Nat) (w : Nat → BitVec 64) : Prop :=
  AscentLimbEq (w (n + 0)) (w (p + 0)) 0#64 (w (g + 0)) (w (c + 0)) ∧
  AscentLimbEq (w (n + 1)) (w (p + 1)) (w (c + 0)) (w (g + 1)) (w (c + 1)) ∧
  AscentLimbEq (w (n + 2)) (w (p + 2)) (w (c + 1)) (w (g + 2)) (w (c + 2)) ∧
  AscentLimbEq (w (n + 3)) (w (p + 3)) (w (c + 2)) (w (g + 3)) (w (c + 3)) ∧
  AscentLimbEq (w (n + 4)) (w (p + 4)) (w (c + 3)) (w (g + 4)) (w (c + 4)) ∧
  AscentLimbEq (w (n + 5)) (w (p + 5)) (w (c + 4)) (w (g + 5)) (w (c + 5)) ∧
  AscentLimbEq (w (n + 6)) (w (p + 6)) (w (c + 5)) (w (g + 6)) 1#64

theorem ascent400Rows_sat_iff (n p g c : Nat) (w : Nat → BitVec 64) :
    (∀ r ∈ ascent400Rows n p g c, r.Sat w) ↔ Ascent400Trace n p g c w := by
  unfold ascent400Rows Ascent400Trace
  simp only [forall_mem_cons', List.not_mem_nil, false_implies, implies_true, and_true,
    ascentCarryRow0_sat_iff, ascentCarryInRow_sat_iff, ascentCarryOutRow_sat_iff, ascentTopRow_sat_iff]
  constructor
  · rintro ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6⟩
    have l0 := (ascentLimb_iff (by decide : (0#64 : BitVec 64).toNat ≤ 1)).1 ⟨a0, b0⟩
    have l1 := (ascentLimb_iff l0.2).1 ⟨a1, b1⟩
    have l2 := (ascentLimb_iff l1.2).1 ⟨a2, b2⟩
    have l3 := (ascentLimb_iff l2.2).1 ⟨a3, b3⟩
    have l4 := (ascentLimb_iff l3.2).1 ⟨a4, b4⟩
    have l5 := (ascentLimb_iff l4.2).1 ⟨a5, b5⟩
    have l6 := (ascentLimb_iff l5.2).1 ⟨a6, b6⟩
    exact ⟨l0, l1, l2, l3, l4, l5, l6⟩
  · rintro ⟨l0, l1, l2, l3, l4, l5, l6⟩
    obtain ⟨a0, b0⟩ := (ascentLimb_iff (by decide : (0#64 : BitVec 64).toNat ≤ 1)).2 l0
    obtain ⟨a1, b1⟩ := (ascentLimb_iff l0.2).2 l1
    obtain ⟨a2, b2⟩ := (ascentLimb_iff l1.2).2 l2
    obtain ⟨a3, b3⟩ := (ascentLimb_iff l2.2).2 l3
    obtain ⟨a4, b4⟩ := (ascentLimb_iff l3.2).2 l4
    obtain ⟨a5, b5⟩ := (ascentLimb_iff l4.2).2 l5
    obtain ⟨a6, b6⟩ := (ascentLimb_iff l5.2).2 l6
    exact ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6⟩

theorem ascent400Rows_bounded {n p g c m : Nat}
    (hn : n + 7 ≤ m) (hp : p + 7 ≤ m) (hg : g + 7 ≤ m) (hc : c + 6 ≤ m) :
    ∀ r ∈ ascent400Rows n p g c, r.Bounded m := by
  unfold ascent400Rows
  simp only [forall_mem_cons', List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨ascentCarryRow0_bounded (by omega) (by omega) (by omega),
    ascentCarryOutRow_bounded (by omega) (by omega) (by omega) (by omega),
    ascentCarryInRow_bounded (by omega) (by omega) (by omega) (by omega),
    ascentCarryOutRow_bounded (by omega) (by omega) (by omega) (by omega),
    ascentCarryInRow_bounded (by omega) (by omega) (by omega) (by omega),
    ascentCarryOutRow_bounded (by omega) (by omega) (by omega) (by omega),
    ascentCarryInRow_bounded (by omega) (by omega) (by omega) (by omega),
    ascentCarryOutRow_bounded (by omega) (by omega) (by omega) (by omega),
    ascentCarryInRow_bounded (by omega) (by omega) (by omega) (by omega),
    ascentCarryOutRow_bounded (by omega) (by omega) (by omega) (by omega),
    ascentCarryInRow_bounded (by omega) (by omega) (by omega) (by omega),
    ascentCarryOutRow_bounded (by omega) (by omega) (by omega) (by omega),
    ascentCarryInRow_bounded (by omega) (by omega) (by omega) (by omega),
    ascentTopRow_bounded (by omega) (by omega) (by omega)⟩

/-- **400-bit strict ascent soundness:** a satisfying 7-limb carry chain over canonical digests
proves `(digestAt w p).toNat < (digestAt w n).toNat` over the naturals (400-bit unsigned order). -/
theorem ascent400_sound {n p g c : Nat} {w : Nat → BitVec 64}
    (hpC : (w (p + 6)).toNat < 2 ^ 16) (hnC : (w (n + 6)).toNat < 2 ^ 16)
    (ht : Ascent400Trace n p g c w) :
    (digestAt w p).toNat < (digestAt w n).toNat := by
  obtain ⟨⟨h0, _⟩, ⟨h1, _⟩, ⟨h2, _⟩, ⟨h3, _⟩, ⟨h4, _⟩, ⟨h5, _⟩, ⟨h6, _⟩⟩ := ht
  have p0 := (w (p + 0)).isLt; have p1 := (w (p + 1)).isLt; have p2 := (w (p + 2)).isLt
  have p3 := (w (p + 3)).isLt; have p4 := (w (p + 4)).isLt; have p5 := (w (p + 5)).isLt
  have n0 := (w (n + 0)).isLt; have n1 := (w (n + 1)).isLt; have n2 := (w (n + 2)).isLt
  have n3 := (w (n + 3)).isLt; have n4 := (w (n + 4)).isLt; have n5 := (w (n + 5)).isLt
  have hzero : (0#64 : BitVec 64).toNat = 0 := rfl
  have hone : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [hzero] at h0
  rw [hone] at h6
  rw [digestAt_toNat_of_canon hpC, digestAt_toNat_of_canon hnC]
  simp only [Nat.add_zero] at *
  omega

/-! ## 3-block `TurboSHAKE256` sponge (`320` bytes = `40` `u64` words) -/

/-- Domain byte for `dsig-sheetpan` receipt-chain hashing (`DOMAIN_RECEIPT_CHAIN = 0x2C`). -/
def receiptDomain : UInt8 := 0x2C

/-- Final-block rate padding word at limb `j` for a `6`-word (`48`-byte) last block under `domain`. -/
def lastBlockPadWord (domain : UInt8) (j : Nat) : BitVec 64 :=
  if j = 6 then BitVec.ofNat 64 domain.toNat
  else if j = 16 then 0x8000000000000000#64
  else 0#64

/-- Pure 3-block `TurboSHAKE256` permutation on `(b0[17], b1[17], b2[6])` (exact 320-byte RFC 9861
sponge with rate `136` bytes = `17` `u64` limbs and domain byte `domain`). -/
def turboShake3BlockOut (b0 b1 b2 : List (BitVec 64)) (domain : UInt8) : Nat → BitVec 64 :=
  let out0 := keccakP12 fun j => if j < 17 then b0.getD j 0#64 else 0#64
  let out1 := keccakP12 fun j => if j < 17 then out0 j ^^^ b1.getD j 0#64 else out0 j
  keccakP12 fun j =>
    out1 j ^^^ (if j < 6 then b2.getD j 0#64 else lastBlockPadWord domain j)

/-- Block-0 absorb row (`j < 25`): pins `w (base + j)` to `w (b0[j])` (`j < 17`) or `0` (`j ≥ 17`). -/
def absorb3B0Row (base : Nat) (b0 : List Nat) (j : Nat) : SlabAndRow :=
  if h : j < b0.length then
    SlabAndRow.eqLin (SlabLin.word (base + j)) (SlabLin.word b0[j])
  else
    SlabAndRow.eqLin (SlabLin.word (base + j)) SlabLin.zero

/-- Block-1 absorb row (`j < 25`): pins `w (base + 325 + j)` to `w (base + 300 + j) ^ w (b1[j])`
(`j < 17`) or `w (base + 300 + j)` (`j ≥ 17`). -/
def absorb3B1Row (base : Nat) (b1 : List Nat) (j : Nat) : SlabAndRow :=
  if h : j < b1.length then
    SlabAndRow.eqLin (SlabLin.word (base + 325 + j))
      ((SlabLin.word (base + 300 + j)).xor (SlabLin.word b1[j]))
  else
    SlabAndRow.eqLin (SlabLin.word (base + 325 + j)) (SlabLin.word (base + 300 + j))

/-- Block-2 absorb row (`j < 25`): pins `w (base + 650 + j)` to `w (base + 625 + j) ^ w (b2[j])`
(`j < 6`) or `w (base + 625 + j) ^ lastBlockPadWord domain j` (`j ≥ 6`). -/
def absorb3B2Row (base : Nat) (b2 : List Nat) (domain : UInt8) (j : Nat) : SlabAndRow :=
  if h : j < b2.length then
    SlabAndRow.eqLin (SlabLin.word (base + 650 + j))
      ((SlabLin.word (base + 625 + j)).xor (SlabLin.word b2[j]))
  else
    SlabAndRow.eqLin (SlabLin.word (base + 650 + j))
      ((SlabLin.word (base + 625 + j)).xor (SlabLin.const (lastBlockPadWord domain j)))

/-- 975 rows over words `base ..< base + 975`: exact 3-block `TurboSHAKE256` sponge absorbing
`b0` (`17` words), `b1` (`17` words), and `b2` (`6` words + RFC 9861 `domain` / `0x80` pad). -/
def emitTurboShake12ThreeBlock (base : Nat) (b0 b1 b2 : List Nat) (domain : UInt8) :
    List SlabAndRow :=
  (List.range 25).map (absorb3B0Row base b0) ++ emitTurboShake12OneBlock base ++
  (List.range 25).map (absorb3B1Row base b1) ++ emitTurboShake12OneBlock (base + 325) ++
  (List.range 25).map (absorb3B2Row base b2 domain) ++ emitTurboShake12OneBlock (base + 650)

/-- Trace condition of the 3-block `TurboSHAKE256` sponge gadget. -/
def ThreeBlockTrace (base : Nat) (b0 b1 b2 : List Nat) (domain : UInt8)
    (w : Nat → BitVec 64) : Prop :=
  (∀ j, j < 25 → w (base + j) = if j < 17 then (b0.map w).getD j 0#64 else 0#64) ∧
  (∀ k, k < 12 → ∀ i, i < 25 →
    w (base + 25 * (k + 1) + i) = keccakRoundBV (rc12 k) (fun j => w (base + 25 * k + j)) i) ∧
  (∀ j, j < 25 →
    w (base + 325 + j) =
      if j < 17 then w (base + 300 + j) ^^^ (b1.map w).getD j 0#64 else w (base + 300 + j)) ∧
  (∀ k, k < 12 → ∀ i, i < 25 →
    w (base + 325 + 25 * (k + 1) + i) =
      keccakRoundBV (rc12 k) (fun j => w (base + 325 + 25 * k + j)) i) ∧
  (∀ j, j < 25 →
    w (base + 650 + j) =
      w (base + 625 + j) ^^^ (if j < 6 then (b2.map w).getD j 0#64 else lastBlockPadWord domain j)) ∧
  (∀ k, k < 12 → ∀ i, i < 25 →
    w (base + 650 + 25 * (k + 1) + i) =
      keccakRoundBV (rc12 k) (fun j => w (base + 650 + 25 * k + j)) i)

private theorem list_map_getD {α β : Type} (f : α → β) (l : List α) (d : β) (j : Nat)
    (h : j < l.length) : (l.map f).getD j d = f l[j] := by
  simp [List.getD, h]

theorem threeBlock_sat_iff (base : Nat) (b0 b1 b2 : List Nat) (domain : UInt8)
    (hb0 : b0.length = 17) (hb1 : b1.length = 17) (hb2 : b2.length = 6)
    (w : Nat → BitVec 64) :
    (∀ r ∈ emitTurboShake12ThreeBlock base b0 b1 b2 domain, r.Sat w) ↔
      ThreeBlockTrace base b0 b1 b2 domain w := by
  unfold emitTurboShake12ThreeBlock ThreeBlockTrace
  simp only [forall_mem_append', forall_mem_map_range, turboShake12OneBlock_sat_iff]
  have e0 : (∀ j, j < 25 → (absorb3B0Row base b0 j).Sat w) ↔
      (∀ j, j < 25 → w (base + j) = if j < 17 then (b0.map w).getD j 0#64 else 0#64) := by
    constructor <;> intro h j hj <;> have hj' := h j hj
    · unfold absorb3B0Row at hj'
      by_cases hlt : j < 17
      · have hlt' : j < b0.length := hb0 ▸ hlt
        simp only [hlt', ↓reduceDIte, eqLin_sat_iff, eval_word] at hj'
        simp only [hlt, ↓reduceIte, list_map_getD w b0 0#64 j hlt']
        exact hj'
      · have hlt' : ¬ j < b0.length := hb0 ▸ hlt
        simp only [hlt', ↓reduceDIte, eqLin_sat_iff, eval_word, eval_zero] at hj'
        simp only [hlt, ↓reduceIte]
        exact hj'
    · unfold absorb3B0Row
      by_cases hlt : j < 17
      · have hlt' : j < b0.length := hb0 ▸ hlt
        simp only [hlt, ↓reduceIte, list_map_getD w b0 0#64 j hlt'] at hj'
        simp only [hlt', ↓reduceDIte, eqLin_sat_iff, eval_word]
        exact hj'
      · have hlt' : ¬ j < b0.length := hb0 ▸ hlt
        simp only [hlt, ↓reduceIte] at hj'
        simp only [hlt', ↓reduceDIte, eqLin_sat_iff, eval_word, eval_zero]
        exact hj'
  have e1 : (∀ j, j < 25 → (absorb3B1Row base b1 j).Sat w) ↔
      (∀ j, j < 25 →
        w (base + 325 + j) =
          if j < 17 then w (base + 300 + j) ^^^ (b1.map w).getD j 0#64 else w (base + 300 + j)) := by
    constructor <;> intro h j hj <;> have hj' := h j hj
    · unfold absorb3B1Row at hj'
      by_cases hlt : j < 17
      · have hlt' : j < b1.length := hb1 ▸ hlt
        simp only [hlt', ↓reduceDIte, eqLin_sat_iff, eval_word, eval_xor] at hj'
        simp only [hlt, ↓reduceIte, list_map_getD w b1 0#64 j hlt']
        exact hj'
      · have hlt' : ¬ j < b1.length := hb1 ▸ hlt
        simp only [hlt', ↓reduceDIte, eqLin_sat_iff, eval_word] at hj'
        simp only [hlt, ↓reduceIte]
        exact hj'
    · unfold absorb3B1Row
      by_cases hlt : j < 17
      · have hlt' : j < b1.length := hb1 ▸ hlt
        simp only [hlt, ↓reduceIte, list_map_getD w b1 0#64 j hlt'] at hj'
        simp only [hlt', ↓reduceDIte, eqLin_sat_iff, eval_word, eval_xor]
        exact hj'
      · have hlt' : ¬ j < b1.length := hb1 ▸ hlt
        simp only [hlt, ↓reduceIte] at hj'
        simp only [hlt', ↓reduceDIte, eqLin_sat_iff, eval_word]
        exact hj'
  have e2 : (∀ j, j < 25 → (absorb3B2Row base b2 domain j).Sat w) ↔
      (∀ j, j < 25 →
        w (base + 650 + j) =
          w (base + 625 + j) ^^^
            (if j < 6 then (b2.map w).getD j 0#64 else lastBlockPadWord domain j)) := by
    constructor <;> intro h j hj <;> have hj' := h j hj
    · unfold absorb3B2Row at hj'
      by_cases hlt : j < 6
      · have hlt' : j < b2.length := hb2 ▸ hlt
        simp only [hlt', ↓reduceDIte, eqLin_sat_iff, eval_word, eval_xor] at hj'
        simp only [hlt, ↓reduceIte, list_map_getD w b2 0#64 j hlt']
        exact hj'
      · have hlt' : ¬ j < b2.length := hb2 ▸ hlt
        simp only [hlt', ↓reduceDIte, eqLin_sat_iff, eval_word, eval_xor, eval_const] at hj'
        simp only [hlt, ↓reduceIte]
        exact hj'
    · unfold absorb3B2Row
      by_cases hlt : j < 6
      · have hlt' : j < b2.length := hb2 ▸ hlt
        simp only [hlt, ↓reduceIte, list_map_getD w b2 0#64 j hlt'] at hj'
        simp only [hlt', ↓reduceDIte, eqLin_sat_iff, eval_word, eval_xor]
        exact hj'
      · have hlt' : ¬ j < b2.length := hb2 ▸ hlt
        simp only [hlt, ↓reduceIte] at hj'
        simp only [hlt', ↓reduceDIte, eqLin_sat_iff, eval_word, eval_xor, eval_const]
        exact hj'
  rw [e0, e1, e2]
  constructor
  · rintro ⟨⟨⟨⟨⟨ha0, hr0⟩, ha1⟩, hr1⟩, ha2⟩, hr2⟩
    exact ⟨ha0, hr0, ha1, hr1, ha2, hr2⟩
  · rintro ⟨ha0, hr0, ha1, hr1, ha2, hr2⟩
    exact ⟨⟨⟨⟨⟨ha0, hr0⟩, ha1⟩, hr1⟩, ha2⟩, hr2⟩

/-- Output limb `i` of a satisfying 3-block sponge trace equals `turboShake3BlockOut`. -/
theorem threeBlockTrace_out {base : Nat} {b0 b1 b2 : List Nat} {domain : UInt8}
    {w : Nat → BitVec 64} (h : ThreeBlockTrace base b0 b1 b2 domain w)
    (i : Nat) (hi : i < 25) (m : Nat) (hm : m = base + 950 + i) :
    w m = turboShake3BlockOut (b0.map w) (b1.map w) (b2.map w) domain i := by
  obtain ⟨ha0, hr0, ha1, hr1, ha2, hr2⟩ := h
  have ho0 : ∀ j, j < 25 →
      w (base + 300 + j) = keccakP12 (fun t => if t < 17 then (b0.map w).getD t 0#64 else 0#64) j := by
    intro j hj
    have h3 := rounds_of_rel base w hr0 12 (Nat.le_refl _) j hj
    rw [show base + 25 * 12 + j = base + 300 + j by omega] at h3
    rw [h3]
    exact keccakRounds_congr ha0 12 j hj
  have ha1' : ∀ j, j < 25 →
      w (base + 325 + j) =
        if j < 17 then
          keccakP12 (fun t => if t < 17 then (b0.map w).getD t 0#64 else 0#64) j ^^^ (b1.map w).getD j 0#64
        else
          keccakP12 (fun t => if t < 17 then (b0.map w).getD t 0#64 else 0#64) j := by
    intro j hj
    rw [ha1 j hj, ho0 j hj]
  have ho1 : ∀ j, j < 25 →
      w (base + 625 + j) =
        keccakP12 (fun t =>
          if t < 17 then
            keccakP12 (fun u => if u < 17 then (b0.map w).getD u 0#64 else 0#64) t ^^^ (b1.map w).getD t 0#64
          else
            keccakP12 (fun u => if u < 17 then (b0.map w).getD u 0#64 else 0#64) t) j := by
    intro j hj
    have h3 := rounds_of_rel (base + 325) w hr1 12 (Nat.le_refl _) j hj
    rw [show base + 325 + 25 * 12 + j = base + 625 + j by omega] at h3
    rw [h3]
    exact keccakRounds_congr ha1' 12 j hj
  have ha2' : ∀ j, j < 25 →
      w (base + 650 + j) =
        (keccakP12 (fun t =>
          if t < 17 then
            keccakP12 (fun u => if u < 17 then (b0.map w).getD u 0#64 else 0#64) t ^^^ (b1.map w).getD t 0#64
          else
            keccakP12 (fun u => if u < 17 then (b0.map w).getD u 0#64 else 0#64) t) j) ^^^
          (if j < 6 then (b2.map w).getD j 0#64 else lastBlockPadWord domain j) := by
    intro j hj
    rw [ha2 j hj, ho1 j hj]
  have h3 := rounds_of_rel (base + 650) w hr2 12 (Nat.le_refl _) i hi
  rw [show base + 650 + 25 * 12 + i = base + 950 + i by omega] at h3
  rw [hm, h3]
  exact keccakRounds_congr ha2' 12 i hi

theorem emitTurboShake12ThreeBlock_bounded {base n : Nat} {b0 b1 b2 : List Nat} {domain : UInt8}
    (h : base + 975 ≤ n)
    (hm0 : ∀ i ∈ b0, i < n) (hm1 : ∀ i ∈ b1, i < n) (hm2 : ∀ i ∈ b2, i < n) :
    ∀ r ∈ emitTurboShake12ThreeBlock base b0 b1 b2 domain, r.Bounded n := by
  unfold emitTurboShake12ThreeBlock
  simp only [forall_mem_append', forall_mem_map_range]
  refine ⟨⟨⟨⟨⟨?_, emitTurboShake12OneBlock_bounded (by omega)⟩, ?_⟩,
    emitTurboShake12OneBlock_bounded (by omega)⟩, ?_⟩,
    emitTurboShake12OneBlock_bounded (by omega)⟩
  · intro j hj
    unfold absorb3B0Row
    split
    · rename_i hlt
      exact eqLin_bounded (bounded_word (by omega)) (bounded_word (hm0 _ (List.getElem_mem hlt)))
    · exact eqLin_bounded (bounded_word (by omega)) (bounded_zero n)
  · intro j hj
    unfold absorb3B1Row
    split
    · rename_i hlt
      exact eqLin_bounded (bounded_word (by omega))
        (bounded_xor (bounded_word (by omega)) (bounded_word (hm1 _ (List.getElem_mem hlt))))
    · exact eqLin_bounded (bounded_word (by omega)) (bounded_word (by omega))
  · intro j hj
    unfold absorb3B2Row
    split
    · rename_i hlt
      exact eqLin_bounded (bounded_word (by omega))
        (bounded_xor (bounded_word (by omega)) (bounded_word (hm2 _ (List.getElem_mem hlt))))
    · exact eqLin_bounded (bounded_word (by omega))
        (bounded_xor (bounded_word (by omega)) (bounded_const _ _))

/-! ## 400-bit `Digest50` receipts and the chain they extend -/

/-- One conservation receipt of an object transition or settlement with full 400-bit `Digest50`
commitments and nullifier (`35` canonical `u64` words). -/
structure BushelReceipt where
  /-- The object class the receipt is about. -/
  bushelId : BitVec 64
  /-- Full 400-bit digest of the verification key of the object's step circuit. -/
  vkDigest : Dsig.Digest50
  instanceId : BitVec 64
  /-- Full 400-bit commitment to the object's state before the transition. -/
  prevCommit : Dsig.Digest50
  /-- Full 400-bit commitment to the object's state after the transition. -/
  postCommit : Dsig.Digest50
  /-- Full 400-bit nullifier of the consumed state. -/
  nullifier : Dsig.Digest50
  assetId : BitVec 64
  /-- Value the transition takes in. -/
  amtIn : BitVec 64
  /-- Value the transition pays out. -/
  amtOut : BitVec 64
  /-- Last era at which the receipt may be ordered. -/
  era : BitVec 64
  /-- Commitment to the object step proof. -/
  stepProofTag : BitVec 64
  deriving DecidableEq, Repr

/-- Block 0 (`17` words) of the 3-block receipt absorb: `root(4) ‖ nullifier(7) ‖ asset ‖ amtIn ‖
amtOut ‖ era ‖ netNext ‖ bushelId`. -/
def receiptBlock0 (root : List (BitVec 64)) (r : BushelReceipt) (netNext : BitVec 64) :
    List (BitVec 64) :=
  root ++ r.nullifier.toWords ++ [r.assetId, r.amtIn, r.amtOut, r.era, netNext, r.bushelId]

/-- Block 1 (`17` words) of the 3-block receipt absorb: `vkDigest(7) ‖ instanceId ‖ prevCommit(7) ‖
postCommit[0..2]`. -/
def receiptBlock1 (r : BushelReceipt) : List (BitVec 64) :=
  r.vkDigest.toWords ++ [r.instanceId] ++ r.prevCommit.toWords ++ r.postCommit.toWords.take 2

/-- Block 2 (`6` words) of the 3-block receipt absorb: `postCommit[2..7] ‖ stepProofTag`. -/
def receiptBlock2 (r : BushelReceipt) : List (BitVec 64) :=
  r.postCommit.toWords.drop 2 ++ [r.stepProofTag]

/-- The 35 words of a receipt, in canonical digest order (`nullifier` first, followed by scalars
and opaque `Digest50` limbs). -/
def BushelReceipt.words (r : BushelReceipt) : List (BitVec 64) :=
  r.nullifier.toWords ++ [r.assetId, r.amtIn, r.amtOut, r.era, r.bushelId] ++
    receiptBlock1 r ++ receiptBlock2 r

/-- The 320 bytes hashed for one receipt (`40` little-endian `u64` words, 3 `TurboSHAKE` blocks). -/
def receiptPreimage (root : List (BitVec 64)) (r : BushelReceipt) (netNext : BitVec 64) :
    List UInt8 :=
  (receiptBlock0 root r netNext ++ receiptBlock1 r ++ receiptBlock2 r).flatMap le8

/-- The next digest: the first 32 bytes of 3-block `TurboSHAKE256` of the 320-byte preimage. -/
def chainDigest (root : List (BitVec 64)) (r : BushelReceipt) (netNext : BitVec 64) :
    List (BitVec 64) :=
  let out := turboShake3BlockOut (receiptBlock0 root r netNext) (receiptBlock1 r) (receiptBlock2 r)
    receiptDomain
  [out 0, out 1, out 2, out 3]

/-- State of a receipt chain: its rolling digest (`4` words), the 400-bit `lastNullifier`
absorbed, and the value taken in minus the value paid out so far (`net`). -/
structure ReceiptChainState where
  root : List (BitVec 64)
  lastNullifier : Dsig.Digest50
  net : BitVec 64
  deriving DecidableEq, Repr

/-- The running balance after a receipt. -/
def netAfter (st : ReceiptChainState) (r : BushelReceipt) : BitVec 64 :=
  st.net + r.amtIn - r.amtOut

/-- Extend the chain by one receipt. -/
def chainAbsorb (st : ReceiptChainState) (r : BushelReceipt) : ReceiptChainState :=
  ⟨chainDigest st.root r (netAfter st r), r.nullifier, netAfter st r⟩

/-- The per-receipt checks against the chain state the receipt extends (full 400-bit strict
nullifier ascent `st.lastNullifier.toNat < r.nullifier.toNat`). -/
def ReceiptOk (asset anchorEra : BitVec 64) (st : ReceiptChainState) (r : BushelReceipt) : Prop :=
  st.lastNullifier.toNat < r.nullifier.toNat ∧ r.assetId = asset ∧
    anchorEra.toNat ≤ r.era.toNat ∧ r.amtOut.toNat ≤ st.net.toNat + r.amtIn.toNat ∧
    st.net.toNat + r.amtIn.toNat - r.amtOut.toNat < 2 ^ 64

/-- Every receipt of the batch passes `ReceiptOk` against the chain as it stands when the
receipt is absorbed. -/
def ReceiptBatchOk (asset anchorEra : BitVec 64) :
    ReceiptChainState → List BushelReceipt → Prop
  | _, [] => True
  | st, r :: rs => ReceiptOk asset anchorEra st r ∧ ReceiptBatchOk asset anchorEra (chainAbsorb st r) rs

def receiptSumIn : List BushelReceipt → Nat
  | [] => 0
  | r :: rs => r.amtIn.toNat + receiptSumIn rs

def receiptSumOut : List BushelReceipt → Nat
  | [] => 0
  | r :: rs => r.amtOut.toNat + receiptSumOut rs

/-- **The receipt step relation.** The batch `rs` is valid from `prev` and absorbing it gives
`post`. -/
def ReceiptStepOk (asset anchorEra : BitVec 64) (prev post : ReceiptChainState)
    (rs : List BushelReceipt) : Prop :=
  ReceiptBatchOk asset anchorEra prev rs ∧ rs.foldl chainAbsorb prev = post

theorem receiptBatchOk_snoc (asset anchorEra : BitVec 64) :
    ∀ (rs : List BushelReceipt) (st : ReceiptChainState) (r : BushelReceipt),
      ReceiptBatchOk asset anchorEra st (rs ++ [r]) ↔
        ReceiptBatchOk asset anchorEra st rs ∧
          ReceiptOk asset anchorEra (rs.foldl chainAbsorb st) r
  | [], st, r => by
    show ReceiptOk asset anchorEra st r ∧ True ↔ True ∧ ReceiptOk asset anchorEra st r
    constructor
    · intro h; exact ⟨trivial, h.1⟩
    · intro h; exact ⟨h.2, trivial⟩
  | x :: rs, st, r => by
    show ReceiptOk asset anchorEra st x ∧
        ReceiptBatchOk asset anchorEra (chainAbsorb st x) (rs ++ [r]) ↔
      (ReceiptOk asset anchorEra st x ∧ ReceiptBatchOk asset anchorEra (chainAbsorb st x) rs) ∧
        ReceiptOk asset anchorEra (rs.foldl chainAbsorb (chainAbsorb st x)) r
    rw [receiptBatchOk_snoc asset anchorEra rs (chainAbsorb st x) r]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨⟨a, b⟩, c⟩
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, b, c⟩

/-- When a receipt passes its balance checks, the next balance is the exact difference. -/
theorem netAfter_toNat {st : ReceiptChainState} {r : BushelReceipt}
    (h1 : r.amtOut.toNat ≤ st.net.toNat + r.amtIn.toNat)
    (h2 : st.net.toNat + r.amtIn.toNat - r.amtOut.toNat < 2 ^ 64) :
    (netAfter st r).toNat = st.net.toNat + r.amtIn.toNat - r.amtOut.toNat := by
  unfold netAfter
  rw [BitVec.toNat_sub, BitVec.toNat_add]
  have ha := st.net.isLt
  have hb := r.amtIn.isLt
  have hc := r.amtOut.isLt
  omega

theorem receiptBatchOk_conservation (asset anchorEra : BitVec 64) :
    ∀ (rs : List BushelReceipt) (st : ReceiptChainState),
      ReceiptBatchOk asset anchorEra st rs →
        st.net.toNat + receiptSumIn rs =
          (rs.foldl chainAbsorb st).net.toNat + receiptSumOut rs
  | [], _, _ => rfl
  | r :: rs, st, h => by
    have h' : ReceiptOk asset anchorEra st r ∧
        ReceiptBatchOk asset anchorEra (chainAbsorb st r) rs := h
    obtain ⟨⟨_, _, _, h1, h2⟩, hrest⟩ := h'
    have ih := receiptBatchOk_conservation asset anchorEra rs (chainAbsorb st r) hrest
    have hn : (chainAbsorb st r).net.toNat = st.net.toNat + r.amtIn.toNat - r.amtOut.toNat :=
      netAfter_toNat h1 h2
    show st.net.toNat + (r.amtIn.toNat + receiptSumIn rs) =
      (rs.foldl chainAbsorb (chainAbsorb st r)).net.toNat + (r.amtOut.toNat + receiptSumOut rs)
    omega

/-- **Conservation along a step.** Over the naturals, the balance before plus the value taken
in is the balance after plus the value paid out. -/
theorem receiptStepOk_conservation {asset anchorEra : BitVec 64} {prev post : ReceiptChainState}
    {rs : List BushelReceipt} (h : ReceiptStepOk asset anchorEra prev post rs) :
    prev.net.toNat + receiptSumIn rs = post.net.toNat + receiptSumOut rs := by
  obtain ⟨hb, hf⟩ := h
  have hc := receiptBatchOk_conservation asset anchorEra rs prev hb
  rw [hf] at hc
  exact hc

/-! ## The 64-word, 22-row slot circuit (`sheetpan_receipt_slot.slbc`) -/

/-- The 22 rows of one 64-word receipt slot starting at word `b`:
* 2 canonical `Digest50` tail checks (`b + 6 < 2^16`, `b + 13 < 2^16`);
* 14 rows for 400-bit strict nullifier ascent (`b..b+7 < b+7..b+14`);
* 6 rows for era bound and exact non-overflowing balance conservation. -/
def slotRows (b : Nat) : List SlabAndRow :=
  [hiZero16Row (b + 6), hiZero16Row (b + 13)] ++
    ascent400Rows (b + 7) b (b + 21) (b + 28) ++
    (addNoOverflowRows (b + 14) (b + 34) (b + 15) ++
      (addNoOverflowRows (b + 16) (b + 17) (b + 35) ++
        addNoOverflowRows (b + 19) (b + 18) (b + 35)))

/-- What the 22 slot rows at word `b` say about a trace. -/
def SlotTraceAt (b : Nat) (w : Nat → BitVec 64) : Prop :=
  (w (b + 6)).toNat < 2 ^ 16 ∧
  (w (b + 13)).toNat < 2 ^ 16 ∧
  Ascent400Trace (b + 7) b (b + 21) (b + 28) w ∧
  (w (b + 14)).toNat + (w (b + 34)).toNat = (w (b + 15)).toNat ∧
  (w (b + 16)).toNat + (w (b + 17)).toNat = (w (b + 35)).toNat ∧
  (w (b + 19)).toNat + (w (b + 18)).toNat = (w (b + 35)).toNat

theorem slotRows_sat_iff (b : Nat) (w : Nat → BitVec 64) :
    (∀ r ∈ slotRows b, r.Sat w) ↔ SlotTraceAt b w := by
  unfold slotRows SlotTraceAt
  simp only [forall_mem_append', forall_mem_cons', List.not_mem_nil, false_implies, implies_true,
    and_true, hiZero16Row_sat_iff, ascent400Rows_sat_iff, addNoOverflowRows_sat_iff]
  constructor
  · rintro ⟨⟨⟨c1, c2⟩, asc⟩, e, g1, g2⟩
    exact ⟨c1, c2, asc, e, g1, g2⟩
  · rintro ⟨c1, c2, asc, e, g1, g2⟩
    exact ⟨⟨⟨c1, c2⟩, asc⟩, e, g1, g2⟩

theorem slotRows_bounded {b n : Nat} (h : b + 36 ≤ n) : ∀ r ∈ slotRows b, r.Bounded n := by
  unfold slotRows
  simp only [forall_mem_append', forall_mem_cons', List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨⟨⟨hiZero16Row_bounded (by omega), hiZero16Row_bounded (by omega)⟩,
      ascent400Rows_bounded (by omega) (by omega) (by omega) (by omega)⟩,
    addNoOverflowRows_bounded (by omega) (by omega) (by omega),
    addNoOverflowRows_bounded (by omega) (by omega) (by omega),
    addNoOverflowRows_bounded (by omega) (by omega) (by omega)⟩

/-- **The receipt slot circuit**: `64` words (`2^6`), no public words, `22` AND rows (`≤ 2^5`). -/
def sheetpanReceiptSlotCircuit : SlabCircuit where
  numWords := 64
  pubIoWords := []
  andRows := slotRows 0

/-- What the 22 rows say about the 64 words of a slot. -/
abbrev SlotTrace (w : Nat → BitVec 64) : Prop := SlotTraceAt 0 w

/-- The checks a slot makes on its words `0..20`. -/
def SlotOk (w : Nat → BitVec 64) : Prop :=
  (w 6).toNat < 2 ^ 16 ∧
  (w 13).toNat < 2 ^ 16 ∧
  (digestAt w 0).toNat < (digestAt w 7).toNat ∧
  (w 14).toNat ≤ (w 15).toNat ∧
  (w 16).toNat + (w 17).toNat = (w 19).toNat + (w 18).toNat

theorem sheetpanReceiptSlotCircuit_sat_iff (w : Nat → BitVec 64) :
    sheetpanReceiptSlotCircuit.Sat [] w ↔ SlotTrace w := by
  rw [sat_iff_pubIo]
  show (([] : List (BitVec 64)) = ([] : List Nat).map w ∧ (∀ r ∈ slotRows 0, r.Sat w) ∧
      (∀ r ∈ ([] : List SlabMul64Row), r.Sat w) ∧
      (∀ rd ∈ ([] : List ShoutReadRow), rd.Sat [] w)) ↔ _
  rw [slotRows_sat_iff]
  constructor
  · rintro ⟨_, h, _, _⟩; exact h
  · intro h; exact ⟨rfl, h, fun r hr => (by cases hr), fun rd hrd => (by cases hrd)⟩

theorem slotTraceAt_slotOk {b : Nat} {w : Nat → BitVec 64} (h : SlotTraceAt b w) :
    SlotOk (fun i => w (b + i)) := by
  obtain ⟨hc1, hc2, hasc, hera, hg1, hg2⟩ := h
  have hlt := ascent400_sound hc1 hc2 hasc
  have hd0 : digestAt (fun i => w (b + i)) 0 = digestAt w b := by
    unfold digestAt; simp only [Nat.add_zero]
  have hd7 : digestAt (fun i => w (b + i)) 7 = digestAt w (b + 7) := by
    unfold digestAt
    simp only [Nat.add_assoc]
  exact ⟨hc1, hc2, by rw [hd0, hd7]; exact hlt, by dsimp only; omega, by dsimp only; omega⟩

theorem slotTrace_slotOk {w : Nat → BitVec 64} (h : SlotTrace w) : SlotOk w := by
  have h' := slotTraceAt_slotOk (b := 0) h
  simpa only [Nat.zero_add] using h'

/-- **Soundness of the 400-bit receipt slot circuit.** -/
theorem sheetpanReceiptSlotCircuit_sound (w : Nat → BitVec 64)
    (h : sheetpanReceiptSlotCircuit.Sat [] w) : SlotOk w :=
  slotTrace_slotOk ((sheetpanReceiptSlotCircuit_sat_iff w).1 h)

/-- Iterative limb-wise carry computation for `n + ~~~p = g + 2^448`. -/
def sub400Carry (w : Nat → BitVec 64) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    ((w (7 + j)).toNat + (2 ^ 64 - 1 - (w j).toNat) + sub400Carry w j) / 2 ^ 64

/-- Fill auxiliary words `21..35` (`gap[7]`, `carry[6]`, `eraGap`, `gross`) of a 64-word slot. -/
def slotFill (w : Nat → BitVec 64) : Nat → BitVec 64 := fun i =>
  if 21 ≤ i ∧ i < 28 then
    let j := i - 21
    BitVec.ofNat 64 (((w (7 + j)).toNat + (2 ^ 64 - 1 - (w j).toNat) + sub400Carry w j) % 2 ^ 64)
  else if 28 ≤ i ∧ i < 34 then
    let j := i - 28
    BitVec.ofNat 64 (sub400Carry w (j + 1))
  else if i = 34 then w 15 - w 14
  else if i = 35 then w 16 + w 17
  else w i

theorem slotFill_base (w : Nat → BitVec 64) {i : Nat} (hi : i < 21) : slotFill w i = w i := by
  unfold slotFill
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split
        · omega
        · rfl

private theorem sub400Carry_le_one (w : Nat → BitVec 64) : ∀ j, sub400Carry w j ≤ 1
  | 0 => by simp [sub400Carry]
  | j + 1 => by
    have ih := sub400Carry_le_one w j
    have hn := (w (7 + j)).isLt
    unfold sub400Carry
    omega

private theorem sub400Carry_limb (w : Nat → BitVec 64) (j : Nat) :
    (w (7 + j)).toNat + (2 ^ 64 - 1 - (w j).toNat) + sub400Carry w j =
      ((w (7 + j)).toNat + (2 ^ 64 - 1 - (w j).toNat) + sub400Carry w j) % 2 ^ 64 +
        2 ^ 64 * sub400Carry w (j + 1) := by
  have hdef : sub400Carry w (j + 1) =
      ((w (7 + j)).toNat + (2 ^ 64 - 1 - (w j).toNat) + sub400Carry w j) / 2 ^ 64 := rfl
  rw [hdef]
  have := Nat.div_add_mod ((w (7 + j)).toNat + (2 ^ 64 - 1 - (w j).toNat) + sub400Carry w j) (2 ^ 64)
  omega

/-- **Completeness of the 400-bit receipt slot circuit.** Any canonical 400-bit ascending receipt
whose gross balance fits 64 bits satisfies the 22-row slot circuit under `slotFill`. -/
theorem sheetpanReceiptSlotCircuit_complete (w : Nat → BitVec 64) (hok : SlotOk w)
    (hfit : (w 16).toNat + (w 17).toNat < 2 ^ 64) :
    sheetpanReceiptSlotCircuit.Sat [] (slotFill w) := by
  rw [sheetpanReceiptSlotCircuit_sat_iff]
  unfold SlotTrace SlotTraceAt
  simp only [Nat.zero_add]
  obtain ⟨hc1, hc2, hlt, hera, hbal⟩ := hok
  have hltNat := hlt
  rw [digestAt_toNat_of_canon hc1, digestAt_toNat_of_canon hc2] at hltNat
  simp only [Nat.zero_add, show (7 + 1 : Nat) = 8 by rfl, show (7 + 2 : Nat) = 9 by rfl,
    show (7 + 3 : Nat) = 10 by rfl, show (7 + 4 : Nat) = 11 by rfl,
    show (7 + 5 : Nat) = 12 by rfl, show (7 + 6 : Nat) = 13 by rfl] at hltNat
  have hL0 : (w 7).toNat + (2 ^ 64 - 1 - (w 0).toNat) + 0 =
      ((w 7).toNat + (2 ^ 64 - 1 - (w 0).toNat) + 0) % 2 ^ 64 + 2 ^ 64 * sub400Carry w 1 :=
    sub400Carry_limb w 0
  have hL1 : (w 8).toNat + (2 ^ 64 - 1 - (w 1).toNat) + sub400Carry w 1 =
      ((w 8).toNat + (2 ^ 64 - 1 - (w 1).toNat) + sub400Carry w 1) % 2 ^ 64 + 2 ^ 64 * sub400Carry w 2 :=
    sub400Carry_limb w 1
  have hL2 : (w 9).toNat + (2 ^ 64 - 1 - (w 2).toNat) + sub400Carry w 2 =
      ((w 9).toNat + (2 ^ 64 - 1 - (w 2).toNat) + sub400Carry w 2) % 2 ^ 64 + 2 ^ 64 * sub400Carry w 3 :=
    sub400Carry_limb w 2
  have hL3 : (w 10).toNat + (2 ^ 64 - 1 - (w 3).toNat) + sub400Carry w 3 =
      ((w 10).toNat + (2 ^ 64 - 1 - (w 3).toNat) + sub400Carry w 3) % 2 ^ 64 + 2 ^ 64 * sub400Carry w 4 :=
    sub400Carry_limb w 3
  have hL4 : (w 11).toNat + (2 ^ 64 - 1 - (w 4).toNat) + sub400Carry w 4 =
      ((w 11).toNat + (2 ^ 64 - 1 - (w 4).toNat) + sub400Carry w 4) % 2 ^ 64 + 2 ^ 64 * sub400Carry w 5 :=
    sub400Carry_limb w 4
  have hL5 : (w 12).toNat + (2 ^ 64 - 1 - (w 5).toNat) + sub400Carry w 5 =
      ((w 12).toNat + (2 ^ 64 - 1 - (w 5).toNat) + sub400Carry w 5) % 2 ^ 64 + 2 ^ 64 * sub400Carry w 6 :=
    sub400Carry_limb w 5
  have hL6 : (w 13).toNat + (2 ^ 64 - 1 - (w 6).toNat) + sub400Carry w 6 =
      ((w 13).toNat + (2 ^ 64 - 1 - (w 6).toNat) + sub400Carry w 6) % 2 ^ 64 + 2 ^ 64 * sub400Carry w 7 :=
    sub400Carry_limb w 6
  have hC1 := sub400Carry_le_one w 1
  have hC2 := sub400Carry_le_one w 2
  have hC3 := sub400Carry_le_one w 3
  have hC4 := sub400Carry_le_one w 4
  have hC5 := sub400Carry_le_one w 5
  have hC6 := sub400Carry_le_one w 6
  have hC7le := sub400Carry_le_one w 7
  have hP0 := (w 0).isLt; have hP1 := (w 1).isLt; have hP2 := (w 2).isLt
  have hP3 := (w 3).isLt; have hP4 := (w 4).isLt; have hP5 := (w 5).isLt
  have hN0 := (w 7).isLt; have hN1 := (w 8).isLt; have hN2 := (w 9).isLt
  have hN3 := (w 10).isLt; have hN4 := (w 11).isLt; have hN5 := (w 12).isLt
  have hC7eq : sub400Carry w 7 = 1 := by omega
  have hRem : ∀ j, j < 7 → (slotFill w (21 + j)).toNat =
      ((w (7 + j)).toNat + (2 ^ 64 - 1 - (w j).toNat) + sub400Carry w j) % 2 ^ 64 := by
    intro j hj
    unfold slotFill
    have hcond : 21 ≤ 21 + j ∧ 21 + j < 28 := by omega
    simp only [hcond, and_self, ↓reduceIte, show 21 + j - 21 = j by omega, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have hCar : ∀ j, j < 6 → (slotFill w (28 + j)).toNat = sub400Carry w (j + 1) := by
    intro j hj
    unfold slotFill
    have h1 : ¬ (21 ≤ 28 + j ∧ 28 + j < 28) := by omega
    have h2 : 28 ≤ 28 + j ∧ 28 + j < 34 := by omega
    simp only [h1, h2, and_self, ↓reduceIte, show 28 + j - 28 = j by omega]
    have hle := sub400Carry_le_one w (j + 1)
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have h34 : (slotFill w 34).toNat = (w 15).toNat - (w 14).toNat := by
    have : slotFill w 34 = w 15 - w 14 := rfl
    rw [this, BitVec.toNat_sub]
    have h14 := (w 14).isLt; have h15 := (w 15).isLt; omega
  have h35 : (slotFill w 35).toNat = (w 16).toNat + (w 17).toNat := by
    have : slotFill w 35 = w 16 + w 17 := rfl
    rw [this, BitVec.toNat_add]
    omega
  refine ⟨by rw [slotFill_base w (by decide)]; exact hc1,
    by rw [slotFill_base w (by decide)]; exact hc2, ?_, ?_, ?_, ?_⟩
  · unfold Ascent400Trace AscentLimbEq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [slotFill_base w (by decide), slotFill_base w (by decide), hRem 0 (by decide),
        hCar 0 (by decide)]
      have hzero : (0#64 : BitVec 64).toNat = 0 := rfl
      rw [hzero]
      exact ⟨hL0, hC1⟩
    · rw [slotFill_base w (by decide), slotFill_base w (by decide), hRem 1 (by decide),
        hCar 0 (by decide), hCar 1 (by decide)]
      exact ⟨hL1, hC2⟩
    · rw [slotFill_base w (by decide), slotFill_base w (by decide), hRem 2 (by decide),
        hCar 1 (by decide), hCar 2 (by decide)]
      exact ⟨hL2, hC3⟩
    · rw [slotFill_base w (by decide), slotFill_base w (by decide), hRem 3 (by decide),
        hCar 2 (by decide), hCar 3 (by decide)]
      exact ⟨hL3, hC4⟩
    · rw [slotFill_base w (by decide), slotFill_base w (by decide), hRem 4 (by decide),
        hCar 3 (by decide), hCar 4 (by decide)]
      exact ⟨hL4, hC5⟩
    · rw [slotFill_base w (by decide), slotFill_base w (by decide), hRem 5 (by decide),
        hCar 4 (by decide), hCar 5 (by decide)]
      exact ⟨hL5, hC6⟩
    · rw [slotFill_base w (by decide), slotFill_base w (by decide), hRem 6 (by decide),
        hCar 5 (by decide)]
      have hL6' := hL6
      rw [hC7eq] at hL6'
      have hone : (1#64 : BitVec 64).toNat = 1 := rfl
      rw [hone]
      exact ⟨hL6', Nat.le_refl 1⟩
  · rw [slotFill_base w (by decide), h34, slotFill_base w (by decide)]; omega
  · rw [slotFill_base w (by decide), slotFill_base w (by decide), h35]
  · rw [slotFill_base w (by decide), slotFill_base w (by decide), h35]; omega

theorem sheetpanReceiptSlotCircuit_wf : sheetpanReceiptSlotCircuit.WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro idx hidx; cases hidx
  · show ∀ r ∈ slotRows 0, r.Bounded 64
    exact slotRows_bounded (by decide)
  · intro r hr; cases hr
  · intro t ht; cases ht
  · intro rd hrd; cases hrd

/-! ## A slot against the receipt relation -/

/-- The words of a 64-word slot match the chain state `st` and receipt `r`. -/
def SlotWords (asset anchorEra : BitVec 64) (st : ReceiptChainState) (r : BushelReceipt)
    (w : Nat → BitVec 64) : Prop :=
  digestAt w 0 = st.lastNullifier ∧
  digestAt w 7 = r.nullifier ∧
  w 14 = anchorEra ∧ w 15 = r.era ∧ w 16 = st.net ∧
  w 17 = r.amtIn ∧ w 18 = r.amtOut ∧ w 20 = r.assetId ∧ r.assetId = asset

/-- **A slot checks one receipt.** If the slot words are those of `st` and `r` and pass
`SlotOk`, the receipt passes `ReceiptOk` (with full 400-bit strict nullifier ascent) and word `19`
is the next running balance. -/
theorem slotOk_receiptOk {asset anchorEra : BitVec 64} {st : ReceiptChainState}
    {r : BushelReceipt} {w : Nat → BitVec 64} (hok : SlotOk w)
    (hw : SlotWords asset anchorEra st r w) :
    ReceiptOk asset anchorEra st r ∧ w 19 = netAfter st r := by
  obtain ⟨h0, h7, h14, h15, h16, h17, h18, _, h20⟩ := hw
  obtain ⟨_, _, ha, hb, hc⟩ := hok
  rw [h0, h7] at ha
  rw [h14, h15] at hb
  rw [h16, h17, h18] at hc
  have hlt := (w 19).isLt
  have hr1 : r.amtOut.toNat ≤ st.net.toNat + r.amtIn.toNat := by omega
  have hr2 : st.net.toNat + r.amtIn.toNat - r.amtOut.toNat < 2 ^ 64 := by omega
  refine ⟨⟨ha, h20, hb, hr1, hr2⟩, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [netAfter_toNat hr1 hr2]
  omega

/-- **Chaining slots.** `B` slots, each passing `SlotOk` on the words of state `s k` and receipt
`r k`, with `s (k + 1)` the 3-block digest link of `s k`, `r k` and slot word `19`, form a
`ReceiptStepOk` step from `s 0` to `s B`. -/
theorem slotChain_stepOk (asset anchorEra : BitVec 64) (B : Nat)
    (slot : Nat → Nat → BitVec 64) (r : Nat → BushelReceipt) (s : Nat → ReceiptChainState)
    (hok : ∀ k, k < B → SlotOk (slot k))
    (hw : ∀ k, k < B → SlotWords asset anchorEra (s k) (r k) (slot k))
    (hs : ∀ k, k < B →
      s (k + 1) = ⟨chainDigest (s k).root (r k) (slot k 19), (r k).nullifier, slot k 19⟩) :
    ReceiptStepOk asset anchorEra (s 0) (s B) ((List.range B).map r) := by
  have inv : ∀ k, k ≤ B →
      ReceiptBatchOk asset anchorEra (s 0) ((List.range k).map r) ∧
        ((List.range k).map r).foldl chainAbsorb (s 0) = s k := by
    intro k
    induction k with
    | zero =>
      intro _
      show ReceiptBatchOk asset anchorEra (s 0) [] ∧ List.foldl chainAbsorb (s 0) [] = s 0
      exact ⟨trivial, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨hb, hf⟩ := ih (by omega)
      obtain ⟨hrok, hnet⟩ := slotOk_receiptOk (hok k (by omega)) (hw k (by omega))
      have habs : chainAbsorb (s k) (r k) = s (k + 1) := by
        have e := hs k (by omega)
        rw [hnet] at e
        exact e.symm
      rw [List.range_succ, List.map_append]
      show ReceiptBatchOk asset anchorEra (s 0) ((List.range k).map r ++ [r k]) ∧
        ((List.range k).map r ++ [r k]).foldl chainAbsorb (s 0) = s (k + 1)
      refine ⟨?_, ?_⟩
      · rw [receiptBatchOk_snoc, hf]
        exact ⟨hb, hrok⟩
      · rw [List.foldl_append, hf]
        exact habs
  exact inv B (Nat.le_refl B)

/-! ## The standalone receipt-batch step circuit (`sheetpan_bushel_receipt_step.slbc`) -/

/-- Words per receipt block in the standalone batch circuit: `64` (slot) + `24` (opaque receipt
words) + `975` (3-block `TurboSHAKE256` sponge trace) = `1063`. -/
def blockStride : Nat := 1063

/-- Starting word index of block `k` (or the closing slot when `k = n`). -/
def blkBase (k : Nat) : Nat := 4 + blockStride * k

/-- Word `j` (`0..3`) of the rolling root before receipt `k`: header `0..3` for `k = 0`, else the
3-block sponge output limbs `1038..1041` of block `k - 1`. -/
def rootWord : Nat → Nat → Nat
  | 0, j => j
  | k + 1, j => blkBase k + 1038 + j

/-- Block 0 (`17` word indices) absorbed for receipt `k`. -/
def msgWordsB0 (k : Nat) : List Nat :=
  let b := blkBase k
  [rootWord k 0, rootWord k 1, rootWord k 2, rootWord k 3,
    b + 7, b + 8, b + 9, b + 10, b + 11, b + 12, b + 13,
    b + 20, b + 17, b + 18, b + 15, b + 19, b + 64]

/-- Block 1 (`17` word indices) absorbed for receipt `k`. -/
def msgWordsB1 (k : Nat) : List Nat :=
  let b := blkBase k
  [b + 65, b + 66, b + 67, b + 68, b + 69, b + 70, b + 71,
    b + 72,
    b + 73, b + 74, b + 75, b + 76, b + 77, b + 78, b + 79,
    b + 80, b + 81]

/-- Block 2 (`6` word indices) absorbed for receipt `k`. -/
def msgWordsB2 (k : Nat) : List Nat :=
  let b := blkBase k
  [b + 82, b + 83, b + 84, b + 85, b + 86, b + 87]

/-- Canonical `< 2^16` rows on limb 6 of `vkDigest`, `prevCommit`, and `postCommit` in block `k`. -/
def opaqueCanonRows (k : Nat) : List SlabAndRow :=
  let b := blkBase k
  [hiZero16Row (b + 71), hiZero16Row (b + 79), hiZero16Row (b + 86)]

/-- Rows carrying all 7 limbs of `nullifier`, running balance `net`, `asset`, and `anchorEra` from
block `k` to block `k + 1`. -/
def linkRows (k : Nat) : List SlabAndRow :=
  let b := blkBase k
  let b' := blkBase (k + 1)
  [ SlabAndRow.eqLin (SlabLin.word (b' + 0)) (SlabLin.word (b + 7)),
    SlabAndRow.eqLin (SlabLin.word (b' + 1)) (SlabLin.word (b + 8)),
    SlabAndRow.eqLin (SlabLin.word (b' + 2)) (SlabLin.word (b + 9)),
    SlabAndRow.eqLin (SlabLin.word (b' + 3)) (SlabLin.word (b + 10)),
    SlabAndRow.eqLin (SlabLin.word (b' + 4)) (SlabLin.word (b + 11)),
    SlabAndRow.eqLin (SlabLin.word (b' + 5)) (SlabLin.word (b + 12)),
    SlabAndRow.eqLin (SlabLin.word (b' + 6)) (SlabLin.word (b + 13)),
    SlabAndRow.eqLin (SlabLin.word (b' + 16)) (SlabLin.word (b + 19)),
    SlabAndRow.eqLin (SlabLin.word (b' + 20)) (SlabLin.word (b + 20)),
    SlabAndRow.eqLin (SlabLin.word (b' + 14)) (SlabLin.word (b + 14)) ]

/-- All `22 + 3 + 975 + 10 = 1010` rows of receipt block `k`. -/
def blockRows (k : Nat) : List SlabAndRow :=
  slotRows (blkBase k) ++ opaqueCanonRows k ++
    emitTurboShake12ThreeBlock (blkBase k + 88) (msgWordsB0 k) (msgWordsB1 k) (msgWordsB2 k)
      receiptDomain ++
    linkRows k

/-- The 26 public words: previous root(4) + lastNullifier(7) + net(1); next root(4) +
lastNullifier(7) + net(1); asset(1); anchorEra(1). -/
def pubWords (n : Nat) : List Nat :=
  let b0 := blkBase 0
  let bn := blkBase n
  [0, 1, 2, 3,
    b0 + 0, b0 + 1, b0 + 2, b0 + 3, b0 + 4, b0 + 5, b0 + 6,
    b0 + 16,
    rootWord n 0, rootWord n 1, rootWord n 2, rootWord n 3,
    bn + 0, bn + 1, bn + 2, bn + 3, bn + 4, bn + 5, bn + 6,
    bn + 16,
    b0 + 20, b0 + 14]

/-- **The 400-bit `Digest50` receipt-batch step circuit** for `numReceipts` receipts. -/
def sheetpanReceiptBatchCircuit (numReceipts : Nat) : SlabCircuit where
  numWords := 68 + blockStride * numReceipts
  pubIoWords := pubWords numReceipts
  andRows := hiZero16Row (blkBase 0 + 6) :: (List.range numReceipts).flatMap blockRows

/-! ## What the batch rows mean on a trace -/

def OpaqueCanonTrace (w : Nat → BitVec 64) (k : Nat) : Prop :=
  (w (blkBase k + 71)).toNat < 2 ^ 16 ∧
  (w (blkBase k + 79)).toNat < 2 ^ 16 ∧
  (w (blkBase k + 86)).toNat < 2 ^ 16

theorem opaqueCanonRows_sat_iff (w : Nat → BitVec 64) (k : Nat) :
    (∀ r ∈ opaqueCanonRows k, r.Sat w) ↔ OpaqueCanonTrace w k := by
  unfold opaqueCanonRows OpaqueCanonTrace
  simp only [forall_mem_cons', List.not_mem_nil, false_implies, implies_true, and_true,
    hiZero16Row_sat_iff]

def LinkTrace (w : Nat → BitVec 64) (k : Nat) : Prop :=
  w (blkBase (k + 1) + 0) = w (blkBase k + 7) ∧
  w (blkBase (k + 1) + 1) = w (blkBase k + 8) ∧
  w (blkBase (k + 1) + 2) = w (blkBase k + 9) ∧
  w (blkBase (k + 1) + 3) = w (blkBase k + 10) ∧
  w (blkBase (k + 1) + 4) = w (blkBase k + 11) ∧
  w (blkBase (k + 1) + 5) = w (blkBase k + 12) ∧
  w (blkBase (k + 1) + 6) = w (blkBase k + 13) ∧
  w (blkBase (k + 1) + 16) = w (blkBase k + 19) ∧
  w (blkBase (k + 1) + 20) = w (blkBase k + 20) ∧
  w (blkBase (k + 1) + 14) = w (blkBase k + 14)

theorem linkRows_sat_iff (w : Nat → BitVec 64) (k : Nat) :
    (∀ r ∈ linkRows k, r.Sat w) ↔ LinkTrace w k := by
  unfold linkRows LinkTrace
  simp only [forall_mem_cons', List.not_mem_nil, false_implies, implies_true, and_true,
    eqLin_sat_iff, eval_word]

/-- What the rows of receipt block `k` say about the trace. -/
def BlockTrace (w : Nat → BitVec 64) (k : Nat) : Prop :=
  SlotTraceAt (blkBase k) w ∧
  OpaqueCanonTrace w k ∧
  ThreeBlockTrace (blkBase k + 88) (msgWordsB0 k) (msgWordsB1 k) (msgWordsB2 k) receiptDomain w ∧
  LinkTrace w k

theorem blockRows_sat_iff (w : Nat → BitVec 64) (k : Nat) :
    (∀ r ∈ blockRows k, r.Sat w) ↔ BlockTrace w k := by
  unfold blockRows BlockTrace
  simp only [forall_mem_append', slotRows_sat_iff, opaqueCanonRows_sat_iff, linkRows_sat_iff,
    threeBlock_sat_iff (blkBase k + 88) (msgWordsB0 k) (msgWordsB1 k) (msgWordsB2 k) receiptDomain rfl rfl rfl]
  constructor
  · rintro ⟨⟨⟨s, o⟩, sp⟩, l⟩; exact ⟨s, o, sp, l⟩
  · rintro ⟨s, o, sp, l⟩; exact ⟨⟨⟨s, o⟩, sp⟩, l⟩

theorem forall_mem_flatMap_range {β : Type} {p : β → Prop} (f : Nat → List β) (n : Nat) :
    (∀ x ∈ (List.range n).flatMap f, p x) ↔ ∀ k, k < n → ∀ x ∈ f k, p x := by
  constructor
  · intro h k hk x hx
    exact h x (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, hx⟩)
  · intro h x hx
    obtain ⟨k, hk, hx⟩ := List.mem_flatMap.1 hx
    exact h k (List.mem_range.1 hk) x hx

/-- What all the rows of `sheetpanReceiptBatchCircuit n` say about a trace. -/
def BatchTrace (n : Nat) (w : Nat → BitVec 64) : Prop :=
  (w (blkBase 0 + 6)).toNat < 2 ^ 16 ∧ ∀ k, k < n → BlockTrace w k

/-- **The circuit holds exactly on a trace meeting `BatchTrace` whose 26 statement words
are the public statement.** -/
theorem sheetpanReceiptBatchCircuit_sat_iff (n : Nat) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) :
    (sheetpanReceiptBatchCircuit n).Sat pubIo w ↔
      pubIo = (pubWords n).map w ∧ BatchTrace n w := by
  rw [sat_iff_pubIo]
  show (pubIo = (pubWords n).map w ∧
      (∀ r ∈ hiZero16Row (blkBase 0 + 6) :: (List.range n).flatMap blockRows, r.Sat w) ∧
      (∀ r ∈ ([] : List SlabMul64Row), r.Sat w) ∧
      (∀ rd ∈ ([] : List ShoutReadRow), rd.Sat [] w)) ↔ _
  rw [forall_mem_cons', hiZero16Row_sat_iff, forall_mem_flatMap_range]
  unfold BatchTrace
  constructor
  · rintro ⟨hio, ⟨hc0, hr⟩, _, _⟩
    exact ⟨hio, hc0, fun k hk => (blockRows_sat_iff w k).1 (hr k hk)⟩
  · rintro ⟨hio, hc0, hr⟩
    exact ⟨hio, ⟨hc0, fun k hk => (blockRows_sat_iff w k).2 (hr k hk)⟩,
      fun r hr' => (by cases hr'), fun rd hrd => (by cases hrd)⟩

/-! ## Reading 400-bit receipts off a trace -/

/-- Receipt `k` of a trace (block `k`). -/
def receiptAt (w : Nat → BitVec 64) (k : Nat) : BushelReceipt :=
  let b := blkBase k
  ⟨w (b + 64), digestAt w (b + 65), w (b + 72), digestAt w (b + 73), digestAt w (b + 80),
    digestAt w (b + 7), w (b + 20), w (b + 17), w (b + 18), w (b + 15), w (b + 87)⟩

/-- The chain state after `k` receipts. -/
def receiptStateAt (w : Nat → BitVec 64) (k : Nat) : ReceiptChainState :=
  ⟨[w (rootWord k 0), w (rootWord k 1), w (rootWord k 2), w (rootWord k 3)],
    digestAt w (blkBase k), w (blkBase k + 16)⟩

/-- The first `n` receipts of a trace. -/
def receiptsOf (w : Nat → BitVec 64) (n : Nat) : List BushelReceipt :=
  (List.range n).map (receiptAt w)

theorem receiptsOf_length (w : Nat → BitVec 64) (n : Nat) : (receiptsOf w n).length = n := by
  unfold receiptsOf
  rw [List.length_map, List.length_range]

theorem list4_ext {α : Type} {a b c d a' b' c' d' : α} (h0 : a = a') (h1 : b = b')
    (h2 : c = c') (h3 : d = d') : [a, b, c, d] = [a', b', c', d'] := by
  subst h0 h1 h2 h3; rfl

theorem chainState_ext {r r' : List (BitVec 64)} {x x' : Dsig.Digest50} {y y' : BitVec 64}
    (hr : r = r') (hx : x = x') (hy : y = y') :
    ReceiptChainState.mk r x y = ReceiptChainState.mk r' x' y' := by
  subst hr hx hy; rfl

/-- One block's rows give the slot checks and the next chain state. -/
theorem blockTrace_step (w : Nat → BitVec 64) (k : Nat) (h : BlockTrace w k) :
    SlotOk (fun i => w (blkBase k + i)) ∧
      receiptStateAt w (k + 1) =
        ⟨chainDigest (receiptStateAt w k).root (receiptAt w k) (w (blkBase k + 19)),
          (receiptAt w k).nullifier, w (blkBase k + 19)⟩ := by
  obtain ⟨hslot, ⟨hvkC, hpreC, hpostC⟩, hsponge, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl16, _, _⟩ := h
  have hnfC : (w (blkBase k + 13)).toNat < 2 ^ 16 := hslot.2.1
  refine ⟨slotTraceAt_slotOk hslot, ?_⟩
  have hb0 : (msgWordsB0 k).map w =
      receiptBlock0 (receiptStateAt w k).root (receiptAt w k) (w (blkBase k + 19)) := by
    unfold msgWordsB0 receiptBlock0 receiptStateAt receiptAt
    dsimp only
    rw [digestAt_toWords_of_canon hnfC]
    rfl
  have hb1 : (msgWordsB1 k).map w = receiptBlock1 (receiptAt w k) := by
    unfold msgWordsB1 receiptBlock1 receiptAt
    dsimp only
    rw [digestAt_toWords_of_canon hvkC, digestAt_toWords_of_canon hpreC,
      digestAt_toWords_of_canon hpostC]
    rfl
  have hb2 : (msgWordsB2 k).map w = receiptBlock2 (receiptAt w k) := by
    unfold msgWordsB2 receiptBlock2 receiptAt
    dsimp only
    rw [digestAt_toWords_of_canon hpostC]
    rfl
  have e0 := threeBlockTrace_out hsponge 0 (by decide) (rootWord (k + 1) 0)
    (by show blkBase k + 1038 + 0 = blkBase k + 88 + 950 + 0; omega)
  have e1 := threeBlockTrace_out hsponge 1 (by decide) (rootWord (k + 1) 1)
    (by show blkBase k + 1038 + 1 = blkBase k + 88 + 950 + 1; omega)
  have e2 := threeBlockTrace_out hsponge 2 (by decide) (rootWord (k + 1) 2)
    (by show blkBase k + 1038 + 2 = blkBase k + 88 + 950 + 2; omega)
  have e3 := threeBlockTrace_out hsponge 3 (by decide) (rootWord (k + 1) 3)
    (by show blkBase k + 1038 + 3 = blkBase k + 88 + 950 + 3; omega)
  rw [hb0, hb1, hb2] at e0 e1 e2 e3
  have hnfEq : digestAt w (blkBase (k + 1)) = (receiptAt w k).nullifier := by
    unfold receiptAt
    dsimp only
    exact digestAt_ext hl0 hl1 hl2 hl3 hl4 hl5 hl6
  exact chainState_ext (list4_ext e0 e1 e2 e3) hnfEq hl16

/-- Every slot carries the anchor era of word `18` (`blkBase 0 + 14`), the asset of word `24`
(`blkBase 0 + 20`), and a canonical `lastNullifier` limb 6 (`< 2^16`). -/
theorem batchTrace_const (n : Nat) (w : Nat → BitVec 64) (h : BatchTrace n w) :
    ∀ k, k ≤ n →
      w (blkBase k + 14) = w (blkBase 0 + 14) ∧
      w (blkBase k + 20) = w (blkBase 0 + 20) ∧
      (w (blkBase k + 6)).toNat < 2 ^ 16
  | 0, _ => ⟨rfl, rfl, h.1⟩
  | k + 1, hk => by
    obtain ⟨h14, h20, _⟩ := batchTrace_const n w h k (by omega)
    obtain ⟨hslot, _, _, _, _, _, _, _, _, hl6, _, l20, l14⟩ := h.2 k (by omega)
    exact ⟨l14.trans h14, l20.trans h20, by rw [hl6]; exact hslot.2.1⟩

theorem batchTrace_stepOk (n : Nat) (w : Nat → BitVec 64) (h : BatchTrace n w) :
    ReceiptStepOk (w (blkBase 0 + 20)) (w (blkBase 0 + 14))
      (receiptStateAt w 0) (receiptStateAt w n) (receiptsOf w n) := by
  have hc := batchTrace_const n w h
  refine slotChain_stepOk (w (blkBase 0 + 20)) (w (blkBase 0 + 14)) n
    (fun k i => w (blkBase k + i)) (receiptAt w) (receiptStateAt w) ?_ ?_ ?_
  · intro k hk
    exact (blockTrace_step w k (h.2 k hk)).1
  · intro k hk
    obtain ⟨h14, h20, _⟩ := hc k (by omega)
    refine ⟨?_, ?_, h14, rfl, rfl, rfl, rfl, rfl, h20⟩
    · unfold receiptStateAt; unfold digestAt; dsimp only; simp only [Nat.zero_add, Nat.add_zero]
    · unfold receiptAt; unfold digestAt; dsimp only
  · intro k hk
    exact (blockTrace_step w k (h.2 k hk)).2

/-- The 26 public words of a 400-bit receipt step. -/
def stmtWords (prev post : ReceiptChainState) (asset anchorEra : BitVec 64) :
    List (BitVec 64) :=
  prev.root ++ prev.lastNullifier.toWords ++ [prev.net] ++
    post.root ++ post.lastNullifier.toWords ++ [post.net, asset, anchorEra]

/-- **Soundness of the 400-bit `Digest50` receipt-batch step circuit.** A satisfying trace carries
`n` receipts with canonical 400-bit digests that form a valid, strictly ascending,
deadline-respecting, value-conserving batch from `prev` to `post`. -/
theorem sheetpanReceiptBatchCircuit_sound (n : Nat) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (h : (sheetpanReceiptBatchCircuit n).Sat pubIo w) :
    pubIo = stmtWords (receiptStateAt w 0) (receiptStateAt w n)
        (w (blkBase 0 + 20)) (w (blkBase 0 + 14)) ∧
      (receiptsOf w n).length = n ∧
      ReceiptStepOk (w (blkBase 0 + 20)) (w (blkBase 0 + 14))
        (receiptStateAt w 0) (receiptStateAt w n) (receiptsOf w n) := by
  obtain ⟨hio, htrace⟩ := (sheetpanReceiptBatchCircuit_sat_iff n pubIo w).1 h
  have hc0 : (w (blkBase 0 + 6)).toNat < 2 ^ 16 := htrace.1
  have hcn : (w (blkBase n + 6)).toNat < 2 ^ 16 := (batchTrace_const n w htrace n (Nat.le_refl n)).2.2
  refine ⟨?_, receiptsOf_length w n, batchTrace_stepOk n w htrace⟩
  rw [hio]
  unfold pubWords stmtWords receiptStateAt
  dsimp only
  rw [digestAt_toWords_of_canon hc0, digestAt_toWords_of_canon hcn]
  rfl

/-- The public statement and step relation alone, with the trace hidden. -/
theorem sheetpanReceiptBatchCircuit_sound_exists (n : Nat) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (h : (sheetpanReceiptBatchCircuit n).Sat pubIo w) :
    ∃ (prev post : ReceiptChainState) (asset anchorEra : BitVec 64) (rs : List BushelReceipt),
      pubIo = stmtWords prev post asset anchorEra ∧ rs.length = n ∧
        ReceiptStepOk asset anchorEra prev post rs :=
  ⟨_, _, _, _, _, sheetpanReceiptBatchCircuit_sound n pubIo w h⟩

/-! ## Well-formedness -/

theorem rootWord_lt {k j n : Nat} (hk : k ≤ n) (hj : j < 4) :
    rootWord k j < 68 + blockStride * n := by
  cases k with
  | zero => show j < 68 + blockStride * n; unfold blockStride; omega
  | succ k => show blkBase k + 1038 + j < 68 + blockStride * n; unfold blkBase blockStride; omega

theorem linkRows_bounded {k n : Nat} (hk : k < n) :
    ∀ r ∈ linkRows k, r.Bounded (68 + blockStride * n) := by
  unfold linkRows blkBase blockStride
  simp only [forall_mem_cons', List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨eqLin_bounded (bounded_word (by omega)) (bounded_word (by omega)),
    eqLin_bounded (bounded_word (by omega)) (bounded_word (by omega)),
    eqLin_bounded (bounded_word (by omega)) (bounded_word (by omega)),
    eqLin_bounded (bounded_word (by omega)) (bounded_word (by omega)),
    eqLin_bounded (bounded_word (by omega)) (bounded_word (by omega)),
    eqLin_bounded (bounded_word (by omega)) (bounded_word (by omega)),
    eqLin_bounded (bounded_word (by omega)) (bounded_word (by omega)),
    eqLin_bounded (bounded_word (by omega)) (bounded_word (by omega)),
    eqLin_bounded (bounded_word (by omega)) (bounded_word (by omega)),
    eqLin_bounded (bounded_word (by omega)) (bounded_word (by omega))⟩

theorem opaqueCanonRows_bounded {k n : Nat} (hk : k < n) :
    ∀ r ∈ opaqueCanonRows k, r.Bounded (68 + blockStride * n) := by
  unfold opaqueCanonRows blkBase blockStride
  simp only [forall_mem_cons', List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨hiZero16Row_bounded (by omega), hiZero16Row_bounded (by omega), hiZero16Row_bounded (by omega)⟩

theorem blockRows_bounded {k n : Nat} (hk : k < n) :
    ∀ r ∈ blockRows k, r.Bounded (68 + blockStride * n) := by
  unfold blockRows
  simp only [forall_mem_append']
  refine ⟨⟨⟨slotRows_bounded (by unfold blkBase blockStride; omega),
      opaqueCanonRows_bounded hk⟩,
    emitTurboShake12ThreeBlock_bounded (by unfold blkBase blockStride; omega) ?_ ?_ ?_⟩,
    linkRows_bounded hk⟩
  · intro i hi
    have r0 := rootWord_lt (k := k) (j := 0) (n := n) (by omega) (by decide)
    have r1 := rootWord_lt (k := k) (j := 1) (n := n) (by omega) (by decide)
    have r2 := rootWord_lt (k := k) (j := 2) (n := n) (by omega) (by decide)
    have r3 := rootWord_lt (k := k) (j := 3) (n := n) (by omega) (by decide)
    simp only [msgWordsB0, List.mem_cons, List.not_mem_nil, or_false] at hi
    unfold blkBase blockStride at *
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro i hi
    simp only [msgWordsB1, List.mem_cons, List.not_mem_nil, or_false] at hi
    unfold blkBase blockStride at *
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro i hi
    simp only [msgWordsB2, List.mem_cons, List.not_mem_nil, or_false] at hi
    unfold blkBase blockStride at *
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem sheetpanReceiptBatchCircuit_wf (n : Nat) : (sheetpanReceiptBatchCircuit n).WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro idx hidx
    show idx < 68 + blockStride * n
    have hidx' : idx ∈ pubWords n := hidx
    have r0 := rootWord_lt (k := n) (j := 0) (n := n) (Nat.le_refl n) (by decide)
    have r1 := rootWord_lt (k := n) (j := 1) (n := n) (Nat.le_refl n) (by decide)
    have r2 := rootWord_lt (k := n) (j := 2) (n := n) (Nat.le_refl n) (by decide)
    have r3 := rootWord_lt (k := n) (j := 3) (n := n) (Nat.le_refl n) (by decide)
    simp only [pubWords, List.mem_cons, List.not_mem_nil, or_false] at hidx'
    unfold blkBase blockStride at *
    rcases hidx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · show ∀ r ∈ hiZero16Row (blkBase 0 + 6) :: (List.range n).flatMap blockRows,
      r.Bounded (68 + blockStride * n)
    rw [forall_mem_cons', forall_mem_flatMap_range]
    exact ⟨hiZero16Row_bounded (by unfold blkBase blockStride; omega), fun k hk => blockRows_bounded hk⟩
  · intro r hr; cases hr
  · intro t ht; cases ht
  · intro rd hrd; cases hrd

/-! ## The empty batch -/

/-- With no receipts every trace whose initial `lastNullifier` limb 6 is canonical (`< 2^16`)
satisfies the circuit, and its statement has the same chain state on both sides. -/
theorem emptyBatch_sat (w : Nat → BitVec 64) (hc : (w (blkBase 0 + 6)).toNat < 2 ^ 16) :
    (sheetpanReceiptBatchCircuit 0).Sat
      (stmtWords (receiptStateAt w 0) (receiptStateAt w 0)
        (w (blkBase 0 + 20)) (w (blkBase 0 + 14))) w := by
  rw [sheetpanReceiptBatchCircuit_sat_iff]
  refine ⟨?_, hc, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  unfold pubWords stmtWords receiptStateAt
  dsimp only
  rw [digestAt_toWords_of_canon hc]
  rfl

/-! ## Pinned descriptors -/

/-- Receipts per step in the pinned batch descriptor. -/
def pinnedBatchSize : Nat := 4

/-- The pinned circuits, by file name. -/
def slbcArtifacts : List (String × ByteArray) :=
  [("sheetpan_receipt_slot.slbc", encodeSlabCircuitSlbc sheetpanReceiptSlotCircuit),
    ("sheetpan_bushel_receipt_step.slbc",
      encodeSlabCircuitSlbc (sheetpanReceiptBatchCircuit pinnedBatchSize))]


/-- Expose the batch recovered from the standalone circuit on the actual
trace. Each next receipt is checked after absorbing the preceding one. -/
theorem receiptBatch_of_circuit {n : Nat} {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (h : (sheetpanReceiptBatchCircuit n).Sat pubIo w) :
    ReceiptBatchOk (w (blkBase 0 + 20)) (w (blkBase 0 + 14)) (receiptStateAt w 0) (receiptsOf w n) ∧
    (receiptsOf w n).foldl chainAbsorb (receiptStateAt w 0) = receiptStateAt w n :=
  (sheetpanReceiptBatchCircuit_sound n pubIo w h).2.2

theorem receiptCircuit_conservation {n : Nat} {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (h : (sheetpanReceiptBatchCircuit n).Sat pubIo w) :
    (receiptStateAt w 0).net.toNat + receiptSumIn (receiptsOf w n) =
      (receiptStateAt w n).net.toNat + receiptSumOut (receiptsOf w n) := by
  obtain ⟨hb, hf⟩ := receiptBatch_of_circuit h
  have hc := receiptBatchOk_conservation _ _ _ _ hb
  rwa [hf] at hc

end Dsig.Spine.SheetpanReceiptSlabEmit
