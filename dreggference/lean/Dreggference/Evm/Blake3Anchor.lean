-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.AnchorDigest
import Dreggference.Evm.Erc8551Pack

/-!
# The BLAKE3 anchor of a batch, computed by a contract

`batchAnchorDigest program genesis seq root bankHash` is one keyed BLAKE3 compression. `anchorC key` computes it from the
sequence number in `v 1`, the root in `v 2` and the bank hash in `v 3`, for a key that is fixed when the contract is made,
and leaves it in `v 4`. `anchor_wp` is its weakest-precondition rule.

Memory: the state in the words 5 to 20, the message in 21 to 36, the rounds left in 37, the root and the bank hash with the
bytes of each 32-bit lane reversed in 38 and 39, two masks in 40 and 41, and one temporary in 42. Every state and message word
is below `2 ^ 32`. A rotation is one multiplication by `2 ^ 32 + 1`, a shift and a mask.
-/

namespace Dreggference.Evm.Blake3Anchor
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Erc8551.Gate
open Dreggference.Evm.SolanaRecordsWprg
open PanZk.Solana.Blake3 (W8 W16 GOp g gOps perm permute rounds start first8 compress)
open Dsig.Emit.RealCrypto (rotr)
open PanZk.Keccak.Keccak256Slab (bswap64 bswap64_bit)
open PanZk.Passkey.Sha256Slab (u u_bit u32_ext)
open Dreggference.Evm.Erc8551.Verifier (digestWords)
set_option autoImplicit false

variable {ctx : CallContext} {Z : List Nat → World → Prop} {Rv : Prop}

/-! ## Reversing the bytes of the 32-bit lanes of a word -/

def maskA : Nat := 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
def maskB : Nat := 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff

/-- Exchange neighbouring pieces of `n` bits; `m` selects the lower ones. -/
def half (x n m : Nat) : Nat := (x / 2 ^ n &&& m) ||| ((x &&& m) * 2 ^ n % 2 ^ 256)

/-- The bytes of each 32-bit lane in the opposite order. -/
def swp (x : Nat) : Nat := half (half x 8 maskA) 16 maskB

theorem maskA_bit (j : Nat) : maskA.testBit j = decide (j < 256 ∧ j % 16 < 8) := by
  by_cases h : j < 256
  · have : ∀ i : Fin 256, maskA.testBit i.val = decide (i.val < 256 ∧ i.val % 16 < 8) := by decide +kernel
    exact this ⟨j, h⟩
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show maskA < 2 ^ 256 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [h]

theorem maskB_bit (j : Nat) : maskB.testBit j = decide (j < 256 ∧ j % 32 < 16) := by
  by_cases h : j < 256
  · have : ∀ i : Fin 256, maskB.testBit i.val = decide (i.val < 256 ∧ i.val % 32 < 16) := by decide +kernel
    exact this ⟨j, h⟩
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show maskB < 2 ^ 256 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [h]

theorem halfA_bit (x j : Nat) : (half x 8 maskA).testBit j =
    if j < 256 then (if j % 16 < 8 then x.testBit (j + 8) else x.testBit (j - 8)) else false := by
  rw [half, Nat.testBit_or, Nat.testBit_and, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_and,
    maskA_bit, maskA_bit]
  by_cases h : j < 256
  · by_cases k : j % 16 < 8
    · have : ¬ (8 ≤ j ∧ (j - 8 < 256 ∧ (j - 8) % 16 < 8)) := by omega
      by_cases h8 : 8 ≤ j
      · have : ¬ (j - 8) % 16 < 8 := by omega
        simp [h, k, this]
      · simp [h, k, h8]
    · have h8 : 8 ≤ j := by omega
      have a : j - 8 < 256 := by omega
      have b : (j - 8) % 16 < 8 := by omega
      simp [h, k, h8, a, b]
  · simp [h]

theorem halfB_bit (x j : Nat) : (half x 16 maskB).testBit j =
    if j < 256 then (if j % 32 < 16 then x.testBit (j + 16) else x.testBit (j - 16)) else false := by
  rw [half, Nat.testBit_or, Nat.testBit_and, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_and,
    maskB_bit, maskB_bit]
  by_cases h : j < 256
  · by_cases k : j % 32 < 16
    · by_cases h8 : 16 ≤ j
      · have : ¬ (j - 16) % 32 < 16 := by omega
        simp [h, k, this]
      · simp [h, k, h8]
    · have h8 : 16 ≤ j := by omega
      have a : j - 16 < 256 := by omega
      have b : (j - 16) % 32 < 16 := by omega
      simp [h, k, h8, a, b]
  · simp [h]

theorem swp_bit (x : Nat) {j : Nat} (h : j < 256) : (swp x).testBit j = x.testBit (j / 32 * 32 + 8 * (3 - j % 32 / 8) + j % 8) := by
  rw [swp, halfB_bit, halfA_bit, halfA_bit]
  repeat' split
  all_goals first | (exfalso; omega) | (congr 1; omega)

theorem swp_high (x : Nat) {j : Nat} (h : 256 ≤ j) : (swp x).testBit j = false := by
  rw [swp, halfB_bit]; simp [Nat.not_lt.mpr h]

theorem swp_lt (x : Nat) : swp x < 2 ^ 256 := Nat.lt_pow_two_of_testBit _ fun _ h => swp_high x h

theorem swp_swp {x : Nat} (hx : x < 2 ^ 256) : swp (swp x) = x := by
  apply Nat.eq_of_testBit_eq; intro j
  by_cases h : j < 256
  · rw [swp_bit _ h, swp_bit _ (by omega)]; congr 1; omega
  · rw [swp_high _ (by omega), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- The 32-bit word `k` that BLAKE3 reads from the 32 bytes of `x`. -/
def wordOf (x k : Nat) : UInt32 := if k % 2 = 0 then lo32 (u256Limb x (k / 2)) else hi32 (u256Limb x (k / 2))

theorem limb_bit (x : Nat) {q i : Nat} (hq : q < 4) (hi : i < 64) :
    (u256Limb x q).getLsbD i = x.testBit (64 * (3 - q) + 8 * (7 - i / 8) + i % 8) := by
  have k : 8 * (7 - i / 8) + i % 8 < 64 := by omega
  have c : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases c with rfl | rfl | rfl | rfl
  all_goals
    simp only [u256Limb]
    rw [bswap64_bit _ _ hi, BitVec.getLsbD_ofNat, decide_eq_true k, Bool.true_and]
    try rw [Nat.testBit_div_two_pow]
    congr 1; omega

theorem toNat_bit (w : UInt32) (j : Nat) : w.toNat.testBit j = w.toBitVec.getLsbD j := rfl

theorem swp_word (x : Nat) {k : Nat} (hk : k < 8) : swp x / 2 ^ (224 - 32 * k) % 2 ^ 32 = (wordOf x k).toNat := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, toNat_bit]
  by_cases h : j < 32
  · rw [decide_eq_true h, Bool.true_and, swp_bit _ (by omega), wordOf]
    split
    · rw [lo32, u_bit _ _ h, limb_bit _ (by omega) (by omega)]; congr 1; omega
    · rw [hi32, u_bit _ _ h, BitVec.getLsbD_ushiftRight, limb_bit _ (by omega) (by omega)]; congr 1; omega
  · rw [decide_eq_false h, Bool.false_and, BitVec.getLsbD_of_ge _ _ (by omega)]

theorem batchMsgWords_get (r b : Nat) : ∀ i : Fin 16, (batchMsgWords r b)[i.val] = wordOf (if i.val < 8 then r else b) (i.val % 8) := by
  intro ⟨i, hi⟩
  have c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [batchMsgWords, wordOf]

theorem lo32_packPair (a b : UInt32) : lo32 (packPair a b) = a := by
  apply u32_ext; intro j h
  rw [lo32, u_bit _ _ h, packPair, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, toNat_bit]
  simp [h, show j < 64 by omega]

theorem hi32_packPair (a b : UInt32) : hi32 (packPair a b) = b := by
  apply u32_ext; intro j h
  rw [hi32, u_bit _ _ h, BitVec.getLsbD_ushiftRight, packPair, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
    toNat_bit, toNat_bit, BitVec.getLsbD_of_ge a.toBitVec _ (by omega), show 32 + j - 32 = j by omega]
  simp [show 32 + j < 64 by omega, show j < 64 by omega]

/-- Eight 32-bit words in one, the first on top. -/
def join (d : W8) : Nat :=
  ((((((d[0].toNat * 2 ^ 32 + d[1].toNat) * 2 ^ 32 + d[2].toNat) * 2 ^ 32 + d[3].toNat) * 2 ^ 32 + d[4].toNat) * 2 ^ 32 +
    d[5].toNat) * 2 ^ 32 + d[6].toNat) * 2 ^ 32 + d[7].toNat

theorem swp_join (d : W8) : swp (join d) = anchorNatOfW8 d := by
  have h0 := d[0].toNat_lt; have h1 := d[1].toNat_lt; have h2 := d[2].toNat_lt; have h3 := d[3].toNat_lt
  have h4 := d[4].toNat_lt; have h5 := d[5].toNat_lt; have h6 := d[6].toNat_lt; have h7 := d[7].toNat_lt
  have lt : join d < 2 ^ 256 := by unfold join; omega
  have w : ∀ k, k < 8 → (wordOf (swp (join d)) k).toNat = join d / 2 ^ (224 - 32 * k) % 2 ^ 32 := fun k hk => by
    rw [← swp_word _ hk, swp_swp lt]
  have w0 : lo32 (u256Limb (swp (join d)) 0) = d[0] := UInt32.toNat_inj.1 ((w 0 (by decide)).trans (by unfold join; omega))
  have w1 : hi32 (u256Limb (swp (join d)) 0) = d[1] := UInt32.toNat_inj.1 ((w 1 (by decide)).trans (by unfold join; omega))
  have w2 : lo32 (u256Limb (swp (join d)) 1) = d[2] := UInt32.toNat_inj.1 ((w 2 (by decide)).trans (by unfold join; omega))
  have w3 : hi32 (u256Limb (swp (join d)) 1) = d[3] := UInt32.toNat_inj.1 ((w 3 (by decide)).trans (by unfold join; omega))
  have w4 : lo32 (u256Limb (swp (join d)) 2) = d[4] := UInt32.toNat_inj.1 ((w 4 (by decide)).trans (by unfold join; omega))
  have w5 : hi32 (u256Limb (swp (join d)) 2) = d[5] := UInt32.toNat_inj.1 ((w 5 (by decide)).trans (by unfold join; omega))
  have w6 : lo32 (u256Limb (swp (join d)) 3) = d[6] := UInt32.toNat_inj.1 ((w 6 (by decide)).trans (by unfold join; omega))
  have w7 : hi32 (u256Limb (swp (join d)) 3) = d[7] := UInt32.toNat_inj.1 ((w 7 (by decide)).trans (by unfold join; omega))
  apply digestWords_inj (swp_lt _) (anchorNatOfW8_lt _)
  rw [digestWords_eq_limbs, digestWords_anchorNatOfW8]
  simp only [packW8]
  rw [lo32_hi32_inj (w0.trans (lo32_packPair d[0] d[1]).symm) (w1.trans (hi32_packPair d[0] d[1]).symm),
    lo32_hi32_inj (w2.trans (lo32_packPair d[2] d[3]).symm) (w3.trans (hi32_packPair d[2] d[3]).symm),
    lo32_hi32_inj (w4.trans (lo32_packPair d[4] d[5]).symm) (w5.trans (hi32_packPair d[4] d[5]).symm),
    lo32_hi32_inj (w6.trans (lo32_packPair d[6] d[7]).symm) (w7.trans (hi32_packPair d[6] d[7]).symm)]

/-! ## Expressions -/

/-- The word of the state, and of the message. -/
def sv (i : Fin 16) : Fin 48 := ⟨5 + i.val, by omega⟩
def mv (i : Fin 16) : Fin 48 := ⟨21 + i.val, by omega⟩

def lo (e : Exp) : Exp := band e (.lit (2 ^ 32 - 1))
def bx (a b : Exp) : Exp := .bin .xor a b
/-- A 32-bit word rotated right by `n`. -/
def rot (e : Exp) (n : Nat) : Exp := field (e * .lit (2 ^ 32 + 1)) n 32

section
variable {σ : St}

theorem ev_lo (e : Exp) (σ : St) : (lo e).ev ctx σ = e.ev ctx σ % 2 ^ 32 := by
  show e.ev ctx σ &&& ((2 ^ 32 - 1) % 2 ^ 256) = _
  rw [Nat.mod_eq_of_lt (by decide)]; exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem add2_ev {i j : Fin 48} {A B : UInt32} (hi : σ.v i = A.toNat) (hj : σ.v j = B.toNat) :
    (lo (v i + v j)).ev ctx σ = (A + B).toNat := by
  have a := A.toNat_lt; have b := B.toNat_lt
  rw [ev_lo, ev_add, ev_v, ev_v, hi, hj, UInt32.toNat_add]; omega

theorem add3_ev {i j k : Fin 48} {A B C : UInt32} (hi : σ.v i = A.toNat) (hj : σ.v j = B.toNat) (hk : σ.v k = C.toNat) :
    (lo (v i + v j + v k)).ev ctx σ = (A + B + C).toNat := by
  have a := A.toNat_lt; have b := B.toNat_lt; have c := C.toNat_lt
  rw [ev_lo, ev_add, ev_add, ev_v, ev_v, ev_v, hi, hj, hk, UInt32.toNat_add, UInt32.toNat_add]; omega

theorem or_split (x : Nat) {n : Nat} (hx : x < 2 ^ 32) (hn : n ≤ 32) :
    (x >>> n) ||| (x <<< (32 - n) % 2 ^ 32) = 2 ^ (32 - n) * (x % 2 ^ n) + x / 2 ^ n := by
  have p : (2 : Nat) ^ 32 = 2 ^ n * 2 ^ (32 - n) := by rw [← Nat.pow_add]; congr 1; omega
  have l : x / 2 ^ n < 2 ^ (32 - n) := Nat.div_lt_of_lt_mul (by rw [← p]; exact hx)
  rw [Nat.two_pow_add_eq_or_of_lt l, Nat.or_comm, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, p, Nat.mul_mod_mul_right, Nat.mul_comm]

/-- The four rotations of BLAKE3. -/
def Rot (n : Nat) (r : UInt32) : Prop :=
  (n = 16 ∨ n = 12 ∨ n = 8 ∨ n = 7) ∧ r.toNat % 32 = n ∧ (32 - r).toNat % 32 = 32 - n
instance (n : Nat) (r : UInt32) : Decidable (Rot n r) := inferInstanceAs (Decidable (_ ∧ _))

theorem rotr_toNat (w : UInt32) {n : Nat} {r : UInt32} (h : Rot n r) :
    w.toNat * (2 ^ 32 + 1) % 2 ^ 256 / 2 ^ n % 2 ^ 32 = (rotr w r).toNat := by
  have lt := w.toNat_lt
  obtain ⟨hn, h1, h2⟩ := h
  rw [rotr, UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft, h1, h2, or_split _ lt (by omega)]
  generalize w.toNat = x at lt
  rw [Nat.mod_eq_of_lt (a := x * (2 ^ 32 + 1)) (b := 2 ^ 256) (by omega)]
  have e : x * (2 ^ 32 + 1) / 2 ^ n = 2 ^ (32 - n) * x + x / 2 ^ n := by
    have p : (2 : Nat) ^ 32 = 2 ^ n * 2 ^ (32 - n) := by rw [← Nat.pow_add]; congr 1; omega
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm x, p, Nat.mul_assoc, Nat.mul_add_div (Nat.two_pow_pos n)]
  rw [e]
  rcases hn with rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceSub] at lt ⊢ <;> omega

theorem rot_ev {i j : Fin 48} {A B : UInt32} {n : Nat} {r : UInt32} (h : Rot n r) (hi : σ.v i = A.toNat) (hj : σ.v j = B.toNat) :
    (rot (bx (v i) (v j)) n).ev ctx σ = (rotr (A ^^^ B) r).toNat := by
  have hn := h.1
  have e : (bx (v i) (v j) * .lit (2 ^ 32 + 1) : Exp).ev ctx σ = (A ^^^ B).toNat * (2 ^ 32 + 1) % 2 ^ 256 := by
    show (σ.v i ^^^ σ.v j) * ((2 ^ 32 + 1) % 2 ^ 256) % 2 ^ 256 = _
    rw [hi, hj, UInt32.toNat_xor, Nat.mod_eq_of_lt (a := 2 ^ 32 + 1) (by decide)]
  rw [rot, ev_field _ _ (by omega) (by omega), e, rotr_toNat _ h]

end

/-! ## One quarter round -/

abbrev Ne4 (o : GOp) : Prop := o.a ≠ o.b ∧ o.a ≠ o.c ∧ o.a ≠ o.d ∧ o.b ≠ o.c ∧ o.b ≠ o.d ∧ o.c ≠ o.d

/-- One `G`, then `d`. -/
def gC (o : GOp) (d : Cmd) : Cmd :=
  .seq (.set (sv o.a) (lo (v (sv o.a) + v (sv o.b) + v (mv o.x)))) <|
  .seq (.set (sv o.d) (rot (bx (v (sv o.d)) (v (sv o.a))) 16)) <|
  .seq (.set (sv o.c) (lo (v (sv o.c) + v (sv o.d)))) <|
  .seq (.set (sv o.b) (rot (bx (v (sv o.b)) (v (sv o.c))) 12)) <|
  .seq (.set (sv o.a) (lo (v (sv o.a) + v (sv o.b) + v (mv o.y)))) <|
  .seq (.set (sv o.d) (rot (bx (v (sv o.d)) (v (sv o.a))) 8)) <|
  .seq (.set (sv o.c) (lo (v (sv o.c) + v (sv o.d)))) <|
  .seq (.set (sv o.b) (rot (bx (v (sv o.b)) (v (sv o.c))) 7)) d

theorem set_same (σ : St) (i : Fin 48) (x : Nat) : (σ.set i x).v i = x := by simp
theorem set_ne (σ : St) {i j : Fin 48} (x : Nat) (h : j ≠ i) : (σ.set i x).v j = σ.v j := by simp [h]
theorem sv_ne {i j : Fin 16} (h : i ≠ j) : sv i ≠ sv j := fun e => h (Fin.ext (by have := congrArg Fin.val e; simp only [sv] at this; omega))
theorem mv_ne {i j : Fin 16} (h : i ≠ j) : mv i ≠ mv j := fun e => h (Fin.ext (by have := congrArg Fin.val e; simp only [mv] at this; omega))
theorem mv_sv (i j : Fin 16) : mv i ≠ sv j := fun e => by have := congrArg Fin.val e; simp only [sv, mv] at this; omega

/-- The memory holds the state `s` and the message `m`. -/
structure At (σ : St) (s m : W16) : Prop where
  st : ∀ i : Fin 16, σ.v (sv i) = s[i.val].toNat
  ms : ∀ i : Fin 16, σ.v (mv i) = m[i.val].toNat

/-- The words that the rounds leave alone. -/
def Kept (j : Fin 48) : Prop := j.val < 4 ∨ j.val = 40 ∨ j.val = 41

/-- What a round leaves alone. -/
structure Fr (σ τ : St) : Prop where
  w : τ.w = σ.w
  k : ∀ j : Fin 48, Kept j ∨ j.val = 37 → τ.v j = σ.v j

theorem Fr.refl (σ : St) : Fr σ σ := ⟨rfl, fun _ _ => rfl⟩
theorem Fr.trans {σ τ υ : St} (h : Fr σ τ) (h' : Fr τ υ) : Fr σ υ := ⟨h'.w.trans h.w, fun j hj => (h'.k j hj).trans (h.k j hj)⟩
theorem Fr.put {σ τ : St} (h : Fr σ τ) (i : Fin 16) (n : Nat) : Fr σ (τ.set (sv i) n) :=
  ⟨h.w, fun j hj => (set_ne _ _ fun e => by
    have := congrArg Fin.val e; simp only [sv] at this; unfold Kept at hj; omega).trans (h.k j hj)⟩

/-- The state `s` but for the four words of `o`, which hold `A`, `B`, `C`, `D`. -/
structure Q4 (σ : St) (o : GOp) (s m : W16) (A B C D : UInt32) : Prop where
  a : σ.v (sv o.a) = A.toNat
  b : σ.v (sv o.b) = B.toNat
  c : σ.v (sv o.c) = C.toNat
  d : σ.v (sv o.d) = D.toNat
  r : ∀ i : Fin 16, i ≠ o.a → i ≠ o.b → i ≠ o.c → i ≠ o.d → σ.v (sv i) = s[i.val].toNat
  ms : ∀ i : Fin 16, σ.v (mv i) = m[i.val].toNat

section
variable {σ : St} {o : GOp} {s m : W16} {A B C D : UInt32}

theorem Q4.setA (h : Q4 σ o s m A B C D) (ne : Ne4 o) {X : UInt32} {n : Nat} (hn : n = X.toNat) : Q4 (σ.set (sv o.a) n) o s m X B C D :=
  ⟨(set_same ..).trans hn, (set_ne _ _ (sv_ne ne.1.symm)).trans h.b, (set_ne _ _ (sv_ne ne.2.1.symm)).trans h.c, (set_ne _ _ (sv_ne ne.2.2.1.symm)).trans h.d,
    fun i a b c d => (set_ne _ _ (sv_ne a)).trans (h.r i a b c d), fun i => (set_ne _ _ (mv_sv _ _)).trans (h.ms i)⟩
theorem Q4.setB (h : Q4 σ o s m A B C D) (ne : Ne4 o) {X : UInt32} {n : Nat} (hn : n = X.toNat) : Q4 (σ.set (sv o.b) n) o s m A X C D :=
  ⟨(set_ne _ _ (sv_ne ne.1)).trans h.a, (set_same ..).trans hn, (set_ne _ _ (sv_ne ne.2.2.2.1.symm)).trans h.c, (set_ne _ _ (sv_ne ne.2.2.2.2.1.symm)).trans h.d,
    fun i a b c d => (set_ne _ _ (sv_ne b)).trans (h.r i a b c d), fun i => (set_ne _ _ (mv_sv _ _)).trans (h.ms i)⟩
theorem Q4.setC (h : Q4 σ o s m A B C D) (ne : Ne4 o) {X : UInt32} {n : Nat} (hn : n = X.toNat) : Q4 (σ.set (sv o.c) n) o s m A B X D :=
  ⟨(set_ne _ _ (sv_ne ne.2.1)).trans h.a, (set_ne _ _ (sv_ne ne.2.2.2.1)).trans h.b, (set_same ..).trans hn, (set_ne _ _ (sv_ne ne.2.2.2.2.2.symm)).trans h.d,
    fun i a b c d => (set_ne _ _ (sv_ne c)).trans (h.r i a b c d), fun i => (set_ne _ _ (mv_sv _ _)).trans (h.ms i)⟩
theorem Q4.setD (h : Q4 σ o s m A B C D) (ne : Ne4 o) {X : UInt32} {n : Nat} (hn : n = X.toNat) : Q4 (σ.set (sv o.d) n) o s m A B C X :=
  ⟨(set_ne _ _ (sv_ne ne.2.2.1)).trans h.a, (set_ne _ _ (sv_ne ne.2.2.2.2.1)).trans h.b, (set_ne _ _ (sv_ne ne.2.2.2.2.2)).trans h.c, (set_same ..).trans hn,
    fun i a b c d => (set_ne _ _ (sv_ne d)).trans (h.r i a b c d), fun i => (set_ne _ _ (mv_sv _ _)).trans (h.ms i)⟩

theorem Q4.at (h : Q4 σ o s m A B C D) :
    At σ ((((s.set o.a.val A o.a.isLt).set o.b.val B o.b.isLt).set o.c.val C o.c.isLt).set o.d.val D o.d.isLt) m := by
  refine ⟨fun i => ?_, h.ms⟩
  rw [Vector.getElem_set, Vector.getElem_set, Vector.getElem_set, Vector.getElem_set]
  by_cases hd : o.d.val = i.val
  · rw [← Fin.ext hd, h.d]; simp
  by_cases hc : o.c.val = i.val
  · have e : o.c = i := Fin.ext hc
    subst e; rw [h.c]; simp [hd]
  by_cases hb : o.b.val = i.val
  · have e : o.b = i := Fin.ext hb
    subst e; rw [h.b]; simp [hd, hc]
  by_cases ha : o.a.val = i.val
  · have e : o.a = i := Fin.ext ha
    subst e; rw [h.a]; simp [hd, hc, hb]
  · rw [h.r i (fun e => ha (e ▸ rfl)) (fun e => hb (e ▸ rfl)) (fun e => hc (e ▸ rfl)) (fun e => hd (e ▸ rfl))]; simp [hd, hc, hb, ha]

theorem gC_wp {d : Cmd} {Q : St → Prop} (ne : Ne4 o) (h : At σ s m)
    (k : ∀ τ, At τ (g s o.a o.b o.c o.d m[o.x.val] m[o.y.val]) m → Fr σ τ → wp ctx Z Rv d Q τ) : wp ctx Z Rv (gC o d) Q σ := by
  have h0 : Q4 σ o s m s[o.a.val] s[o.b.val] s[o.c.val] s[o.d.val] := ⟨h.st _, h.st _, h.st _, h.st _, fun i _ _ _ _ => h.st i, h.ms⟩
  unfold gC
  refine wp_set fun n1 e1 => ?_
  have h1 := h0.setA ne (e1.trans (add3_ev h0.a h0.b (h0.ms _)))
  refine wp_set fun n2 e2 => ?_
  have h2 := h1.setD ne (e2.trans (rot_ev (r := 16) (by decide) h1.d h1.a))
  refine wp_set fun n3 e3 => ?_
  have h3 := h2.setC ne (e3.trans (add2_ev h2.c h2.d))
  refine wp_set fun n4 e4 => ?_
  have h4 := h3.setB ne (e4.trans (rot_ev (r := 12) (by decide) h3.b h3.c))
  refine wp_set fun n5 e5 => ?_
  have h5 := h4.setA ne (e5.trans (add3_ev h4.a h4.b (h4.ms _)))
  refine wp_set fun n6 e6 => ?_
  have h6 := h5.setD ne (e6.trans (rot_ev (r := 8) (by decide) h5.d h5.a))
  refine wp_set fun n7 e7 => ?_
  have h7 := h6.setC ne (e7.trans (add2_ev h6.c h6.d))
  refine wp_set fun n8 e8 => ?_
  have h8 := h7.setB ne (e8.trans (rot_ev (r := 7) (by decide) h7.b h7.c))
  exact k _ h8.at (((((((((Fr.refl σ).put _ _).put _ _).put _ _).put _ _).put _ _).put _ _).put _ _).put _ _)

end

/-! ## A round and the permutation of the message -/

def gsC : List GOp → Cmd → Cmd
  | [], d => d
  | o :: l, d => gC o (gsC l d)

theorem gsC_wp {m : W16} {d : Cmd} {Q : St → Prop} : ∀ (l : List GOp), (∀ o ∈ l, Ne4 o) → ∀ {σ : St} {s : W16}, At σ s m →
    (∀ τ, At τ (l.foldl (fun s o => g s o.a o.b o.c o.d m[o.x] m[o.y]) s) m → Fr σ τ → wp ctx Z Rv d Q τ) → wp ctx Z Rv (gsC l d) Q σ
  | [], _, σ, _, h, k => k σ h (Fr.refl σ)
  | o :: l, hl, _, _, h, k => gC_wp (hl o (.head _)) h fun _ h1 f1 =>
      gsC_wp l (fun o ho => hl o (.tail _ ho)) h1 fun τ h2 f2 => k τ h2 (f1.trans f2)

/-- Copies `(to, from)`, one after another. -/
def movesC : List (Fin 48 × Fin 48) → Cmd → Cmd
  | [], d => d
  | (i, k) :: l, d => .seq (.set i (v k)) (movesC l d)

/-- Where the word `j` comes from after the copies. -/
def src : List (Fin 48 × Fin 48) → Fin 48 → Fin 48
  | [], j => j
  | (i, k) :: l, j => if src l j = i then k else src l j

theorem movesC_wp {d : Cmd} {Q : St → Prop} : ∀ (l : List (Fin 48 × Fin 48)) {σ : St},
    (∀ τ : St, τ.w = σ.w → (∀ j, τ.v j = σ.v (src l j)) → wp ctx Z Rv d Q τ) → wp ctx Z Rv (movesC l d) Q σ
  | [], σ, h => h σ rfl fun _ => rfl
  | (i, k) :: l, σ, h => wp_set fun x hx => movesC_wp l fun τ hw hv => h τ hw fun j => by
      rw [hv j, St.set_v, src]
      by_cases e : src l j = i
      · simp only [e, ite_true]; exact hx
      · simp only [e, ite_false]

/-- The message permutation as two cycles of eight. -/
def permL : List (Fin 48 × Fin 48) :=
  [(42, mv 0), (mv 0, mv 2), (mv 2, mv 3), (mv 3, mv 10), (mv 10, mv 12), (mv 12, mv 9), (mv 9, mv 11), (mv 11, mv 5), (mv 5, 42),
   (42, mv 1), (mv 1, mv 6), (mv 6, mv 4), (mv 4, mv 7), (mv 7, mv 13), (mv 13, mv 14), (mv 14, mv 15), (mv 15, mv 8), (mv 8, 42)]

theorem permL_mv : ∀ i : Fin 16, src permL (mv i) = mv (perm i) := by decide
theorem permL_sv : ∀ i : Fin 16, src permL (sv i) = sv i := by decide
theorem permL_kept : ∀ j : Fin 48, j.val < 4 ∨ j.val = 40 ∨ j.val = 41 ∨ j.val = 37 → src permL j = j := by decide

theorem permC_wp {σ : St} {s m : W16} {d : Cmd} {Q : St → Prop} (h : At σ s m) (k : ∀ τ, At τ s (permute m) → Fr σ τ → wp ctx Z Rv d Q τ) :
    wp ctx Z Rv (movesC permL d) Q σ :=
  movesC_wp permL fun τ hw hv => k τ
    ⟨fun i => by rw [hv, permL_sv, h.st], fun i => by rw [hv, permL_mv, h.ms]; simp [permute]⟩
    ⟨hw, fun j hj => by rw [hv, permL_kept j (by unfold Kept at hj; omega)]⟩

/-- One round, the permutation, and one off the count. -/
def roundC : Cmd := gsC gOps (movesC permL (.set 37 (v 37 - .lit 1)))

theorem gOps_ne : ∀ o ∈ gOps, Ne4 o := by decide

theorem roundC_wp {σ : St} {s m : W16} {n : Nat} {Q : St → Prop} (h : At σ s m) (hn : σ.v 37 = n + 1) (n7 : n < 7)
    (k : ∀ τ, At τ (PanZk.Solana.Blake3.round s m) (permute m) → τ.v 37 = n → τ.w = σ.w → (∀ j, Kept j → τ.v j = σ.v j) → Q τ) :
    wp ctx Z Rv roundC Q σ := by
  unfold roundC
  refine gsC_wp gOps gOps_ne h fun τ h1 f1 => permC_wp h1 fun υ h2 f2 => ?_
  have f := f1.trans f2
  refine k _ ⟨fun i => (set_ne _ _ fun e => ?_).trans (h2.st i), fun i => (set_ne _ _ fun e => ?_).trans (h2.ms i)⟩
    ((set_same ..).trans ?_) f.w fun j hj => (set_ne _ _ fun e => ?_).trans (f.k j (.inl hj))
  · have := congrArg Fin.val e; simp only [sv] at this; change _ = 37 at this; omega
  · have := congrArg Fin.val e; simp only [mv] at this; change _ = 37 at this; omega
  · rw [ev_sub, ev_v, ev_lit, f.k 37 (.inr rfl), hn]; omega
  · subst e; unfold Kept at hj; change 37 < 4 ∨ 37 = 40 ∨ 37 = 41 at hj; omega

/-! ## Sixteen words at once -/

def fillC (dst : Fin 16 → Fin 48) (f : Fin 16 → Exp) : List (Fin 16) → Cmd → Cmd
  | [], d => d
  | i :: l, d => .seq (.set (dst i) (f i)) (fillC dst f l d)

/-- The words outside a block, and the world, are as before. -/
def Out (dst : Fin 16 → Fin 48) (σ τ : St) : Prop := τ.w = σ.w ∧ ∀ j, (∀ i, j ≠ dst i) → τ.v j = σ.v j

theorem fillC_go {dst : Fin 16 → Fin 48} {f : Fin 16 → Exp} {x : Fin 16 → Nat} {σ : St} {d : Cmd} {Q : St → Prop}
    (inj : ∀ {i j}, i ≠ j → dst i ≠ dst j) (he : ∀ i τ, Out dst σ τ → (f i).ev ctx τ = x i)
    (k : ∀ τ, Out dst σ τ → (∀ i, τ.v (dst i) = x i) → wp ctx Z Rv d Q τ) :
    ∀ (l : List (Fin 16)) (τ : St), Out dst σ τ → (∀ i, i ∈ l ∨ τ.v (dst i) = x i) → wp ctx Z Rv (fillC dst f l d) Q τ
  | [], τ, o, h => k τ o fun i => (h i).resolve_left (List.not_mem_nil)
  | i :: l, τ, o, h => wp_set fun n hn => fillC_go inj he k l _
      ⟨o.1, fun j hj => (set_ne _ _ (hj i)).trans (o.2 j hj)⟩ fun j => by
        by_cases e : j = i
        · subst e; exact .inr ((set_same ..).trans (hn.trans (he _ _ o)))
        · rcases h j with h | h
          · rcases List.mem_cons.1 h with h | h
            · exact absurd h e
            · exact .inl h
          · exact .inr ((set_ne _ _ (inj e)).trans h)

theorem fillC_wp {dst : Fin 16 → Fin 48} {f : Fin 16 → Exp} (x : Fin 16 → Nat) {σ : St} {d : Cmd} {Q : St → Prop}
    (inj : ∀ {i j}, i ≠ j → dst i ≠ dst j) (he : ∀ i τ, Out dst σ τ → (f i).ev ctx τ = x i)
    (k : ∀ τ, Out dst σ τ → (∀ i, τ.v (dst i) = x i) → wp ctx Z Rv d Q τ) : wp ctx Z Rv (fillC dst f (List.finRange 16) d) Q σ :=
  fillC_go inj he k _ σ ⟨rfl, fun _ _ => rfl⟩ fun i => .inl (List.mem_finRange i)

/-- The first state for the counter in `v 1`. -/
def startE (key : W8) (i : Fin 16) : Exp :=
  if i.val = 12 then lo (v 1) else if i.val = 13 then shr (v 1) 32 else .lit (start key 0 64 batchCompressFlags)[i.val].toNat

theorem start_get (cv : W8) (t : Nat) (len fl : UInt32) {i : Nat} (h : i < 16) : (start cv t len fl)[i] =
    if h : i < 8 then cv[i] else
      (#v[PanZk.Solana.Blake3.iv[0], PanZk.Solana.Blake3.iv[1], PanZk.Solana.Blake3.iv[2], PanZk.Solana.Blake3.iv[3], UInt32.ofNat t, UInt32.ofNat (t / 2 ^ 32), len, fl] : W8)[i - 8] := by
  unfold start; exact Vector.getElem_append _

theorem start_same (cv : W8) (t t' : Nat) (len fl : UInt32) {i : Nat} (h : i < 16) (h1 : i ≠ 12) (h2 : i ≠ 13) :
    (start cv t len fl)[i] = (start cv t' len fl)[i] := by
  rw [start_get, start_get]
  have c : i < 8 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 14 ∨ i = 15 := by omega
  rcases c with c | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [c, dite_true]
  all_goals rfl

theorem startE_ev (key : W8) {σ : St} {t : Nat} (h : σ.v 1 = t) (ht : t < 2 ^ 64) (i : Fin 16) :
    (startE key i).ev ctx σ = (start key t 64 batchCompressFlags)[i.val].toNat := by
  unfold startE
  by_cases h1 : i.val = 12
  · have e : (start key t 64 batchCompressFlags)[i.val] = UInt32.ofNat t := by
      have k : ∀ (k : Nat) (hk : k < 16), k = 12 → (start key t 64 batchCompressFlags)[k] = UInt32.ofNat t := by
        intro k hk e; subst e; rw [start_get]; rfl
      exact k _ i.isLt h1
    rw [e]
    simp only [h1, ite_true]
    rw [ev_lo, ev_v, h, UInt32.toNat_ofNat']
  · by_cases h2 : i.val = 13
    · have e : (start key t 64 batchCompressFlags)[i.val] = UInt32.ofNat (t / 2 ^ 32) := by
        have k : ∀ (k : Nat) (hk : k < 16), k = 13 → (start key t 64 batchCompressFlags)[k] = UInt32.ofNat (t / 2 ^ 32) := by
          intro k hk e; subst e; rw [start_get]; rfl
        exact k _ i.isLt h2
      rw [e]
      simp only [h2, ite_true, show ¬ (13 = 12) by decide, ite_false]
      rw [ev_shr _ _ (by decide), ev_v, h, UInt32.toNat_ofNat']; omega
    · simp only [h1, h2, ite_false]
      rw [ev_lit, start_same key 0 t _ _ i.isLt h1 h2]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (UInt32.toNat_lt _) (by decide))

/-- The message, from the two words with reversed lanes. -/
def msgE (i : Fin 16) : Exp := field (v (if i.val < 8 then 38 else 39)) (224 - 32 * (i.val % 8)) 32

theorem msgE_ev {σ : St} {r b : Nat} (h1 : σ.v 38 = swp r) (h2 : σ.v 39 = swp b) (i : Fin 16) :
    (msgE i).ev ctx σ = (batchMsgWords r b)[i.val].toNat := by
  rw [msgE, ev_field _ _ (by omega) (by omega), ev_v, batchMsgWords_get, ← swp_word _ (by omega)]
  by_cases h : i.val < 8
  · simp only [h, ite_true, h1]
  · simp only [h, ite_false, h2]

/-! ## Lanes reversed in place -/

def halfE (i : Fin 48) (n : Nat) (k : Fin 48) : Exp := bor (band (shr (v i) n) (v k)) (shl (band (v i) (v k)) n)

theorem halfE_ev (σ : St) (i k : Fin 48) {n : Nat} (hn : n < 2 ^ 256) : (halfE i n k).ev ctx σ = half (σ.v i) n (σ.v k) := by
  rw [halfE, ev_bor, ev_band, ev_shr _ _ hn, ev_shl _ _ hn, ev_band]; rfl

/-- `v t` becomes `v i` with reversed lanes. -/
def swC (t i : Fin 48) (d : Cmd) : Cmd := .seq (.set t (halfE i 8 40)) (.seq (.set t (halfE t 16 41)) d)

theorem swC_wp {σ : St} {t i : Fin 48} {d : Cmd} {Q : St → Prop} (ha : σ.v 40 = maskA) (hb : σ.v 41 = maskB) (t1 : t ≠ 41)
    (k : ∀ τ : St, τ.w = σ.w → τ.v t = swp (σ.v i) → (∀ j, j ≠ t → τ.v j = σ.v j) → wp ctx Z Rv d Q τ) : wp ctx Z Rv (swC t i d) Q σ := by
  unfold swC
  refine wp_set fun x hx => wp_set fun y hy => k _ rfl ((set_same ..).trans ?_) fun j hj => (set_ne _ _ hj).trans (set_ne _ _ hj)
  rw [hy, halfE_ev _ _ _ (by decide), set_same, set_ne _ _ t1.symm, hb, hx, halfE_ev _ _ _ (by decide), ha]; rfl

/-! ## The digest -/

def outX (i j : Fin 16) : Exp := bx (v (sv i)) (v (sv j))
def outH (a : Exp) (i j : Fin 16) : Exp := shl a 32 + outX i j
def outE : Exp := outH (outH (outH (outH (outH (outH (outH (outX 0 8) 1 9) 2 10) 3 11) 4 12) 5 13) 6 14) 7 15

theorem outX_ev {σ : St} {i j : Fin 16} {A B D : UInt32} (hi : σ.v (sv i) = A.toNat) (hj : σ.v (sv j) = B.toNat) (hd : D = A ^^^ B) :
    (outX i j).ev ctx σ = D.toNat := by
  show σ.v (sv i) ^^^ σ.v (sv j) = _; rw [hi, hj, hd, UInt32.toNat_xor]

theorem outH_ev {σ : St} {a : Exp} {P : Nat} {i j : Fin 16} {D : UInt32} (ha : a.ev ctx σ = P) (hP : P < 2 ^ 224)
    (h : (outX i j).ev ctx σ = D.toNat) : (outH a i j).ev ctx σ = P * 2 ^ 32 + D.toNat := by
  have l := D.toNat_lt
  rw [outH, ev_add, ev_shl _ _ (by decide), ha, h]; omega

theorem outE_ev {σ : St} {s m : W16} {d : W8} (h : At σ s m) (hd : ∀ (i : Nat) (hi : i < 8), d[i] = s[i] ^^^ s[i + 8]) :
    outE.ev ctx σ = join d := by
  have h0 := d[0].toNat_lt; have h1 := d[1].toNat_lt; have h2 := d[2].toNat_lt; have h3 := d[3].toNat_lt
  have h4 := d[4].toNat_lt; have h5 := d[5].toNat_lt; have h6 := d[6].toNat_lt
  have x0 := outX_ev (ctx := ctx) (h.st 0) (h.st 8) (hd 0 (by decide))
  have x1 := outX_ev (ctx := ctx) (h.st 1) (h.st 9) (hd 1 (by decide))
  have x2 := outX_ev (ctx := ctx) (h.st 2) (h.st 10) (hd 2 (by decide))
  have x3 := outX_ev (ctx := ctx) (h.st 3) (h.st 11) (hd 3 (by decide))
  have x4 := outX_ev (ctx := ctx) (h.st 4) (h.st 12) (hd 4 (by decide))
  have x5 := outX_ev (ctx := ctx) (h.st 5) (h.st 13) (hd 5 (by decide))
  have x6 := outX_ev (ctx := ctx) (h.st 6) (h.st 14) (hd 6 (by decide))
  have x7 := outX_ev (ctx := ctx) (h.st 7) (h.st 15) (hd 7 (by decide))
  exact outH_ev (outH_ev (outH_ev (outH_ev (outH_ev (outH_ev (outH_ev x0 (by omega) x1) (by omega) x2) (by omega) x3) (by omega) x4)
    (by omega) x5) (by omega) x6) (by omega) x7

theorem digest_get (cv : W8) (m : W16) (t : Nat) (len fl : UInt32) (i : Nat) (hi : i < 8) :
    (first8 (compress cv m t len fl))[i] = (rounds 7 (start cv t len fl) m)[i] ^^^ (rounds 7 (start cv t len fl) m)[i + 8] := by
  simp only [first8, compress, Vector.getElem_ofFn, hi, dite_true]; rfl

/-! ## The whole statement -/

/-- The anchor digest under `key`: from `v 1` (the sequence number), `v 2` (the root) and `v 3` (the bank hash) to `v 4`. -/
def anchorC (key : W8) : Cmd :=
  .seq (.set 40 (.lit maskA)) <| .seq (.set 41 (.lit maskB)) <| swC 38 2 <| swC 39 3 <|
  fillC sv (startE key) (List.finRange 16) <| fillC mv msgE (List.finRange 16) <|
  .seq (.set 37 (.lit 7)) <| .seq (.loop (v 37) roundC) <| .seq (.set 4 outE) <| swC 4 4 .skip

theorem anchorC_ok (key : W8) : (anchorC key).ok = true := rfl

/-- The world, the arguments and the masks. -/
structure Kp (σ τ : St) : Prop where
  w : τ.w = σ.w
  k : ∀ j : Fin 48, j.val < 4 → τ.v j = σ.v j
  a : τ.v 40 = maskA
  b : τ.v 41 = maskB

theorem Kp.next {σ τ υ : St} (h : Kp σ τ) (hw : υ.w = τ.w) (hv : ∀ j, Kept j → υ.v j = τ.v j) : Kp σ υ :=
  ⟨hw.trans h.w, fun j hj => (hv j (.inl hj)).trans (h.k j hj), (hv 40 (.inr (.inl rfl))).trans h.a, (hv 41 (.inr (.inr rfl))).trans h.b⟩

/-- A kept word is not one of these. -/
theorem kept_ne {j i : Fin 48} (h : Kept j) (hi : 4 ≤ i.val ∧ i.val ≠ 40 ∧ i.val ≠ 41) : j ≠ i := fun e => by
  subst e; unfold Kept at h; omega

theorem kept_sv {j : Fin 48} (h : Kept j) (i : Fin 16) : j ≠ sv i := kept_ne h ⟨by simp only [sv]; omega, by simp only [sv]; omega, by simp only [sv]; omega⟩
theorem kept_mv {j : Fin 48} (h : Kept j) (i : Fin 16) : j ≠ mv i := kept_ne h ⟨by simp only [mv]; omega, by simp only [mv]; omega, by simp only [mv]; omega⟩

theorem far_sv (j : Fin 48) (h : 37 ≤ j.val) (i : Fin 16) : j ≠ sv i := fun e => by
  have := congrArg Fin.val e; simp only [sv] at this; omega

theorem anchorC_wp {key : W8} {seq root bank : Nat} {Q : St → Prop} {σ : St} (h1 : σ.v 1 = seq) (h2 : σ.v 2 = root) (h3 : σ.v 3 = bank)
    (hs : seq < 2 ^ 64)
    (h : ∀ τ : St, τ.w = σ.w → (∀ j : Fin 48, j.val < 4 → τ.v j = σ.v j) →
      τ.v 4 = anchorNatOfW8 (first8 (compress key (batchMsgWords root bank) seq 64 batchCompressFlags)) → Q τ) :
    wp ctx Z Rv (anchorC key) Q σ := by
  unfold anchorC
  refine wp_set fun a ha => wp_set fun b hb => ?_
  have k0 : Kp σ ((σ.set 40 a).set 41 b) := by
    refine ⟨rfl, fun j hj => (set_ne _ _ fun e => ?_).trans (set_ne _ _ fun e => ?_), ?_, ?_⟩
    · subst e; exact absurd hj (by decide)
    · subst e; exact absurd hj (by decide)
    · rw [set_ne _ _ (by decide), set_same, ha, ev_lit]; exact Nat.mod_eq_of_lt (by decide)
    · rw [set_same, hb, ev_lit]; exact Nat.mod_eq_of_lt (by decide)
  generalize (σ.set 40 a).set 41 b = σ0 at k0
  refine swC_wp k0.a k0.b (by decide) fun σ1 w1 r1 f1 => ?_
  have k1 : Kp σ σ1 := k0.next w1 fun j hj => f1 j (kept_ne hj (by decide))
  rw [k0.k 2 (by decide), h2] at r1
  refine swC_wp k1.a k1.b (by decide) fun σ2 w2 r2 f2 => ?_
  have k2 : Kp σ σ2 := k1.next w2 fun j hj => f2 j (kept_ne hj (by decide))
  rw [k1.k 3 (by decide), h3] at r2
  have r1' : σ2.v 38 = swp root := (f2 38 (by decide)).trans r1
  refine fillC_wp (fun i => (start key seq 64 batchCompressFlags)[i.val].toNat) sv_ne
    (fun i τ o => startE_ev key ((o.2 1 (kept_sv (.inl (by decide)))).trans ((k2.k 1 (by decide)).trans h1)) hs i) fun σ3 o3 s3 => ?_
  have k3 : Kp σ σ3 := k2.next o3.1 fun j hj => o3.2 j (kept_sv hj)
  have r3 : σ3.v 38 = swp root := (o3.2 38 (far_sv 38 (by decide))).trans r1'
  have r4 : σ3.v 39 = swp bank := (o3.2 39 (far_sv 39 (by decide))).trans r2
  refine fillC_wp (fun i => (batchMsgWords root bank)[i.val].toNat) mv_ne
    (fun i τ o => msgE_ev ((o.2 38 (by decide)).trans r3) ((o.2 39 (by decide)).trans r4) i) fun σ4 o4 m4 => ?_
  have k4 : Kp σ σ4 := k3.next o4.1 fun j hj => o4.2 j (kept_mv hj)
  have s4 : ∀ i, σ4.v (sv i) = _ := fun i => (o4.2 _ fun j e => mv_sv j i e.symm).trans (s3 i)
  refine wp_set fun c hc => ?_
  let S := rounds 7 (start key seq 64 batchCompressFlags) (batchMsgWords root bank)
  refine ⟨fun τ => ∃ n s m, n ≤ 7 ∧ τ.v 37 = n ∧ At τ s m ∧ rounds n s m = S ∧ Kp σ τ, ?_, ?_, ?_⟩
  · refine ⟨7, _, _, Nat.le_refl 7, (set_same ..).trans hc, ⟨fun i => (set_ne _ _ ?_).trans (s4 i), fun i => (set_ne _ _ ?_).trans (m4 i)⟩, rfl,
      k4.next rfl fun j hj => set_ne _ _ (kept_ne hj (by decide))⟩
    · exact (far_sv 37 (by decide) i).symm
    · revert i; decide
  · rintro τ ⟨n, s, m, n7, hn, hat, hr, hk⟩ hc
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have : τ.v 37 ≠ 0 := hc; omega⟩
    exact roundC_wp hat hn (by omega) fun υ a1 a2 a3 a4 => ⟨n, _, _, by omega, a2, a1, hr, hk.next a3 a4⟩
  · rintro τ ⟨n, s, m, n7, hn, hat, hr, hk⟩ hc
    have n0 : n = 0 := hn.symm.trans hc
    subst n0
    have hr : s = S := hr
    subst hr
    refine wp_set fun y hy => swC_wp ?_ ?_ (by decide) fun υ w5 r5 f5 => h υ (w5.trans hk.w) (fun j hj => ?_) ?_
    · exact (set_ne _ _ (by decide)).trans hk.a
    · exact (set_ne _ _ (by decide)).trans hk.b
    · have ne : j ≠ 4 := fun e => by subst e; exact absurd hj (by decide)
      exact (f5 j ne).trans ((set_ne _ _ ne).trans (hk.k j hj))
    · rw [r5, set_same, hy, outE_ev hat (digest_get key (batchMsgWords root bank) seq 64 batchCompressFlags), swp_join]

/-- **The contract computes the anchor of a batch.** After `anchorC` the word `v 4` is `batchAnchorDigest`; the world and
the words `v 0` to `v 3` are as before. -/
theorem anchor_wp {program genesis seq root bank : Nat} {d : Cmd} {Q : St → Prop} {σ : St} (h1 : σ.v 1 = seq) (h2 : σ.v 2 = root)
    (h3 : σ.v 3 = bank) (hs : seq < 2 ^ 64)
    (h : ∀ τ : St, τ.w = σ.w → τ.v 0 = σ.v 0 → τ.v 1 = seq → τ.v 2 = root → τ.v 3 = bank →
      τ.v 4 = batchAnchorDigest program genesis seq root bank → wp ctx Z Rv d Q τ) :
    wp ctx Z Rv (.seq (anchorC (configBlake3Key program genesis)) d) Q σ :=
  anchorC_wp (Q := wp ctx Z Rv d Q) h1 h2 h3 hs fun τ hw hk h4 =>
    h τ hw (hk 0 (by decide)) ((hk 1 (by decide)).trans h1) ((hk 2 (by decide)).trans h2) ((hk 3 (by decide)).trans h3) h4

#assert_std_axioms anchor_wp anchorC_ok

end Dreggference.Evm.Blake3Anchor
