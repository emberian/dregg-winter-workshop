-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilHashes
import PanZk.Zkvm.SovereignCall
import PanZk.WitnessedCall.QuorumEntry

/-! # Two blocks for the agent call context

The 28-byte domain leaves four bytes of the first key in the fourth
word. Each 50-byte key includes the 18 zero bytes above its ledger
digest. Episode and place occupy eight bytes each.
-/
namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.Zkvm.SolanaSquared.Book (Word Dg wide)
open PanZk.Bushel.PqSmartWallet (Bytes le le_length)
open PanZk.Bushel.GuardedWallet (num)
open PanZk.Zkvm.ProofFission.Book (valN)
open PanZk.Zkvm.MlDsaBook (wordByte wordByte_le8)
open PanZk.WitnessedCall.Quorum (padWith padWith_length)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def ctxWords (m d k : Dg) (e p : Word) : List Word :=
  [0x732d616e616c6f73#64, 0x612e646572617571#64, 0x6c61632d746e6567#64,
   0x31762f6c#64 ^^^ (m.a <<< 32), (m.a >>> 32) ^^^ (m.b <<< 32),
   (m.b >>> 32) ^^^ (m.c <<< 32), (m.c >>> 32) ^^^ (m.d <<< 32), m.d >>> 32, 0#64,
   e <<< 48, (e >>> 16) ^^^ (p <<< 48), (p >>> 16) ^^^ (d.a <<< 48),
   (d.a >>> 16) ^^^ (d.b <<< 48), (d.b >>> 16) ^^^ (d.c <<< 48),
   (d.c >>> 16) ^^^ (d.d <<< 48), d.d >>> 16, 0#64, 0#64,
   k.a, k.b, k.c, k.d, 0#64, 0#64, 0x10000#64, 0#64, 0#64, 0#64, 0#64,
   0#64, 0#64, 0#64, 0#64, 0x8000000000000000#64]

private theorem num_cat (l r : Bytes) : num (l ++ r) = num l + 256 ^ l.length * num r := by
  induction l with
  | nil => simp [num]
  | cons x l ih =>
    simp only [List.cons_append, num, ih, List.length_cons, Nat.pow_succ, Nat.mul_add]
    rw [Nat.mul_comm (256 ^ l.length) 256, Nat.mul_assoc]
    omega

private def octets (ws : List Word) : Bytes := ws.flatMap (fun x => le 8 x.toNat)

private theorem linear (ws : List Word) : num (octets ws) = valN ws := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change num (le 8 x.toNat ++ octets xs) = _
    rw [num_cat, ih, num_le _ _ x.isLt, le_length]; rfl

private theorem getD_append_l {l r : Bytes} {i : Nat} (h : i < l.length) :
    (l ++ r).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_append_r {l r : Bytes} {i : Nat} (h : l.length ≤ i) :
    (l ++ r).getD i 0 = r.getD (i - l.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private theorem byte_at (ws : List Word) (i : Nat) (hi : i < 8 * ws.length) :
    (octets ws).getD i 0 = wordByte (ws.getD (i / 8) 0#64) (i % 8) := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    change (le 8 x.toNat ++ octets xs).getD i 0 = _
    by_cases h : i < 8
    · rw [getD_append_l (by rwa [le_length]), Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h,
        List.getD_cons_zero, wordByte_le8 x i h]
    · rw [getD_append_r (by rw [le_length]; omega), le_length, ih _ (by simp at hi; omega),
        show i / 8 = (i-8) / 8 + 1 by omega, List.getD_cons_succ, show (i-8) % 8 = i % 8 by omega]

private theorem ctxWide (d : Dg) : (wide d).toNat = valN d.words := by
  unfold wide
  rw [BitVec.toNat_setWidth_of_le (by decide)]
  simp only [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt d.a.isLt,
    ← Nat.shiftLeft_add_eq_or_of_lt d.b.isLt, ← Nat.shiftLeft_add_eq_or_of_lt d.c.isLt,
    Dg.words, valN]
  simp only [Nat.shiftLeft_eq]
  omega

private theorem disjoint (x y : Word) {n : Nat} (hx : x.toNat < 2^n) :
    (x ^^^ (y <<< n)).toNat = x.toNat + (y.toNat * 2^n) % 2^64 := by
  have low (i : Nat) (hi : i < 64) :
      x.getLsbD i = false ∨ (y <<< n).getLsbD i = false := by
    by_cases small : i < n
    · right; simp [BitVec.getLsbD_shiftLeft, small]
    left
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
  have sep : x &&& (y <<< n) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rcases low i hi with e | e <;> simp only [BitVec.getLsbD_and, e, Bool.false_and,
      Bool.and_false, BitVec.getLsbD_zero]
  have eq : x ^^^ (y <<< n) = x ||| (y <<< n) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rcases low i hi with e | e <;> simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, e,
      Bool.false_or, Bool.or_false, Bool.xor_false, Bool.false_xor]
  rw [eq, ← BitVec.add_eq_or_of_and_eq_zero _ _ sep, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  have h := Nat.mod_lt (y.toNat * 2^n) (by show 0 < 2^64; decide)
  by_cases big : 64 ≤ n
  · have e : y <<< n = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [BitVec.getLsbD_shiftLeft, show i < n by omega]
    have ey := congrArg BitVec.toNat e
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at ey
    rw [ey]; exact x.isLt
  have div : 2^n ∣ y.toNat * 2^n % 2^64 :=
    (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (by omega : n ≤ 64))).2 (Nat.dvd_mul_left _ _)
  obtain ⟨q, eq⟩ := div
  have h' : 2^n ∣ 2^64 := Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨r, er⟩ := h'
  rw [eq, er] at h ⊢
  have hqr := Nat.lt_of_mul_lt_mul_left h
  have := Nat.mul_le_mul_left (2^n) hqr
  rw [Nat.mul_succ] at this
  omega

theorem ctxSize (m d k : Dg) (e p : Word) :
    (askPreimage (wide m) ⟨e.toNat,p.toNat⟩ (wide d) (wide k)).length = 194 := by
  simp only [askPreimage, key, w, List.length_append, le_length]; rfl

private theorem splice (x y : Word) (n : Nat) (h : n ≤ 64) :
    ((x >>> n) ^^^ (y <<< (64-n))).toNat =
      x.toNat / 2^n + (y.toNat * 2^(64-n)) % 2^64 := by
  rw [disjoint _ _ (BitVec.toNat_ushiftRight_lt x n h), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem encoded (m d k : Dg) (e p : Word) :
    padWith 1 136 (askPreimage (wide m) ⟨e.toNat,p.toNat⟩ (wide d) (wide k)) =
      octets (ctxWords m d k e p) := by
  apply PanZk.Bushel.PqQuorumWallet.num_inj
  · rw [padWith_length _ _ _ (by decide), ctxSize]
    simp only [octets, ctxWords, List.flatMap_cons, List.flatMap_nil,
      List.length_append, le_length]; rfl
  rw [linear, padWith, ctxSize]
  have domain : num askDomain = 0x31762f6c6c61632d746e6567612e646572617571732d616e616c6f73 := by decide +kernel
  have sz : askDomain.length = 28 := by decide +kernel
  have tail : num (List.replicate 76 0) = 0 := by decide +kernel
  simp only [show 136 - 1 - 194 % 136 = 77 by decide, show (77 : Nat) - 1 = 76 by decide,
    ite_eq_right (by decide : (77 : Nat) ≠ 0), askPreimage, key, w, num_cat, List.length_append,
    le_length, sz, domain, num_le 50 _ (key_lt _), num_le 8 e.toNat e.isLt, num_le 8 p.toNat p.isLt,
    tail, List.length_replicate, List.length_cons, List.length_nil]
  simp only [ctxWide, ctxWords, Dg.words, valN]
  have a (x y : Word) := splice x y (n := 32) (by decide)
  have b (x y : Word) := splice x y (n := 16) (by decide)
  simp only [show 64 - 32 = (32 : Nat) by decide] at a
  simp only [show 64 - 16 = (48 : Nat) by decide] at b
  simp only [a, b, disjoint (0x31762f6c#64) _ (by decide : (0x31762f6c#64).toNat < 2^32),
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, num, show (1 : UInt8).toNat = 1 by rfl, show (128 : UInt8).toNat = 128 by rfl]
  omega

theorem ctxPadded (m d k : Dg) (e p : Word) (i : Nat) (h : i < 136 * 2) :
    (padWith 1 136 (askPreimage (wide m) ⟨e.toNat,p.toNat⟩ (wide d) (wide k))).getD i 0 =
      wordByte ((ctxWords m d k e p).getD (i/8) 0#64) (i%8) := by
  rw [encoded, byte_at _ _ h]

#assert_std_axioms ctxSize ctxPadded
end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
