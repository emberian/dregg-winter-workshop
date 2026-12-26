-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsaBook.ShakeBridge

/-!
# One-block Keccak-256 for a guardian's schedule

The seed, the tagged leaf and a pair of child nodes each fit in one rate block.
They use the permutation of the signature book, but the bytes of the guardian's
Keccak padding (domain byte 1). The VM carries that block as 17 little-endian words.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SolanaSquared.Book (Word w64 Dg)
open PanZk.Bushel.PqSmartWallet (Bytes le le_length)
open PanZk.Bushel.GuardedWallet (word keccakNum keccak256 keccakPad)
open PanZk.Bushel.PqQuorumWallet (dgN dgB dgN_inj)
open Dsig.Emit.MlDsa (xorBytes zeroState chunks)
open Dsig.Compiler.SlabKeccak (keccakFRounds_congr)

set_option autoImplicit false

abbrev dgNat := Dg.nat

theorem dgNat_lt (d : Dg) : dgNat d < word := Dg.nat_lt d

theorem dgN_dgNat (d : Dg) : dgN (dgNat d) = d := by
  have := d.a.isLt
  have := d.b.isLt
  have := d.c.isLt
  have := d.d.isLt
  apply Dg.ext <;> simp only [dgN, dgNat, Dg.nat, w64, ← BitVec.toNat_inj, BitVec.toNat_ofNat] <;> omega

theorem dgNat_dgN {n : Nat} (hn : n < word) : dgNat (dgN n) = n :=
  dgN_inj (dgNat_lt _) hn (dgN_dgNat _)

theorem le_split (n m a : Nat) : le (n + m) a = le n a ++ le m (a / 256 ^ n) := by
  induction n generalizing a with
  | zero => simp [le]
  | succ n ih =>
    rw [Nat.succ_add, le, le, ih, List.cons_append, Nat.div_div_eq_div_mul, Nat.pow_succ']

theorem le_trunc (n a : Nat) : le n (a % 256 ^ n) = le n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [le, le, Nat.pow_succ', Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ih]

theorem le32_dgN (a : Nat) : le 32 a =
      le 8 (dgN a).a.toNat ++ le 8 (dgN a).b.toNat ++
      le 8 (dgN a).c.toNat ++ le 8 (dgN a).d.toNat := by
    rw [le_split 8 24, le_split 8 16, le_split 8 8]
    simp only [dgN, w64, BitVec.toNat_ofNat, show (2 : Nat)^64 = 256^8 by decide,
      le_trunc, List.append_assoc]

theorem le32_dgNat (d : Dg) : le 32 (dgNat d) =
    le 8 d.a.toNat ++ le 8 d.b.toNat ++ le 8 d.c.toNat ++ le 8 d.d.toNat := by
  rw [le32_dgN, dgN_dgNat]

private theorem le_byte (n a i : Nat) (hi : i < n) :
    (le n a).getD i 0 = UInt8.ofNat (a >>> (8 * i)) := by
  induction i generalizing n a with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      apply UInt8.toNat_inj.mp
      simp [le, UInt8.toNat_ofNat']
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [le, List.getD_cons_succ, ih n _ (by omega), Nat.shiftRight_eq_div_pow,
        Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.mul_succ, Nat.add_comm,
        Nat.pow_add]

/-- When a message field starts partway through a lane, the low bytes are the
end of the preceding word and the high bytes the beginning of the next. -/
theorem le_across (n : Nat) (hn : n ≤ 8) (x y : Word) :
    le 8 ((x >>> (64 - 8 * n)) ^^^ (y <<< (8 * n))).toNat =
      le n (x.toNat / 256 ^ (8 - n)) ++ le (8 - n) y.toNat := by
  apply List.ext_getElem (by simp only [List.length_append, le_length]; omega)
  intro i h₁ h₂
  have hi : i < 8 := by simpa only [le_length] using h₁
  have get (l : Bytes) (h : i < l.length) : l[i] = l.getD i 0 := by
    simp [List.getD_eq_getElem?_getD, h]
  rw [get _ h₁, get _ h₂, wordByte_le8 _ _ hi]
  have hx : x.toNat / 256 ^ (8 - n) = (x >>> (64 - 8 * n)).toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show 64 - 8 * n = 8 * (8 - n) by omega,
      Nat.pow_mul]
  rw [hx]
  by_cases h : i < n
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [le_length]; exact h),
      ← List.getD_eq_getElem?_getD, le_byte _ _ _ h]
    apply uint8_eq_of_testBit
    intro b hb
    change _ = (wordByte (x >>> (64 - 8 * n)) i).toNat.testBit b
    simp [wordByte_testBit, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hb,
      show 8 * i + b < 8 * n by omega]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [le_length]; omega),
      ← List.getD_eq_getElem?_getD, le_length, le_byte _ _ _ (by omega)]
    apply uint8_eq_of_testBit
    intro b hb
    change _ = (wordByte y (i - n)).toNat.testBit b
    simp only [wordByte_testBit, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, hb, decide_true, decide_false, Bool.not_false,
      Bool.true_and, Bool.false_xor, show ¬ (8 * i + b < 8 * n) by omega,
      show 8 * i + b < 64 by omega,
      BitVec.getLsbD_of_ge x (64 - 8 * n + (8 * i + b)) (by omega),
      show 8 * i + b - 8 * n = 8 * (i - n) + b by omega]

private theorem flat_get (ws : List Word) (i : Nat) (hi : i < 8 * ws.length) :
    (ws.flatMap (fun w => le 8 w.toNat)).getD i 0 = wordByte (ws.getD (i / 8) 0#64) (i % 8) := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
    rw [List.flatMap_cons]
    by_cases h : i < 8
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [le_length]; exact h),
        ← List.getD_eq_getElem?_getD, wordByte_le8 _ _ h, Nat.div_eq_of_lt h,
        Nat.mod_eq_of_lt h, List.getD_cons_zero]
    · rw [List.length_cons] at hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [le_length]; omega),
        ← List.getD_eq_getElem?_getD, le_length, ih (i - 8) (by omega),
        show i / 8 = (i - 8) / 8 + 1 by omega, show (i - 8) % 8 = i % 8 by omega,
        List.getD_cons_succ]

/-- The 17 words of Keccak padding and eight zero capacity words are the
absorbed initial state. The 26th and 27th arguments turn off further absorption. -/
theorem spongeC_keccak {mem : Heap} {o ret : Word} (msg : Bytes) (ws : List Word)
    (hl : ws.length = 17)
    (hp : ws.flatMap (fun w => le 8 w.toNat) = keccakPad msg)
    (h : spongeC mem 0#64 1#64 (ws ++ List.replicate 8 0#64 ++ [0#64, 0#64, o]) ret) :
    dgN (keccakNum msg) = ⟨wd mem o 0, wd mem o 1, wd mem o 2, wd mem o 3⟩ := by
  let cs := ws ++ List.replicate 8 0#64 ++ [0#64, 0#64, o]
  let st := fun i => cs.getD i 0#64
  have len : (ws ++ List.replicate 8 0#64).length = 25 := by simp [hl]
  have hrun : SpongeRuns mem 1 st 0#64 false false o := by
    have e25 : cs.getD 25 0#64 = 0#64 := by
      unfold cs
      rw [getD_append_r (by omega), len]
      rfl
    have e26 : cs.getD 26 0#64 = 0#64 := by
      unfold cs
      rw [getD_append_r (by omega), len]
      rfl
    have e27 : cs.getD 27 0#64 = o := by
      unfold cs
      rw [getD_append_r (by omega), len]
      rfl
    have run : SpongeRuns mem 1 st 0#64 ((cs.getD 25 0#64).getLsbD 0)
        ((cs.getD 26 0#64).getLsbD 0) (cs.getD 27 0#64) := h (by decide)
    rw [e25, e26, e27, BitVec.getLsbD_zero] at run
    exact run
  have hplen : (keccakPad msg).length = 136 := by
    have aux (l : List Word) : (l.flatMap (fun w => le 8 w.toNat)).length = 8 * l.length := by
      induction l with
      | nil => rfl
      | cons w l ih =>
        rw [List.flatMap_cons, List.length_append, le_length, ih, List.length_cons]
        omega
    rw [← hp, aux, hl]
  have hchunks : chunks 136 (keccakPad msg) = [keccakPad msg] := by
    unfold chunks
    rw [hplen]
    change [((keccakPad msg).drop 0).take 136] = [keccakPad msg]
    rw [List.drop_zero, List.take_of_length_le (by omega)]
  have hx : xorBytes zeroState (keccakPad msg) = stateWords st := by
    rw [← stateWords_zero]
    refine (xorBytes_stateWords (fun _ => 0#64) (keccakPad msg) st (by omega) ?_).trans ?_
    · intro i hi
      unfold st cs
      rw [getD_append_l (by omega), hplen]
      by_cases hb : i < 136
      · rw [ite_eq_left hb, ← hp, flat_get ws i (by omega), getD_append_l (by omega)]
      · rw [ite_eq_right hb, getD_append_r (by omega), hl]
        have hz : (List.replicate 8 0#64).getD (i / 8 - 17) 0#64 = 0#64 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
            (show i / 8 - 17 < (List.replicate 8 0#64).length by simp; omega), List.getElem_replicate]
          rfl
        rw [hz, wordByte_zero]
    · exact stateWords_congr fun j _ => BitVec.zero_xor (x := st j)
  obtain ⟨s, hs, hr⟩ := hrun
  obtain ⟨hstep, hout⟩ := hr 0 (by decide)
  have hs1 : Dsig.Emit.MlDsa.keccakF (stateWords st) = stateWords (s 1) := by
    rw [stateWords_keccakF]
    symm
    refine stateWords_congr fun i hi => ?_
    rw [hstep i hi]
    refine keccakFRounds_congr (fun j hj => ?_) 24 i hi
    simp [blockAt, hs j hj]
  have out : keccak256 msg = arrBytes mem o 32 := by
    simp only [keccak256, hchunks, List.foldl_cons, List.foldl_nil, hx, hs1, arrBytes]
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.mp hi
    rw [stateByte_stateWords _ _ (by omega)]
    have eq := hout (i / 8) (by omega)
    rw [show o + w64 (11 * 0) = o by simp [w64]] at eq
    rw [eq]
  change dgB (keccak256 msg) = _
  rw [out, dgB_arrBytes_32]

#assert_std_axioms dgNat_lt dgN_dgNat dgNat_dgN le_split le_trunc le32_dgN le32_dgNat le_across spongeC_keccak

end PanZk.Zkvm.WalletBook
