-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.LeafWords
import PanZk.Zkvm.WalletBook.Hash

/-!
# The guardian seed and event leaf in region 20

Both calls to region 1 are single-block Keccak-256 computations. The second
block encodes the member, event tag, seed digest and key digest at the byte
offsets used by `GuardedWallet.leafBytes`.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.MlDsaBook (wd spongeC)
open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SolanaSquared.Book (Word w64 Dg)
open PanZk.Bushel.PqSmartWallet (Bytes le le_length GuardianRec)
open PanZk.Bushel.GuardedWallet (keccakNum keccakPad GuardianFits Tag eventOf leafBytes leafTag slotTag)
open PanZk.Bushel.PqQuorumWallet (dgN)

set_option autoImplicit false

theorem seed_bytes_length {seed : List Word} (len : seed.length = 8) :
    (seed.flatMap fun w => le 8 w.toNat).length = 64 := by
  have h (l : List Word) : (l.flatMap fun w => le 8 w.toNat).length = 8 * l.length := by
    induction l with
    | nil => rfl
    | cons w l ih =>
      rw [List.flatMap_cons, List.length_append, le_length, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]
  rw [h, len]

private theorem seed_pad {seed : List Word} (len : seed.length = 8) :
    ((seed ++ [1#64] ++ List.replicate 7 0#64 ++ [0x8000000000000000#64]).flatMap
      fun w => le 8 w.toNat) = keccakPad (seed.flatMap fun w => le 8 w.toNat) := by
  unfold keccakPad
  rw [seed_bytes_length len]
  simp only [List.flatMap_append, List.append_assoc]
  rfl

/-- The third word contains the last byte of the leaf tag, the member, the event kind
and the first two bytes of the slot tag. The 32-bit bound keeps these fields disjoint. -/
private theorem member_word (m : Nat) (hm : m < 256 ^ 4) :
    le 8 (((w64 m) <<< 8) ^^^ 0x7170000000000066#64).toNat =
      [102] ++ le 4 m ++ [0,112,113] := by
  let y := w64 m ^^^ 0x71700000000000#64
  have e : ((w64 m) <<< 8) ^^^ 0x7170000000000066#64 =
      (0x6600000000000000#64 >>> 56) ^^^ (y <<< 8) := by
    unfold y
    rw [BitVec.shiftLeft_xor_distrib, ← BitVec.xor_assoc, BitVec.xor_comm (0x6600000000000000#64 >>> 56),
      BitVec.xor_assoc]
    rfl
  have h : y.toNat = m ^^^ 0x71700000000000 := by
    simp only [y, BitVec.toNat_xor, w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show m < 2^64 by omega)]
  have lo : y.toNat % 256 ^ 4 = m := by
    rw [h, show (256 : Nat)^4 = 2^32 by decide, Nat.xor_mod_two_pow,
      Nat.mod_eq_of_lt (show m < 2^32 by omega),
      show (0x71700000000000 : Nat) % 2^32 = 0 by decide, Nat.xor_zero]
  have hi : y.toNat / 256 ^ 4 = 0x717000 := by
    rw [h, show (256 : Nat)^4 = 2^32 by decide, Nat.xor_div_two_pow,
      Nat.div_eq_of_lt (show m < 2^32 by omega), Nat.zero_xor]
  rw [e]
  have a : le 8 ((0x6600000000000000#64 >>> 56) ^^^ (y <<< 8)).toNat =
      [102] ++ le 7 y.toNat := le_across 1 (by decide) _ _
  rw [a, le_split 4 3 y.toNat, ← le_trunc 4 y.toNat, lo, hi, List.append_assoc]
  rfl

private theorem chain_first (x : Word) :
    le 8 (0x746f#64 ^^^ (x <<< 16)).toNat = [111,116] ++ le 6 x.toNat :=
  le_across 2 (by decide) 0x746f000000000000#64 x

private theorem chain_middle (x y : Word) :
    le 8 ((x >>> 48) ^^^ (y <<< 16)).toNat =
      le 2 (x.toNat / 256 ^ 6) ++ le 6 y.toNat := le_across 2 (by decide) x y

/-- The four bytes of the outcome are zero between the lane and the seed hash. -/
private theorem lane_seed (x y : Word) :
    le 8 ((x >>> 48) ^^^ (y <<< 48)).toNat =
      le 2 (x.toNat / 256 ^ 6) ++ le 4 0 ++ le 2 y.toNat := by
  have e : x >>> 48 = (x >>> 32) >>> 16 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  rw [e]
  have h : le 8 (((x >>> 32) >>> 16) ^^^ (y <<< 48)).toNat =
      le 6 ((x >>> 32).toNat / 256 ^ 2) ++ le 2 y.toNat := le_across 6 (by decide) _ _
  rw [h, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    show (2 : Nat)^32 * 256^2 = 256^6 by decide, le_split 2 4,
    Nat.div_eq_of_lt (show x.toNat / 256^6 < 256^2 by have := x.isLt; omega)]

private theorem hash_middle (x y : Word) :
    le 8 ((x >>> 16) ^^^ (y <<< 48)).toNat =
      le 6 (x.toNat / 256 ^ 2) ++ le 2 y.toNat := le_across 6 (by decide) x y

private theorem hash_last (x : Word) :
    le 8 ((x >>> 16) ^^^ 0x0001000000000000#64).toNat =
      le 6 (x.toNat / 256 ^ 2) ++ [1,0] := le_across 6 (by decide) x 1#64

private theorem chain_bytes (n : Nat) (hn : n < 256 ^ 8) :
    le 8 n = le 6 (w64 n).toNat ++ le 2 ((w64 n).toNat / 256 ^ 6) := by
  rw [show (w64 n).toNat = n from Nat.mod_eq_of_lt hn]
  exact le_split 6 2 n

private theorem hash_bytes (n : Nat) :
    le 32 n =
      (le 2 (dgN n).a.toNat ++ le 6 ((dgN n).a.toNat / 256 ^ 2)) ++
      (le 2 (dgN n).b.toNat ++ le 6 ((dgN n).b.toNat / 256 ^ 2)) ++
      (le 2 (dgN n).c.toNat ++ le 6 ((dgN n).c.toNat / 256 ^ 2)) ++
      (le 2 (dgN n).d.toNat ++ le 6 ((dgN n).d.toNat / 256 ^ 2)) := by
  rw [le32_dgN, le_split 2 6, le_split 2 6, le_split 2 6, le_split 2 6]

private theorem leaf_padding (bs : Bytes) (h : bs.length = 126) :
    keccakPad bs = bs ++ [1,0,0,0,0,0,0,0,0,128] := by
  unfold keccakPad
  rw [h]
  simp only [List.append_assoc]
  rfl

private theorem leaf_pad {g : GuardianRec} (fit : GuardianFits g) (lane : Word)
    (seedHash keyHash : Nat) :
    ((leafBlock ⟨w64 g.member, w64 g.chainId, w64 g.epoch, w64 g.count⟩ lane
      (dgN seedHash) (dgN keyHash)).flatMap fun w => le 8 w.toNat) =
    keccakPad (leafBytes g.member (eventOf g lane.toNat) seedHash keyHash) := by
  have hl : (leafBytes g.member (eventOf g lane.toNat) seedHash keyHash).length = 126 := by
    simp only [leafBytes, List.length_append, le_length, Tag.bytes_length]
    rfl
  rw [leaf_padding _ hl]
  simp only [leafBlock, List.flatMap_cons, List.flatMap_nil, List.append_nil, member_word _ fit.1,
    chain_first, chain_middle, lane_seed, hash_middle, hash_last]
  simp only [leafBytes, eventOf, Tag.bytes, chain_bytes g.chainId fit.2.1, chain_bytes g.epoch fit.2.2.1,
    hash_bytes]
  have hLane : le 8 lane.toNat = le 6 lane.toNat ++ le 2 (lane.toNat / 256 ^ 6) :=
    le_split 6 2 lane.toNat
  have t₀ : le 8 (0x2f32762f72747170#64).toNat = [112,113,116,114,47,118,50,47] := by decide
  have t₁ : le 8 (0x61656c2d746f6c73#64).toNat = [115,108,111,116,45,108,101,97] := by decide
  have t₃ : le 8 (0x6c732f31762f7274#64).toNat = [116,114,47,118,49,47,115,108] := by decide
  have stop : le 8 (0x8000000000000000#64).toNat = [0,0,0,0,0,0,0,128] := by decide
  have kind : le 1 0 = [0] := by decide
  simp only [hLane, leafTag, slotTag, t₀, t₁, t₃, stop, kind, List.append_assoc,
    List.cons_append, List.nil_append]

/-- The first sponge result is the Keccak digest of a 64-byte seed. -/
theorem seed_hash {mem : Heap} {seed : List Word} {out ret : Word} (len : seed.length = 8)
    (hs : spongeC mem 0#64 1#64 (seedWords seed ++ [0#64, 0#64, out]) ret) :
    (⟨wd mem out 0, wd mem out 1, wd mem out 2, wd mem out 3⟩ : Dg) =
      dgN (keccakNum (seed.flatMap fun w => le 8 w.toNat)) :=
  (spongeC_keccak (o := out) _ _ (by simp [len]) (seed_pad len) hs).symm

/-- The second sponge result is the digest of the scheduled event leaf. -/
theorem leaf_hash {mem : Heap} {g : GuardianRec} {lane out ret : Word}
    {seedHash keyHash : Nat} (fit : GuardianFits g)
    (hs : spongeC mem 0#64 1#64
      (leafWords ⟨w64 g.member, w64 g.chainId, w64 g.epoch, w64 g.count⟩ lane
        (dgN seedHash) (dgN keyHash) ++ [0#64, 0#64, out]) ret) :
    (⟨wd mem out 0, wd mem out 1, wd mem out 2, wd mem out 3⟩ : Dg) =
      dgN (keccakNum (leafBytes g.member (eventOf g lane.toNat) seedHash keyHash)) :=
  (spongeC_keccak (o := out) _ _ rfl (leaf_pad fit lane seedHash keyHash) hs).symm

#assert_std_axioms seed_bytes_length seed_hash leaf_hash

end PanZk.Zkvm.WalletBook
