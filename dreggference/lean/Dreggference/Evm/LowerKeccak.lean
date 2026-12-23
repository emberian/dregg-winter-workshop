-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.LowerBase
import Dreggference.Evm.LowerBytes
import Dreggference.Evm.TrieKeccak

/-!
# Keccak-256 of a lifted byte string, as a 256-bit word

A lifted byte string (`Data`) is a sequence of pieces of static lengths: whole words, byte
ranges of words, call data and return data ranges, literal bytes and zeros. Its Keccak-256 is
`keccakLayW` (`TrieKeccak`) of a layout: the literal bytes are the layout's constant bytes, and
every other piece is placed as message words at its byte offset. A piece of a word, `l ≤ 32`
bytes of it from byte `s`, is first shifted into the top of a word followed by zeros (`pieceW`,
wiring), and that word's 32 big-endian bytes are placed as four byte-swapped limbs
(`wordMsgW`); the zeros after the piece add nothing where they overlap the next piece. A call
data or return data range is read 32 bytes at a time from the atom words that hold it.

`placePieceW_sound`: the placed words add exactly the piece's bytes at its offset (`atB`).
`digestW` byte swaps the digest words back into the four little-endian limbs of the digest read
big-endian, which is how the EVM reads a `KECCAK256` result; `digestW_sound`: for digest words
that are `keccak256Words bs`, the limbs hold Jaune's `Bytes.keccak bs`
(`KeccakBridge.keccak256Words_eq_jaune`).

The expression lowering (`LowerExpr.compileData`) places the pieces of a byte string and calls
these gadgets.
-/

namespace Dreggference.Evm.Sym
open Jaune
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl Dsig.Compiler.SlabKeccak
open PanZk.Zkvm.Word256 PanZk.Keccak.Keccak256Slab
open Dreggference.Evm.TrieKeccak (placed foldl_xor_u8)
set_option autoImplicit false

/-! ## Bytes at an offset -/

/-- Byte `p` of the bytes `bs` laid from byte `o`: zero before `o` and past their end. -/
def atB (o : Nat) (bs : List UInt8) (p : Nat) : UInt8 := if o ≤ p then bs.getD (p - o) 0 else 0

theorem atB_nil (o p : Nat) : atB o [] p = 0 := by simp [atB]

theorem atB_append (o : Nat) (a b : List UInt8) (p : Nat) :
    atB o (a ++ b) p = atB o a p ^^^ atB (o + a.length) b p := by
  unfold atB
  by_cases h1 : o ≤ p
  · by_cases h2 : p - o < a.length
    · have h3 : ¬ (o + a.length ≤ p) := by omega
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h3, UInt8.xor_zero]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h2]
    · have h3 : o + a.length ≤ p := by omega
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h3]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : a.length ≤ p - o),
        List.getElem?_eq_none (by omega : a.length ≤ p - o), Option.getD_none, UInt8.zero_xor]
      congr 2; omega
  · have h3 : ¬ (o + a.length ≤ p) := by omega
    rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h3, UInt8.xor_zero]

theorem atB_replicate (o k p : Nat) : atB o (List.replicate k 0) p = 0 := by
  unfold atB
  split
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  · rfl

theorem atB_zero (bs : List UInt8) (p : Nat) : atB 0 bs p = bs.getD p 0 := by simp [atB]

theorem getD_le8 (v : BitVec 64) (t : Nat) :
    (le8 v).getD t 0 = if t < 8 then byteOf v t else 0 := by
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | t <;> simp [le8] <;> intro h <;> omega

/-! ## Placed words -/

theorem placed_nil (w : Nat → BitVec 64) (p : Nat) : placed w [] p = 0 := rfl

theorem placed_append (w : Nat → BitVec 64) (a b : List (Nat × Nat)) (p : Nat) :
    placed w (a ++ b) p = placed w a p ^^^ placed w b p := by
  unfold placed
  rw [List.foldl_append,
    foldl_xor_u8 (fun q => if q.1 ≤ p ∧ p < q.1 + 8 then byteOf (w q.2) (p - q.1) else 0)]

theorem placed_one (w : Nat → BitVec 64) (o x p : Nat) :
    placed w [(o, x)] p = atB o (le8 (w x)) p := by
  show (0 : UInt8) ^^^ (if o ≤ p ∧ p < o + 8 then byteOf (w x) (p - o) else 0) = _
  rw [UInt8.zero_xor]
  unfold atB
  rw [getD_le8]
  by_cases h1 : o ≤ p
  · by_cases h2 : p < o + 8
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right (fun h => h2 h.2), ite_eq_left h1, ite_eq_right (by omega)]
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]

/-- Message words placed 8 bytes apart from byte `o`. -/
def placeAt : Nat → List WWord → List (Nat × Nat)
  | _, [] => []
  | o, x :: xs => (o, x.idx) :: placeAt (o + 8) xs

theorem placed_placeAt (w : Nat → BitVec 64) :
    ∀ (o : Nat) (xs : List WWord) (p : Nat),
      placed w (placeAt o xs) p = atB o ((xs.map (·.val w)).flatMap le8) p
  | o, [], p => by simp [placeAt, placed_nil, atB_nil]
  | o, x :: xs, p => by
    rw [placeAt, show (o, x.idx) :: placeAt (o + 8) xs = [(o, x.idx)] ++ placeAt (o + 8) xs from rfl,
      placed_append, placed_one, placed_placeAt w (o + 8) xs p, List.map_cons, List.flatMap_cons,
      atB_append]
    rfl

/-! ## Byte strings of equal length are equal when their numbers are -/

theorem bytes_eq_of_toNat : ∀ {a b : Bytes}, a.length = b.length →
    Bytes.toNat a = Bytes.toNat b → a = b
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, h => by
    have hl' : xs.length = ys.length := by simpa using hl
    rw [Bytes.toNat_cons, Bytes.toNat_cons, hl'] at h
    have hx := Bytes.toNat_lt xs
    have hy := Bytes.toNat_lt ys
    rw [hl'] at hx
    have hp : 0 < 256 ^ ys.length := Nat.pow_pos (by decide)
    have hq : x.toNat = y.toNat := by
      have e1 := congrArg (· / 256 ^ ys.length) h
      rwa [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hx, Nat.zero_add,
        Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hy, Nat.zero_add] at e1
    have hr : Bytes.toNat xs = Bytes.toNat ys := by
      have e2 := congrArg (· % 256 ^ ys.length) h
      rwa [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx,
        Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy] at e2
    rw [UInt8.toNat_inj.mp hq, bytes_eq_of_toNat hl' hr]
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

/-- A 32-byte string read as a word gives back its bytes. -/
theorem toBytes_toU256 (bs : Bytes) (h : bs.length = 32) : (Bytes.toU256 bs).toBytes = bs :=
  bytes_eq_of_toNat (by rw [U256.length_toBytes, h])
    (by rw [toNat_toBytes, Bytes.toU256_toNat bs (by omega)])

theorem length_sliceD (xs : Bytes) (o n : Nat) : (Jaune.List.sliceD xs o n 0).length = n := by
  rw [sliceD_eq_map]; simp

/-- The first `l ≤ 32` of the 32 bytes from `c` are the `l` bytes from `c`. -/
theorem sliceD_head (B : Bytes) (c l : Nat) (hl : l ≤ 32) :
    Jaune.List.sliceD (Jaune.List.sliceD B c 32 0) 0 l 0 = Jaune.List.sliceD B c l 0 := by
  rw [sliceD_eq_map, sliceD_eq_map, sliceD_eq_map]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, Nat.zero_add, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range (show i < 32 by omega), Option.map_some, Option.getD_some]

/-- Bytes from at or past the end are zeros. -/
theorem sliceD_past (xs : Bytes) (s n : Nat) (h : xs.length ≤ s) :
    Jaune.List.sliceD xs s n 0 = List.replicate n 0 := by
  rw [sliceD_eq_map]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : xs.length ≤ s + i), Option.getD_none]

/-! ## Placing a word and a piece of a word -/

/-- The four message words of a word's 32 big-endian bytes, placed from byte `o`. -/
def placeWordW (o : Nat) (ls : List SlabLin) : SlabM (List (Nat × Nat)) := do
  let ws ← wordMsgW ls
  return placeAt o ws

theorem placeWordW_noPub (o : Nat) (ls : List SlabLin) : NoPub (placeWordW o ls) :=
  NoPub.bind (wordMsgW_noPub ls) fun _ => NoPub.pure _

theorem placeWordW_sound (w : Nat → BitVec 64) (o : Nat) {ls : List SlabLin} {x : U256}
    (h : Holds w ls x) :
    SlabSound w (placeWordW o ls) (fun r => ∀ p, placed w r p = atB o x.toBytes p) := by
  unfold placeWordW
  apply (wordMsgW_sound w ls x h).step; intro ws hws
  exact SlabSound.pure w _ fun p => by rw [placed_placeAt, hws]

/-- The `l ≤ 32` bytes of the word `ls` from byte `s`, placed from byte `o`: the piece shifted
to the top of a word (wiring), whose bytes past the piece are zero. -/
def placePieceW (o : Nat) (ls : List SlabLin) (s l : Nat) : SlabM (List (Nat × Nat)) :=
  if l = 0 then pure [] else do
    let v ← pieceW ls s l (32 - l)
    placeWordW o v

theorem placePieceW_noPub (o : Nat) (ls : List SlabLin) (s l : Nat) :
    NoPub (placePieceW o ls s l) := by
  unfold placePieceW
  split
  · exact NoPub.pure _
  · exact NoPub.bind (NoPub.of (pieceW_pubIoRev _ _ _ _)) fun _ => placeWordW_noPub _ _

theorem placePieceW_sound (w : Nat → BitVec 64) (o : Nat) {ls : List SlabLin} {x : U256}
    (h : Holds w ls x) (s l : Nat) (hl : l ≤ 32) :
    SlabSound w (placePieceW o ls s l)
      (fun r => ∀ p, placed w r p = atB o (Jaune.List.sliceD x.toBytes s l 0) p) := by
  unfold placePieceW
  split
  · next h0 =>
    subst h0
    exact SlabSound.pure w _ fun p => by rw [placed_nil, sliceD_eq_map]; simp [atB_nil]
  · apply (pieceW_sound w h s l (32 - l) (by omega)).step; intro v hv
    refine (placeWordW_sound w o hv).weaken fun r hr p => ?_
    have hS := length_sliceD x.toBytes s l
    have hN : Bytes.toNat (Jaune.List.sliceD x.toBytes s l 0 ++ List.replicate (32 - l) 0) =
        Bytes.toNat (Jaune.List.sliceD x.toBytes s l 0) * 256 ^ (32 - l) := by
      rw [toNat_app, toNat_rep0, List.length_replicate, Nat.add_zero]
    have hlt : Bytes.toNat (Jaune.List.sliceD x.toBytes s l 0) * 256 ^ (32 - l) < 2 ^ 256 := by
      rw [← hN]
      exact Nat.lt_of_lt_of_le (Bytes.toNat_lt _) (by rw [List.length_append, hS, List.length_replicate, show l + (32 - l) = 32 by omega])
    have hb : (Nat.toU256 (Bytes.toNat (Jaune.List.sliceD x.toBytes s l 0) * 256 ^ (32 - l))).toBytes =
        Jaune.List.sliceD x.toBytes s l 0 ++ List.replicate (32 - l) 0 :=
      bytes_eq_of_toNat (by simp [U256.length_toBytes, hS]; omega)
        (by rw [toNat_toBytes, toNat_lit_small hlt, hN])
    rw [hr p, hb, atB_append, atB_replicate, UInt8.xor_zero]

/-! ## The digest as a word -/

/-- The digest words' limbs as a 256-bit word: each digest word byte swapped, last first. -/
def digestW (dg : WVec 4) : SlabM (List SlabLin) := do
  let d0 ← bswap64W (dg.words.getD 3 default)
  let d1 ← bswap64W (dg.words.getD 2 default)
  let d2 ← bswap64W (dg.words.getD 1 default)
  let d3 ← bswap64W (dg.words.getD 0 default)
  return [d0.lin, d1.lin, d2.lin, d3.lin]

theorem digestW_noPub (dg : WVec 4) : NoPub (digestW dg) := by
  unfold digestW
  refine NoPub.bind (NoPub.of (bswap64W_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (bswap64W_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (bswap64W_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (bswap64W_pubIoRev _)) fun _ => ?_
  exact NoPub.pure _

theorem digestW_sound (w : Nat → BitVec 64) (dg : WVec 4) (bs : Bytes)
    (hdg : dg.vals w = keccak256Words bs) :
    SlabSound w (digestW dg) (fun r => Holds w r bs.keccak) := by
  unfold digestW
  have hk := KeccakBridge.keccak256Words_eq_jaune bs
  rw [← hdg] at hk
  have hl : dg.words.length = 4 := dg.len_eq
  obtain ⟨g0, g1, g2, g3, hg⟩ : ∃ g0 g1 g2 g3, dg.words = [g0, g1, g2, g3] := by
    match dg.words, hl with
    | [g0, g1, g2, g3], _ => exact ⟨g0, g1, g2, g3, rfl⟩
  have hv : dg.vals w = [g0.val w, g1.val w, g2.val w, g3.val w] := by
    simp [WVec.vals, hg]
  rw [hv] at hk
  generalize hK : bs.keccak = K at hk
  obtain ⟨⟨A, B⟩, ⟨C, D⟩⟩ := K
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, U256.toBytes, U128.toBytes,
    List.append_assoc] at hk
  have hlen : ∀ v : BitVec 64, (le8 v).length = 8 := fun _ => rfl
  have hlen' : ∀ u : UInt64, u.toBytes.length = 8 := fun _ => rfl
  obtain ⟨e0, hk⟩ := List.append_inj hk (by rw [hlen, hlen'])
  obtain ⟨e1, hk⟩ := List.append_inj hk (by rw [hlen, hlen'])
  obtain ⟨e2, e3⟩ := List.append_inj hk (by rw [hlen, hlen'])
  have q0 : g0.val w = bswap64 A.toBitVec := le8_inj (by rw [e0, le8_bswap])
  have q1 : g1.val w = bswap64 B.toBitVec := le8_inj (by rw [e1, le8_bswap])
  have q2 : g2.val w = bswap64 C.toBitVec := le8_inj (by rw [e2, le8_bswap])
  have q3 : g3.val w = bswap64 D.toBitVec := le8_inj (by rw [e3, le8_bswap])
  rw [hg]
  apply (bswap64W_sound w _).step; intro d0 h0
  apply (bswap64W_sound w _).step; intro d1 h1
  apply (bswap64W_sound w _).step; intro d2 h2
  apply (bswap64W_sound w _).step; intro d3 h3
  apply SlabSound.pure
  apply Holds.of_limbs
  simp only [List.getD_cons_succ, List.getD_cons_zero] at h0 h1 h2 h3
  show _ = u256Limbs ⟨⟨A, B⟩, ⟨C, D⟩⟩
  simp only [List.map_cons, List.map_nil, WWord.eval_lin, h0, h1, h2, h3, q0, q1, q2, q3,
    bswap64_bswap64]
  rfl

/-! ## The constant bytes of a byte string -/

/-- The bytes of a byte string that are constants: its literal bytes, zero everywhere else. -/
def Data.cbytes : Data → List UInt8
  | .nil => []
  | .cons _ ws => List.replicate 32 0 ++ ws.cbytes
  | .part _ _ l ws | .cd _ _ l ws | .rd _ _ l ws | .zeros l ws | .mem _ _ _ l ws => List.replicate l 0 ++ ws.cbytes
  | .lit bs ws => bs ++ ws.cbytes

#assert_std_axioms placeWordW_sound placePieceW_sound digestW_sound

end Dreggference.Evm.Sym
