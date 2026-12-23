import Dsig.Compiler.SlabDsl
import Dsig.Compiler.SlabCircuitCodec
import PanZk.Zkvm.SortedGapNft

/-!
# `PanZk.Zkvm.SortedGapNftSlabEmit` — the sorted-gap nullifier tree as Lean-authored `SLBC`

The word circuits that `dsig-v2/crates/dsig-sheetpan/src/sorted_gap_nft.rs` proves a run-grouped batch insertion
with, authored as `SlabCircuit`s and pinned as `SLBC` bytes. Rust only composes them: it runs
each circuit as a word coprocessor and links them by `Wiring` and by the hash channel.

* **`gapLaneCircuit d`** (`SLBC` v2): one slot update of a depth-`d` tree. One lane of a SIMD
  segment proves one update: either the in-place split of a run's gap (`head`) or a tail append
  (`append`); which one is a public per-lane selector. The lane computes the old and new Merkle
  paths of slot `idx` bottom-up over one shared sibling path: the `d` levels are one
  `UniformRowBlock` with `count = d`, so the descriptor stores one level's rows. Level `r` reads
  bit `r` of `idx` as `t_r = idx >>> r`, so `t_d = 0` is the range check `idx < 2^d`.
* **`gapFrameCircuit`**: the two 70-byte `NFT_STATE_V1 ‖ root ‖ next_free_le8` messages whose
  `TurboSHAKE` digests are the public statement.
* **`gapBridgeCircuit dom`**: the 22-word row `[en, dom, packed(13), out(7)]` between a hash
  channel and a `TurboSHAKE` sponge of domain `dom`.

Main results:
* `gapLane_sound`: a satisfying lane trace has canonical digests, `newLo < newHi`,
  `bound ≤ oldLo`, the head/append update shape, `idx < 2^d`, and the packed preimage of every
  hash tuple it emits is the 100-byte `left ‖ right` encoding of the right pair;
* `gapLane_merkle`: if every emitted tuple's output is the hash of its preimage, the lane's old
  and new roots are `SortedGapNft.merkleEvalPath` of the old and new leaf over one sibling path;
* `gapFrame_sound`, `gapBridge_sound`: the message packing and the bridge row.
-/

namespace PanZk.Zkvm.SortedGapNftSlabEmit

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabDsl

set_option autoImplicit false

/-! ## 1. Digests as words -/

/-- A 50-byte digest as 7 little-endian 64-bit words (word 6 holds the last 2 bytes). -/
abbrev Dig := Fin 7 → BitVec 64

/-- The digest stored at words `b, …, b + 6`. -/
def dg (w : Nat → BitVec 64) (b : Nat) : Dig := fun k => w (b + k.val)

/-- The 400-bit value of 7 little-endian limbs. -/
def v7 (x : Nat → Nat) : Nat :=
  x 0 + 2 ^ 64 * (x 1 + 2 ^ 64 * (x 2 + 2 ^ 64 * (x 3 + 2 ^ 64 * (x 4 + 2 ^ 64 *
    (x 5 + 2 ^ 64 * x 6)))))

/-- The 400-bit value of the digest at words `b, …, b + 6`. -/
def val (w : Nat → BitVec 64) (b : Nat) : Nat := v7 (fun k => (w (b + k)).toNat)

/-- A digest is canonical when its top 48 bits are zero. -/
def Canon (w : Nat → BitVec 64) (b : Nat) : Prop := (w (b + 6)).toNat < 2 ^ 16

/-- `a ‖ b`, two canonical 50-byte digests, as the 13 little-endian words of 100 bytes (the high
32 bits of the last word are zero). -/
def packList (a b : Dig) : List (BitVec 64) :=
  [a 0, a 1, a 2, a 3, a 4, a 5, a 6 ^^^ (b 0 <<< 16),
    (b 0 >>> 48) ^^^ (b 1 <<< 16), (b 1 >>> 48) ^^^ (b 2 <<< 16), (b 2 >>> 48) ^^^ (b 3 <<< 16),
    (b 3 >>> 48) ^^^ (b 4 <<< 16), (b 4 >>> 48) ^^^ (b 5 <<< 16), (b 5 >>> 48) ^^^ (b 6 <<< 16)]

/-- Word `6 + j` of `packList a b` (`j < 7`). -/
def packTail (a b : Dig) : Fin 7 → BitVec 64
  | ⟨0, _⟩ => a 6 ^^^ (b 0 <<< 16)
  | ⟨1, _⟩ => (b 0 >>> 48) ^^^ (b 1 <<< 16)
  | ⟨2, _⟩ => (b 1 >>> 48) ^^^ (b 2 <<< 16)
  | ⟨3, _⟩ => (b 2 >>> 48) ^^^ (b 3 <<< 16)
  | ⟨4, _⟩ => (b 3 >>> 48) ^^^ (b 4 <<< 16)
  | ⟨5, _⟩ => (b 4 >>> 48) ^^^ (b 5 <<< 16)
  | ⟨6, _⟩ => (b 5 >>> 48) ^^^ (b 6 <<< 16)

theorem packList_eq (a b : Dig) :
    packList a b = [a 0, a 1, a 2, a 3, a 4, a 5, packTail a b 0, packTail a b 1, packTail a b 2,
      packTail a b 3, packTail a b 4, packTail a b 5, packTail a b 6] := rfl

/-! ## 2. Linear forms over lists of words -/

/-- `op` applied to the XOR of the words `ws`, as a linear form (`op` distributes over XOR). -/
def bLin (ws : List Nat) (op : SlabShiftOp) : SlabLin := ⟨0#64, ws.map (fun i => (i, op))⟩

/-- XOR of the words `ws`. -/
def xorOf (w : Nat → BitVec 64) : List Nat → BitVec 64
  | [] => 0#64
  | i :: is => w i ^^^ xorOf w is

theorem bLin_eval (w : Nat → BitVec 64) (op : SlabShiftOp) (f : BitVec 64 → BitVec 64)
    (hf : ∀ x, op.eval x = f x) (h0 : f 0#64 = 0#64) (hx : ∀ x y, f (x ^^^ y) = f x ^^^ f y) :
    ∀ ws : List Nat, (bLin ws op).eval w = f (xorOf w ws)
  | [] => by rw [eval_eq]; show 0#64 ^^^ 0#64 = f 0#64; rw [h0]; rfl
  | i :: is => by
    have ih := bLin_eval w op f hf h0 hx is
    rw [eval_eq] at ih ⊢
    show 0#64 ^^^ termsXor w ((i, op) :: is.map (fun i => (i, op))) = _
    rw [termsXor_cons, xorOf, hx, hf]
    have : termsXor w (is.map (fun i => (i, op))) = f (xorOf w is) := by
      rw [← ih]; exact (BitVec.zero_xor).symm
    rw [this, BitVec.zero_xor]

theorem bLin_id (w : Nat → BitVec 64) (ws : List Nat) : (bLin ws .id).eval w = xorOf w ws :=
  bLin_eval w .id id (fun _ => rfl) rfl (fun _ _ => rfl) ws

theorem bLin_sll (w : Nat → BitVec 64) (s : UInt8) (hs : s.toNat < 64) (ws : List Nat) :
    (bLin ws (.sll s)).eval w = xorOf w ws <<< s.toNat :=
  bLin_eval w (.sll s) (· <<< s.toNat) (fun x => eval_sll s x hs) (BitVec.zero_shiftLeft _)
    (fun x y => BitVec.shiftLeft_xor_distrib x y _) ws

theorem bLin_srl (w : Nat → BitVec 64) (s : UInt8) (hs : s.toNat < 64) (ws : List Nat) :
    (bLin ws (.srl s)).eval w = xorOf w ws >>> s.toNat :=
  bLin_eval w (.srl s) (· >>> s.toNat) (fun x => eval_srl s x hs) BitVec.zero_ushiftRight
    (fun x y => BitVec.ushiftRight_xor_distrib x y _) ws

theorem xorOf_one (w : Nat → BitVec 64) (i : Nat) : xorOf w [i] = w i := by
  simp [xorOf]

/-! ## 3. Row shapes and their meaning -/

/-- `x >>> s = 0`, i.e. `x < 2^s`. -/
def hiZeroRow (x : Nat) (s : UInt8) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.shift x (.srl s)) SlabLin.zero

theorem hiZeroRow_sound (w : Nat → BitVec 64) (x : Nat) (s : UInt8) (hs : s.toNat < 64)
    (h : (hiZeroRow x s).Sat w) : (w x).toNat < 2 ^ s.toNat := by
  rw [hiZeroRow, eqLin_sat_iff, eval_shift, eval_zero, eval_srl s _ hs] at h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 this

/-- Word `x` equals the constant `c`. -/
def constRow (x : Nat) (c : BitVec 64) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.word x) (SlabLin.const c)

theorem constRow_sound (w : Nat → BitVec 64) (x : Nat) (c : BitVec 64)
    (h : (constRow x c).Sat w) : w x = c := by
  rw [constRow, eqLin_sat_iff, eval_word, eval_const] at h
  exact h

/-- Word `dst` is word `6 + j` of `a ‖ b` where limb `k` of `a` (of `b`) is the XOR of the words
`aw k` (`bw k`). -/
def packRow (dst : Nat) (aw bw : Nat → List Nat) : Fin 7 → SlabAndRow
  | ⟨0, _⟩ => SlabAndRow.eqLin (SlabLin.word dst) ((bLin (aw 6) .id).xor (bLin (bw 0) (.sll 16)))
  | ⟨k + 1, _⟩ => SlabAndRow.eqLin (SlabLin.word dst)
      ((bLin (bw k) (.srl 48)).xor (bLin (bw (k + 1)) (.sll 16)))

theorem packRow_sound (w : Nat → BitVec 64) (dst : Nat) (aw bw : Nat → List Nat) (j : Fin 7)
    (h : (packRow dst aw bw j).Sat w) :
    w dst = packTail (fun k => xorOf w (aw k)) (fun k => xorOf w (bw k)) j := by
  match j, h with
  | ⟨0, _⟩, h =>
    rw [packRow, eqLin_sat_iff, eval_word, eval_xor, bLin_id, bLin_sll w 16 (by decide)] at h
    exact h
  | ⟨k + 1, hk⟩, h =>
    rw [packRow, eqLin_sat_iff, eval_word, eval_xor, bLin_srl w 48 (by decide),
      bLin_sll w 16 (by decide)] at h
    rw [h]
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl

/-- `out = mask ? t : e` for a mask word in `{0, 2^64 - 1}`. -/
def muxRow (mask t e out : Nat) : SlabAndRow :=
  ⟨SlabLin.word mask, (SlabLin.word t).xor (SlabLin.word e), (SlabLin.word out).xor (SlabLin.word e)⟩

theorem muxRow_sound (w : Nat → BitVec 64) (mask t e out : Nat) (h : (muxRow mask t e out).Sat w) :
    w out = w e ^^^ (w mask &&& (w t ^^^ w e)) := by
  have h' : (w mask &&& (w t ^^^ w e)) ^^^ (w out ^^^ w e) = 0#64 := by
    have := h
    simp only [SlabAndRow.Sat, muxRow, eval_word, eval_xor] at this
    exact this
  have := BitVec.xor_eq_zero_iff.1 h'
  rw [this, ← BitVec.xor_assoc, BitVec.xor_comm (w e), BitVec.xor_assoc, BitVec.xor_self,
    BitVec.xor_zero]

/-- `mask &&& 1 = t ^ (tNext <<< 1)`: with `tNext = t >>> 1`, bit 0 of `mask` is bit 0 of `t`. -/
def bitRow (mask t tNext : Nat) : SlabAndRow :=
  ⟨SlabLin.word mask, SlabLin.const 1#64, (SlabLin.word t).xor (SlabLin.shift tNext (.sll 1))⟩

theorem low_bit_xor (x : BitVec 64) : x ^^^ ((x >>> 1) <<< 1) = x &&& 1#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  rcases i with _ | i <;> simp_all [Nat.add_comm]

theorem and_one_toNat (x : BitVec 64) : (x &&& 1#64).toNat = x.toNat % 2 := by
  rw [BitVec.toNat_and]
  show x.toNat &&& 1 = x.toNat % 2
  exact Nat.and_one_is_mod x.toNat

/-- The selector words of a mux: `mask` is all-ones iff `t` is odd. -/
theorem mask_bit (w : Nat → BitVec 64) (mask t tNext : Nat)
    (hb : (boolRow mask).Sat w) (hbit : (bitRow mask t tNext).Sat w) (hsh : w tNext = w t >>> 1) :
    (w mask = BitVec.allOnes 64 ∧ (w t).toNat % 2 = 1) ∨ (w mask = 0#64 ∧ (w t).toNat % 2 = 0) := by
  have hm := boolRow_sound mask w hb
  have h' : (w mask &&& 1#64) ^^^ (w t ^^^ (w tNext <<< 1)) = 0#64 := by
    have := hbit
    simp only [SlabAndRow.Sat, bitRow, eval_word, eval_xor, eval_const, eval_shift,
      eval_sll 1 _ (by decide)] at this
    exact this
  have heq := BitVec.xor_eq_zero_iff.1 h'
  rw [hsh, low_bit_xor] at heq
  rcases hm with hm | hm
  · right
    refine ⟨hm, ?_⟩
    rw [hm, BitVec.zero_and] at heq
    have hn := congrArg BitVec.toNat heq
    rw [and_one_toNat] at hn
    simp at hn
    omega
  · left
    refine ⟨hm, ?_⟩
    rw [hm, BitVec.allOnes_and] at heq
    have hn := congrArg BitVec.toNat heq
    rw [and_one_toNat] at hn
    simp at hn
    omega

/-! ## 4. One Merkle level (the block template)

Template codes `0 … 50` are the level's own words, `51 + j` is word `j` of the next level:

| code      | word                                   |
|-----------|----------------------------------------|
| `0`       | `t = idx >>> r`                        |
| `1 … 7`   | old path digest entering the level     |
| `8 … 14`  | new path digest entering the level     |
| `15 … 21` | sibling                                |
| `22`      | mask, all-ones iff bit `r` of `idx`    |
| `23 … 29` | old left child                         |
| `30 … 36` | new left child                         |
| `37 … 43` | packed words `6 … 12` of the old node  |
| `44 … 50` | packed words `6 … 12` of the new node  |

The right child is `left ⊕ cur ⊕ sib`, so it needs no words: the packing rows take it as a
three-term linear form. -/

/-- Words per level. -/
def levelStride : Nat := 51

/-- Words of a level that the next level's rows read (`t`, old and new digests). -/
def levelCarry : Nat := 15

/-- Old packing rows of a level: limb `k` of the left child is word `23 + k`, of the right child
`23 + k ⊕ 1 + k ⊕ 15 + k`. -/
def levelPackOld : List SlabAndRow :=
  (List.finRange 7).map (fun (j : Fin 7) => packRow (37 + j.val) (fun k => [23 + k]) (fun k => [23 + k, 1 + k, 15 + k]) j)

def levelPackNew : List SlabAndRow :=
  (List.finRange 7).map (fun (j : Fin 7) => packRow (44 + j.val) (fun k => [30 + k]) (fun k => [30 + k, 8 + k, 15 + k]) j)

def levelRows : List SlabAndRow :=
  [hiZeroRow 21 16, SlabAndRow.eqLin (SlabLin.word 51) (SlabLin.shift 0 (.srl 1)), boolRow 22,
    bitRow 22 0 51] ++
  (List.range 7).map (fun k => muxRow 22 (15 + k) (1 + k) (23 + k)) ++
  (List.range 7).map (fun k => muxRow 22 (15 + k) (8 + k) (30 + k)) ++
  levelPackOld ++ levelPackNew

/-- The packed preimage words of a node hash: the left child's words `0 … 5` and the packed
words `6 … 12`, at template codes `left` and `packed`. -/
def packedCodes (left packed : Nat) : List Nat :=
  [left, left + 1, left + 2, left + 3, left + 4, left + 5,
    packed, packed + 1, packed + 2, packed + 3, packed + 4, packed + 5, packed + 6]

/-- `cond ? a : b` on digests. -/
def pick (c : Prop) [Decidable c] (a b : Dig) : Dig := if c then a else b

/-- What the rows of one level say about the words it sees. -/
structure LevelSpec (v : Nat → BitVec 64) : Prop where
  sibCanon : Canon v 15
  shift : v 51 = v 0 >>> 1
  packOld : (packedCodes 23 37).map v =
    packList (pick ((v 0).toNat % 2 = 1) (dg v 15) (dg v 1)) (pick ((v 0).toNat % 2 = 1) (dg v 1) (dg v 15))
  packNew : (packedCodes 30 44).map v =
    packList (pick ((v 0).toNat % 2 = 1) (dg v 15) (dg v 8)) (pick ((v 0).toNat % 2 = 1) (dg v 8) (dg v 15))

theorem mem_levelRows_mux_old {k : Nat} (hk : k < 7) : muxRow 22 (15 + k) (1 + k) (23 + k) ∈ levelRows := by
  unfold levelRows
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))))

theorem mem_levelRows_mux_new {k : Nat} (hk : k < 7) : muxRow 22 (15 + k) (8 + k) (30 + k) ∈ levelRows := by
  unfold levelRows
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inr (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)))

/-- Mux of one side: with `mask` all-ones the left child is the sibling and `left ⊕ cur ⊕ sib`
is `cur`; with `mask = 0` the left child is `cur` and the right one the sibling. -/
theorem mux_side (v : Nat → BitVec 64) (cur left : Nat) (bit : Prop) [Decidable bit]
    (hmux : ∀ k, k < 7 → v (left + k) = v (cur + k) ^^^ (v 22 &&& (v (15 + k) ^^^ v (cur + k))))
    (hm : (v 22 = BitVec.allOnes 64 ∧ bit) ∨ (v 22 = 0#64 ∧ ¬ bit)) :
    (fun k : Fin 7 => xorOf v [left + k]) = pick bit (dg v 15) (dg v cur) ∧
    (fun k : Fin 7 => xorOf v [left + k, cur + k, 15 + k]) = pick bit (dg v cur) (dg v 15) := by
  rcases hm with ⟨hm, hb⟩ | ⟨hm, hb⟩
  · have hl : ∀ k, k < 7 → v (left + k) = v (15 + k) := by
      intro k hk
      rw [hmux k hk, hm, BitVec.allOnes_and, ← BitVec.xor_assoc, BitVec.xor_comm (v (cur + k)),
        BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    refine ⟨funext fun k => ?_, funext fun k => ?_⟩
    · simp only [xorOf, BitVec.xor_zero, pick, hb, ↓reduceIte, dg, hl k k.2]
    · simp only [xorOf, BitVec.xor_zero, pick, hb, ↓reduceIte, dg, hl k k.2]
      rw [BitVec.xor_comm, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · have hl : ∀ k, k < 7 → v (left + k) = v (cur + k) := by
      intro k hk
      rw [hmux k hk, hm, BitVec.zero_and, BitVec.xor_zero]
    refine ⟨funext fun k => ?_, funext fun k => ?_⟩
    · simp only [xorOf, BitVec.xor_zero, pick, hb, ↓reduceIte, dg, hl k k.2]
    · simp only [xorOf, BitVec.xor_zero, pick, hb, ↓reduceIte, dg, hl k k.2]
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem pack_codes (v : Nat → BitVec 64) (left packed : Nat) (a b : Dig)
    (hl : ∀ k : Fin 7, v (left + k) = a k)
    (hp : ∀ j : Fin 7, v (packed + j) = packTail a b j) :
    (packedCodes left packed).map v = packList a b := by
  have h0 : v (left + 0) = a 0 := hl 0
  have h1 : v (left + 1) = a 1 := hl 1
  have h2 : v (left + 2) = a 2 := hl 2
  have h3 : v (left + 3) = a 3 := hl 3
  have h4 : v (left + 4) = a 4 := hl 4
  have h5 : v (left + 5) = a 5 := hl 5
  have p0 : v (packed + 0) = packTail a b 0 := hp 0
  have p1 : v (packed + 1) = packTail a b 1 := hp 1
  have p2 : v (packed + 2) = packTail a b 2 := hp 2
  have p3 : v (packed + 3) = packTail a b 3 := hp 3
  have p4 : v (packed + 4) = packTail a b 4 := hp 4
  have p5 : v (packed + 5) = packTail a b 5 := hp 5
  have p6 : v (packed + 6) = packTail a b 6 := hp 6
  rw [Nat.add_zero] at h0 p0
  rw [packList_eq]
  simp only [packedCodes, List.map_cons, List.map_nil]
  rw [h0, h1, h2, h3, h4, h5, p0, p1, p2, p3, p4, p5, p6]

theorem levelRows_sound (v : Nat → BitVec 64) (h : ∀ row ∈ levelRows, row.Sat v) : LevelSpec v := by
  have hcanon : (hiZeroRow 21 16).Sat v := h _ (by simp [levelRows])
  have hsh : (SlabAndRow.eqLin (SlabLin.word 51) (SlabLin.shift 0 (.srl 1))).Sat v :=
    h _ (by simp [levelRows])
  have hb : (boolRow 22).Sat v := h _ (by simp [levelRows])
  have hbit : (bitRow 22 0 51).Sat v := h _ (by simp [levelRows])
  have hshift : v 51 = v 0 >>> 1 := by
    rw [eqLin_sat_iff, eval_word, eval_shift, eval_srl 1 _ (by decide)] at hsh
    exact hsh
  have hm := mask_bit v 22 0 51 hb hbit hshift
  have hm' : (v 22 = BitVec.allOnes 64 ∧ (v 0).toNat % 2 = 1) ∨
      (v 22 = 0#64 ∧ ¬ (v 0).toNat % 2 = 1) := by
    rcases hm with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  have hmo := mux_side v 1 23 _ (fun k hk => muxRow_sound v _ _ _ _ (h _ (mem_levelRows_mux_old hk))) hm'
  have hmn := mux_side v 8 30 _ (fun k hk => muxRow_sound v _ _ _ _ (h _ (mem_levelRows_mux_new hk))) hm'
  refine ⟨?_, hshift, ?_, ?_⟩
  · have := hiZeroRow_sound v 21 16 (by decide) hcanon
    exact this
  · apply pack_codes v 23 37
    · intro k
      have := congrFun hmo.1 k; simp only [xorOf, BitVec.xor_zero] at this; exact this
    · intro j
      have hr := packRow_sound v (37 + j) (fun k => [23 + k]) (fun k => [23 + k, 1 + k, 15 + k]) j
        (h _ (by unfold levelRows levelPackOld; simp only [List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨j, List.mem_finRange j, rfl⟩)))
      rw [hr, hmo.1, hmo.2]
  · apply pack_codes v 30 44
    · intro k
      have := congrFun hmn.1 k; simp only [xorOf, BitVec.xor_zero] at this; exact this
    · intro j
      have hr := packRow_sound v (44 + j) (fun k => [30 + k]) (fun k => [30 + k, 8 + k, 15 + k]) j
        (h _ (by unfold levelRows levelPackNew; simp only [List.mem_append, List.mem_map]; exact Or.inr ⟨j, List.mem_finRange j, rfl⟩))
      rw [hr, hmn.1, hmn.2]

/-! ## 5. 400-bit comparisons -/

theorem lex_lt (x y : Nat → Nat) (hx : ∀ j, j < 7 → x j < 2 ^ 64) (hy : ∀ j, j < 7 → y j < 2 ^ 64)
    (k : Nat) (hk : k < 7) (hlt : x k < y k) (heq : ∀ j, k < j → j < 7 → x j = y j) :
    v7 x < v7 y := by
  have := hx 0 (by decide); have := hx 1 (by decide); have := hx 2 (by decide)
  have := hx 3 (by decide); have := hx 4 (by decide); have := hx 5 (by decide)
  have := hx 6 (by decide); have := hy 0 (by decide); have := hy 1 (by decide)
  have := hy 2 (by decide); have := hy 3 (by decide); have := hy 4 (by decide)
  have := hy 5 (by decide); have := hy 6 (by decide)
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have e1 := heq 1 (by decide) (by decide); have e2 := heq 2 (by decide) (by decide); have e3 := heq 3 (by decide) (by decide); have e4 := heq 4 (by decide) (by decide); have e5 := heq 5 (by decide) (by decide); have e6 := heq 6 (by decide) (by decide)
    unfold v7 at *; omega
  · have e2 := heq 2 (by decide) (by decide); have e3 := heq 3 (by decide) (by decide); have e4 := heq 4 (by decide) (by decide); have e5 := heq 5 (by decide) (by decide); have e6 := heq 6 (by decide) (by decide)
    unfold v7 at *; omega
  · have e3 := heq 3 (by decide) (by decide); have e4 := heq 4 (by decide) (by decide); have e5 := heq 5 (by decide) (by decide); have e6 := heq 6 (by decide) (by decide)
    unfold v7 at *; omega
  · have e4 := heq 4 (by decide) (by decide); have e5 := heq 5 (by decide) (by decide); have e6 := heq 6 (by decide) (by decide)
    unfold v7 at *; omega
  · have e5 := heq 5 (by decide) (by decide); have e6 := heq 6 (by decide) (by decide)
    unfold v7 at *; omega
  · have e6 := heq 6 (by decide) (by decide)
    unfold v7 at *; omega
  · unfold v7 at *; omega

theorem toNat_lt64 (x : BitVec 64) : x.toNat < 2 ^ 64 := x.isLt

theorem op_word (w : Nat → BitVec 64) (i : Nat) : (Op.word i).val w = w i := by
  simp only [Op.val, Op.lin, eval_word]

theorem op_const (w : Nat → BitVec 64) (c : BitVec 64) : (Op.const c).val w = c := rfl

/-- Limb `k` of `a` is below limb `k` of `b`, and the limbs above `k` agree. -/
def ltKind (a b k : Nat) : List Atom :=
  .lt (.word (a + k)) (.word (b + k)) ::
    (List.range (6 - k)).map (fun j => .eq (.word (a + (k + 1 + j))) (.word (b + (k + 1 + j))))

/-- All 7 limbs agree. -/
def eqKind (a b : Nat) : List Atom := (List.range 7).map (fun j => .eq (.word (a + j)) (.word (b + j)))

/-- `val a < val b`: one kind per most significant differing limb. -/
def lt400Row (a b : Nat) : MuxRow := ⟨[], (List.range 7).map (ltKind a b)⟩

/-- `val a ≤ val b`. -/
def le400Row (a b : Nat) : MuxRow := ⟨[], (List.range 7).map (ltKind a b) ++ [eqKind a b]⟩

theorem ltKind_sound (w : Nat → BitVec 64) (a b k : Nat) (hk : k < 7)
    (h : ∀ x ∈ ltKind a b k, x.Holds [] w) : val w a < val w b := by
  apply lex_lt _ _ (fun j _ => toNat_lt64 _) (fun j _ => toNat_lt64 _) k hk
  · have := h _ List.mem_cons_self
    simpa only [Atom.Holds, op_word] using this
  · intro j hkj hj
    have := h _ (List.mem_cons_of_mem _
      (List.mem_map.2 ⟨j - k - 1, List.mem_range.2 (by omega), rfl⟩))
    simp only [Atom.Holds, op_word] at this
    rw [show k + 1 + (j - k - 1) = j by omega] at this
    show (w (a + j)).toNat = (w (b + j)).toNat
    rw [this]

theorem eqKind_sound (w : Nat → BitVec 64) (a b : Nat)
    (h : ∀ x ∈ eqKind a b, x.Holds [] w) : val w a = val w b := by
  have e : ∀ j, j < 7 → w (a + j) = w (b + j) := by
    intro j hj
    have := h _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
    simpa only [Atom.Holds, op_word] using this
  have e0 : w a = w b := by simpa using e 0 (by decide)
  unfold val v7
  simp only [Nat.add_zero, e0, e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide),
    e 5 (by decide), e 6 (by decide)]

theorem lt400Row_sound (w : Nat → BitVec 64) (a b : Nat) (h : (lt400Row a b).Holds [] w) :
    val w a < val w b := by
  rcases h.2 with h | ⟨as, has, hall⟩
  · simp [lt400Row] at h
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 has
    exact ltKind_sound w a b k (List.mem_range.1 hk) hall

theorem le400Row_sound (w : Nat → BitVec 64) (a b : Nat) (h : (le400Row a b).Holds [] w) :
    val w a ≤ val w b := by
  rcases h.2 with h | ⟨as, has, hall⟩
  · simp [le400Row] at h
  · rcases List.mem_append.1 has with has | has
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 has
      exact Nat.le_of_lt (ltKind_sound w a b k (List.mem_range.1 hk) hall)
    · rw [List.mem_singleton] at has
      subst has
      exact Nat.le_of_eq (eqKind_sound w a b hall)

/-! ## 6. The lane circuit -/

def wEn : Nat := 0
def wDomLeaf : Nat := 1
def wDomNode : Nat := 2
def wTailIn : Nat := 3
def wTailOut : Nat := 4
def wPreNext : Nat := 5
def wOldLo : Nat := 6
def wOldHi : Nat := 13
def wNewLo : Nat := 20
def wNewHi : Nat := 27
def wBound : Nat := 34
def wPOldLeaf : Nat := 41
def wPNewLeaf : Nat := 48
/-- First word of level 0. -/
def wLevels : Nat := 55

/-- Word `j` of level `r`; level `d` is the root (only its `levelCarry` words exist). -/
def lvl (r j : Nat) : Nat := wLevels + r * levelStride + j

/-- `idx`: `t` of level 0. -/
def wIdx : Nat := wLevels

/-- First auxiliary word of the comparison rows (the head selector). -/
def auxBase (d : Nat) : Nat := lvl d levelCarry

/-- Head kind: the run's gap `(lo, hi)` at `idx < preNext` becomes `(lo, nf₀)`; the tail is
unchanged. -/
def headKind : List Atom :=
  (List.range 7).map (fun k => .eq (.word (wNewLo + k)) (.word (wOldLo + k))) ++
    [.lt (.word wIdx) (.word wPreNext), .eq (.word wTailOut) (.word wTailIn)]

/-- Append kind: the empty slot `idx = tailIn` gets a leaf, and the tail advances by one. -/
def appendKind : List Atom :=
  (List.range 7).map (fun k => .eq (.word (wOldLo + k)) (.const 0#64)) ++
    (List.range 7).map (fun k => .eq (.word (wOldHi + k)) (.const 0#64)) ++
    [.eq (.word wIdx) (.word wTailIn), .add (.word wTailIn) (.const 1#64) (.word wTailOut)]

def kindRow : MuxRow := ⟨[], [headKind, appendKind]⟩

/-- The comparison rows: update kind (selectors `auxBase d`, `auxBase d + 1`), `newLo < newHi`,
`bound ≤ oldLo`. -/
def cmpRows : List MuxRow := [kindRow, lt400Row wNewLo wNewHi, le400Row wBound wOldLo]

theorem cmpRows_width : (cmpRows.map MuxRow.width).sum = 33 := by decide

def levelBlock (d : Nat) : UniformRowBlock where
  count := d
  idxBase := 0
  refs := (List.range (levelStride + levelCarry)).map (fun j => .affine (wLevels + j) levelStride)
  templateAndRows := levelRows

def leafPackOld : List SlabAndRow :=
  (List.finRange 7).map (fun (j : Fin 7) => packRow (wPOldLeaf + j.val) (fun k => [wOldLo + k]) (fun k => [wOldHi + k]) j)

def leafPackNew : List SlabAndRow :=
  (List.finRange 7).map (fun (j : Fin 7) => packRow (wPNewLeaf + j.val) (fun k => [wNewLo + k]) (fun k => [wNewHi + k]) j)

def laneFixedRows (d : Nat) : List SlabAndRow :=
  [hiZeroRow wEn 1, constRow wDomLeaf 0x1A#64, constRow wDomNode 0x1B#64,
    hiZeroRow (wOldLo + 6) 16, hiZeroRow (wOldHi + 6) 16, hiZeroRow (wNewLo + 6) 16,
    hiZeroRow (wNewHi + 6) 16, hiZeroRow (wBound + 6) 16,
    SlabAndRow.eqLin (SlabLin.word (lvl d 0)) SlabLin.zero] ++ leafPackOld ++ leafPackNew

/-- **The lane circuit of a depth-`d` tree.** -/
def gapLaneCircuit (d : Nat) : SlabCircuit where
  numWords := auxBase d + 33
  pubIoWords := []
  andRows := laneFixedRows d ++ (compileRows cmpRows (auxBase d)).1
  shoutReads := (compileRows cmpRows (auxBase d)).2
  blocks := [levelBlock d]

/-- Preimage words of the old and new leaf hashes. -/
def leafTupleOld : List Nat := packedCodes wOldLo wPOldLeaf
def leafTupleNew : List Nat := packedCodes wNewLo wPNewLeaf

/-- Preimage words of the old and new node hashes of level `r`. -/
def nodeTupleOld (r : Nat) : List Nat := (packedCodes 23 37).map (lvl r)
def nodeTupleNew (r : Nat) : List Nat := (packedCodes 30 44).map (lvl r)

/-- Bit `r` of `idx`. -/
def bitOf (w : Nat → BitVec 64) (r : Nat) : Prop := (w wIdx).toNat / 2 ^ r % 2 = 1

instance (w : Nat → BitVec 64) (r : Nat) : Decidable (bitOf w r) :=
  inferInstanceAs (Decidable (_ = _))

/-- What a satisfying lane trace says. -/
structure LaneSpec (d : Nat) (w : Nat → BitVec 64) : Prop where
  en : (w wEn).toNat < 2
  domLeaf : w wDomLeaf = 0x1A#64
  domNode : w wDomNode = 0x1B#64
  canonOldLo : Canon w wOldLo
  canonOldHi : Canon w wOldHi
  canonNewLo : Canon w wNewLo
  canonNewHi : Canon w wNewHi
  canonBound : Canon w wBound
  sibCanon : ∀ r, r < d → Canon w (lvl r 15)
  idxLt : (w wIdx).toNat < 2 ^ d
  ordered : val w wNewLo < val w wNewHi
  bounded : val w wBound ≤ val w wOldLo
  head : w (auxBase d) = BitVec.allOnes 64 →
    (∀ k, k < 7 → w (wNewLo + k) = w (wOldLo + k)) ∧
      (w wIdx).toNat < (w wPreNext).toNat ∧ w wTailOut = w wTailIn
  append : w (auxBase d + 1) = BitVec.allOnes 64 →
    (∀ k, k < 7 → w (wOldLo + k) = 0#64 ∧ w (wOldHi + k) = 0#64) ∧
      w wIdx = w wTailIn ∧ (w wTailIn).toNat + 1 = (w wTailOut).toNat
  leafOld : leafTupleOld.map w = packList (dg w wOldLo) (dg w wOldHi)
  leafNew : leafTupleNew.map w = packList (dg w wNewLo) (dg w wNewHi)
  nodeOld : ∀ r, r < d → (nodeTupleOld r).map w =
    packList (pick (bitOf w r) (dg w (lvl r 15)) (dg w (lvl r 1)))
      (pick (bitOf w r) (dg w (lvl r 1)) (dg w (lvl r 15)))
  nodeNew : ∀ r, r < d → (nodeTupleNew r).map w =
    packList (pick (bitOf w r) (dg w (lvl r 15)) (dg w (lvl r 8)))
      (pick (bitOf w r) (dg w (lvl r 8)) (dg w (lvl r 15)))

theorem view_lt (d r j : Nat) (w : Nat → BitVec 64) (hj : j < 66) :
    (levelBlock d).view r w j = w (lvl r j) := by
  have hj' : j < levelStride + levelCarry := hj
  simp only [UniformRowBlock.view, levelBlock, List.getElem?_map, List.getElem?_range hj',
    Option.map_some, BlockRef.value]
  congr 1
  simp only [lvl, wLevels, levelStride]
  omega

theorem dg_view (d r b : Nat) (w : Nat → BitVec 64) (hb : b + 7 ≤ 66) :
    dg ((levelBlock d).view r w) b = dg w (lvl r b) := by
  funext k
  simp only [dg]
  rw [view_lt d r _ w (by omega)]
  congr 1
  simp only [lvl]
  omega

theorem pick_congr {c c' : Prop} [Decidable c] [Decidable c'] (h : c ↔ c') (a b : Dig) :
    pick c a b = pick c' a b := by
  by_cases hc : c
  · simp [pick, hc, h.1 hc]
  · simp [pick, hc, (not_congr h).1 hc]

theorem kindRow_sound (w : Nat → BitVec 64) (e : Nat)
    (hr : ∀ x ∈ (kindRow.compile e).1, x.Sat w) (hs : ∀ rd ∈ (kindRow.compile e).2, rd.Sat [] w) :
    (w e = BitVec.allOnes 64 → ∀ a ∈ headKind, a.Holds [] w) ∧
      (w (e + 1) = BitVec.allOnes 64 → ∀ a ∈ appendKind, a.Holds [] w) := by
  have hk : ∀ x ∈ (compileKinds kindRow.kinds e (e + kindRow.kinds.length)).1, x.Sat w := by
    intro x hx
    apply hr x
    simp only [MuxRow.compile, List.mem_append]
    exact Or.inl (Or.inr hx)
  have hks : ∀ rd ∈ (compileKinds kindRow.kinds e (e + kindRow.kinds.length)).2, rd.Sat [] w := by
    intro rd hrd
    apply hs rd
    simp only [MuxRow.compile, List.mem_append]
    exact Or.inl hrd
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · exact compileKinds_sound [] w kindRow.kinds e _ hk hks 0 (by decide) (by simpa using h1)
  · exact compileKinds_sound [] w kindRow.kinds e _ hk hks 1 (by decide) h1

theorem eq_atom {w : Nat → BitVec 64} {i j : Nat} (h : (Atom.eq (.word i) (.word j)).Holds [] w) :
    w i = w j := by
  simpa only [Atom.Holds, op_word] using h

theorem eq0_atom {w : Nat → BitVec 64} {i : Nat} (h : (Atom.eq (.word i) (.const 0#64)).Holds [] w) :
    w i = 0#64 := by
  simpa only [Atom.Holds, op_word, op_const] using h

/-- **Soundness of the lane circuit.** -/
theorem gapLane_sound (d : Nat) (w : Nat → BitVec 64) (h : (gapLaneCircuit d).Sat [] w) :
    LaneSpec d w := by
  obtain ⟨_, hb, ha, _, hrd⟩ := (sat_iff_blocks _ _ _).1 h
  have hblk : (levelBlock d).Sat [] w := hb _ List.mem_cons_self
  have hfix : ∀ row ∈ laneFixedRows d, row.Sat w := fun row hr => ha row (List.mem_append_left _ hr)
  have hcmp : ∀ row ∈ (compileRows cmpRows (auxBase d)).1, row.Sat w :=
    fun row hr => ha row (List.mem_append_right _ hr)
  have hcmpr : ∀ rd ∈ (compileRows cmpRows (auxBase d)).2, rd.Sat [] w := hrd
  have hholds := compileRows_sound [] w cmpRows (auxBase d) hcmp hcmpr
  have hkind := kindRow_sound w (auxBase d)
    (fun x hx => hcmp x (by simp only [cmpRows, compileRows, List.mem_append]; exact Or.inl hx))
    (fun rd hx => hcmpr rd (by simp only [cmpRows, compileRows, List.mem_append]; exact Or.inl hx))
  have hlev : ∀ r, r < d → LevelSpec ((levelBlock d).view r w) :=
    fun r hr => levelRows_sound _ (hblk r hr).1
  have hbase : ∀ row ∈ [hiZeroRow wEn 1, constRow wDomLeaf 0x1A#64, constRow wDomNode 0x1B#64,
      hiZeroRow (wOldLo + 6) 16, hiZeroRow (wOldHi + 6) 16, hiZeroRow (wNewLo + 6) 16,
      hiZeroRow (wNewHi + 6) 16, hiZeroRow (wBound + 6) 16,
      SlabAndRow.eqLin (SlabLin.word (lvl d 0)) SlabLin.zero], row.Sat w :=
    fun row hr => hfix row (List.mem_append_left _ (List.mem_append_left _ hr))
  -- `t_r = idx >>> r`
  have ht : ∀ r, r ≤ d → (w (lvl r 0)).toNat = (w wIdx).toNat / 2 ^ r := by
    intro r
    induction r with
    | zero => intro _; simp [lvl, wIdx]
    | succ r ih =>
      intro hr
      have hs := (hlev r (by omega)).shift
      rw [view_lt d r 51 w (by decide), view_lt d r 0 w (by decide)] at hs
      rw [show lvl (r + 1) 0 = lvl r 51 by simp only [lvl, levelStride, Nat.succ_mul]; omega, hs,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ih (by omega), Nat.div_div_eq_div_mul,
        ← Nat.pow_succ]
  have hbit : ∀ r, r < d → (((levelBlock d).view r w 0).toNat % 2 = 1 ↔ bitOf w r) := by
    intro r hr
    rw [view_lt d r 0 w (by decide), ht r (by omega)]
    rfl
  have hcanon := fun (x : Nat) (hx : hiZeroRow (x + 6) 16 ∈ [hiZeroRow wEn 1, constRow wDomLeaf 0x1A#64,
      constRow wDomNode 0x1B#64, hiZeroRow (wOldLo + 6) 16, hiZeroRow (wOldHi + 6) 16,
      hiZeroRow (wNewLo + 6) 16, hiZeroRow (wNewHi + 6) 16, hiZeroRow (wBound + 6) 16,
      SlabAndRow.eqLin (SlabLin.word (lvl d 0)) SlabLin.zero]) =>
    (hiZeroRow_sound w (x + 6) 16 (by decide) (hbase _ hx) : Canon w x)
  have hlt := lt400Row_sound w wNewLo wNewHi (hholds _ (by simp [cmpRows]))
  have hle := le400Row_sound w wBound wOldLo (hholds _ (by simp [cmpRows]))
  refine ⟨?_, ?_, ?_, hcanon wOldLo (by simp), hcanon wOldHi (by simp), hcanon wNewLo (by simp),
    hcanon wNewHi (by simp), hcanon wBound (by simp), ?_, ?_, hlt, hle, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hiZeroRow_sound w wEn 1 (by decide) (hbase _ (by simp))
  · exact constRow_sound w _ _ (hbase _ (by simp))
  · exact constRow_sound w _ _ (hbase _ (by simp))
  · intro r hr
    have := (hlev r hr).sibCanon
    unfold Canon at this ⊢
    rw [view_lt d r _ w (by decide)] at this
    rw [show lvl r 15 + 6 = lvl r (15 + 6) by simp only [lvl]]
    exact this
  · have h0 := hbase (SlabAndRow.eqLin (SlabLin.word (lvl d 0)) SlabLin.zero) (by simp)
    rw [eqLin_sat_iff, eval_word, eval_zero] at h0
    have := ht d (Nat.le_refl d)
    rw [h0] at this
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 this.symm
  · intro hsel
    have hk := hkind.1 hsel
    refine ⟨fun k hk7 => eq_atom (hk _ (List.mem_append_left _
      (List.mem_map.2 ⟨k, List.mem_range.2 hk7, rfl⟩))), ?_, ?_⟩
    · have := hk _ (List.mem_append_right _ List.mem_cons_self)
      simpa only [Atom.Holds, op_word] using this
    · exact eq_atom (hk _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  · intro hsel
    have hk := hkind.2 hsel
    refine ⟨fun k hk7 => ⟨eq0_atom (hk _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨k, List.mem_range.2 hk7, rfl⟩)))), eq0_atom (hk _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.2 ⟨k, List.mem_range.2 hk7, rfl⟩))))⟩, ?_, ?_⟩
    · exact eq_atom (hk _ (List.mem_append_right _ List.mem_cons_self))
    · have := hk _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
      simpa only [Atom.Holds, op_word, op_const, BitVec.toNat_ofNat] using this
  · apply pack_codes w wOldLo wPOldLeaf _ _ (fun _ => rfl)
    intro j
    rw [packRow_sound w _ _ _ j (hfix _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩))))]
    congr 1 <;> funext k <;> simp [xorOf, dg]
  · apply pack_codes w wNewLo wPNewLeaf _ _ (fun _ => rfl)
    intro j
    rw [packRow_sound w _ _ _ j (hfix _ (List.mem_append_right _
      (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)))]
    congr 1 <;> funext k <;> simp [xorOf, dg]
  · intro r hr
    have hp := (hlev r hr).packOld
    have hmap : (nodeTupleOld r).map w = (packedCodes 23 37).map ((levelBlock d).view r w) := by
      rw [nodeTupleOld, List.map_map]
      apply List.map_congr_left
      intro c hc
      simp only [packedCodes, List.mem_cons, List.mem_nil_iff, or_false] at hc
      exact (view_lt d r c w (by omega)).symm
    rw [hmap, hp, dg_view d r 15 w (by decide), dg_view d r 1 w (by decide),
      pick_congr (hbit r hr), pick_congr (hbit r hr)]
  · intro r hr
    have hp := (hlev r hr).packNew
    have hmap : (nodeTupleNew r).map w = (packedCodes 30 44).map ((levelBlock d).view r w) := by
      rw [nodeTupleNew, List.map_map]
      apply List.map_congr_left
      intro c hc
      simp only [packedCodes, List.mem_cons, List.mem_nil_iff, or_false] at hc
      exact (view_lt d r c w (by omega)).symm
    rw [hmap, hp, dg_view d r 15 w (by decide), dg_view d r 8 w (by decide),
      pick_congr (hbit r hr), pick_congr (hbit r hr)]

/-! ## 7. The lane's roots are Merkle path evaluations -/

/-- A path evaluated bottom-up: level `r` reads bit `r` of `idx`. -/
def upPath {D : Type} (HN : D → D → D) (idx : Nat) (leaf : D) (sib : Nat → D) : Nat → D
  | 0 => leaf
  | r + 1 => if idx / 2 ^ r % 2 = 1 then HN (sib r) (upPath HN idx leaf sib r)
    else HN (upPath HN idx leaf sib r) (sib r)

theorem bit_mod {idx d r : Nat} (h : r < d) : idx % 2 ^ d / 2 ^ r % 2 = idx / 2 ^ r % 2 := by
  have hd : 2 ^ d = 2 ^ r * 2 ^ (d - r) := by rw [← Nat.pow_add]; congr 1; omega
  rw [hd, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  have := Nat.pow_dvd_pow 2 (show 1 ≤ d - r by omega)
  simpa using this

theorem upPath_mod {D : Type} (HN : D → D → D) (idx : Nat) (leaf : D) (sib : Nat → D) (d : Nat) :
    ∀ r, r ≤ d → upPath HN (idx % 2 ^ d) leaf sib r = upPath HN idx leaf sib r
  | 0, _ => rfl
  | r + 1, h => by
    simp only [upPath, bit_mod (show r < d by omega), upPath_mod HN idx leaf sib d r (by omega)]

/-- **Bottom-up equals top-down.** The sibling list of `merkleEvalPath` is top level first. -/
theorem upPath_eq {D : Type} (HN : D → D → D) (leaf : D) (sib : Nat → D) :
    ∀ (d idx : Nat), upPath HN idx leaf sib d =
      SortedGapNft.merkleEvalPath HN d idx leaf ((List.range d).reverse.map sib)
  | 0, _ => rfl
  | d + 1, idx => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons]
    simp only [SortedGapNft.merkleEvalPath]
    rw [← upPath_eq HN leaf sib d (idx % 2 ^ d), upPath_mod HN idx leaf sib d d (Nat.le_refl d)]
    rfl

/-- The sibling path of a lane, top level first. -/
def sibPath (d : Nat) (w : Nat → BitVec 64) : List Dig := (List.range d).reverse.map (fun r => dg w (lvl r 15))

/-- Node hash of the sorted-gap tree over a digest hash `H dom preimage`. -/
def nodeHash (H : BitVec 64 → List (BitVec 64) → Dig) (l r : Dig) : Dig := H 0x1B#64 (packList l r)

/-- Leaf hash of the gap `(lo, hi)`. -/
def leafHash (H : BitVec 64 → List (BitVec 64) → Dig) (lo hi : Dig) : Dig := H 0x1A#64 (packList lo hi)

theorem chain_up (H : BitVec 64 → List (BitVec 64) → Dig) (d : Nat) (w : Nat → BitVec 64)
    (cur : Nat → Dig) (leaf : Dig) (h0 : cur 0 = leaf)
    (hs : ∀ r, r < d → cur (r + 1) = nodeHash H (pick (bitOf w r) (dg w (lvl r 15)) (cur r))
      (pick (bitOf w r) (cur r) (dg w (lvl r 15)))) :
    ∀ r, r ≤ d → cur r = upPath (nodeHash H) (w wIdx).toNat leaf (fun r => dg w (lvl r 15)) r
  | 0, _ => h0
  | r + 1, h => by
    rw [hs r (by omega), chain_up H d w cur leaf h0 hs r (by omega)]
    simp only [upPath, pick]
    by_cases hb : bitOf w r
    · have hb' : (w wIdx).toNat / 2 ^ r % 2 = 1 := hb
      simp only [hb, hb', ↓reduceIte]
    · have hb' : ¬ (w wIdx).toNat / 2 ^ r % 2 = 1 := hb
      simp only [hb, hb', ↓reduceIte]

/-- **The lane's roots.** If every hash tuple a lane emits (domain word, packed preimage, output
digest) carries the hash of its preimage, the old and new roots are the Merkle path evaluations
of the old and new leaf over the lane's one sibling path at `idx`. -/
theorem gapLane_merkle (d : Nat) (w : Nat → BitVec 64) (hs : LaneSpec d w)
    (H : BitVec 64 → List (BitVec 64) → Dig)
    (hLeafOld : dg w (lvl 0 1) = H (w wDomLeaf) (leafTupleOld.map w))
    (hLeafNew : dg w (lvl 0 8) = H (w wDomLeaf) (leafTupleNew.map w))
    (hNodeOld : ∀ r, r < d → dg w (lvl (r + 1) 1) = H (w wDomNode) ((nodeTupleOld r).map w))
    (hNodeNew : ∀ r, r < d → dg w (lvl (r + 1) 8) = H (w wDomNode) ((nodeTupleNew r).map w)) :
    dg w (lvl d 1) = SortedGapNft.merkleEvalPath (nodeHash H) d (w wIdx).toNat
        (leafHash H (dg w wOldLo) (dg w wOldHi)) (sibPath d w) ∧
      dg w (lvl d 8) = SortedGapNft.merkleEvalPath (nodeHash H) d (w wIdx).toNat
        (leafHash H (dg w wNewLo) (dg w wNewHi)) (sibPath d w) := by
  constructor
  · rw [sibPath, ← upPath_eq]
    refine chain_up H d w (fun r => dg w (lvl r 1)) _ ?_ ?_ d (Nat.le_refl d)
    · rw [hLeafOld, hs.leafOld, hs.domLeaf]; rfl
    · intro r hr
      rw [hNodeOld r hr, hs.nodeOld r hr, hs.domNode]; rfl
  · rw [sibPath, ← upPath_eq]
    refine chain_up H d w (fun r => dg w (lvl r 8)) _ ?_ ?_ d (Nat.le_refl d)
    · rw [hLeafNew, hs.leafNew, hs.domLeaf]; rfl
    · intro r hr
      rw [hNodeNew r hr, hs.nodeNew r hr, hs.domNode]; rfl

/-- The lane circuit's meaning, end to end. -/
theorem gapLane_sat_implies_update (d : Nat) (w : Nat → BitVec 64) (h : (gapLaneCircuit d).Sat [] w)
    (H : BitVec 64 → List (BitVec 64) → Dig)
    (hLeafOld : dg w (lvl 0 1) = H (w wDomLeaf) (leafTupleOld.map w))
    (hLeafNew : dg w (lvl 0 8) = H (w wDomLeaf) (leafTupleNew.map w))
    (hNodeOld : ∀ r, r < d → dg w (lvl (r + 1) 1) = H (w wDomNode) ((nodeTupleOld r).map w))
    (hNodeNew : ∀ r, r < d → dg w (lvl (r + 1) 8) = H (w wDomNode) ((nodeTupleNew r).map w)) :
    LaneSpec d w ∧
      dg w (lvl d 1) = SortedGapNft.merkleEvalPath (nodeHash H) d (w wIdx).toNat
        (leafHash H (dg w wOldLo) (dg w wOldHi)) (sibPath d w) ∧
      dg w (lvl d 8) = SortedGapNft.merkleEvalPath (nodeHash H) d (w wIdx).toNat
        (leafHash H (dg w wNewLo) (dg w wNewHi)) (sibPath d w) :=
  let hs := gapLane_sound d w h
  ⟨hs, gapLane_merkle d w hs H hLeafOld hLeafNew hNodeOld hNodeNew⟩

/-! ## 8. The state frame -/

/-- `"NFT_STAT"` and `"E_V1"` as little-endian words. -/
def tagW0 : BitVec 64 := 0x544154535F54464E#64
def tagW1Lo : BitVec 64 := 0x31565F45#64

/-- The 70-byte message `"NFT_STATE_V1" ‖ root ‖ next_free_le8` as 9 little-endian words (the
high 16 bits of the last word are zero). -/
def stateMsg (root : Dig) (next : BitVec 64) : List (BitVec 64) :=
  [tagW0, tagW1Lo ^^^ (root 0 <<< 32),
    (root 0 >>> 32) ^^^ (root 1 <<< 32), (root 1 >>> 32) ^^^ (root 2 <<< 32),
    (root 2 >>> 32) ^^^ (root 3 <<< 32), (root 3 >>> 32) ^^^ (root 4 <<< 32),
    (root 4 >>> 32) ^^^ (root 5 <<< 32),
    ((root 5 >>> 32) ^^^ (root 6 <<< 32)) ^^^ (next <<< 48), next >>> 16]

def shiftJoinRow (dst lo hi : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.word dst) ((SlabLin.shift lo (.srl 32)).xor (SlabLin.shift hi (.sll 32)))

/-- Rows defining words `msg … msg + 8` as `stateMsg (dg w root) (w next)`. -/
def msgRows (root next msg : Nat) : List SlabAndRow :=
  [constRow msg tagW0,
    SlabAndRow.eqLin (SlabLin.word (msg + 1)) ((SlabLin.const tagW1Lo).xor (SlabLin.shift root (.sll 32))),
    shiftJoinRow (msg + 2) root (root + 1), shiftJoinRow (msg + 3) (root + 1) (root + 2),
    shiftJoinRow (msg + 4) (root + 2) (root + 3), shiftJoinRow (msg + 5) (root + 3) (root + 4),
    shiftJoinRow (msg + 6) (root + 4) (root + 5),
    SlabAndRow.eqLin (SlabLin.word (msg + 7))
      (((SlabLin.shift (root + 5) (.srl 32)).xor (SlabLin.shift (root + 6) (.sll 32))).xor
        (SlabLin.shift next (.sll 48))),
    SlabAndRow.eqLin (SlabLin.word (msg + 8)) (SlabLin.shift next (.srl 16))]

def msgWords (msg : Nat) : List Nat :=
  [msg, msg + 1, msg + 2, msg + 3, msg + 4, msg + 5, msg + 6, msg + 7, msg + 8]

theorem shiftJoinRow_sound (w : Nat → BitVec 64) (dst lo hi : Nat) (h : (shiftJoinRow dst lo hi).Sat w) :
    w dst = (w lo >>> 32) ^^^ (w hi <<< 32) := by
  rw [shiftJoinRow, eqLin_sat_iff, eval_word, eval_xor, eval_shift, eval_shift,
    eval_srl 32 _ (by decide), eval_sll 32 _ (by decide)] at h
  exact h

theorem msgRows_sound (w : Nat → BitVec 64) (root next msg : Nat)
    (h : ∀ row ∈ msgRows root next msg, row.Sat w) :
    (msgWords msg).map w = stateMsg (dg w root) (w next) := by
  have h0 := constRow_sound w _ _ (h (constRow msg tagW0) (by simp [msgRows]))
  have h1 := h (SlabAndRow.eqLin (SlabLin.word (msg + 1))
    ((SlabLin.const tagW1Lo).xor (SlabLin.shift root (.sll 32)))) (by simp [msgRows])
  rw [eqLin_sat_iff, eval_word, eval_xor, eval_const, eval_shift, eval_sll 32 _ (by decide)] at h1
  have h2 := shiftJoinRow_sound w _ _ _ (h (shiftJoinRow (msg + 2) root (root + 1)) (by simp [msgRows]))
  have h3 := shiftJoinRow_sound w _ _ _ (h (shiftJoinRow (msg + 3) (root + 1) (root + 2)) (by simp [msgRows]))
  have h4 := shiftJoinRow_sound w _ _ _ (h (shiftJoinRow (msg + 4) (root + 2) (root + 3)) (by simp [msgRows]))
  have h5 := shiftJoinRow_sound w _ _ _ (h (shiftJoinRow (msg + 5) (root + 3) (root + 4)) (by simp [msgRows]))
  have h6 := shiftJoinRow_sound w _ _ _ (h (shiftJoinRow (msg + 6) (root + 4) (root + 5)) (by simp [msgRows]))
  have h7 := h (SlabAndRow.eqLin (SlabLin.word (msg + 7))
      (((SlabLin.shift (root + 5) (.srl 32)).xor (SlabLin.shift (root + 6) (.sll 32))).xor
        (SlabLin.shift next (.sll 48)))) (by simp [msgRows])
  rw [eqLin_sat_iff, eval_word, eval_xor, eval_xor, eval_shift, eval_shift, eval_shift,
    eval_srl 32 _ (by decide), eval_sll 32 _ (by decide), eval_sll 48 _ (by decide)] at h7
  have h8 := h (SlabAndRow.eqLin (SlabLin.word (msg + 8)) (SlabLin.shift next (.srl 16))) (by simp [msgRows])
  rw [eqLin_sat_iff, eval_word, eval_shift, eval_srl 16 _ (by decide)] at h8
  simp only [msgWords, List.map_cons, List.map_nil]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  rfl

def fPreRoot : Nat := 0
def fPreNext : Nat := 7
def fPostRoot : Nat := 8
def fPostNext : Nat := 15
def fPreMsg : Nat := 16
def fPostMsg : Nat := 25
def fPreDigest : Nat := 34
def fPostDigest : Nat := 41

/-- **The state frame**: both roots and digests canonical, both messages packed. -/
def gapFrameCircuit : SlabCircuit where
  numWords := 48
  pubIoWords := []
  andRows := [hiZeroRow (fPreRoot + 6) 16, hiZeroRow (fPostRoot + 6) 16,
    hiZeroRow (fPreDigest + 6) 16, hiZeroRow (fPostDigest + 6) 16] ++
    msgRows fPreRoot fPreNext fPreMsg ++ msgRows fPostRoot fPostNext fPostMsg

structure FrameSpec (w : Nat → BitVec 64) : Prop where
  canonPreRoot : Canon w fPreRoot
  canonPostRoot : Canon w fPostRoot
  canonPreDigest : Canon w fPreDigest
  canonPostDigest : Canon w fPostDigest
  preMsg : (msgWords fPreMsg).map w = stateMsg (dg w fPreRoot) (w fPreNext)
  postMsg : (msgWords fPostMsg).map w = stateMsg (dg w fPostRoot) (w fPostNext)

theorem gapFrame_sound (w : Nat → BitVec 64) (h : gapFrameCircuit.Sat [] w) : FrameSpec w := by
  obtain ⟨_, _, ha, _, _⟩ := (sat_iff_blocks _ _ _).1 h
  have hc := fun (x : Nat) (hx : hiZeroRow (x + 6) 16 ∈ gapFrameCircuit.andRows) =>
    (hiZeroRow_sound w (x + 6) 16 (by decide) (ha _ hx) : Canon w x)
  refine ⟨hc _ (by simp [gapFrameCircuit]), hc _ (by simp [gapFrameCircuit]),
    hc _ (by simp [gapFrameCircuit]), hc _ (by simp [gapFrameCircuit]), ?_, ?_⟩
  · exact msgRows_sound w _ _ _ (fun row hr => ha row
      (List.mem_append_left _ (List.mem_append_right _ hr)))
  · exact msgRows_sound w _ _ _ (fun row hr => ha row (List.mem_append_right _ hr))

/-! ## 9. Hash bridges -/

/-- The 22-word row `[en, dom, packed(13), out(7)]` of a hash bridge: `en ∈ {0, 1}` and the
domain word is `dom`. -/
def gapBridgeCircuit (dom : BitVec 64) : SlabCircuit where
  numWords := 22
  pubIoWords := []
  andRows := [hiZeroRow 0 1, constRow 1 dom]

theorem gapBridge_sound (dom : BitVec 64) (w : Nat → BitVec 64) (h : (gapBridgeCircuit dom).Sat [] w) :
    (w 0).toNat < 2 ∧ w 1 = dom := by
  obtain ⟨_, _, ha, _, _⟩ := (sat_iff_blocks _ _ _).1 h
  exact ⟨hiZeroRow_sound w 0 1 (by decide) (ha _ (by simp [gapBridgeCircuit])),
    constRow_sound w _ _ (ha _ (by simp [gapBridgeCircuit]))⟩

/-! ## 10. Pinned descriptors -/

/-- Deepest tree with a pinned lane circuit (`MAX_TREE_DEPTH` of `sorted_gap_nft.rs`). -/
def maxDepth : Nat := 40

/-- The pinned circuits, by file name. -/
def slbcArtifacts : List (String × ByteArray) :=
  [("gap_frame.slbc", encodeSlabCircuitSlbc gapFrameCircuit),
    ("gap_bridge_leaf.slbc", encodeSlabCircuitSlbc (gapBridgeCircuit 0x1A#64)),
    ("gap_bridge_node.slbc", encodeSlabCircuitSlbc (gapBridgeCircuit 0x1B#64))] ++
  (List.range maxDepth).map (fun i =>
    (s!"gap_lane_d{i + 1}.slbc", encodeSlabCircuitSlbc (gapLaneCircuit (i + 1))))

/-- Write every pinned descriptor into `dir`. -/
def writeArtifacts (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for (name, bytes) in slbcArtifacts do
    IO.FS.writeBinFile (dir / name) bytes

end PanZk.Zkvm.SortedGapNftSlabEmit
