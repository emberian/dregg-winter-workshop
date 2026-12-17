-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.Ssz
import PanZk.Passkey.Sha256ArxChain

/-!
# SSZ over SHA-256 compression instances

The gadgets the Ethereum step circuit (`Dreggference.Finality.EthStep`) is written with. A
32-byte SSZ chunk is held by eight trace words, each a big-endian `u32` in its low half
(`wordOf w g`: word `i` of the chunk at `g i`). Every SSZ hash is `Ssz.sha`, SHA-256 of a
64-byte message: two chained compressions, instances of `Dsig.Curves.Sha256Arx.prog`
(`Sha256ArxChain.chainInsts`), which a circuit discharges by an add-rotate-xor block or by
`Sha256ArxChain.instRows` (a uniform block of `Sha256Slab.compressRows`).

The initial hash value and the padding block of a 64-byte message are the same words for every
pair hash: `constRows iv pad` pins them once, and every pair hash reads them
(`pairInsts`, `pair_sound`). Over pair hashes:

* `treeInsts`, `treeRoot`, `tree_sound`: the SSZ root of `2^d` chunks (`Ssz.tree`);
* `branchInsts`, `branchRoot`, `branch_sound`: a Merkle branch at a fixed generalized index
  (`Ssz.merkleFold`, so `Ssz.branch` holds of the computed root).
-/

namespace Dreggference.Finality.EthSlab

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
open PanZk.Passkey.Sha256Slab (u wd)
open PanZk.Passkey.Sha256Words
open PanZk.Passkey.Sha256ArxChain
open Ssz (Word sha)
open Dreggference.Tactics (merkleFold)

set_option autoImplicit false

/-- Word `i` of a chunk is at `g i`. -/
abbrev Grp := Nat → Nat

/-- The chunk a group holds: byte `p` is byte `p % 4` (big-endian) of word `p / 4`. -/
def wordOf (w : Nat → BitVec 64) (g : Grp) : Word :=
  Vector.ofFn fun p : Fin 32 => beByte (u (w (g (p.val / 4)))) (p.val % 4)

/-- The eight words from `b`. -/
def at_ (b : Nat) : Grp := (b + ·)

theorem wordOf_getD (w : Nat → BitVec 64) (g : Grp) (p : Nat) (hp : p < 32) :
    (wordOf w g).toList.getD p 0 = beByte (u (w (g (p / 4)))) (p % 4) := by
  simp [wordOf, List.getD_eq_getElem?_getD, hp]

theorem wordOf_length (w : Nat → BitVec 64) (g : Grp) : (wordOf w g).toList.length = 32 := by
  simp

theorem wordOf_congr {w : Nat → BitVec 64} {g h : Grp} (e : ∀ i, i < 8 → w (g i) = w (h i)) :
    wordOf w g = wordOf w h := by
  apply Vector.ext
  intro p hp
  simp only [wordOf, Vector.getElem_ofFn]
  rw [e _ (by omega)]

/-! ## One pair hash -/

/-- The message words of the pair hash of `a` and `b`: the two chunks, then the padding block. -/
def padMw (pad : Nat) (a b : Grp) : Nat → Nat :=
  fun j => if j < 8 then a j else if j < 16 then b (j - 8) else pad + (j - 16)

/-- The initial hash value at `iv .. iv + 7` and the padding block of a 64-byte message at
`pad .. pad + 15`, shared by every pair hash. -/
def constRows (iv pad : Nat) : List SlabAndRow :=
  hashRows (iv + ·) (padMw pad (fun _ => 0) (fun _ => 0)) 64 2

/-- The two compressions of the pair hash of `a` and `b`, writing `ob .. ob + 15`; the digest
is the group `at_ (ob + 8)`. -/
def pairInsts (iv pad : Nat) (a b : Grp) (ob : Nat) : List (List Nat × List Nat) :=
  chainInsts (iv + ·) (padMw pad a b) ob 2

theorem pairInsts_shape (iv pad : Nat) (a b : Grp) (ob : Nat) :
    ∀ x ∈ pairInsts iv pad a b ob, x.1.length = 24 ∧ x.2.length = 8 :=
  chainInsts_shape 2 _ _ ob

theorem hashRows_pad (iv pad : Nat) (a b : Grp) :
    hashRows (iv + ·) (padMw pad a b) 64 2 = constRows iv pad := by
  unfold constRows hashRows
  congr 1

/-- **A pair hash.** On a trace satisfying the shared rows and the two instances, the digest
group holds `sha` of the two chunks. -/
theorem pair_sound (w : Nat → BitVec 64) (iv pad : Nat) (a b : Grp) (ob : Nat)
    (hc : ∀ r ∈ constRows iv pad, r.Sat w) (hs : ∀ x ∈ pairInsts iv pad a b ob, ShaSat w x) :
    wordOf w (at_ (ob + 8)) = sha (wordOf w a) (wordOf w b) := by
  have h := hash_sound w (iv + ·) (padMw pad a b) ob 64 1 rfl
    (by rw [hashRows_pad]; exact hc) hs
  have msg : (msgBytes (padMw pad a b) (1 + 1) w).take 64 =
      (wordOf w a).toList ++ (wordOf w b).toList := by
    apply list_ext_getD
    · rw [List.length_take, length_msgBytes]; simp
    · intro p hp
      rw [List.length_take, length_msgBytes] at hp
      rw [getD_take _ _ _ (by omega), msgBytes_getD _ _ _ _ (by omega)]
      by_cases lo : p < 32
      · rw [PanZk.Zkvm.Sha256XorAnd.getD_append_left (by simp; omega), wordOf_getD _ _ _ lo]
        simp only [padMw, show p / 4 < 8 by omega, ↓reduceIte]
      · rw [PanZk.Zkvm.Sha256XorAnd.getD_append_right (by simp; omega), wordOf_length,
          wordOf_getD _ _ _ (by omega)]
        simp only [padMw, show ¬ p / 4 < 8 by omega, show p / 4 < 16 by omega, ↓reduceIte]
        rw [show p / 4 - 8 = (p - 32) / 4 by omega, show (p - 32) % 4 = p % 4 by omega]
  have dig : PanZk.Passkey.digestBytes (outVec ob 1 w) = (wordOf w (at_ (ob + 8))).toList := by
    apply list_ext_getD
    · rw [length_digestBytes]; simp
    · intro p hp
      rw [length_digestBytes] at hp
      rw [digestBytes_getD _ _ hp, wordOf_getD _ _ _ hp]
      simp [outVec, vget, at_, show p / 4 < 8 by omega]
  apply Vector.toList_inj.1
  rw [← dig, ← h, msg]
  simp [sha]

/-! ## Trees -/

/-- The pair hashes of the SSZ tree of depth `d` over the chunks `leaf 0 .. leaf (2^d - 1)`:
level by level, pair `i` of a level at `ob + 16 i`. -/
def treeInsts (iv pad : Nat) : (d : Nat) → (leaf : Nat → Grp) → (ob : Nat) →
    List (List Nat × List Nat)
  | 0, _, _ => []
  | d + 1, leaf, ob =>
    (List.range (2 ^ d)).flatMap (fun i => pairInsts iv pad (leaf (2 * i)) (leaf (2 * i + 1))
      (ob + 16 * i)) ++
    treeInsts iv pad d (fun i => at_ (ob + 16 * i + 8)) (ob + 16 * 2 ^ d)

/-- The group holding the root. -/
def treeRoot : (d : Nat) → (leaf : Nat → Grp) → (ob : Nat) → Grp
  | 0, leaf, _ => leaf 0
  | d + 1, _, ob => treeRoot d (fun i => at_ (ob + 16 * i + 8)) (ob + 16 * 2 ^ d)

/-- Words a tree of depth `d` writes from `ob`. -/
def treeWords (d : Nat) : Nat := 16 * (2 ^ d - 1)

theorem treeInsts_shape (iv pad : Nat) :
    ∀ (d : Nat) (leaf : Nat → Grp) (ob : Nat),
      ∀ x ∈ treeInsts iv pad d leaf ob, x.1.length = 24 ∧ x.2.length = 8
  | 0, _, _ => fun _ hx => nomatch hx
  | d + 1, leaf, ob => by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.1 hx
      exact pairInsts_shape _ _ _ _ _ x hi
    · exact treeInsts_shape iv pad d _ _ x hx

theorem level_congr (H : Ssz.Hash) :
    ∀ (d j : Nat) (f g : Nat → Word),
      (∀ i, j * 2 ^ d ≤ i → i < (j + 1) * 2 ^ d → f i = g i) → Ssz.level H f d j = Ssz.level H g d j
  | 0, j, f, g, h => h j (by simp) (by simp)
  | d + 1, j, f, g, h => by
    show Ssz.level H (Ssz.parents H f) d j = Ssz.level H (Ssz.parents H g) d j
    apply level_congr H d j
    intro k lo hi
    unfold Ssz.parents
    have p : 0 < 2 ^ d := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at h
    have e1 : j * (2 ^ d * 2) ≤ 2 * k := by rw [← Nat.mul_assoc]; omega
    have e2 : 2 * k + 1 < (j + 1) * (2 ^ d * 2) := by rw [← Nat.mul_assoc]; omega
    rw [h (2 * k) e1 (by omega), h (2 * k + 1) (by omega) e2]

theorem tree_succ (H : Ssz.Hash) (f : Nat → Word) (d : Nat) :
    Ssz.tree H f (d + 1) = Ssz.tree H (Ssz.parents H f) d := rfl

theorem merkleFold_cons (H : Ssz.Hash) (leaf s : Word) (i : Nat) (p : List Word) :
    merkleFold H leaf i (s :: p) = merkleFold H (if i % 2 = 0 then H leaf s else H s leaf) (i / 2) p :=
  rfl

theorem tree_congr (H : Ssz.Hash) {f g : Nat → Word} {d : Nat}
    (h : ∀ i, i < 2 ^ d → f i = g i) : Ssz.tree H f d = Ssz.tree H g d :=
  level_congr H d 0 f g (fun i _ hi => h i (by simpa using hi))

/-- **An SSZ tree.** -/
theorem tree_sound (w : Nat → BitVec 64) (iv pad : Nat) (hc : ∀ r ∈ constRows iv pad, r.Sat w) :
    ∀ (d : Nat) (leaf : Nat → Grp) (ob : Nat), (∀ x ∈ treeInsts iv pad d leaf ob, ShaSat w x) →
      wordOf w (treeRoot d leaf ob) = Ssz.tree sha (fun i => wordOf w (leaf i)) d
  | 0, leaf, _, _ => by simp only [treeRoot]; rfl
  | d + 1, leaf, ob, hs => by
    have ih := tree_sound w iv pad hc d (fun i => at_ (ob + 16 * i + 8)) (ob + 16 * 2 ^ d)
      (fun x hx => hs x (List.mem_append_right _ hx))
    rw [treeRoot, ih, tree_succ]
    apply tree_congr
    intro i hi
    unfold Ssz.parents
    exact pair_sound w iv pad _ _ _ hc fun x hx =>
      hs x (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hx⟩))

/-! ## Branches at a fixed index -/

/-- The pair hashes of a walk from `leaf` with the siblings `path` at the generalized index `i`
(leaf first; an odd index puts the accumulator on the right), step `k` at `ob + 16 k`. -/
def branchInsts (iv pad : Nat) : (leaf : Grp) → (i : Nat) → (path : List Grp) → (ob : Nat) →
    List (List Nat × List Nat)
  | _, _, [], _ => []
  | leaf, i, s :: p, ob =>
    (if i % 2 = 0 then pairInsts iv pad leaf s ob else pairInsts iv pad s leaf ob) ++
      branchInsts iv pad (at_ (ob + 8)) (i / 2) p (ob + 16)

def branchRoot : (leaf : Grp) → (i : Nat) → (path : List Grp) → (ob : Nat) → Grp
  | leaf, _, [], _ => leaf
  | _, i, _ :: p, ob => branchRoot (at_ (ob + 8)) (i / 2) p (ob + 16)

theorem branchInsts_shape (iv pad : Nat) :
    ∀ (leaf : Grp) (i : Nat) (path : List Grp) (ob : Nat),
      ∀ x ∈ branchInsts iv pad leaf i path ob, x.1.length = 24 ∧ x.2.length = 8
  | _, _, [], _ => fun _ hx => nomatch hx
  | leaf, i, s :: p, ob => by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · split at hx <;> exact pairInsts_shape _ _ _ _ _ x hx
    · exact branchInsts_shape iv pad _ _ p _ x hx

/-- **A Merkle walk.** -/
theorem branch_sound (w : Nat → BitVec 64) (iv pad : Nat) (hc : ∀ r ∈ constRows iv pad, r.Sat w) :
    ∀ (leaf : Grp) (i : Nat) (path : List Grp) (ob : Nat),
      (∀ x ∈ branchInsts iv pad leaf i path ob, ShaSat w x) →
      wordOf w (branchRoot leaf i path ob) = merkleFold sha (wordOf w leaf) i (path.map (wordOf w))
  | leaf, i, [], _, _ => by simp only [branchRoot, List.map_nil]; rfl
  | leaf, i, s :: p, ob, hs => by
    have ih := branch_sound w iv pad hc (at_ (ob + 8)) (i / 2) p (ob + 16)
      (fun x hx => hs x (List.mem_append_right _ hx))
    rw [branchRoot, ih, List.map_cons, merkleFold_cons]
    refine congrArg (fun x => merkleFold sha x (i / 2) (p.map (wordOf w))) ?_
    have hp := fun x hx => hs x (List.mem_append_left _ hx)
    by_cases e : i % 2 = 0
    · simp only [e, ↓reduceIte] at hp ⊢
      exact pair_sound w iv pad _ _ _ hc hp
    · simp only [e, ↓reduceIte] at hp ⊢
      exact pair_sound w iv pad _ _ _ hc hp

/-- Words a walk of `n` steps writes from `ob`. -/
def branchWords (n : Nat) : Nat := 16 * n

/-! ## Integers and their SSZ chunks -/

open PanZk.Passkey.Sha256Slab (shr shrOp_bit u_bit u8_toNat andRow_eq)
open PanZk.Passkey.Sha256Chain (ff_bit)

/-- Byte `p < 8` (little-endian) of the integer word `x` is chunk byte `p` of the group `g`. -/
def linkRow (x : Nat) (g : Grp) (p : Nat) : SlabAndRow :=
  ⟨(shr (g (p / 4)) (8 * (3 - p % 4))).xor (SlabLin.shift x (.srl (UInt8.ofNat (8 * p)))),
    SlabLin.const (BitVec.ofNat 64 255), SlabLin.zero⟩

/-- The group `g` is the SSZ chunk of the integer word `x`: its first eight bytes are `x`
little-endian, its last six words zero. -/
def chunkRows (x : Nat) (g : Grp) : List SlabAndRow :=
  (List.range 8).map (linkRow x g) ++
    (List.range 6).map fun i => SlabAndRow.eqLin (wd (g (i + 2))) SlabLin.zero

theorem linkRow_bit {x : Nat} {g : Grp} {p : Nat} {w : Nat → BitVec 64} (hp : p < 8)
    (h : (linkRow x g p).Sat w) (i : Nat) (hi : i < 8) :
    (beByte (u (w (g (p / 4)))) (p % 4)).toBitVec.getLsbD i = (w x).getLsbD (8 * p + i) := by
  have hq := andRow_eq h
  rw [eval_zero, eval_const, eval_xor, shr, eval_shift, eval_shift,
    eval_srl _ _ (by rw [u8_toNat _ (by omega)]; omega)] at hq
  have hb := congrArg (fun y => BitVec.getLsbD y i) hq
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_ushiftRight] at hb
  rw [shrOp_bit _ (by omega) _ i (by omega), ff_bit i hi, u8_toNat _ (by omega),
    decide_eq_true (show i < 64 by omega),
    decide_eq_true (show 8 * (3 - p % 4) + i < 32 by omega)] at hb
  rw [beByte_bit _ _ i (by omega) hi, u_bit _ _ (by omega)]
  revert hb
  cases (w (g (p / 4))).getLsbD (8 * (3 - p % 4) + i) <;> cases (w x).getLsbD (8 * p + i) <;> simp

theorem chunkRows_sound {x : Nat} {g : Grp} {w : Nat → BitVec 64}
    (h : ∀ r ∈ chunkRows x g, r.Sat w) : wordOf w g = Ssz.chunk (UInt64.ofBitVec (w x)) := by
  apply Vector.ext
  intro p hp
  simp only [wordOf, Ssz.chunk, Vector.getElem_ofFn, UInt64.toNat_ofBitVec]
  by_cases lo : p < 8
  · apply u8_ext
    intro i hi
    rw [linkRow_bit lo (h _ (List.mem_append_left _ (List.mem_map.2 ⟨p, List.mem_range.2 lo, rfl⟩)))
      i hi]
    show _ = (BitVec.ofNat 8 _).getLsbD i
    rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and,
      show (256 : Nat) ^ p = 2 ^ (8 * p) by rw [Nat.pow_mul], Nat.testBit_div_two_pow,
      ← BitVec.testBit_toNat, Nat.add_comm i]
  · have z := h _ (List.mem_append_right _
      (List.mem_map.2 ⟨p / 4 - 2, List.mem_range.2 (by omega), rfl⟩))
    rw [eqLin_sat_iff, eval_word, eval_zero, show p / 4 - 2 + 2 = p / 4 by omega] at z
    rw [z]
    have big : (w x).toNat / 256 ^ p = 0 := by
      apply Nat.div_eq_of_lt
      have := (w x).isLt
      have : 2 ^ 64 ≤ 256 ^ p := by
        rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [big]
    have hk : p % 4 < 4 := Nat.mod_lt _ (by decide)
    obtain e | e | e | e : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
    all_goals (rw [e]; rfl)

/-! ## Selectors -/

/-- A mask word: all ones for `true`, zero for `false`. -/
def maskOf (t : Bool) : BitVec 64 := if t then BitVec.allOnes 64 else 0#64

/-- `m` is a mask (every bit equals its top bit) and `b` is `1` or `0` with it. -/
def bitRows (b m : Nat) : List SlabAndRow :=
  [SlabAndRow.eqLin (wd m) (SlabLin.shift m (.sar 63)),
   SlabAndRow.eqLin (wd b) (SlabLin.shift m (.srl 63))]

theorem bitRows_sound {b m : Nat} {w : Nat → BitVec 64} (h : ∀ r ∈ bitRows b m, r.Sat w) :
    ∃ t : Bool, w m = maskOf t ∧ w b = (if t then 1#64 else 0#64) := by
  have h1 := (eqLin_sat_iff w _ _).1 (h _ List.mem_cons_self)
  have h2 := (eqLin_sat_iff w _ _).1 (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [eval_word, eval_shift] at h1 h2
  rw [eval_srl _ _ (by decide)] at h2
  change w m = (w m).sshiftRight (min 63 63) at h1
  refine ⟨(w m).msb, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have e : (w m).getLsbD i = (w m).msb := by
      have hi1 : (w m).getLsbD i = ((w m).sshiftRight (min 63 63)).getLsbD i :=
        congrArg (·.getLsbD i) h1
      rw [hi1, BitVec.getLsbD_sshiftRight]
      by_cases i0 : i = 0
      · subst i0; simp [BitVec.msb_eq_getLsbD_last]
      · simp only [show min 63 63 = 63 from rfl, show ¬ (63 + i < 64) by omega, ↓reduceIte,
          decide_eq_false (show ¬ 64 ≤ i by omega), Bool.not_false, Bool.true_and]
    rw [e]
    cases (w m).msb
    · simp [maskOf]
    · simp only [maskOf, ↓reduceIte, BitVec.getLsbD_allOnes, hi, decide_true]
  · rw [h2]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_ushiftRight]
    by_cases i0 : i = 0
    · subst i0
      cases hm : (w m).msb <;> simp [BitVec.msb_eq_getLsbD_last] at hm ⊢ <;> exact hm
    · cases (w m).msb <;> simp [BitVec.getLsbD_of_ge _ _ (show 64 ≤ 63 + i by omega), i0]

/-- Under the mask `m`, words `x` and `y` are equal. -/
def condRow (m : SlabLin) (x y : Nat) : SlabAndRow := ⟨m, (wd x).xor (wd y), SlabLin.zero⟩

theorem condRow_sound {m : SlabLin} {x y : Nat} {w : Nat → BitVec 64} (h : (condRow m x y).Sat w)
    (hm : m.eval w = maskOf true) : w x = w y := by
  have e := andRow_eq h
  rw [eval_zero, hm, eval_xor, eval_word, eval_word] at e
  simp only [maskOf, ↓reduceIte, BitVec.allOnes_and] at e
  exact (BitVec.xor_eq_zero_iff.1 e.symm)

/-- `out` is `a` under the mask `m` and `c` otherwise. -/
def muxRow (m : SlabLin) (a c out : Nat) : SlabAndRow :=
  ⟨m, (wd a).xor (wd c), (wd out).xor (wd c)⟩

theorem muxRow_sound {m : SlabLin} {a c out : Nat} {w : Nat → BitVec 64} (h : (muxRow m a c out).Sat w)
    (t : Bool) (hm : m.eval w = maskOf t) : w out = if t then w a else w c := by
  have e := andRow_eq h
  rw [hm, eval_xor, eval_xor, eval_word, eval_word, eval_word] at e
  cases t
  · simp only [maskOf, Bool.false_eq_true, ↓reduceIte, BitVec.zero_and] at e ⊢
    exact BitVec.xor_eq_zero_iff.1 e
  · simp only [maskOf, ↓reduceIte, BitVec.allOnes_and] at e ⊢
    have := congrArg (· ^^^ w c) e
    simpa [BitVec.xor_assoc] using this

theorem not_mask (x : SlabLin) (w : Nat → BitVec 64) (t : Bool) (h : x.eval w = maskOf t) :
    x.not.eval w = maskOf !t := by
  rw [eval_not, h]
  cases t <;> simp [maskOf]

/-- `out` is the mask of both. -/
def andMaskRow (m n : SlabLin) (out : Nat) : SlabAndRow := ⟨m, n, wd out⟩

theorem andMaskRow_sound {m n : SlabLin} {out : Nat} {w : Nat → BitVec 64}
    (h : (andMaskRow m n out).Sat w) (s t : Bool) (hm : m.eval w = maskOf s)
    (hn : n.eval w = maskOf t) : w out = maskOf (s && t) := by
  have e := andRow_eq h
  rw [eval_word, hm, hn] at e
  rw [e]
  cases s <;> cases t <;> simp [maskOf]

/-! ## Counting the bits of a bitmap -/

/-- How many of `b 0 .. b (k - 1)` hold. -/
def cnt (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => cnt b k + if b k then 1 else 0

/-- Bit `i` of the bitmap held in the words `bits ..`: bit `i % 64` of word `bits + i / 64`. -/
def bitOf (w : Nat → BitVec 64) (bits i : Nat) : Bool := (w (bits + i / 64)).getLsbD (i % 64)

/-- `bw + i` holds bit `i` of the bitmap (0 or 1), `acc + i + 1 = acc + i + bw + i`, from
`acc + 0`, for `i < n`. -/
def popRows (bits bw acc n : Nat) : List SlabAndRow :=
  (List.range n).flatMap fun i =>
    ⟨SlabLin.shift (bits + i / 64) (.srl (UInt8.ofNat (i % 64))), SlabLin.const 1#64, wd (bw + i)⟩ ::
      addNoOverflowRows (acc + i) (bw + i) (acc + i + 1)

theorem popRows_sound {bits bw acc : Nat} {w : Nat → BitVec 64} :
    ∀ n, (∀ r ∈ popRows bits bw acc n, r.Sat w) →
      (w (acc + n)).toNat = (w acc).toNat + cnt (bitOf w bits) n
  | 0, _ => rfl
  | n + 1, h => by
    have rest := popRows_sound n fun r hr => h r (by
      unfold popRows at hr ⊢
      rw [List.range_succ, List.flatMap_append]
      exact List.mem_append_left _ hr)
    have mem : ∀ r ∈ (⟨SlabLin.shift (bits + n / 64) (.srl (UInt8.ofNat (n % 64))), SlabLin.const 1#64,
        wd (bw + n)⟩ : SlabAndRow) :: addNoOverflowRows (acc + n) (bw + n) (acc + n + 1), r.Sat w :=
      fun r hr => h r (by
        unfold popRows
        rw [List.range_succ, List.flatMap_append]
        exact List.mem_append_right _ (by simpa using hr))
    have add := addNoOverflowRows_sound fun r hr => mem r (List.mem_cons_of_mem _ hr)
    have bit := andRow_eq (mem _ List.mem_cons_self)
    rw [eval_word, eval_const, eval_shift, eval_srl _ _ (by rw [u8_toNat _ (by omega)]; omega),
      u8_toNat _ (by omega)] at bit
    have bv : (w (bw + n)).toNat = if bitOf w bits n then 1 else 0 := by
      rw [bit, bitOf]
      cases hb : (w (bits + n / 64)).getLsbD (n % 64)
      · have : (w (bits + n / 64) >>> (n % 64)) &&& 1#64 = 0#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          by_cases i0 : i = 0
          · subst i0; simp [hb]
          · simp [i0]
        rw [this]; rfl
      · have : (w (bits + n / 64) >>> (n % 64)) &&& 1#64 = 1#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          by_cases i0 : i = 0
          · subst i0; simp [hb]
          · simp [i0]
        rw [this]; rfl
    rw [show acc + (n + 1) = acc + n + 1 by omega, ← add, rest, bv, cnt]
    omega

/-! ## Low halves

A chunk word is read through its low 32 bits (`u`). Compression outputs of `Sha256Slab` rows may
carry bits above them, so equalities between chunk words compare low halves (`lowRow`), and a
hash output enters a public word through `cleanRow`. -/

def lowMask : BitVec 64 := BitVec.ofNat 64 0xFFFFFFFF

theorem u_eq_of_low {x y : BitVec 64} (h : (x ^^^ y) &&& lowMask = 0#64) : u x = u y := by
  apply UInt32.toBitVec_inj.1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have b := congrArg (fun z => z.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, lowMask, BitVec.getLsbD_ofNat] at b
  rw [show (0xFFFFFFFF : Nat).testBit i = true by
    rw [show (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simpa using hi,
    decide_eq_true (show i < 64 by omega)] at b
  have ux := u_bit x i hi
  have uy := u_bit y i hi
  rw [ux, uy]
  revert b
  cases x.getLsbD i <;> cases y.getLsbD i <;> simp

theorem u_and_low (x : BitVec 64) : u (x &&& lowMask) = u x :=
  u_eq_of_low (by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    cases x.getLsbD i <;> cases lowMask.getLsbD i <;> simp)

/-- The low halves of `x` and `y` agree. -/
def lowRow (x y : Nat) : SlabAndRow := ⟨(wd x).xor (wd y), SlabLin.const lowMask, SlabLin.zero⟩

theorem lowRow_sound {x y : Nat} {w : Nat → BitVec 64} (h : (lowRow x y).Sat w) :
    u (w x) = u (w y) := by
  have e := andRow_eq h
  rw [eval_zero, eval_const, eval_xor, eval_word, eval_word] at e
  exact u_eq_of_low e.symm

/-- `y` is the low half of `x`. -/
def cleanRow (x y : Nat) : SlabAndRow := ⟨wd x, SlabLin.const lowMask, wd y⟩

theorem cleanRow_sound {x y : Nat} {w : Nat → BitVec 64} (h : (cleanRow x y).Sat w) :
    u (w y) = u (w x) := by
  have e := andRow_eq h
  rw [eval_word, eval_const, eval_word] at e
  rw [e, u_and_low]

/-- Under a low mask (`lowMask` or zero), the low halves of `x` and `y` agree. -/
theorem condRow_low {m : SlabLin} {x y : Nat} {w : Nat → BitVec 64} (h : (condRow m x y).Sat w)
    (hm : m.eval w = lowMask) : u (w x) = u (w y) := by
  have e := andRow_eq h
  rw [eval_zero, hm, eval_xor, eval_word, eval_word, BitVec.and_comm] at e
  exact u_eq_of_low e.symm

theorem wordOf_congr_u {w : Nat → BitVec 64} {g h : Grp} (e : ∀ i, i < 8 → u (w (g i)) = u (w (h i))) :
    wordOf w g = wordOf w h := by
  apply Vector.ext
  intro p hp
  simp only [wordOf, Vector.getElem_ofFn]
  rw [e _ (by omega)]

end Dreggference.Finality.EthSlab
