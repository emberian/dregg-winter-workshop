-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabDsl
import Dsig.Compiler.SlabRun
import Dsig.Tactics.StdAxioms
import Dsig.Tooth
import PanZk.Authmesh.UniformBlindVcSlabEmit
import PanZk.Pool.RoutedNullifiersStep

/-!
# The spend of a routed note as one hiding circuit

A *routed note* is a `DRGPOOL5` note whose tag names the epoch it was born in
(`routedAppTag born`). Its nullifiers are horizon-routed (`PanZk.Pool.RoutedNullifiers`): the
note has a key `noteKey sk cm leafIdx scope` that is never published, and in ladder block
`(ℓ, j)` its value is `routedNf key ℓ j`.

`routedSpendCircuit P` is a `2-in / 2-out` spend of routed notes at horizon `h`. Its public words
are the note tree's root, the scope, the root of the table of closed blocks, `h`, the public flow,
two output commitments, a binding, and for each input the `L + 1` values the note routes in epoch
`h` and the `L + 1` it routes in epoch `h + 1`. Everything else is in the witness: the key, the
note, its place in the tree, its birth epoch, and which blocks were opened.

For each input the circuit checks:

* the note opens to a commitment whose tag is `routedAppTag born`, its owner root is of the spend
  key, the commitment is not the empty leaf, and (for a real input) it is in the note tree at
  `leafIdx`;
* the published values are `routedNf key ℓ (h >>> ℓ)` and `routedNf key ℓ ((h + 1) >>> ℓ)`;
* `K` *slots*, each a ladder block or nothing. The blocks of the slots that hold one tile
  `[born, h)` left to right (`RoutedNullifiers.Chain`). For each, an interval opening
  `lo < routedNf key ℓ j < hi` in a binary gap tree, whose root is in the table of closed blocks at
  the block's index `ℓ · 2^R + j`. A slot that holds nothing has the same rows, so the number of
  blocks, and with it the note's age, is not in the statement.

Every one-block `TurboSHAKE256` call is a slot of one `UniformRowBlock` bank.

Main results:

* `routedSpendCircuit_sat_implies_valid`: a satisfying trace is a `ValidRoutedSpend` of its public
  words (no assumption on the hash).
* `routedNullifierSpendCircuit_sound`: against a note tree and a table of closed roots given as
  data, every real input's commitment and every opened block's root is `SlotResolved` there.
* `cover_meets_history`: with the validator's honest view of a history (`HonestView`), a chain of
  opened blocks over `[born, h)` and an earlier spend of the same key in an epoch of `[born, h)`
  give a Merkle collision, computed. With `Chain.le` (`born ≤ h`) this is why a spend cannot skip
  the block its note was spent in: the birth epoch is the commitment's.
* Teeth: a satisfying trace has every published value `routedNf` of one key
  (`tooth_published_values_of_one_key`), has `born ≤ h` (`tooth_born_after_horizon_unsat`), and a
  value inside its block's tree contradicts the opening (`tooth_spent_value_opening_collision`).
-/

namespace PanZk.Pool.RoutedNullifiersSlab

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabKeccak
open Dsig.Compiler.SlabDsl
open PanZk.Pool.PoolSpend
  (hash32Lo nodeTag poolDomain QuadStep StepWF pathRoot treeNode treeNode_length
   Pool poolLeaf poolLeaf_length emptyLeaf TraceCollision)
open PanZk.Pool.Pool5Spend
  (pk5Tag own5Tag note5Tag pkPrf5 ownerRoot5 note5Words note5Commit QuadMemberAt pool5Root
   SlotResolved slotResolved_of_member four_pow_eq_two_pow assertLeafIdxW assertLeafIdxW_sound
   bit_mask_zero_iff PathsCollide pool5_distinct_note_openings_collision)
open PanZk.Pool.CoReceiptFill
  (turboShake1Block32_eq_hash32Lo assertNonZeroVec4 assertNonZeroVec4_sound)
open PanZk.Authmesh.UniformBlindVc
  (keccakBankBlock keccakBankBlock_sat_slot allocKeccakBank allocKeccakBank_sound absorbIntoSlotW
   absorbIntoSlotW_sound quadMerkleStepSlotW quadMerkleClimbSlotW_sound selectMaskVec
   selectMaskVec_sound)
open PanZk.Zkvm.SortedGapNft (GapLeaf MTree merkleEvalPath MerkleCollision)
open PanZk.Pool.RoutedNullifiers
  (Block Chain Opening HonestView HonestTree History treeSet mem_treeSet View)

set_option autoImplicit false

/-! ## 1. Tags and the pure specification -/

/-- `"DRGRNB/1"` as a little-endian word: the second word of a routed note's tag. It is not zero,
so the standard spend (`Pool5Spend`, tag zero) takes no routed note. -/
def routedMark : BitVec 64 := 0x312F424E52475244#64

/-- The tag of a routed note born in epoch `born`. -/
def routedAppTag (born : BitVec 64) : List (BitVec 64) := [born, routedMark, 0#64, 0#64]

/-- `"DRGRKEY/1"` (9 bytes): `9 + 104 = 113` bytes, one block. -/
def rkeyTag : List UInt8 := [0x44, 0x52, 0x47, 0x52, 0x4B, 0x45, 0x59, 0x2F, 0x31]

/-- `"DRGRNF/2"` (8 bytes): `8 + 48 = 56` bytes, one block. -/
def rnfTag : List UInt8 := [0x44, 0x52, 0x47, 0x52, 0x4E, 0x46, 0x2F, 0x32]

/-- `"DRGRGAP/1"` (9 bytes): `9 + 64 = 73` bytes, one block. -/
def rgapTag : List UInt8 := [0x44, 0x52, 0x47, 0x52, 0x47, 0x41, 0x50, 0x2F, 0x31]

/-- `"DRGRGN/1"` (8 bytes): `8 + 64 = 72` bytes, one block. -/
def rgnTag : List UInt8 := [0x44, 0x52, 0x47, 0x52, 0x47, 0x4E, 0x2F, 0x31]

/-- The key of the note with commitment `cm` at slot `leafIdx`, under the spend key `sk`. A spend
never publishes it. -/
def noteKey (sk cm : List (BitVec 64)) (leafIdx : BitVec 64) (scope : List (BitVec 64)) :
    List (BitVec 64) :=
  hash32Lo rkeyTag (sk ++ cm ++ [leafIdx] ++ scope)

/-- The value the note of key `key` has in ladder block `(level, run)`. -/
def routedNf (key : List (BitVec 64)) (level run : BitVec 64) : List (BitVec 64) :=
  hash32Lo rnfTag (key ++ [level, run])

/-- Four little-endian words as a number below `2^256`. -/
def v4 (a b c d : BitVec 64) : Nat :=
  a.toNat + 2 ^ 64 * b.toNat + 2 ^ 128 * c.toNat + 2 ^ 192 * d.toNat

/-- The number a 32-byte value is: its four words, little-endian. -/
def val4 : List (BitVec 64) → Nat
  | [a, b, c, d] => v4 a b c d
  | _ => 0

/-- The four little-endian words of a number. -/
def words4 (n : Nat) : List (BitVec 64) :=
  [BitVec.ofNat 64 n, BitVec.ofNat 64 (n / 2 ^ 64), BitVec.ofNat 64 (n / 2 ^ 128),
    BitVec.ofNat 64 (n / 2 ^ 192)]

theorem words4_val4 {x : List (BitVec 64)} (h : x.length = 4) : words4 (val4 x) = x := by
  rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    have hd := d.isLt
    simp only [val4, v4, words4, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_ofNat] <;> omega
  · simp at h

/-- The leaf hash of a gap `(lo, hi)` of 32-byte values. -/
def gapHLeaf (g : GapLeaf) : List (BitVec 64) :=
  hash32Lo rgapTag (words4 g.lo ++ words4 g.hi)

/-- The node hash of a block's gap tree. -/
def gapHNode (l r : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo rgnTag (l ++ r)

/-- The values a note of key `key` routes in epoch `e`, for levels `ℓ0, ℓ0 + 1, …, ℓ0 + n - 1`,
four words each. -/
def ladderVals (key : List (BitVec 64)) (e : BitVec 64) : Nat → Nat → List (BitVec 64)
  | _, 0 => []
  | ℓ0, n + 1 => routedNf key (BitVec.ofNat 64 ℓ0) (e >>> ℓ0) ++ ladderVals key e (ℓ0 + 1) n

theorem ladderVals_length (key : List (BitVec 64)) (e : BitVec 64) :
    ∀ (ℓ0 n : Nat), (ladderVals key e ℓ0 n).length = 4 * n
  | _, 0 => rfl
  | ℓ0, n + 1 => by
    simp only [ladderVals, List.length_append, ladderVals_length key e (ℓ0 + 1) n]
    show 4 + 4 * n = 4 * (n + 1)
    omega

/-- Block `b` of the ladder is opened for `key` against the table of closed roots `closedRoot`:
some root that is not the empty leaf is in the table at the block's index `level · 2^R + run`, and
an interval opening of the note's value in the block checks against that root. -/
def BlockOpened (R g dc : Nat) (closedRoot key : List (BitVec 64)) (b : Block) : Prop :=
  ∃ (root : List (BitVec 64)) (o : Opening (List (BitVec 64))),
    root.length = 4 ∧ root ≠ emptyLeaf ∧
    QuadMemberAt dc closedRoot root (b.level * 2 ^ R + b.run) ∧
    o.check gapHLeaf gapHNode g root
      (val4 (routedNf key (BitVec.ofNat 64 b.level) (BitVec.ofNat 64 b.run))) = true

/-! ## 2. Gadgets -/

theorem shr63_lt (x : BitVec 64) : (x >>> 63).toNat < 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

theorem shr63_bits (x : BitVec 64) : ∀ i, 0 < i → (x >>> 63).getLsbD i = false := by
  intro i hi
  have h := shr63_lt x
  have h2 : 2 ≤ 2 ^ i := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    simpa using this
  have hz : (x >>> 63).toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, hz]
  rfl

theorem shr63_bit0 (x : BitVec 64) : ((x >>> 63).getLsbD 0).toNat = (x >>> 63).toNat := by
  have h := shr63_lt x
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hc : (x >>> 63).toNat = 0 ∨ (x >>> 63).toNat = 1 := by omega
  rcases hc with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; rfl

/-- The carries of `a + ¬b + 1` over four limbs: no carry out of the top limb is `a < b`. -/
theorem lt256_of_carries {a0 a1 a2 a3 b0 b1 b2 b3 k0 k1 k2 : Nat}
    (ha0 : a0 < 2 ^ 64) (ha1 : a1 < 2 ^ 64) (ha2 : a2 < 2 ^ 64) (_ha3 : a3 < 2 ^ 64)
    (hb0 : b0 < 2 ^ 64) (hb1 : b1 < 2 ^ 64) (hb2 : b2 < 2 ^ 64) (hb3 : b3 < 2 ^ 64)
    (h0 : k0 = if 2 ^ 64 ≤ a0 + (2 ^ 64 - 1 - b0) + 1 then 1 else 0)
    (h1 : k1 = if 2 ^ 64 ≤ a1 + (2 ^ 64 - 1 - b1) + k0 then 1 else 0)
    (h2 : k2 = if 2 ^ 64 ≤ a2 + (2 ^ 64 - 1 - b2) + k1 then 1 else 0)
    (h3 : 0 = if 2 ^ 64 ≤ a3 + (2 ^ 64 - 1 - b3) + k2 then 1 else 0) :
    a0 + 2 ^ 64 * a1 + 2 ^ 128 * a2 + 2 ^ 192 * a3 <
      b0 + 2 ^ 64 * b1 + 2 ^ 128 * b2 + 2 ^ 192 * b3 := by
  split at h0 <;> split at h1 <;> split at h2 <;> split at h3 <;> omega

/-- `a < b` as 256-bit little-endian numbers: four carry words, five rows. -/
def assertLt256 (a b : WVec 4) : SlabM Unit := do
  let a0 := a.words[0]'(by rw [a.len_eq]; decide)
  let a1 := a.words[1]'(by rw [a.len_eq]; decide)
  let a2 := a.words[2]'(by rw [a.len_eq]; decide)
  let a3 := a.words[3]'(by rw [a.len_eq]; decide)
  let b0 := b.words[0]'(by rw [b.len_eq]; decide)
  let b1 := b.words[1]'(by rw [b.len_eq]; decide)
  let b2 := b.words[2]'(by rw [b.len_eq]; decide)
  let b3 := b.words[3]'(by rw [b.len_eq]; decide)
  let c0 ← allocPrivWord
  let c1 ← allocPrivWord
  let c2 ← allocPrivWord
  let c3 ← allocPrivWord
  emitRows
    [ carryRow a0.lin b0.lin.not (SlabLin.const 1#64) c0.idx
    , carryRow a1.lin b1.lin.not (sr63 c0.idx) c1.idx
    , carryRow a2.lin b2.lin.not (sr63 c1.idx) c2.idx
    , carryRow a3.lin b3.lin.not (sr63 c2.idx) c3.idx
    , topBitRow .always c3.idx 0#64 ]

@[simp] theorem assertLt256_pubIoRev (a b : WVec 4) (s : SlabSt) :
    ((assertLt256 a b).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertLt256_sound (w : Nat → BitVec 64) (a b : WVec 4) :
    SlabSound w (assertLt256 a b) (fun _ => val4 (a.vals w) < val4 (b.vals w)) := by
  rcases a with ⟨aws, ha⟩
  rcases b with ⟨bws, hb⟩
  rcases aws with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> try (simp at ha; done)
  rcases bws with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> try (simp at hb; done)
  unfold assertLt256
  dsimp only
  apply (allocPrivWord_sound w).step; intro c0 _
  apply (allocPrivWord_sound w).step; intro c1 _
  apply (allocPrivWord_sound w).step; intro c2 _
  apply (allocPrivWord_sound w).step; intro c3 _
  refine (emitRows_sound w _).weaken fun _ h => ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  obtain ⟨h0, h1, h2, h3, ht⟩ := h
  have s0 := (carryRow_spec (by rw [eval_const]; exact one_bits) h0).1
  have s1 := (carryRow_spec (by rw [eval_sr63]; exact shr63_bits _) h1).1
  have s2 := (carryRow_spec (by rw [eval_sr63]; exact shr63_bits _) h2).1
  have s3 := (carryRow_spec (by rw [eval_sr63]; exact shr63_bits _) h3).1
  have t := topBitRow_sound ht trivial
  rw [eval_not, WWord.eval_lin, WWord.eval_lin, eval_const, BitVec.toNat_not,
    show ((1#64).getLsbD 0).toNat = 1 from rfl] at s0
  rw [eval_not, WWord.eval_lin, WWord.eval_lin, eval_sr63, BitVec.toNat_not, shr63_bit0] at s1 s2 s3
  rw [t] at s3
  exact lt256_of_carries (a0.val w).isLt (a1.val w).isLt (a2.val w).isLt (a3.val w).isLt
    (b0.val w).isLt (b1.val w).isLt (b2.val w).isLt (b3.val w).isLt s0 s1 s2 s3

/-- Two word lists are equal word by word. -/
def assertEqWords (xs ys : List WWord) : SlabM Unit :=
  emitRows ((xs.zip ys).map fun p => SlabAndRow.eqLin p.1.lin p.2.lin)

@[simp] theorem assertEqWords_pubIoRev (xs ys : List WWord) (s : SlabSt) :
    ((assertEqWords xs ys).run s).2.pubIoRev = s.pubIoRev := rfl

theorem eqWords_of_rows (w : Nat → BitVec 64) :
    ∀ (xs ys : List WWord), xs.length = ys.length →
      (∀ r ∈ (xs.zip ys).map (fun p => SlabAndRow.eqLin p.1.lin p.2.lin), r.Sat w) →
      xs.map (fun x => x.val w) = ys.map (fun x => x.val w)
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.forall_mem_cons] at h
    have hx : x.val w = y.val w := by
      have := h.1
      rw [eqLin_sat_iff, WWord.eval_lin, WWord.eval_lin] at this
      exact this
    simp only [List.map_cons, hx, eqWords_of_rows w xs ys (Nat.succ.inj hlen) h.2]
  | [], _ :: _, hlen, _ => nomatch hlen
  | _ :: _, [], hlen, _ => nomatch hlen

theorem assertEqWords_sound (w : Nat → BitVec 64) (xs ys : List WWord)
    (hlen : xs.length = ys.length) :
    SlabSound w (assertEqWords xs ys)
      (fun _ => xs.map (fun x => x.val w) = ys.map (fun x => x.val w)) :=
  (emitRows_sound w _).weaken fun _ h => eqWords_of_rows w xs ys hlen h

/-! ### One level of a binary gap tree -/

/-- `merkleEvalPath` one level up: the new top sibling `sib` and bit `t` of the index. -/
theorem merkleEvalPath_top {Digest : Type} (HNode : Digest → Digest → Digest) (t n : Nat)
    (leafH sib : Digest) (sibs : List Digest) :
    merkleEvalPath HNode (t + 1) (n % 2 ^ (t + 1)) leafH (sib :: sibs) =
      if n / 2 ^ t % 2 = 1 then HNode sib (merkleEvalPath HNode t (n % 2 ^ t) leafH sibs)
      else HNode (merkleEvalPath HNode t (n % 2 ^ t) leafH sibs) sib := by
  have h1 : n % 2 ^ (t + 1) % 2 ^ t = n % 2 ^ t :=
    Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 (Nat.le_succ t))
  have h2 : n % 2 ^ (t + 1) / 2 ^ t % 2 = n / 2 ^ t % 2 := by
    rw [Nat.pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]
  simp only [merkleEvalPath, h1, h2]

/-- One level of a binary Merkle path in bank slot `slotBase`: bit `t` of `idx` says on which
side the running digest is. Five words beside the sibling's four are the bit's mask and the two
sides. -/
def binMerkleStepSlotW (slotBase : Nat) (idx : WWord) (t : Nat) (cur : WVec 4) : SlabM (WVec 4) := do
  let m ← allocPrivWord
  assertBoolW m
  emitRow ⟨SlabLin.const (1#64 <<< t), idx.lin.xor m.lin, SlabLin.zero⟩
  let sib ← allocPrivVec 4
  let left ← selectMaskVec m sib cur
  let right ← selectMaskVec m cur sib
  absorbIntoSlotW slotBase rgnTag (left ++w right) poolDomain

@[simp] theorem binMerkleStepSlotW_pubIoRev (slotBase : Nat) (idx : WWord) (t : Nat)
    (cur : WVec 4) (s : SlabSt) :
    ((binMerkleStepSlotW slotBase idx t cur).run s).2.pubIoRev = s.pubIoRev := by
  simp [binMerkleStepSlotW]

theorem binMerkleStepSlotW_sound (w : Nat → BitVec 64) (slotBase : Nat)
    (hperm : ∀ r ∈ emitTurboShake12OneBlock slotBase, r.Sat w)
    (idx : WWord) (t : Nat) (ht : t < 64) (cur : WVec 4) :
    SlabSound w (binMerkleStepSlotW slotBase idx t cur)
      (fun out => ∃ sib : List (BitVec 64),
        out.vals w = if (idx.val w).toNat / 2 ^ t % 2 = 1 then gapHNode sib (cur.vals w)
          else gapHNode (cur.vals w) sib) := by
  unfold binMerkleStepSlotW
  apply (allocPrivWord_sound w).step; intro m _
  apply (assertBoolW_sound w m).step; intro _ hBool
  apply (emitRow_sound w _).step; intro _ hBit
  apply (allocPrivVec_sound w 4).step; intro sib _
  apply (selectMaskVec_sound w m sib cur).step; intro left ⟨hL1, hL0⟩
  apply (selectMaskVec_sound w m cur sib).step; intro right ⟨hR1, hR0⟩
  refine (absorbIntoSlotW_sound w slotBase rgnTag (left ++w right) poolDomain hperm).weaken
    fun out hHash => ?_
  have hNode : out.vals w = gapHNode (left.vals w) (right.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, gapHNode] using hHash
  rw [andZero_sat_iff, eval_const, eval_xor, WWord.eval_lin, WWord.eval_lin] at hBit
  have hb := bit_mask_zero_iff t ht _ _ hBit
  have hdiv : ((idx.val w).toNat / 2 ^ t % 2 = 1) ↔ (idx.val w).getLsbD t = true := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  refine ⟨sib.vals w, ?_⟩
  rcases hBool with h0 | h1
  · have hf : (idx.val w).getLsbD t = false := by rw [hb, h0]; simp
    have hn : ¬ ((idx.val w).toNat / 2 ^ t % 2 = 1) := fun h => by
      rw [hdiv.1 h] at hf; exact Bool.noConfusion hf
    simp only [hn, ↓reduceIte]
    rw [hNode, hL0 h0, hR0 h0]
  · have htr : (idx.val w).getLsbD t = true := by
      rw [hb, h1, BitVec.getLsbD_allOnes]; simp [ht]
    simp only [hdiv.2 htr, ↓reduceIte]
    rw [hNode, hL1 h1, hR1 h1]

/-- A binary path of depth `g` from `leaf`, levels `0 … g - 1` in bank slots
`startSlot … startSlot + g - 1`: the root is `merkleEvalPath` of the leaf at `idx mod 2^g`. -/
theorem binMerkleClimbSlotW_sound (w : Nat → BitVec 64) (keccakBase totalSlots startSlot g : Nat)
    (hg : g < 64) (hbound : startSlot + g ≤ totalSlots)
    (hbank : ∀ i, i < totalSlots → ∀ r ∈ emitTurboShake12OneBlock (keccakBase + i * 325), r.Sat w)
    (idx : WWord) (leaf : WVec 4) :
    SlabSound w
      (foldRangeM g leaf
        (fun t cur => binMerkleStepSlotW (keccakBase + (startSlot + t) * 325) idx t cur))
      (fun rootW => ∃ sibs : List (List (BitVec 64)), sibs.length = g ∧
        rootW.vals w =
          merkleEvalPath gapHNode g ((idx.val w).toNat % 2 ^ g) (leaf.vals w) sibs) := by
  refine foldRangeM_sound g leaf
    (fun t cur => binMerkleStepSlotW (keccakBase + (startSlot + t) * 325) idx t cur)
    (fun t cur => ∃ sibs : List (List (BitVec 64)), sibs.length = t ∧
      cur.vals w = merkleEvalPath gapHNode t ((idx.val w).toNat % 2 ^ t) (leaf.vals w) sibs)
    ⟨[], rfl, rfl⟩ (fun t cur ht ⟨sibs, hlen, hcur⟩ => ?_)
  have hperm := hbank (startSlot + t) (by omega)
  refine (binMerkleStepSlotW_sound w _ hperm idx t (by omega) cur).weaken fun next ⟨sib, hstep⟩ => ?_
  refine ⟨sib :: sibs, by simp [hlen], ?_⟩
  rw [merkleEvalPath_top, hstep, hcur]

/-! ### The level of a slot's block -/

theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

theorem shl_toNat (x : BitVec 64) (s : Nat) (h : x.toNat * 2 ^ s < 2 ^ 64) :
    (x <<< s).toNat = x.toNat * 2 ^ s := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

theorem mul_pow_lt {n ℓ L R : Nat} (hn : n ≤ 2 ^ R) (hℓ : ℓ ≤ L) (hRL : R + L < 64) :
    n * 2 ^ ℓ < 2 ^ 64 :=
  calc n * 2 ^ ℓ ≤ 2 ^ R * 2 ^ L :=
        Nat.mul_le_mul hn (Nat.pow_le_pow_right (by decide) hℓ)
    _ = 2 ^ (R + L) := (Nat.pow_add 2 R L).symm
    _ < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hRL

/-- The rows of the selector of level `ℓ`: it is `0` or all ones, and when it is all ones the
level word is `ℓ` and the block's first epoch and the next block's are the run and the run after
it, shifted by `ℓ`. -/
def levelRows (s : WWord) (ℓ : Nat) (lvl run run1 start stop : WWord) : List SlabAndRow :=
  [ boolRow s.idx
  , ⟨s.lin, lvl.lin.xor (SlabLin.const (BitVec.ofNat 64 ℓ)), SlabLin.zero⟩
  , ⟨s.lin, start.lin.xor (run.shift (.sll (UInt8.ofNat ℓ))), SlabLin.zero⟩
  , ⟨s.lin, stop.lin.xor (run1.shift (.sll (UInt8.ofNat ℓ))), SlabLin.zero⟩ ]

/-- The rows of the selectors of levels `ℓ0, ℓ0 + 1, …`, one per word of the list. -/
def selRows (lvl run run1 start stop : WWord) : List WWord → Nat → List SlabAndRow
  | [], _ => []
  | s :: ss, ℓ => levelRows s ℓ lvl run run1 start stop ++ selRows lvl run run1 start stop ss (ℓ + 1)

/-- What a set selector of level `ℓ` says of the slot's words. -/
def LevelAt (w : Nat → BitVec 64) (ℓ : Nat) (lvl run run1 start stop : WWord) : Prop :=
  lvl.val w = BitVec.ofNat 64 ℓ ∧ start.val w = run.val w <<< ℓ ∧ stop.val w = run1.val w <<< ℓ

theorem selRows_sound (w : Nat → BitVec 64) (lvl run run1 start stop : WWord) :
    ∀ (ss : List WWord) (ℓ0 : Nat), ℓ0 + ss.length ≤ 64 →
      (∀ r ∈ selRows lvl run run1 start stop ss ℓ0, r.Sat w) →
      (∀ i ∈ ss.map WWord.idx, w i = 0#64 ∨ w i = BitVec.allOnes 64) ∧
      (∀ i ∈ ss.map WWord.idx, w i = BitVec.allOnes 64 →
        ∃ ℓ, ℓ < ℓ0 + ss.length ∧ LevelAt w ℓ lvl run run1 start stop)
  | [], _, _, _ => ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | s :: ss, ℓ0, hlen, h => by
    simp only [selRows, levelRows, List.cons_append, List.nil_append, List.forall_mem_cons] at h
    obtain ⟨hb, hl, hs, he, hrest⟩ := h
    simp only [List.length_cons] at hlen
    have ih := selRows_sound w lvl run run1 start stop ss (ℓ0 + 1) (by omega) hrest
    have hbool := boolRow_sound s.idx w hb
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [List.map_cons, List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact hbool
      · exact ih.1 i hi
    · intro i hi hone
      simp only [List.map_cons, List.mem_cons] at hi
      rcases hi with rfl | hi
      · refine ⟨ℓ0, by simp only [List.length_cons]; omega, ?_⟩
        have hℓ : ℓ0 < 64 := by omega
        have hu : (UInt8.ofNat ℓ0).toNat = ℓ0 := u8_toNat_ofNat ℓ0 (by omega)
        have hs1 : s.val w = BitVec.allOnes 64 := hone
        rw [andZero_sat_iff, WWord.eval_lin, eval_xor, WWord.eval_lin, eval_const, hs1,
          BitVec.allOnes_and, BitVec.xor_eq_zero_iff] at hl
        rw [andZero_sat_iff, WWord.eval_lin, eval_xor, WWord.eval_lin, WWord.eval_shift,
          eval_sll _ _ (by rw [hu]; exact hℓ), hu, hs1, BitVec.allOnes_and,
          BitVec.xor_eq_zero_iff] at hs he
        exact ⟨hl, hs, he⟩
      · obtain ⟨ℓ, hℓ, hat⟩ := ih.2 i hi hone
        exact ⟨ℓ, by simp only [List.length_cons]; omega, hat⟩

/-! ### One slot of the cover -/

theorem chain_snoc {a m : Nat} {xs : List Block} (hx : Chain a m xs) (b : Block)
    (hs : b.start = m) : Chain a b.stop (xs ++ [b]) := by
  induction hx with
  | nil => exact Chain.cons b [] hs (Chain.nil _)
  | cons b' bs hs' _ ih => exact Chain.cons b' _ hs' (ih hs)

/-- Bank slots of one slot of the cover: the note's value, the gap leaf, the gap tree's path and
the path in the table of closed roots. -/
def slotsPer (g dc : Nat) : Nat := 2 + g + dc

/-- One slot of the cover, from the running epoch `cur`: a block that begins at `cur`, opened for
`key` (when `act` is all ones), or nothing (when it is zero). Returns the epoch after it. The
level's selectors, the block, its gap and both paths are the prover's; the rows are the same in
both cases. -/
def slotW (L R g dc kb s0 : Nat) (key closedRoot : WVec 4) (one : WWord) (cur : WWord) :
    SlabM WWord := do
  let act ← allocPrivWord
  assertBoolW act
  let sels ← allocPrivVec (L + 1)
  let lvl ← allocPrivWord
  let run ← allocPrivWord
  assertShiftRightZeroW run R
  let run1 ← addNoOverflowW run one
  let start ← allocPrivWord
  let stop ← allocPrivWord
  emitRows (selRows lvl run run1 start stop sels.words 0)
  emitRow (oneRow sels.indices)
  emitRow ⟨act.lin, start.lin.xor cur.lin, SlabLin.zero⟩
  let next ← selectMaskW act stop cur
  let x ← absorbIntoSlotW (kb + s0 * 325) rnfTag
    (key ++w WVec.ofSingle lvl ++w WVec.ofSingle run) poolDomain
  let lo ← allocPrivVec 4
  let hi ← allocPrivVec 4
  assertLt256 lo x
  assertLt256 x hi
  let leaf ← absorbIntoSlotW (kb + (s0 + 1) * 325) rgapTag (lo ++w hi) poolDomain
  let gidx ← allocPrivWord
  assertShiftRightZeroW gidx g
  let groot ← foldRangeM g leaf
    (fun t c => binMerkleStepSlotW (kb + (s0 + 2 + t) * 325) gidx t c)
  assertNonZeroVec4 groot
  let lsh ← allocPrivWord
  emitRow (SlabAndRow.eqLin lsh.lin (lvl.shift (.sll (UInt8.ofNat R))))
  let cidx ← addNoOverflowW lsh run
  assertShiftRightZeroW cidx (2 * dc)
  let croot ← foldRangeM dc groot
    (fun t c => quadMerkleStepSlotW (kb + (s0 + 2 + g + t) * 325) cidx t c)
  assertGatedEqVec act croot closedRoot
  return next

theorem slotW_pubIoRev (L R g dc kb s0 : Nat) (key closedRoot : WVec 4) (one cur : WWord)
    (s : SlabSt) :
    ((slotW L R g dc kb s0 key closedRoot one cur).run s).2.pubIoRev = s.pubIoRev := by
  simp [slotW, foldRangeM_pubIoRev]

theorem slotW_sound (w : Nat → BitVec 64) (L R g dc kb slots s0 : Nat)
    (hRL : R + L < 64) (hg : g < 64) (hdc : 2 * dc < 64)
    (hbank : ∀ i, i < slots → ∀ r ∈ emitTurboShake12OneBlock (kb + i * 325), r.Sat w)
    (hslots : s0 + 2 + g + dc ≤ slots)
    (key closedRoot : WVec 4) (one : WWord) (hone : one.val w = 1#64) (cur : WWord) :
    SlabSound w (slotW L R g dc kb s0 key closedRoot one cur)
      (fun next => next.val w = cur.val w ∨
        ∃ b : Block, b.level ≤ L ∧ b.run < 2 ^ R ∧ b.start = (cur.val w).toNat ∧
          b.stop = (next.val w).toNat ∧
          BlockOpened R g dc (closedRoot.vals w) (key.vals w) b) := by
  unfold slotW
  apply (allocPrivWord_sound w).step; intro act _
  apply (assertBoolW_sound w act).step; intro _ hAct
  apply (allocPrivVec_sound w (L + 1)).step; intro sels _
  apply (allocPrivWord_sound w).step; intro lvl _
  apply (allocPrivWord_sound w).step; intro run _
  apply (assertShiftRightZeroW_sound w run R (by omega)).step; intro _ hRun
  apply (addNoOverflowW_sound w run one).step; intro run1 hRun1
  apply (allocPrivWord_sound w).step; intro start _
  apply (allocPrivWord_sound w).step; intro stop _
  apply (emitRows_sound w _).step; intro _ hSel
  apply (emitRow_sound w _).step; intro _ hOne
  apply (emitRow_sound w _).step; intro _ hStart
  apply (selectMaskW_sound w act stop cur).step; intro next ⟨_, hN1, hN0⟩
  apply (absorbIntoSlotW_sound w _ rnfTag (key ++w WVec.ofSingle lvl ++w WVec.ofSingle run)
    poolDomain (hbank s0 (by omega))).step; intro x hX
  apply (allocPrivVec_sound w 4).step; intro lo _
  apply (allocPrivVec_sound w 4).step; intro hi _
  apply (assertLt256_sound w lo x).step; intro _ hLo
  apply (assertLt256_sound w x hi).step; intro _ hHi
  apply (absorbIntoSlotW_sound w _ rgapTag (lo ++w hi) poolDomain
    (hbank (s0 + 1) (by omega))).step; intro leaf hLeaf
  apply (allocPrivWord_sound w).step; intro gidx _
  apply (assertShiftRightZeroW_sound w gidx g hg).step; intro _ hGidx
  apply (binMerkleClimbSlotW_sound w kb slots (s0 + 2) g hg (by omega) hbank gidx leaf).step
  intro groot ⟨sibs, hsl, hgroot⟩
  apply (assertNonZeroVec4_sound w groot).step; intro _ hNZ
  apply (allocPrivWord_sound w).step; intro lsh _
  apply (emitRow_sound w _).step; intro _ hLsh
  apply (addNoOverflowW_sound w lsh run).step; intro cidx hCidx
  apply (assertShiftRightZeroW_sound w cidx (2 * dc) hdc).step; intro _ hCb
  apply (quadMerkleClimbSlotW_sound w kb slots (s0 + 2 + g) dc hdc (by omega) hbank cidx
    groot).step
  intro croot ⟨ps, hpl, hpwf, hproot, hpmod⟩
  apply (assertGatedEqVec_sound w act croot closedRoot).step; intro _ hC
  apply SlabSound.pure
  rcases hAct with h0 | h1
  · exact Or.inl (hN0 h0)
  · right
    have hsel := selRows_sound w lvl run run1 start stop sels.words 0
      (by rw [sels.len_eq]; omega) hSel
    obtain ⟨i, hiMem, hiOne⟩ := oneRow_sound sels.indices w hOne hsel.1
    obtain ⟨ℓ, hℓ, hlv, hst, hsp⟩ := hsel.2 i hiMem hiOne
    rw [sels.len_eq] at hℓ
    have hℓL : ℓ ≤ L := by omega
    have h1n : (one.val w).toNat = 1 := by rw [hone]; rfl
    have hstartN : (start.val w).toNat = (run.val w).toNat * 2 ^ ℓ := by
      rw [hst]; exact shl_toNat _ _ (mul_pow_lt (Nat.le_of_lt hRun) hℓL hRL)
    have hstopN : (stop.val w).toNat = ((run.val w).toNat + 1) * 2 ^ ℓ := by
      rw [hsp, shl_toNat _ _ (mul_pow_lt (by omega) hℓL hRL)]; congr 1; omega
    have hcur : start.val w = cur.val w := by
      rw [andZero_sat_iff, WWord.eval_lin, eval_xor, WWord.eval_lin, WWord.eval_lin, h1,
        BitVec.allOnes_and, BitVec.xor_eq_zero_iff] at hStart
      exact hStart
    have hRu : (UInt8.ofNat R).toNat = R := u8_toNat_ofNat R (by omega)
    have hlshN : (lsh.val w).toNat = ℓ * 2 ^ R := by
      rw [eqLin_sat_iff, WWord.eval_lin, WWord.eval_shift, eval_sll _ _ (by rw [hRu]; omega),
        hRu, hlv] at hLsh
      have hℓ64 : (BitVec.ofNat 64 ℓ).toNat = ℓ := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      rw [hLsh, shl_toNat _ _ (by
        rw [hℓ64]
        exact mul_pow_lt (Nat.le_of_lt (Nat.lt_of_le_of_lt hℓL Nat.lt_two_pow_self))
          (Nat.le_refl R) (by omega)), hℓ64]
    have hxv : x.vals w =
        routedNf (key.vals w) (BitVec.ofNat 64 ℓ) (BitVec.ofNat 64 (run.val w).toNat) := by
      rw [hX, turboShake1Block32_eq_hash32Lo, ofNat_toNat64]
      simp [routedNf, hlv]
    have hleafv : leaf.vals w =
        gapHLeaf ⟨val4 (lo.vals w), val4 (hi.vals w)⟩ := by
      rw [hLeaf, turboShake1Block32_eq_hash32Lo]
      simp [gapHLeaf, words4_val4 (lo.vals_length w), words4_val4 (hi.vals_length w)]
    refine ⟨⟨ℓ, (run.val w).toNat⟩, hℓL, hRun, ?_, ?_, groot.vals w,
      ⟨(gidx.val w).toNat, ⟨val4 (lo.vals w), val4 (hi.vals w)⟩, sibs⟩, groot.vals_length w, hNZ,
      ⟨ps, hpl, hpwf, hproot.symm.trans (hC h1), ?_⟩, ?_⟩
    · show (run.val w).toNat * 2 ^ ℓ = (cur.val w).toNat
      rw [← hstartN, hcur]
    · show ((run.val w).toNat + 1) * 2 ^ ℓ = (next.val w).toNat
      rw [hN1 h1, hstopN]
    · show _ = ℓ * 2 ^ R + (run.val w).toNat
      rw [← hpmod, Nat.mod_eq_of_lt hCb, ← hCidx, hlshN]
    · simp only [Opening.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨⟨⟨hGidx, hsl⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [← hxv]; exact hLo
      · rw [← hxv]; exact hHi
      · rw [hgroot, Nat.mod_eq_of_lt hGidx, hleafv]

/-! ### The cover: `K` slots from the note's birth epoch -/

/-- The slots so far hold blocks that tile `[born, cur)`, each on the ladder and opened. -/
def ChainInv (L R g dc : Nat) (closedRoot key : List (BitVec 64)) (born cur : BitVec 64) : Prop :=
  ∃ bs : List Block, Chain born.toNat cur.toNat bs ∧
    ∀ b ∈ bs, b.level ≤ L ∧ b.run < 2 ^ R ∧ BlockOpened R g dc closedRoot key b

theorem slotsW_sound (w : Nat → BitVec 64) (L K R g dc kb slots base : Nat)
    (hRL : R + L < 64) (hg : g < 64) (hdc : 2 * dc < 64)
    (hbank : ∀ i, i < slots → ∀ r ∈ emitTurboShake12OneBlock (kb + i * 325), r.Sat w)
    (hslots : base + K * slotsPer g dc ≤ slots)
    (key closedRoot : WVec 4) (one : WWord) (hone : one.val w = 1#64) (born : WWord) :
    SlabSound w
      (foldRangeM K born
        (fun t cur => slotW L R g dc kb (base + t * slotsPer g dc) key closedRoot one cur))
      (fun last => ChainInv L R g dc (closedRoot.vals w) (key.vals w) (born.val w) (last.val w)) := by
  refine foldRangeM_sound K born
    (fun t cur => slotW L R g dc kb (base + t * slotsPer g dc) key closedRoot one cur)
    (fun _ cur => ChainInv L R g dc (closedRoot.vals w) (key.vals w) (born.val w) (cur.val w))
    ⟨[], Chain.nil _, fun _ h => absurd h List.not_mem_nil⟩
    (fun t cur ht ⟨bs, hch, hall⟩ => ?_)
  have hmul : (t + 1) * slotsPer g dc ≤ K * slotsPer g dc := Nat.mul_le_mul_right _ ht
  rw [Nat.succ_mul] at hmul
  have hp : slotsPer g dc = 2 + g + dc := rfl
  refine (slotW_sound w L R g dc kb slots _ hRL hg hdc hbank (by omega) key closedRoot one hone
    cur).weaken fun next hnext => ?_
  rcases hnext with heq | ⟨b, hl, hr, hs, he, hop⟩
  · exact ⟨bs, by rw [heq]; exact hch, hall⟩
  · refine ⟨bs ++ [b], by rw [← he]; exact chain_snoc hch b hs, ?_⟩
    intro b' hb'
    rcases List.mem_append.1 hb' with h | h
    · exact hall b' h
    · rw [List.mem_singleton] at h
      rw [h]
      exact ⟨hl, hr, hop⟩

/-! ### The values a spend publishes -/

/-- The note's values in epoch `e` for levels `ℓ0, …, ℓ0 + n - 1`, in bank slots `s0, …`: four
words a level. -/
def ladderW (kb : Nat) (key : WVec 4) (e : WWord) : Nat → Nat → Nat → SlabM (List WWord)
  | 0, _, _ => pure []
  | n + 1, s0, ℓ0 => do
    let lv ← allocPrivWord
    assertEqConstW lv (BitVec.ofNat 64 ℓ0)
    let r ← allocPrivWord
    emitRow (SlabAndRow.eqLin r.lin (e.shift (.srl (UInt8.ofNat ℓ0))))
    let x ← absorbIntoSlotW (kb + s0 * 325) rnfTag
      (key ++w WVec.ofSingle lv ++w WVec.ofSingle r) poolDomain
    let rest ← ladderW kb key e n (s0 + 1) (ℓ0 + 1)
    return x.words ++ rest

theorem ladderW_pubIoRev (kb : Nat) (key : WVec 4) (e : WWord) :
    ∀ (n s0 ℓ0 : Nat) (s : SlabSt), ((ladderW kb key e n s0 ℓ0).run s).2.pubIoRev = s.pubIoRev
  | 0, _, _, _ => rfl
  | n + 1, s0, ℓ0, s => by
    simp [ladderW, ladderW_pubIoRev kb key e n (s0 + 1) (ℓ0 + 1)]

theorem ladderW_sound (w : Nat → BitVec 64) (kb slots : Nat)
    (hbank : ∀ i, i < slots → ∀ r ∈ emitTurboShake12OneBlock (kb + i * 325), r.Sat w)
    (key : WVec 4) (e : WWord) :
    ∀ (n s0 ℓ0 : Nat), s0 + n ≤ slots → ℓ0 + n ≤ 64 →
      SlabSound w (ladderW kb key e n s0 ℓ0)
        (fun out => out.length = 4 * n ∧
          out.map (fun x => x.val w) = ladderVals (key.vals w) (e.val w) ℓ0 n)
  | 0, _, _, _, _ => SlabSound.pure w [] ⟨rfl, rfl⟩
  | n + 1, s0, ℓ0, hs, hl => by
    unfold ladderW
    apply (allocPrivWord_sound w).step; intro lv _
    apply (assertEqConstW_sound w lv _).step; intro _ hlv
    apply (allocPrivWord_sound w).step; intro r _
    apply (emitRow_sound w _).step; intro _ hr
    apply (absorbIntoSlotW_sound w _ rnfTag (key ++w WVec.ofSingle lv ++w WVec.ofSingle r)
      poolDomain (hbank s0 (by omega))).step; intro x hx
    apply (ladderW_sound w kb slots hbank key e n (s0 + 1) (ℓ0 + 1) (by omega) (by omega)).step
    intro rest ⟨hlen, hrest⟩
    apply SlabSound.pure
    have hu : (UInt8.ofNat ℓ0).toNat = ℓ0 := u8_toNat_ofNat ℓ0 (by omega)
    rw [eqLin_sat_iff, WWord.eval_lin, WWord.eval_shift, eval_srl _ _ (by rw [hu]; omega),
      hu] at hr
    have hxv : x.vals w = routedNf (key.vals w) (BitVec.ofNat 64 ℓ0) (e.val w >>> ℓ0) := by
      rw [hx, turboShake1Block32_eq_hash32Lo]
      simp [routedNf, hlv, hr]
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, x.len_eq, hlen]; omega
    · simp only [List.map_append, ladderVals, hrest]
      congr 1

/-! ## 3. One input of a spend -/

/-- The ladder and the trees of a deployment: top level `L`, `K` slots an input, runs below `2^R`,
a 4-ary note tree of depth `d`, binary gap trees of depth `g`, and a 4-ary table of closed roots of
depth `dc`. -/
structure Params where
  L : Nat
  K : Nat
  R : Nat
  d : Nat
  g : Nat
  dc : Nat
  deriving Repr, DecidableEq

/-- What the soundness theorems need of the parameters: a block's last epoch and its index in the
table fit a word, and so do the trees' slots. -/
structure Params.WF (P : Params) : Prop where
  hRL : P.R + P.L < 64
  hd : 2 * P.d < 64
  hg : P.g < 64
  hdc : 2 * P.dc < 64

/-- Bank slots of one input: the spend key's public key, the owner root, the commitment, the note's
key, the note tree's path, the two published ladders, and the slots of the cover. -/
def inSlots (P : Params) : Nat := 4 + P.d + 2 * (P.L + 1) + P.K * slotsPer P.g P.dc

/-- Bank slots of the whole spend: two inputs and two output commitments. -/
def totalSlots (P : Params) : Nat := 2 * inSlots P + 2

/-- The commitment of a routed note born in epoch `born`. -/
def routedCm (asset : List (BitVec 64)) (amt : BitVec 64) (sk guard : List (BitVec 64))
    (born : BitVec 64) (salt : List (BitVec 64)) : List (BitVec 64) :=
  note5Commit asset amt (ownerRoot5 (pkPrf5 sk) guard) (routedAppTag born) salt

/-- One input, decoded from a satisfying trace. -/
structure ValidRoutedInput (P : Params) (noteRoot scope closedRoot txAsset : List (BitVec 64))
    (h : BitVec 64) (pubNow pubNext : List (BitVec 64)) (inVal : BitVec 64) : Type where
  isDummy : Bool
  sk : List (BitVec 64)
  guard : List (BitVec 64)
  asset : List (BitVec 64)
  salt : List (BitVec 64)
  born : BitVec 64
  leafIdx : BitVec 64
  hsk : sk.length = 4
  hguard : guard.length = 4
  hasset : asset.length = 4
  hsalt : salt.length = 3
  hcm : routedCm asset inVal sk guard born salt ≠ emptyLeaf
  hdummyZero : isDummy = true → inVal = 0#64
  hdummyIdx : isDummy = true → 2 ^ 63 ≤ leafIdx.toNat
  hrealAsset : isDummy = false → asset = txAsset
  hrealIdx : isDummy = false → leafIdx.toNat < 4 ^ P.d
  hmember : isDummy = false →
    QuadMemberAt P.d noteRoot (routedCm asset inVal sk guard born salt) leafIdx.toNat
  hnow : pubNow =
    ladderVals (noteKey sk (routedCm asset inVal sk guard born salt) leafIdx scope) h 0 (P.L + 1)
  hnext : pubNext =
    ladderVals (noteKey sk (routedCm asset inVal sk guard born salt) leafIdx scope) (h + 1#64) 0
      (P.L + 1)
  hcover : ChainInv P.L P.R P.g P.dc closedRoot
    (noteKey sk (routedCm asset inVal sk guard born salt) leafIdx scope) born h

/-- The commitment the input opens. -/
def ValidRoutedInput.cm {P : Params} {noteRoot scope closedRoot txAsset : List (BitVec 64)}
    {h : BitVec 64} {pubNow pubNext : List (BitVec 64)} {inVal : BitVec 64}
    (v : ValidRoutedInput P noteRoot scope closedRoot txAsset h pubNow pubNext inVal) :
    List (BitVec 64) :=
  routedCm v.asset inVal v.sk v.guard v.born v.salt

/-- The note's key: what its routed values are of. -/
def ValidRoutedInput.key {P : Params} {noteRoot scope closedRoot txAsset : List (BitVec 64)}
    {h : BitVec 64} {pubNow pubNext : List (BitVec 64)} {inVal : BitVec 64}
    (v : ValidRoutedInput P noteRoot scope closedRoot txAsset h pubNow pubNext inVal) :
    List (BitVec 64) :=
  noteKey v.sk v.cm v.leafIdx scope

/-- One input in bank slots `s0 …`: the note's opening, its key, its place in the note tree, the
values it publishes for epochs `h` and `h + 1`, and the cover of `[born, h)`. A dummy input
(`isDummy` all ones) has amount zero and a leaf index with bit 63 set, and its commitment is in no
tree; its published values are still `routedNf` of its own key. Returns the amount. -/
def routedInputW (P : Params) (kb s0 : Nat) (noteRoot scope closedRoot txAsset : WVec 4)
    (h h1 one markW zeroW : WWord) (pubNow pubNext : WVec (4 * (P.L + 1))) : SlabM WWord := do
  let isDummy ← allocPrivWord
  assertBoolW isDummy
  let isReal ← allocPrivWord
  emitRow (SlabAndRow.eqLin isReal.lin isDummy.lin.not)
  let sk ← allocPrivVec 4
  let guard ← allocPrivVec 4
  let asset ← allocPrivVec 4
  let amt ← allocPrivWord
  let born ← allocPrivWord
  let salt ← allocPrivVec 3
  let leafIdx ← allocPrivWord
  emitRow ⟨isDummy.lin, amt.lin, SlabLin.zero⟩
  assertGatedEqVec isReal asset txAsset
  let pk ← absorbIntoSlotW (kb + s0 * 325) pk5Tag sk poolDomain
  let own ← absorbIntoSlotW (kb + (s0 + 1) * 325) own5Tag (pk ++w guard) poolDomain
  let cm ← absorbIntoSlotW (kb + (s0 + 2) * 325) note5Tag
    (asset ++w WVec.ofSingle amt ++w own ++w
      (WVec.ofSingle born ++w WVec.ofSingle markW ++w WVec.ofSingle zeroW ++w
        WVec.ofSingle zeroW) ++w salt) poolDomain
  let key ← absorbIntoSlotW (kb + (s0 + 3) * 325) rkeyTag
    (sk ++w cm ++w WVec.ofSingle leafIdx ++w scope) poolDomain
  assertLeafIdxW isDummy leafIdx (2 * P.d)
  let root ← foldRangeM P.d cm
    (fun t cur => quadMerkleStepSlotW (kb + (s0 + 4 + t) * 325) leafIdx t cur)
  assertGatedEqVec isReal root noteRoot
  assertNonZeroVec4 cm
  let nowC ← ladderW kb key h (P.L + 1) (s0 + 4 + P.d) 0
  assertEqWords pubNow.words nowC
  let nextC ← ladderW kb key h1 (P.L + 1) (s0 + 4 + P.d + (P.L + 1)) 0
  assertEqWords pubNext.words nextC
  let last ← foldRangeM P.K born
    (fun t cur => slotW P.L P.R P.g P.dc kb
      (s0 + 4 + P.d + 2 * (P.L + 1) + t * slotsPer P.g P.dc) key closedRoot one cur)
  assertEqW last h
  return amt

theorem routedInputW_pubIoRev (P : Params) (kb s0 : Nat)
    (noteRoot scope closedRoot txAsset : WVec 4) (h h1 one markW zeroW : WWord)
    (pubNow pubNext : WVec (4 * (P.L + 1))) (s : SlabSt) :
    ((routedInputW P kb s0 noteRoot scope closedRoot txAsset h h1 one markW zeroW pubNow
      pubNext).run s).2.pubIoRev = s.pubIoRev := by
  simp [routedInputW, foldRangeM_pubIoRev, ladderW_pubIoRev, slotW_pubIoRev]

theorem routedInputW_sound (w : Nat → BitVec 64) (P : Params) (hP : P.WF) (kb slots s0 : Nat)
    (hbank : ∀ i, i < slots → ∀ r ∈ emitTurboShake12OneBlock (kb + i * 325), r.Sat w)
    (hslots : s0 + inSlots P ≤ slots)
    (noteRoot scope closedRoot txAsset : WVec 4) (h h1 one markW zeroW : WWord)
    (hone : one.val w = 1#64) (hmark : markW.val w = routedMark) (hzero : zeroW.val w = 0#64)
    (hh1 : h1.val w = h.val w + 1#64) (pubNow pubNext : WVec (4 * (P.L + 1))) :
    SlabSound w
      (routedInputW P kb s0 noteRoot scope closedRoot txAsset h h1 one markW zeroW pubNow pubNext)
      (fun amt => Nonempty (ValidRoutedInput P (noteRoot.vals w) (scope.vals w)
        (closedRoot.vals w) (txAsset.vals w) (h.val w) (pubNow.vals w) (pubNext.vals w)
        (amt.val w))) := by
  have hin : inSlots P = 4 + P.d + 2 * (P.L + 1) + P.K * slotsPer P.g P.dc := rfl
  have hRL := hP.hRL
  unfold routedInputW
  apply (allocPrivWord_sound w).step; intro isDummy _
  apply (assertBoolW_sound w isDummy).step; intro _ hBool
  apply (allocPrivWord_sound w).step; intro isReal _
  apply (emitRow_sound w _).step; intro _ hRealRow
  apply (allocPrivVec_sound w 4).step; intro sk _
  apply (allocPrivVec_sound w 4).step; intro guard _
  apply (allocPrivVec_sound w 4).step; intro asset _
  apply (allocPrivWord_sound w).step; intro amt _
  apply (allocPrivWord_sound w).step; intro born _
  apply (allocPrivVec_sound w 3).step; intro salt _
  apply (allocPrivWord_sound w).step; intro leafIdx _
  apply (emitRow_sound w _).step; intro _ hDumAmt
  apply (assertGatedEqVec_sound w isReal asset txAsset).step; intro _ hAsset
  apply (absorbIntoSlotW_sound w _ pk5Tag sk poolDomain (hbank s0 (by omega))).step
  intro pk hPk
  apply (absorbIntoSlotW_sound w _ own5Tag (pk ++w guard) poolDomain
    (hbank (s0 + 1) (by omega))).step
  intro own hOwn
  apply (absorbIntoSlotW_sound w _ note5Tag
    (asset ++w WVec.ofSingle amt ++w own ++w
      (WVec.ofSingle born ++w WVec.ofSingle markW ++w WVec.ofSingle zeroW ++w
        WVec.ofSingle zeroW) ++w salt) poolDomain (hbank (s0 + 2) (by omega))).step
  intro cm hCm
  apply (absorbIntoSlotW_sound w _ rkeyTag (sk ++w cm ++w WVec.ofSingle leafIdx ++w scope)
    poolDomain (hbank (s0 + 3) (by omega))).step
  intro key hKey
  apply (assertLeafIdxW_sound w isDummy leafIdx (2 * P.d) hP.hd).step
  intro _ ⟨hIdxReal, hIdxDummy⟩
  apply (quadMerkleClimbSlotW_sound w kb slots (s0 + 4) P.d hP.hd (by omega) hbank leafIdx
    cm).step
  intro root ⟨ps, hpl, hpwf, hproot, hpmod⟩
  apply (assertGatedEqVec_sound w isReal root noteRoot).step; intro _ hRoot
  apply (assertNonZeroVec4_sound w cm).step; intro _ hCmNZ
  apply (ladderW_sound w kb slots hbank key h (P.L + 1) (s0 + 4 + P.d) 0 (by omega)
    (by omega)).step
  intro nowC ⟨hNowLen, hNow⟩
  apply (assertEqWords_sound w pubNow.words nowC (by rw [pubNow.len_eq, hNowLen])).step
  intro _ hNowEq
  apply (ladderW_sound w kb slots hbank key h1 (P.L + 1) (s0 + 4 + P.d + (P.L + 1)) 0
    (by omega) (by omega)).step
  intro nextC ⟨hNextLen, hNext⟩
  apply (assertEqWords_sound w pubNext.words nextC (by rw [pubNext.len_eq, hNextLen])).step
  intro _ hNextEq
  apply (slotsW_sound w P.L P.K P.R P.g P.dc kb slots (s0 + 4 + P.d + 2 * (P.L + 1)) hRL
    hP.hg hP.hdc hbank (by omega) key closedRoot one hone born).step
  intro last hChain
  apply (assertEqW_sound w last h).step; intro _ hLast
  apply SlabSound.pure
  have hPkEq : pk.vals w = pkPrf5 (sk.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, pkPrf5] using hPk
  have hOwnEq : own.vals w = ownerRoot5 (pkPrf5 (sk.vals w)) (guard.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, ownerRoot5, hPkEq] using hOwn
  have hCmEq : cm.vals w =
      routedCm (asset.vals w) (amt.val w) (sk.vals w) (guard.vals w) (born.val w)
        (salt.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, routedCm, note5Commit, note5Words, routedAppTag,
      hOwnEq, hmark, hzero, List.append_assoc] using hCm
  have hKeyEq : key.vals w =
      noteKey (sk.vals w)
        (routedCm (asset.vals w) (amt.val w) (sk.vals w) (guard.vals w) (born.val w)
          (salt.vals w)) (leafIdx.val w) (scope.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, noteKey, hCmEq, List.append_assoc] using hKey
  have hRealEq : isReal.val w = ~~~ isDummy.val w := by
    rw [eqLin_sat_iff, eval_not, WWord.eval_lin, WWord.eval_lin] at hRealRow
    exact hRealRow
  have hNowV : pubNow.vals w = ladderVals (key.vals w) (h.val w) 0 (P.L + 1) :=
    hNowEq.trans hNow
  have hNextV : pubNext.vals w = ladderVals (key.vals w) (h.val w + 1#64) 0 (P.L + 1) := by
    rw [← hh1]; exact hNextEq.trans hNext
  rw [hLast] at hChain
  rw [hKeyEq] at hNowV hNextV hChain
  rw [hCmEq] at hCmNZ
  rcases hBool with hNotDum | hIsDum
  · have hRealOn : isReal.val w = BitVec.allOnes 64 := by
      rw [hRealEq, hNotDum, BitVec.not_zero]
    have hlt := hIdxReal hNotDum
    refine ⟨⟨false, sk.vals w, guard.vals w, asset.vals w, salt.vals w, born.val w,
      leafIdx.val w, sk.vals_length w, guard.vals_length w, asset.vals_length w,
      salt.vals_length w, hCmNZ, (fun h => nomatch h), (fun h => nomatch h),
      (fun _ => hAsset hRealOn), (fun _ => by rw [four_pow_eq_two_pow]; exact hlt), ?_, hNowV,
      hNextV, hChain⟩⟩
    intro _
    refine ⟨ps, hpl, hpwf, ?_, ?_⟩
    · rw [← hCmEq, ← hproot, hRoot hRealOn]
    · rw [← hpmod, Nat.mod_eq_of_lt hlt]
  · have hamt0 : amt.val w = 0#64 := by
      rw [andZero_sat_iff, WWord.eval_lin, WWord.eval_lin, hIsDum, BitVec.allOnes_and] at hDumAmt
      exact hDumAmt
    exact ⟨⟨true, sk.vals w, guard.vals w, asset.vals w, salt.vals w, born.val w,
      leafIdx.val w, sk.vals_length w, guard.vals_length w, asset.vals_length w,
      salt.vals_length w, hCmNZ, (fun _ => hamt0), (fun _ => hIdxDummy hIsDum), (fun h => nomatch h),
      (fun h => nomatch h), (fun h => nomatch h), hNowV, hNextV, hChain⟩⟩

/-! ## 4. The spend -/

/-- The public words of a spend (`30 + 16 (L + 1)`). -/
structure RoutedPub (L : Nat) where
  noteRoot : WVec 4
  scope : WVec 4
  closedRoot : WVec 4
  horizon : WWord
  pubAsset : WVec 4
  pubOut : WWord
  cmOut0 : WVec 4
  cmOut1 : WVec 4
  binding : WVec 4
  now0 : WVec (4 * (L + 1))
  next0 : WVec (4 * (L + 1))
  now1 : WVec (4 * (L + 1))
  next1 : WVec (4 * (L + 1))

/-- The statement, in the order of the public words: the note tree's root, the scope, the root of
the table of closed blocks, the horizon, the asset and amount that leave, the two commitments
made, a binding, and for each input its values of epoch `horizon` and of the next. -/
def mkRoutedPubIo (noteRoot scope closedRoot : List (BitVec 64)) (horizon : BitVec 64)
    (pubAsset : List (BitVec 64)) (pubOut : BitVec 64)
    (cmOut0 cmOut1 binding now0 next0 now1 next1 : List (BitVec 64)) : List (BitVec 64) :=
  noteRoot ++ scope ++ closedRoot ++ [horizon] ++ pubAsset ++ [pubOut] ++ cmOut0 ++ cmOut1 ++
    binding ++ now0 ++ next0 ++ now1 ++ next1

def RoutedPub.toPubIo {L : Nat} (p : RoutedPub L) (w : Nat → BitVec 64) : List (BitVec 64) :=
  mkRoutedPubIo (p.noteRoot.vals w) (p.scope.vals w) (p.closedRoot.vals w) (p.horizon.val w)
    (p.pubAsset.vals w) (p.pubOut.val w) (p.cmOut0.vals w) (p.cmOut1.vals w) (p.binding.vals w)
    (p.now0.vals w) (p.next0.vals w) (p.now1.vals w) (p.next1.vals w)

def allocRoutedPub (L : Nat) : SlabM (RoutedPub L) := do
  let noteRoot ← allocPubVec 4
  let scope ← allocPubVec 4
  let closedRoot ← allocPubVec 4
  let horizon ← allocPubWord
  let pubAsset ← allocPubVec 4
  let pubOut ← allocPubWord
  let cmOut0 ← allocPubVec 4
  let cmOut1 ← allocPubVec 4
  let binding ← allocPubVec 4
  let now0 ← allocPubVec (4 * (L + 1))
  let next0 ← allocPubVec (4 * (L + 1))
  let now1 ← allocPubVec (4 * (L + 1))
  let next1 ← allocPubVec (4 * (L + 1))
  return { noteRoot, scope, closedRoot, horizon, pubAsset, pubOut, cmOut0, cmOut1, binding,
           now0, next0, now1, next1 }

theorem allocRoutedPub_pubSound (w : Nat → BitVec 64) (L : Nat) :
    SlabSoundPub w (allocRoutedPub L) (fun p => p.toPubIo w) (fun _ => True) where
  pub_map s := by
    simp [allocRoutedPub, allocPubVec, allocPubWord, RoutedPub.toPubIo, mkRoutedPubIo,
      WWord.val, List.append_assoc]
  sound := ⟨fun _ _ => trivial⟩

/-- A spend, decoded from a satisfying trace. -/
structure ValidRoutedSpend (P : Params) (noteRoot scope closedRoot : List (BitVec 64))
    (horizon : BitVec 64) (pubAsset : List (BitVec 64)) (pubOut : BitVec 64)
    (cmOut0 cmOut1 now0 next0 now1 next1 : List (BitVec 64)) : Type where
  txAsset : List (BitVec 64)
  inVal0 : BitVec 64
  inVal1 : BitVec 64
  in0 : ValidRoutedInput P noteRoot scope closedRoot txAsset horizon now0 next0 inVal0
  in1 : ValidRoutedInput P noteRoot scope closedRoot txAsset horizon now1 next1 inVal1
  outVal0 : BitVec 64
  outOwner0 : List (BitVec 64)
  outTag0 : List (BitVec 64)
  outSalt0 : List (BitVec 64)
  outVal1 : BitVec 64
  outOwner1 : List (BitVec 64)
  outTag1 : List (BitVec 64)
  outSalt1 : List (BitVec 64)
  htx : txAsset.length = 4
  hnext : horizon.toNat + 1 < 2 ^ 64
  hconserve : inVal0.toNat + inVal1.toNat = outVal0.toNat + outVal1.toNat + pubOut.toNat
  hcm0 : cmOut0 = note5Commit txAsset outVal0 outOwner0 outTag0 outSalt0
  hcm1 : cmOut1 = note5Commit txAsset outVal1 outOwner1 outTag1 outSalt1
  hpubOn : pubOut ≠ 0#64 → pubAsset = txAsset
  hpubOff : pubOut = 0#64 → pubAsset = List.replicate 4 0#64

/-- The body of a spend, its hash calls in the bank at `kb`: two inputs, two notes made (of any
tag: a note made may be a routed one of any birth epoch), and what goes in is what comes out. -/
def routedSpendBody (P : Params) (kb : Nat) (pub : RoutedPub P.L) : SlabM (RoutedPub P.L) := do
  let one ← allocPrivWord
  assertEqConstW one 1#64
  let markW ← allocPrivWord
  assertEqConstW markW routedMark
  let zeroW ← allocPrivWord
  assertEqConstW zeroW 0#64
  let h1 ← addNoOverflowW pub.horizon one
  let txAsset ← allocPrivVec 4
  let in0 ← routedInputW P kb 0 pub.noteRoot pub.scope pub.closedRoot txAsset pub.horizon h1 one
    markW zeroW pub.now0 pub.next0
  let in1 ← routedInputW P kb (inSlots P) pub.noteRoot pub.scope pub.closedRoot txAsset
    pub.horizon h1 one markW zeroW pub.now1 pub.next1
  let outVal0 ← allocPrivWord
  let outOwner0 ← allocPrivVec 4
  let outTag0 ← allocPrivVec 4
  let outSalt0 ← allocPrivVec 3
  let cm0 ← absorbIntoSlotW (kb + (2 * inSlots P) * 325) note5Tag
    (txAsset ++w WVec.ofSingle outVal0 ++w outOwner0 ++w outTag0 ++w outSalt0) poolDomain
  assertEqVec pub.cmOut0 cm0
  let outVal1 ← allocPrivWord
  let outOwner1 ← allocPrivVec 4
  let outTag1 ← allocPrivVec 4
  let outSalt1 ← allocPrivVec 3
  let cm1 ← absorbIntoSlotW (kb + (2 * inSlots P + 1) * 325) note5Tag
    (txAsset ++w WVec.ofSingle outVal1 ++w outOwner1 ++w outTag1 ++w outSalt1) poolDomain
  assertEqVec pub.cmOut1 cm1
  let inSum ← addNoOverflowW in0 in1
  let outSum ← addNoOverflowW outVal0 outVal1
  assertAddNoOverflowW outSum pub.pubOut inSum
  let hasPub ← isNonZeroMaskW pub.pubOut
  assertGatedEqVec hasPub pub.pubAsset txAsset
  assertZeroWhenMaskZeroVec hasPub pub.pubAsset
  return pub

theorem routedSpendBody_pubIoRev (P : Params) (kb : Nat) (pub : RoutedPub P.L) (s : SlabSt) :
    ((routedSpendBody P kb pub).run s).2.pubIoRev = s.pubIoRev := by
  simp [routedSpendBody, routedInputW_pubIoRev]

theorem routedSpendBody_fst (P : Params) (kb : Nat) (pub : RoutedPub P.L) (s : SlabSt) :
    ((routedSpendBody P kb pub).run s).1 = pub := by
  simp [routedSpendBody]

theorem routedSpendBody_sound (w : Nat → BitVec 64) (P : Params) (hP : P.WF) (kb : Nat)
    (hbank : ∀ i, i < totalSlots P →
      ∀ r ∈ emitTurboShake12OneBlock (kb + i * 325), r.Sat w)
    (pub : RoutedPub P.L) :
    SlabSound w (routedSpendBody P kb pub)
      (fun out => out = pub ∧ Nonempty (ValidRoutedSpend P (pub.noteRoot.vals w)
        (pub.scope.vals w) (pub.closedRoot.vals w) (pub.horizon.val w) (pub.pubAsset.vals w)
        (pub.pubOut.val w) (pub.cmOut0.vals w) (pub.cmOut1.vals w) (pub.now0.vals w)
        (pub.next0.vals w) (pub.now1.vals w) (pub.next1.vals w))) := by
  have ht : totalSlots P = 2 * inSlots P + 2 := rfl
  unfold routedSpendBody
  apply (allocPrivWord_sound w).step; intro one _
  apply (assertEqConstW_sound w one 1#64).step; intro _ hone
  apply (allocPrivWord_sound w).step; intro markW _
  apply (assertEqConstW_sound w markW routedMark).step; intro _ hmark
  apply (allocPrivWord_sound w).step; intro zeroW _
  apply (assertEqConstW_sound w zeroW 0#64).step; intro _ hzero
  apply (addNoOverflowW_sound w pub.horizon one).step; intro h1 hH1
  have h1n : (one.val w).toNat = 1 := by rw [hone]; rfl
  have hnext : (pub.horizon.val w).toNat + 1 < 2 ^ 64 := by
    have := (h1.val w).isLt; omega
  have hh1 : h1.val w = pub.horizon.val w + 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt hnext]
    omega
  apply (allocPrivVec_sound w 4).step; intro txAsset _
  apply (routedInputW_sound w P hP kb (totalSlots P) 0 hbank (by omega) pub.noteRoot pub.scope
    pub.closedRoot txAsset pub.horizon h1 one markW zeroW hone hmark hzero hh1 pub.now0
    pub.next0).step
  intro in0 ⟨v0⟩
  apply (routedInputW_sound w P hP kb (totalSlots P) (inSlots P) hbank (by omega) pub.noteRoot
    pub.scope pub.closedRoot txAsset pub.horizon h1 one markW zeroW hone hmark hzero hh1
    pub.now1 pub.next1).step
  intro in1 ⟨v1⟩
  apply (allocPrivWord_sound w).step; intro outVal0 _
  apply (allocPrivVec_sound w 4).step; intro outOwner0 _
  apply (allocPrivVec_sound w 4).step; intro outTag0 _
  apply (allocPrivVec_sound w 3).step; intro outSalt0 _
  apply (absorbIntoSlotW_sound w _ note5Tag
    (txAsset ++w WVec.ofSingle outVal0 ++w outOwner0 ++w outTag0 ++w outSalt0) poolDomain
    (hbank (2 * inSlots P) (by omega))).step
  intro cm0 hCm0
  apply (assertEqVec_sound w pub.cmOut0 cm0).step; intro _ hEq0
  apply (allocPrivWord_sound w).step; intro outVal1 _
  apply (allocPrivVec_sound w 4).step; intro outOwner1 _
  apply (allocPrivVec_sound w 4).step; intro outTag1 _
  apply (allocPrivVec_sound w 3).step; intro outSalt1 _
  apply (absorbIntoSlotW_sound w _ note5Tag
    (txAsset ++w WVec.ofSingle outVal1 ++w outOwner1 ++w outTag1 ++w outSalt1) poolDomain
    (hbank (2 * inSlots P + 1) (by omega))).step
  intro cm1 hCm1
  apply (assertEqVec_sound w pub.cmOut1 cm1).step; intro _ hEq1
  apply (addNoOverflowW_sound w in0 in1).step; intro inSum hInSum
  apply (addNoOverflowW_sound w outVal0 outVal1).step; intro outSum hOutSum
  apply (assertAddNoOverflowW_sound w outSum pub.pubOut inSum).step; intro _ hBal
  apply (isNonZeroMaskW_sound w pub.pubOut).step; intro hasPub hMask
  apply (assertGatedEqVec_sound w hasPub pub.pubAsset txAsset).step; intro _ hPubOn
  apply (assertZeroWhenMaskZeroVec_sound w hasPub pub.pubAsset).step; intro _ hPubOff
  apply SlabSound.pure
  refine ⟨rfl, ⟨⟨txAsset.vals w, in0.val w, in1.val w, v0, v1, outVal0.val w, outOwner0.vals w,
    outTag0.vals w, outSalt0.vals w, outVal1.val w, outOwner1.vals w, outTag1.vals w,
    outSalt1.vals w, txAsset.vals_length w, hnext, by omega, ?_, ?_, ?_, ?_⟩⟩⟩
  · rw [hEq0, hCm0, turboShake1Block32_eq_hash32Lo]
    simp [note5Commit, note5Words, List.append_assoc]
  · rw [hEq1, hCm1, turboShake1Block32_eq_hash32Lo]
    simp [note5Commit, note5Words, List.append_assoc]
  · intro hne
    exact hPubOn (by rw [hMask]; simp [hne])
  · intro he
    exact hPubOff (by rw [hMask]; simp [he])

/-- The whole builder: the public words, the bank, the body. Returns the public handles and the
bank's first word. -/
def routedSpendM (P : Params) : SlabM (RoutedPub P.L × Nat) := do
  let pub ← allocRoutedPub P.L
  let kb ← allocKeccakBank (totalSlots P)
  let out ← routedSpendBody P kb pub
  return (out, kb)

/-- **The spend circuit.** `SLBC` v2: the flat rows of the body and one `UniformRowBlock` of
`totalSlots P` `Keccak-p[1600, 12]` permutations. -/
def routedSpendCircuit (P : Params) : SlabCircuit :=
  let r := (routedSpendM P).run SlabSt.empty
  { r.2.toCircuit with blocks := [keccakBankBlock r.1.2 (totalSlots P)] }

/-- **Circuit soundness, no assumption on the hash.** A satisfying trace of `routedSpendCircuit P`
is a `ValidRoutedSpend` of its public words. -/
theorem routedSpendCircuit_sat_implies_valid (P : Params) (hP : P.WF)
    (noteRoot scope closedRoot : List (BitVec 64)) (horizon : BitVec 64)
    (pubAsset : List (BitVec 64)) (pubOut : BitVec 64)
    (cmOut0 cmOut1 binding now0 next0 now1 next1 : List (BitVec 64))
    (hNoteRoot : noteRoot.length = 4) (hScope : scope.length = 4)
    (hClosed : closedRoot.length = 4) (hPubAsset : pubAsset.length = 4)
    (hCm0 : cmOut0.length = 4) (hCm1 : cmOut1.length = 4) (hBinding : binding.length = 4)
    (hNow0 : now0.length = 4 * (P.L + 1)) (hNext0 : next0.length = 4 * (P.L + 1))
    (hNow1 : now1.length = 4 * (P.L + 1))
    (w : Nat → BitVec 64)
    (hsat : (routedSpendCircuit P).Sat
      (mkRoutedPubIo noteRoot scope closedRoot horizon pubAsset pubOut cmOut0 cmOut1 binding
        now0 next0 now1 next1) w) :
    Nonempty (ValidRoutedSpend P noteRoot scope closedRoot horizon pubAsset pubOut cmOut0 cmOut1
      now0 next0 now1 next1) := by
  rw [sat_iff_blocks] at hsat
  obtain ⟨hio_raw, hblks, hand_raw, hmul_raw, _⟩ := hsat
  let rM := (routedSpendM P).run SlabSt.empty
  have hblk : (keccakBankBlock rM.1.2 (totalSlots P)).Sat [] w :=
    hblks _ (List.mem_singleton.2 rfl)
  have hbank : ∀ idx, idx < totalSlots P →
      ∀ r ∈ emitTurboShake12OneBlock (rM.1.2 + idx * 325), r.Sat w :=
    fun idx hidx => keccakBankBlock_sat_slot rM.1.2 (totalSlots P) idx hidx w hblk
  have hrows : rM.2.RowsSat w := (toCircuit_rows_iff w rM.2).1 ⟨hand_raw, hmul_raw⟩
  have hpubStep : ((allocRoutedPub P.L).run SlabSt.empty).2.pubIoRev.reverse.map w =
      ((allocRoutedPub P.L).run SlabSt.empty).1.toPubIo w := by
    have hp := (allocRoutedPub_pubSound w P.L).pub_map SlabSt.empty
    simpa [SlabSt.empty] using hp
  have hrM_eq : rM.1.2 =
      ((allocKeccakBank (totalSlots P)).run ((allocRoutedPub P.L).run SlabSt.empty).2).1 := by
    simp [rM, routedSpendM]
  have hrM_pub : rM.1.1 = ((allocRoutedPub P.L).run SlabSt.empty).1 := by
    simp [rM, routedSpendM, routedSpendBody_fst]
  have hrM_ioRev : rM.2.pubIoRev = ((allocRoutedPub P.L).run SlabSt.empty).2.pubIoRev := by
    simp [rM, routedSpendM, routedSpendBody_pubIoRev]
  have hio : mkRoutedPubIo noteRoot scope closedRoot horizon pubAsset pubOut cmOut0 cmOut1
      binding now0 next0 now1 next1 = rM.1.1.toPubIo w := by
    have h1 : (routedSpendCircuit P).pubIoWords = rM.2.pubIoRev.reverse := rfl
    rw [h1, hrM_ioRev, hpubStep, ← hrM_pub] at hio_raw
    exact hio_raw
  have hbodySat :
      ((routedSpendBody P rM.1.2 rM.1.1).run
        ((allocKeccakBank (totalSlots P)).run
          ((allocRoutedPub P.L).run SlabSt.empty).2).2).2.RowsSat w := by
    rw [hrM_pub, hrM_eq]
    simpa [rM, routedSpendM] using hrows
  obtain ⟨_, ⟨V⟩⟩ := (routedSpendBody_sound w P hP rM.1.2 hbank rM.1.1).hold _ hbodySat
  let out := rM.1.1
  change mkRoutedPubIo _ _ _ _ _ _ _ _ _ _ _ _ _ = out.toPubIo w at hio
  unfold mkRoutedPubIo RoutedPub.toPubIo at hio
  obtain ⟨h12, eNext1⟩ := List.append_inj hio
    (by simp [hNoteRoot, hScope, hClosed, hPubAsset, hCm0, hCm1, hBinding, hNow0, hNext0, hNow1])
  obtain ⟨h11, eNow1⟩ := List.append_inj h12
    (by simp [hNoteRoot, hScope, hClosed, hPubAsset, hCm0, hCm1, hBinding, hNow0, hNext0])
  obtain ⟨h10, eNext0⟩ := List.append_inj h11
    (by simp [hNoteRoot, hScope, hClosed, hPubAsset, hCm0, hCm1, hBinding, hNow0])
  obtain ⟨h9, eNow0⟩ := List.append_inj h10
    (by simp [hNoteRoot, hScope, hClosed, hPubAsset, hCm0, hCm1, hBinding])
  obtain ⟨h8, _⟩ := List.append_inj h9
    (by simp [hNoteRoot, hScope, hClosed, hPubAsset, hCm0, hCm1])
  obtain ⟨h7, eCm1⟩ := List.append_inj h8 (by simp [hNoteRoot, hScope, hClosed, hPubAsset, hCm0])
  obtain ⟨h6, eCm0⟩ := List.append_inj h7 (by simp [hNoteRoot, hScope, hClosed, hPubAsset])
  obtain ⟨h5, ePubOutL⟩ := List.append_inj h6 (by simp [hNoteRoot, hScope, hClosed, hPubAsset])
  obtain ⟨h4, ePubAsset⟩ := List.append_inj h5 (by simp [hNoteRoot, hScope, hClosed])
  obtain ⟨h3, eHorizonL⟩ := List.append_inj h4 (by simp [hNoteRoot, hScope, hClosed])
  obtain ⟨h2, eClosed⟩ := List.append_inj h3 (by simp [hNoteRoot, hScope])
  obtain ⟨eNoteRoot, eScope⟩ := List.append_inj h2 (by simp [hNoteRoot])
  have eHorizon : horizon = out.horizon.val w := (List.cons.inj eHorizonL).1
  have ePubOut : pubOut = out.pubOut.val w := (List.cons.inj ePubOutL).1
  rw [eNoteRoot, eScope, eClosed, eHorizon, ePubAsset, ePubOut, eCm0, eCm1, eNow0, eNext0, eNow1,
    eNext1]
  exact ⟨V⟩

/-! ## 5. Against a note tree and a table of closed roots, as data -/

/-- Block `b` is opened for `key` against the table `closed`: an interval opening of the note's
value in the block checks against a root that the table holds at the block's index, or that is on
a path to the table's root every such path of which has two colliding node calls
(`PathsCollide`). -/
def BlockResolved (R g dc : Nat) (closed : Pool) (key : List (BitVec 64)) (b : Block) : Prop :=
  ∃ (root : List (BitVec 64)) (o : Opening (List (BitVec 64))),
    (closed (b.level * 2 ^ R + b.run) = some root ∨
      PathsCollide dc closed root (b.level * 2 ^ R + b.run)) ∧
    o.check gapHLeaf gapHNode g root
      (val4 (routedNf key (BitVec.ofNat 64 b.level) (BitVec.ofNat 64 b.run))) = true

theorem blockResolved_of_opened {R g dc : Nat} {closed : Pool}
    (hclosed : ∀ j leaf, closed j = some leaf → leaf.length = 4) {key : List (BitVec 64)}
    {b : Block} (h : BlockOpened R g dc (pool5Root dc closed) key b) :
    BlockResolved R g dc closed key b := by
  obtain ⟨root, o, hlen, hne, hm, hc⟩ := h
  refine ⟨root, o, ?_, hc⟩
  rcases slotResolved_of_member dc closed hclosed hlen hm with hcol | he | hs
  · exact Or.inr hcol
  · exact absurd he hne
  · exact Or.inl hs

/-- An input against the note tree `notes` and the table `closed`: a real input's commitment is
what the note tree holds at its slot (or is on a path to the root there every such path of which
has two colliding node calls), and the blocks of its cover tile `[born, h)` and are each resolved
in the table. -/
def InputResolved (P : Params) (notes closed : Pool) {scope txAsset : List (BitVec 64)}
    {h : BitVec 64} {pubNow pubNext : List (BitVec 64)} {inVal : BitVec 64}
    (v : ValidRoutedInput P (pool5Root P.d notes) scope (pool5Root P.dc closed) txAsset h pubNow
      pubNext inVal) : Prop :=
  (v.isDummy = false → notes v.leafIdx.toNat = some v.cm ∨
    PathsCollide P.d notes v.cm v.leafIdx.toNat) ∧
  ∃ bs : List Block, Chain v.born.toNat h.toNat bs ∧
    ∀ b ∈ bs, b.level ≤ P.L ∧ b.run < 2 ^ P.R ∧ BlockResolved P.R P.g P.dc closed v.key b

theorem inputResolved (P : Params) (notes closed : Pool)
    (hnotes : ∀ j leaf, notes j = some leaf → leaf.length = 4)
    (hclosed : ∀ j leaf, closed j = some leaf → leaf.length = 4)
    {scope txAsset : List (BitVec 64)} {h : BitVec 64} {pubNow pubNext : List (BitVec 64)}
    {inVal : BitVec 64}
    (v : ValidRoutedInput P (pool5Root P.d notes) scope (pool5Root P.dc closed) txAsset h pubNow
      pubNext inVal) : InputResolved P notes closed v := by
  refine ⟨fun hr => ?_, ?_⟩
  · rcases slotResolved_of_member P.d notes hnotes rfl (v.hmember hr) with hcol | he | hs
    · exact Or.inr hcol
    · exact absurd he v.hcm
    · exact Or.inl hs
  obtain ⟨bs, hch, hall⟩ := v.hcover
  exact ⟨bs, hch, fun b hb =>
    ⟨(hall b hb).1, (hall b hb).2.1, blockResolved_of_opened hclosed (hall b hb).2.2⟩⟩

/-- **Soundness against the trees.** For a note tree `notes` and a table of closed roots `closed`,
a satisfying trace of the spend whose public roots are theirs is a `ValidRoutedSpend` each input
of which is `InputResolved`: a real input's note is at its slot of `notes` (or a path with two
colliding calls reaches the root there), and each block of
its cover of `[born, horizon)` has an interval opening of the note's value against the root the
table holds for the block (or, again, a path with two colliding calls). -/
theorem routedNullifierSpendCircuit_sound (P : Params) (hP : P.WF) (notes closed : Pool)
    (hnotes : ∀ j leaf, notes j = some leaf → leaf.length = 4)
    (hclosed : ∀ j leaf, closed j = some leaf → leaf.length = 4)
    (scope : List (BitVec 64)) (horizon : BitVec 64) (pubAsset : List (BitVec 64))
    (pubOut : BitVec 64) (cmOut0 cmOut1 binding now0 next0 now1 next1 : List (BitVec 64))
    (hScope : scope.length = 4) (hPubAsset : pubAsset.length = 4)
    (hCm0 : cmOut0.length = 4) (hCm1 : cmOut1.length = 4) (hBinding : binding.length = 4)
    (hNow0 : now0.length = 4 * (P.L + 1)) (hNext0 : next0.length = 4 * (P.L + 1))
    (hNow1 : now1.length = 4 * (P.L + 1))
    (w : Nat → BitVec 64)
    (hsat : (routedSpendCircuit P).Sat
      (mkRoutedPubIo (pool5Root P.d notes) scope (pool5Root P.dc closed) horizon pubAsset pubOut
        cmOut0 cmOut1 binding now0 next0 now1 next1) w) :
    ∃ V : ValidRoutedSpend P (pool5Root P.d notes) scope (pool5Root P.dc closed) horizon pubAsset
        pubOut cmOut0 cmOut1 now0 next0 now1 next1,
      InputResolved P notes closed V.in0 ∧ InputResolved P notes closed V.in1 := by
  have hN : (pool5Root P.d notes).length = 4 :=
    treeNode_length (poolLeaf notes) (poolLeaf_length notes hnotes) P.d 0
  have hC : (pool5Root P.dc closed).length = 4 :=
    treeNode_length (poolLeaf closed) (poolLeaf_length closed hclosed) P.dc 0
  obtain ⟨V⟩ := routedSpendCircuit_sat_implies_valid P hP (pool5Root P.d notes) scope
    (pool5Root P.dc closed) horizon pubAsset pubOut cmOut0 cmOut1 binding now0 next0 now1 next1
    hN hScope hC hPubAsset hCm0 hCm1 hBinding hNow0 hNext0 hNow1 w hsat
  exact ⟨V, inputResolved P notes closed hnotes hclosed V.in0,
    inputResolved P notes closed hnotes hclosed V.in1⟩

/-! ## 6. The validator's view of a history -/

/-- The note's value in a block, over numbers: the nullifier function of
`PanZk.Pool.RoutedNullifiers` for these circuits. A key is its four words' number. -/
def nfN (k ℓ j : Nat) : Nat :=
  val4 (routedNf (words4 k) (BitVec.ofNat 64 ℓ) (BitVec.ofNat 64 j))

theorem nfN_val4 {key : List (BitVec 64)} (hkey : key.length = 4) (ℓ j : Nat) :
    nfN (val4 key) ℓ j = val4 (routedNf key (BitVec.ofNat 64 ℓ) (BitVec.ofNat 64 j)) := by
  simp only [nfN, words4_val4 hkey]

/-- **A value its block's tree holds has no opening.** Against the validator's honest view of
`hist`, an interval opening of key `k`'s value in a closed block `b` that holds the epoch of an
earlier spend of `k` is a Merkle collision of the gap tree's hashes, computed from the opening and
the block's tree (`Step.openingCollision`). -/
theorem opened_block_holds_value_collision {L MAX g : Nat} {hist : History}
    {V : View (List (BitVec 64))} (hv : HonestView gapHLeaf gapHNode nfN L MAX g hist V)
    (k : Nat) (b : Block) (hl : b.level ≤ L) (hstop : b.stop ≤ V.cur)
    (o : Opening (List (BitVec 64)))
    (ho : o.check gapHLeaf gapHNode g (V.root b) (nfN k b.level b.run) = true)
    (e : Nat) (hmem : (k, e) ∈ hist) (hce : b.Contains e) :
    Nonempty (MerkleCollision gapHLeaf gapHNode) := by
  obtain ⟨t, hroot, ht⟩ := hv.2.2 b hl hstop
  have hx : nfN k b.level b.run ∈ treeSet nfN L hist b.level b.run :=
    mem_treeSet.2 ⟨(k, e), hmem, hl, (Block.contains_iff b e).1 hce, rfl⟩
  rw [← hroot] at ho
  exact ⟨PanZk.Pool.RoutedNullifiers.Step.openingCollision gapHLeaf gapHNode MAX g ht ho hx⟩

/-- **The cover meets every earlier spend of the note.** The validator's view `V` is the honest
one for `hist`, and the table `closed` holds its root of every closed block. An input's cover
tiles `[born, h)` with resolved blocks (`InputResolved`), `h ≤ V.cur`. If the history has a spend
of the same key in an epoch `e` of `[born, h)`, then the gap tree's hashes collide (computed), or
a block's root is on a table path with two colliding calls. The epochs from `h` on are the
validator's own to check: it holds their values.

`born` is the commitment's (`ValidRoutedInput.hmember`, `tooth_forged_born_collision`) and
`born ≤ h` (`tooth_born_after_horizon_unsat`), so no spend of the note is before `born`: a note
cannot be spent in an epoch its later spend's cover leaves out. -/
theorem cover_meets_history (P : Params) {MAX : Nat} {closed : Pool} {hist : History}
    {V : View (List (BitVec 64))}
    (hv : HonestView gapHLeaf gapHNode nfN P.L MAX P.g hist V)
    (htable : ∀ b : Block, b.level ≤ P.L → b.stop ≤ V.cur →
      closed (b.level * 2 ^ P.R + b.run) = some (V.root b))
    {key : List (BitVec 64)} (hkey : key.length = 4) {born h : Nat} (hh : h ≤ V.cur)
    {bs : List Block} (hch : Chain born h bs)
    (hres : ∀ b ∈ bs, b.level ≤ P.L ∧ b.run < 2 ^ P.R ∧ BlockResolved P.R P.g P.dc closed key b)
    {e : Nat} (hmem : (val4 key, e) ∈ hist) (hbe : born ≤ e) (heh : e < h) :
    Nonempty (MerkleCollision gapHLeaf gapHNode) ∨
      ∃ b ∈ bs, ∃ root,
        PathsCollide P.dc closed root (b.level * 2 ^ P.R + b.run) := by
  obtain ⟨b, hb, hce⟩ := (hch.mem_iff e).2 ⟨hbe, heh⟩
  obtain ⟨hl, _, root, o, hroot, ho⟩ := hres b hb
  have hstop : b.stop ≤ V.cur := Nat.le_trans (hch.start_ge b hb).2 hh
  rcases hroot with hs | hcol
  · left
    have hr : root = V.root b := Option.some.inj (hs.symm.trans (htable b hl hstop))
    rw [hr, ← nfN_val4 hkey] at ho
    exact opened_block_holds_value_collision hv (val4 key) b hl hstop o ho e hmem hce
  · exact Or.inr ⟨b, hb, root, hcol⟩

/-! ## 7. Teeth -/

/-- **A birth epoch after the horizon has no trace.** The slots tile `[born, h)`, so every input of
a satisfying trace has `born ≤ h`: a note is not spent before the epoch its commitment names. -/
#tooth tooth_born_after_horizon_unsat : ∀ {P : Params}
    {noteRoot scope closedRoot txAsset : List (BitVec 64)} {h : BitVec 64}
    {pubNow pubNext : List (BitVec 64)} {inVal : BitVec 64}
    (v : ValidRoutedInput P noteRoot scope closedRoot txAsset h pubNow pubNext inVal),
    v.born.toNat ≤ h.toNat := by
  intro P noteRoot scope closedRoot txAsset h pubNow pubNext inVal v
  obtain ⟨bs, hch, _⟩ := v.hcover
  exact hch.le

/-- **The birth epoch is the commitment's.** Two openings of one commitment that name different
birth epochs are a collision of the commitment hash between those two calls: a later spend of a
note cannot name a later birth to leave out the block of an earlier one
(`RoutedNullifiers.late_born_double_spend`). -/
#tooth tooth_forged_born_collision : ∀ (a1 sk1 g1 s1 a2 sk2 g2 s2 : List (BitVec 64))
    (v1 v2 b1 b2 : BitVec 64), a1.length = 4 → s1.length = 3 → a2.length = 4 → s2.length = 3 →
    b1 ≠ b2 → routedCm a1 v1 sk1 g1 b1 s1 = routedCm a2 v2 sk2 g2 b2 s2 →
    TraceCollision
      [(note5Tag, note5Words a1 v1 (ownerRoot5 (pkPrf5 sk1) g1) (routedAppTag b1) s1),
       (note5Tag, note5Words a2 v2 (ownerRoot5 (pkPrf5 sk2) g2) (routedAppTag b2) s2)] := by
  intro a1 sk1 g1 s1 a2 sk2 g2 s2 v1 v2 b1 b2 ha1 hs1 ha2 hs2 hne hcm
  exact pool5_distinct_note_openings_collision a1 _ _ s1 a2 _ _ s2 v1 v2 ha1 rfl rfl hs1 ha2 rfl
    rfl hs2 hcm (fun heq => hne (by
      have ht : routedAppTag b1 = routedAppTag b2 := congrArg (fun x => x.2.2.2.1) heq
      exact (List.cons.inj ht).1))

/-- **The published values are the note's.** Two inputs of one key at one horizon publish the same
values: the words a validator records are `routedNf` of the opened note's key and of nothing a
prover chooses. -/
#tooth tooth_published_values_of_one_key : ∀ {P : Params}
    {noteRoot scope closedRoot txAsset noteRoot' closedRoot' txAsset' : List (BitVec 64)}
    {h : BitVec 64} {now next now' next' : List (BitVec 64)} {inVal inVal' : BitVec 64}
    (v : ValidRoutedInput P noteRoot scope closedRoot txAsset h now next inVal)
    (v' : ValidRoutedInput P noteRoot' scope closedRoot' txAsset' h now' next' inVal'),
    v.key = v'.key → now = now' ∧ next = next' := by
  intro P noteRoot scope closedRoot txAsset noteRoot' closedRoot' txAsset' h now next now' next'
    inVal inVal' v v' hk
  have h1 : now = ladderVals v.key h 0 (P.L + 1) := v.hnow
  have h2 : now' = ladderVals v'.key h 0 (P.L + 1) := v'.hnow
  have h3 : next = ladderVals v.key (h + 1#64) 0 (P.L + 1) := v.hnext
  have h4 : next' = ladderVals v'.key (h + 1#64) 0 (P.L + 1) := v'.hnext
  exact ⟨by rw [h1, h2, hk], by rw [h3, h4, hk]⟩

/-- **A spent value has no opening.** Against the validator's honest view, whoever shows an interval
opening `lo < x < hi` of a key's value `x` in a closed block that holds the epoch of an earlier
spend of that key has a Merkle collision of the gap tree's hashes: the value is one of the tree's,
and lies in none of its gaps. -/
#tooth tooth_spent_value_opening_collision : ∀ {L MAX g : Nat} {hist : History}
    {V : View (List (BitVec 64))}, HonestView gapHLeaf gapHNode nfN L MAX g hist V →
    ∀ (k e : Nat) (b : Block), b.level ≤ L → b.stop ≤ V.cur → (k, e) ∈ hist → b.Contains e →
    (∃ o : Opening (List (BitVec 64)),
      o.check gapHLeaf gapHNode g (V.root b) (nfN k b.level b.run) = true) →
    Nonempty (MerkleCollision gapHLeaf gapHNode) := by
  intro L MAX g hist V hv k e b hl hstop hmem hce ⟨o, ho⟩
  exact opened_block_holds_value_collision hv k b hl hstop o ho e hmem hce

/-! ## 8. Emission: the circuit and the order its words are computed in -/

/-- `SLBC` v2 bytes of the spend circuit. -/
def routedSpendSlbc (P : Params) : ByteArray :=
  encodeSlabCircuitSlbc (routedSpendCircuit P)

/-- Public words of the spend. -/
def pubWords (P : Params) : Nat := 30 + 16 * (P.L + 1)

/-- Words of one slot of the cover (`slotW`). -/
def slotWords (P : Params) : Nat := P.L + 37 + 13 * P.g + 20 * P.dc

/-- Words of one input (`routedInputW`). -/
def inputWords (P : Params) : Nat := 30 + 20 * P.d + 4 * (P.L + 1) + P.K * slotWords P

/-- The body's first word: after the public words and the bank. -/
def bodyBase (P : Params) : Nat := pubWords P + 325 * totalSlots P

/-- The words of the slot at `b` that the prover chooses, in order: the active mask, the level's
selectors, the level, the run, the block's first epoch and the next block's, the gap's two ends,
the gap's slot, for each level of the gap tree the bit's mask and the sibling, and for each level
of the table's path its four masks and four children. The rest of the slot's words are computed
from these. -/
def slotAdvice (P : Params) (b : Nat) : List Nat :=
  (List.range (P.L + 4)).map (b + ·) ++ [b + P.L + 5, b + P.L + 6] ++
  (List.range 8).map (b + P.L + 8 + ·) ++ [b + P.L + 24] ++
  (List.range P.g).flatMap (fun t => (List.range 5).map (b + P.L + 25 + 13 * t + ·)) ++
  (List.range (20 * P.dc)).map (b + P.L + 37 + 13 * P.g + ·)

/-- The words of the input at `b` that the prover chooses: the dummy mask, the spend key, the
guardian root, the asset, the amount, the birth epoch, the salt, the leaf index, the note tree's
path (four masks and four children a level), and each slot's. -/
def inputAdvice (P : Params) (b : Nat) : List Nat :=
  [b] ++ (List.range (18 + 20 * P.d)).map (b + 2 + ·) ++
  (List.range P.K).flatMap
    (fun t => slotAdvice P (b + 30 + 20 * P.d + 4 * (P.L + 1) + t * slotWords P))

/-- Every word of the spend that the prover chooses, in order: the transaction's asset, the two
inputs, and the two notes made (amount, owner, tag, salt each). -/
def adviceWords (P : Params) : List Nat :=
  let b := bodyBase P
  (List.range 4).map (b + 4 + ·) ++ inputAdvice P (b + 8) ++
  inputAdvice P (b + 8 + inputWords P) ++
  (List.range 24).map (b + 8 + 2 * inputWords P + ·)

/-- The words a run starts from: the public words, then the prover's. -/
def runInputs (P : Params) : List Nat := List.range (pubWords P) ++ adviceWords P

private def encodeRoutedSpendRun (c : SlabCircuit) (ins : List Nat) : Option ByteArray :=
  let C : Dsig.Compiler.SlabCall.Circuit := ⟨c, []⟩
  let order := C.schedule ins
  if C.runOkFast (fun _ => none) ins order then
    some (Dsig.Compiler.SlabCall.encodeRun C ((List.range ins.length).zip ins |>.map
      fun p => (p.2, p.1)) order)
  else none

/-- `SLRN` bytes: the order in which the rest of the witness is computed from `runInputs P`, value
`k` of the prover's vector going to word `(runInputs P)[k]`. `none` unless the order reaches every
word of the circuit (`Circuit.runOkFast`). -/
def routedSpendRun (P : Params) : Option ByteArray :=
  encodeRoutedSpendRun (routedSpendCircuit P) (runInputs P)

/-- Write `<stem>.slbc` and `<stem>.slrn`. Refuses parameters outside `Params.WF`, a table too
small for the ladder's blocks, and a circuit whose run order does not reach every word. -/
def emitRoutedSpend (P : Params) (stem : String) : IO Unit := do
  unless P.R + P.L < 64 ∧ 2 * P.d < 64 ∧ P.g < 64 ∧ 2 * P.dc < 64 do
    throw (IO.userError s!"routed-spend: parameters outside Params.WF")
  unless (P.L + 1) * 2 ^ P.R ≤ 4 ^ P.dc do
    throw (IO.userError s!"routed-spend: the table of closed roots is too small for the ladder")
  let c := routedSpendCircuit P
  unless c.numWords = bodyBase P + 36 + 2 * inputWords P do
    throw (IO.userError s!"routed-spend: {c.numWords} words, the layout says otherwise")
  let ins := runInputs P
  let some run := encodeRoutedSpendRun c ins
    | throw (IO.userError "routed-spend: a word no row defines")
  let bytes := encodeSlabCircuitSlbc c
  IO.FS.writeBinFile (stem ++ ".slbc") bytes
  IO.FS.writeBinFile (stem ++ ".slrn") run
  IO.println s!"routed-spend L={P.L} K={P.K} R={P.R} d={P.d} g={P.g} dc={P.dc}: words={c.numWords} pubIo={c.pubIoWords.length} flatAndRows={c.andRows.length} bank={totalSlots P} inputs={ins.length} slbc={bytes.size} slrn={run.size}"

#assert_std_axioms ladderVals_length shr63_lt shr63_bits shr63_bit0 lt256_of_carries
  assertLt256_pubIoRev assertEqWords_pubIoRev eqWords_of_rows assertEqWords_sound merkleEvalPath_top
  binMerkleStepSlotW_pubIoRev binMerkleStepSlotW_sound ofNat_toNat64 shl_toNat mul_pow_lt chain_snoc
  slotW_pubIoRev ladderW_pubIoRev routedInputW_pubIoRev allocRoutedPub_pubSound
  routedSpendBody_pubIoRev routedSpendBody_fst blockResolved_of_opened inputResolved nfN_val4

end PanZk.Pool.RoutedNullifiersSlab

#assert_std_axioms
  PanZk.Pool.RoutedNullifiersSlab.words4_val4
  PanZk.Pool.RoutedNullifiersSlab.assertLt256_sound
  PanZk.Pool.RoutedNullifiersSlab.binMerkleClimbSlotW_sound
  PanZk.Pool.RoutedNullifiersSlab.selRows_sound
  PanZk.Pool.RoutedNullifiersSlab.slotW_sound
  PanZk.Pool.RoutedNullifiersSlab.slotsW_sound
  PanZk.Pool.RoutedNullifiersSlab.ladderW_sound
  PanZk.Pool.RoutedNullifiersSlab.routedInputW_sound
  PanZk.Pool.RoutedNullifiersSlab.routedSpendBody_sound
  PanZk.Pool.RoutedNullifiersSlab.routedSpendCircuit_sat_implies_valid
  PanZk.Pool.RoutedNullifiersSlab.routedNullifierSpendCircuit_sound
  PanZk.Pool.RoutedNullifiersSlab.opened_block_holds_value_collision
  PanZk.Pool.RoutedNullifiersSlab.cover_meets_history
  PanZk.Pool.RoutedNullifiersSlab.tooth_born_after_horizon_unsat
  PanZk.Pool.RoutedNullifiersSlab.tooth_forged_born_collision
  PanZk.Pool.RoutedNullifiersSlab.tooth_published_values_of_one_key
  PanZk.Pool.RoutedNullifiersSlab.tooth_spent_value_opening_collision
