import PanZk.Keccak.Keccak256Slab
import PanZk.Pool.Pool5JoinSplitAndPoiSlabEmit

/-!
# `Pool5JoinSplit` for the EVM vault: `KECCAK256` notes and tree, three outputs, shielded fee

`DreggFiVault` (`Dreggference/Evm/DreggFiVault*.lean`) commits notes and hashes its 4-ary tree
with the `KECCAK256` opcode:

* note `keccak256("DRGPN5K" || asset || uint128 amount || ownerRoot || appTag || bytes24 salt)`
  (`eNoteCommitment`, `143 B`, two rate blocks);
* node `keccak256("DRGQN5K" || c0 || c1 || c2 || c3)` (`eQuadNodeHash`, `135 B`, one block);

and `spendPrivate` takes `SpendParams = (poolRoot, nf0, nf1, cmOut[3], pubAsset, pubOut,
recipient, memoHash)` under the vault's `poolScope`. This circuit proves exactly that statement:

* two inputs, each a real note in the vault tree or a zero-value dummy, with the
  `DRGPOOL5` key, owner and nullifier derivations of `Pool5Spend` (one-block `TurboSHAKE256`,
  which the vault never recomputes); a dummy's leaf index has bit `63` set, so its nullifier is
  that of no tree slot (`Pool5Spend.pool5_dummy_nullifier_collision`);
* three outputs in the inputs' asset: `cmOut0` (any `appTag`), `cmOut1` and `cmOut2` (standard
  notes). A relayer is paid with `cmOut2`, a shielded note it can open, so a private transfer
  (`pubOut = 0`) shows neither its asset (`pubAsset = 0`) nor any fee;
* 128-bit conservation `in0 + in1 = out0 + out1 + out2 + pubOut` without overflow, and
  `pubAsset = asset` exactly when `pubOut ≠ 0`.

`recipient` and `memoHash` are public words the proof is bound to and the vault reads; the circuit
puts no constraint on them.

Every 32-byte value is carried as 4 words of its memory bytes (`Keccak256Slab`). The `44` public
words are the 11 statement fields in the order of `DreggFiVault.eSpendStatementsRootAt4`.

The hash back ends are parameters: `K256Hash` for the `KECCAK256` calls (`2 (2 + d) + 6`
permutations) and `JsHash` for the `TurboSHAKE256` calls (`6`). `pool5JoinSplitEvmCircuit d` uses
inline slots (`WPRG` v1).

`pool5JoinSplitEvmCircuit_sat_implies_valid` (and `Ports.compact_sat_implies_valid`,
`Ports.quarterCompact_sat_implies_valid` for the port circuits) state that each input opening is
the trace's own words (`EvmJsInputAt`): input `0` from word `48`, input `1` from where the builder
places its gadget (`evmJsIn1Base`; word `400` in the port circuits). Tree membership is stated
against the public `poolRoot`; a statement against the vault's leaves, with a collision escape
among the trace's node calls, needs the vault's tree, which `DreggFiVault` holds.
-/

namespace PanZk.Pool.Pool5JoinSplitEvm

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabKeccak
open Dsig.Compiler.SlabDsl
open PanZk.Pool.PoolSpend
  (QuadStep StepWF pathIdx poolDomain encodeSlabCircuitWprg wprgTotalTerms)
open PanZk.Pool.Pool5Spend
  (pk5Tag own5Tag nf5Tag pkPrf5 ownerRoot5 note5Nullifier four_pow_eq_two_pow digit4_of_two_bits
   mod_next_four_pow pathIdx_cons_zero assertLeafIdxW assertLeafIdxW_pubIoRev assertLeafIdxW_sound)
open PanZk.Pool.CoReceiptFill (turboShake1Block32_eq_hash32Lo)
open PanZk.Pool.Pool5Consolidate
  (assertZeroWhenMaskAllOnesVec assertZeroWhenMaskAllOnesVec_pubIoRev
   assertZeroWhenMaskAllOnesVec_sound)
open PanZk.Pool.Pool5JoinSplitAndPoi
  (JsHash JsHash.Sound jsFlatHash jsFlatHash_sound assertZeroWhenMaskAllOnesW
   assertZeroWhenMaskAllOnesW_sound assertNeqVec4 assertNeqVec4_sound)
open PanZk.Keccak.KeccakChunkBank (quadMerkleStepWithW quadMerkleStepWithW_pubIoRev)
open PanZk.Keccak.Keccak256Slab
open PanZk.Pool.Pool5Spend.SlabAt

set_option autoImplicit false

/-! ## 1. Specification -/

/-- `"DRGPN5K"`: `7 + 32 + 16 + 32 + 32 + 24 = 143 B`, two `KECCAK256` rate blocks. -/
def drgpn5kTag : List UInt8 := [0x44, 0x52, 0x47, 0x50, 0x4E, 0x35, 0x4B]

/-- `"DRGQN5K"`: `7 + 4 * 32 = 135 B`, one `KECCAK256` rate block. -/
def drgqn5kTag : List UInt8 := [0x44, 0x52, 0x47, 0x51, 0x4E, 0x35, 0x4B]

/-- The 17 words after the tag of a vault note: `asset (4) || uint128 amount (2) || ownerRoot (4)
|| appTag (4) || salt (3)`. -/
def evmNoteWords (asset : List (BitVec 64)) (amt : Nat) (owner appTag salt : List (BitVec 64)) :
    List (BitVec 64) :=
  asset ++ u128BeWords amt ++ owner ++ appTag ++ salt

/-- `DreggFiVaultHelpers.eNoteCommitment`. -/
def evmNoteCommit (asset : List (BitVec 64)) (amt : Nat) (owner appTag salt : List (BitVec 64)) :
    List (BitVec 64) :=
  keccak256Words (drgpn5kTag ++ (evmNoteWords asset amt owner appTag salt).flatMap le8)

/-- `DreggFiVaultHelpers.eQuadNodeHash`. -/
def evmQuadNode (c0 c1 c2 c3 : List (BitVec 64)) : List (BitVec 64) :=
  keccak256Words (drgqn5kTag ++ (c0 ++ (c1 ++ (c2 ++ c3))).flatMap le8)

theorem evmNote_msg_bytes (asset owner appTag salt : List (BitVec 64)) (amt : Nat)
    (ha : asset.length = 4) (ho : owner.length = 4) (ht : appTag.length = 4)
    (hs : salt.length = 3) :
    (drgpn5kTag ++ (evmNoteWords asset amt owner appTag salt).flatMap le8).length = 143 := by
  rw [List.length_append, flatMap_le8_length]
  simp [evmNoteWords, u128BeWords, drgpn5kTag, ha, ho, ht, hs]

/-- Parent digest: `cur` at position `s.1` among the three siblings. -/
def evmClimb (s : QuadStep) (cur : List (BitVec 64)) : List (BitVec 64) :=
  if s.1 = 0 then evmQuadNode cur s.2.1 s.2.2.1 s.2.2.2
  else if s.1 = 1 then evmQuadNode s.2.1 cur s.2.2.1 s.2.2.2
  else if s.1 = 2 then evmQuadNode s.2.1 s.2.2.1 cur s.2.2.2
  else evmQuadNode s.2.1 s.2.2.1 s.2.2.2 cur

/-- Fold a path (top level first) from `leaf`. -/
def evmPathRoot : List QuadStep → List (BitVec 64) → List (BitVec 64)
  | [], leaf => leaf
  | s :: ps, leaf => evmClimb s (evmPathRoot ps leaf)

/-- `leaf` sits at index `idx` of a depth-`d` vault tree with root `root`. -/
def EvmQuadMemberAt (d : Nat) (root leaf : List (BitVec 64)) (idx : Nat) : Prop :=
  ∃ ps : List QuadStep,
    ps.length = d ∧ (∀ s ∈ ps, StepWF s) ∧ evmPathRoot ps leaf = root ∧ pathIdx ps 0 = idx

/-- The 32 memory bytes of a `uint256` holding a `uint128`, as 4 words. -/
def u256OfU128Words (v : Nat) : List (BitVec 64) := [0#64, 0#64] ++ u128BeWords v

/-! ## 2. Hash back ends -/

/-- Where the `KECCAK256` calls are computed: call `slot` uses permutation slots
`slot ..< slot + k256Blocks len`. -/
structure K256Hash where
  hash : Nat → {n : Nat} → List UInt8 → WVec n → SlabM (WVec 4)
  hash_pubIoRev : ∀ (slot : Nat) {n : Nat} (pfx : List UInt8) (msg : WVec n) (s : SlabSt),
    ((hash slot pfx msg).run s).2.pubIoRev = s.pubIoRev

/-- `H` computes `KECCAK256` for every call that fits in the first `slots` slots. -/
def K256Hash.Sound (H : K256Hash) (w : Nat → BitVec 64) (slots : Nat) : Prop :=
  ∀ slot {n : Nat} (pfx : List UInt8) (msg : WVec n),
    slot + k256Blocks (pfx.length + 8 * n) ≤ slots →
    SlabSound w (H.hash slot pfx msg)
      (fun out => out.vals w = keccak256Words (pfx ++ (msg.vals w).flatMap le8))

/-- Inline back end: each call allocates and constrains its own slots. -/
def k256FlatHash : K256Hash where
  hash := fun _ {_} pfx msg => keccak256FlatW pfx msg
  hash_pubIoRev := fun _ {_} pfx msg s => keccak256FlatW_pubIoRev pfx msg s

theorem k256FlatHash_sound (w : Nat → BitVec 64) (slots : Nat) : k256FlatHash.Sound w slots :=
  fun _ {_} pfx msg _ => keccak256FlatW_sound w pfx msg

/-- `KECCAK256` permutations of `pool5JoinSplitEvmBody d`: `2 + d` per input, `2` per output. -/
def evmJsK256Slots (d : Nat) : Nat := 2 * (2 + d) + 6

/-- One-block `TurboSHAKE256` calls of `pool5JoinSplitEvmBody d`: `pkPrf`, `ownerRoot`, `nf` per
input. -/
def evmJsTsSlots : Nat := 6

theorem note_blocks : k256Blocks (drgpn5kTag.length + 8 * (4 + 2 + 4 + 4 + 3)) = 2 := rfl
theorem node_blocks : k256Blocks (drgqn5kTag.length + 8 * (4 + 4 + 4 + 4)) = 1 := rfl

/-! ## 3. 4-ary `KECCAK256` Merkle step -/

theorem quadMerkleStepWithW_soundK (w : Nat → BitVec 64) (h : WVec 16 → SlabM (WVec 4))
    (hh : ∀ m : WVec 16, SlabSound w (h m)
      (fun out => out.vals w = keccak256Words (drgqn5kTag ++ (m.vals w).flatMap le8)))
    (leafIdx : WWord) (t : Nat) (ht : 2 * t + 1 < 64) (cur : WVec 4) :
    SlabSound w (quadMerkleStepWithW h leafIdx t cur)
      (fun out => ∃ s : QuadStep, StepWF s ∧
        out.vals w = evmClimb s (cur.vals w) ∧
        ((leafIdx.val w).toNat / 2 ^ (2 * t)) % 4 = s.1) := by
  unfold quadMerkleStepWithW
  apply (allocPrivWord_sound w).step; intro m0 _
  apply (allocPrivWord_sound w).step; intro m1 _
  apply (allocPrivWord_sound w).step; intro m2 _
  apply (allocPrivWord_sound w).step; intro m3 _
  apply (allocPrivVec_sound w 4).step; intro c0 _
  apply (allocPrivVec_sound w 4).step; intro c1 _
  apply (allocPrivVec_sound w 4).step; intro c2 _
  apply (allocPrivVec_sound w 4).step; intro c3 _
  apply (assertStrictOneHot4_sound w m0 m1 m2 m3).step; intro _ hOneHot
  apply (assertQuadIndexBits_sound w leafIdx t ht m0 m1 m2 m3).step; intro _ ⟨hBit0, hBit1⟩
  apply (assertGatedEqVec_sound w m0 c0 cur).step; intro _ hSel0
  apply (assertGatedEqVec_sound w m1 c1 cur).step; intro _ hSel1
  apply (assertGatedEqVec_sound w m2 c2 cur).step; intro _ hSel2
  apply (assertGatedEqVec_sound w m3 c3 cur).step; intro _ hSel3
  refine (hh (c0 ++w c1 ++w c2 ++w c3)).weaken fun out hHash => ?_
  have hNode : out.vals w = evmQuadNode (c0.vals w) (c1.vals w) (c2.vals w) (c3.vals w) := by
    simpa [evmQuadNode, List.append_assoc] using hHash
  have h2t : 2 * t < 64 := by omega
  rcases hOneHot with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · refine ⟨(0, c1.vals w, c2.vals w, c3.vals w),
      ⟨(by decide : (0 : Nat) < 4), c1.vals_length w, c2.vals_length w, c3.vals_length w⟩, ?_, ?_⟩
    · rw [hNode, hSel0 h0]; rfl
    · rw [h1, h3] at hBit0; rw [h2, h3] at hBit1
      exact digit4_of_two_bits (leafIdx.val w) t 0 (by decide) ht
        (by simpa using hBit0) (by simpa using hBit1)
  · refine ⟨(1, c0.vals w, c2.vals w, c3.vals w),
      ⟨(by decide : (1 : Nat) < 4), c0.vals_length w, c2.vals_length w, c3.vals_length w⟩, ?_, ?_⟩
    · rw [hNode, hSel1 h1]; rfl
    · rw [h1, h3, BitVec.xor_zero, BitVec.getLsbD_allOnes, decide_eq_true h2t] at hBit0
      rw [h2, h3] at hBit1
      exact digit4_of_two_bits (leafIdx.val w) t 1 (by decide) ht hBit0 (by simpa using hBit1)
  · refine ⟨(2, c0.vals w, c1.vals w, c3.vals w),
      ⟨(by decide : (2 : Nat) < 4), c0.vals_length w, c1.vals_length w, c3.vals_length w⟩, ?_, ?_⟩
    · rw [hNode, hSel2 h2]; rfl
    · rw [h1, h3] at hBit0
      rw [h2, h3, BitVec.xor_zero, BitVec.getLsbD_allOnes, decide_eq_true ht] at hBit1
      exact digit4_of_two_bits (leafIdx.val w) t 2 (by decide) ht (by simpa using hBit0) hBit1
  · refine ⟨(3, c0.vals w, c1.vals w, c2.vals w),
      ⟨(by decide : (3 : Nat) < 4), c0.vals_length w, c1.vals_length w, c2.vals_length w⟩, ?_, ?_⟩
    · rw [hNode, hSel3 h3]; rfl
    · rw [h1, h3, BitVec.zero_xor, BitVec.getLsbD_allOnes, decide_eq_true h2t] at hBit0
      rw [h2, h3, BitVec.zero_xor, BitVec.getLsbD_allOnes, decide_eq_true ht] at hBit1
      exact digit4_of_two_bits (leafIdx.val w) t 3 (by decide) ht hBit0 hBit1

theorem quadMerkleClimbWithW_soundK (w : Nat → BitVec 64) (d : Nat) (hd : 2 * d < 64)
    (h : Nat → WVec 16 → SlabM (WVec 4))
    (hh : ∀ t, t < d → ∀ m : WVec 16, SlabSound w (h t m)
      (fun out => out.vals w = keccak256Words (drgqn5kTag ++ (m.vals w).flatMap le8)))
    (leafIdx : WWord) (cmIn : WVec 4) :
    SlabSound w
      (foldRangeM d cmIn (fun t cur => quadMerkleStepWithW (h t) leafIdx t cur))
      (fun rootW => ∃ ps : List QuadStep,
        ps.length = d ∧ (∀ s ∈ ps, StepWF s) ∧
        rootW.vals w = evmPathRoot ps (cmIn.vals w) ∧
        (leafIdx.val w).toNat % 2 ^ (2 * d) = pathIdx ps 0) := by
  refine foldRangeM_sound d cmIn
    (fun t cur => quadMerkleStepWithW (h t) leafIdx t cur)
    (fun t cur => ∃ ps : List QuadStep,
      ps.length = t ∧ (∀ s ∈ ps, StepWF s) ∧
      cur.vals w = evmPathRoot ps (cmIn.vals w) ∧
      (leafIdx.val w).toNat % 2 ^ (2 * t) = pathIdx ps 0)
    ⟨[], rfl, (fun _ h => nomatch h), rfl, by simp [pathIdx, Nat.mod_one]⟩
    (fun t cur ht ⟨ps, hlen, hwf, hcur, hmod⟩ => ?_)
  refine (quadMerkleStepWithW_soundK w (h t) (hh t ht) leafIdx t (by omega) cur).weaken
    fun next ⟨s, hs, hstep, hdig⟩ => ?_
  refine ⟨s :: ps, by simp [hlen], ?_, hstep.trans (congrArg (evmClimb s) hcur), ?_⟩
  · intro s' hs'
    rcases List.mem_cons.1 hs' with rfl | hs'
    · exact hs
    · exact hwf s' hs'
  · rw [pathIdx_cons_zero, hlen, four_pow_eq_two_pow, ← hmod, ← hdig]
    exact mod_next_four_pow (leafIdx.val w).toNat t

/-! ## 4. Statement -/

/-- Public handles (`44` words), in `DreggFiVault.eSpendStatementsRootAt4` order. -/
structure EvmJsPubWires where
  poolScope : WVec 4
  poolRoot  : WVec 4
  nf0       : WVec 4
  nf1       : WVec 4
  cmOut0    : WVec 4
  cmOut1    : WVec 4
  cmOut2    : WVec 4
  pubAsset  : WVec 4
  pubOut    : WVec 4
  recipient : WVec 4
  memoHash  : WVec 4

def mkEvmJsPubIo (poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset pubOut recipient
    memoHash : List (BitVec 64)) : List (BitVec 64) :=
  poolScope ++ poolRoot ++ nf0 ++ nf1 ++ cmOut0 ++ cmOut1 ++ cmOut2 ++ pubAsset ++ pubOut ++
    recipient ++ memoHash

def EvmJsPubWires.toPubIo (p : EvmJsPubWires) (w : Nat → BitVec 64) : List (BitVec 64) :=
  mkEvmJsPubIo (p.poolScope.vals w) (p.poolRoot.vals w) (p.nf0.vals w) (p.nf1.vals w)
    (p.cmOut0.vals w) (p.cmOut1.vals w) (p.cmOut2.vals w) (p.pubAsset.vals w) (p.pubOut.vals w)
    (p.recipient.vals w) (p.memoHash.vals w)

/-- A valid input slot: a real vault note (`isDummy = false`) or a zero-value dummy. -/
structure ValidEvmJsInput (d : Nat) (poolRoot poolScope txAsset nf : List (BitVec 64))
    (inVal : Nat) : Type where
  isDummy       : Bool
  skSpend       : List (BitVec 64)
  guardRoot     : List (BitVec 64)
  asset         : List (BitVec 64)
  appTag        : List (BitVec 64)
  salt          : List (BitVec 64)
  leafIdx       : BitVec 64
  hsk           : skSpend.length = 4
  hguard        : guardRoot.length = 4
  hasset        : asset.length = 4
  happ          : appTag.length = 4
  hsalt         : salt.length = 3
  hinLt         : inVal < 2 ^ 128
  hleafBnd      : isDummy = false → leafIdx.toNat < 4 ^ d
  hdummyIdx     : isDummy = true → 2 ^ 63 ≤ leafIdx.toNat
  hdummyZero    : isDummy = true → inVal = 0
  hrealAsset    : isDummy = false → asset = txAsset
  hrealStandard : isDummy = false → appTag = List.replicate 4 0#64
  hnf           : nf = note5Nullifier skSpend
    (evmNoteCommit asset inVal (ownerRoot5 (pkPrf5 skSpend) guardRoot) appTag salt)
    leafIdx poolScope
  hrealMember   : isDummy = false →
    EvmQuadMemberAt d poolRoot
      (evmNoteCommit asset inVal (ownerRoot5 (pkPrf5 skSpend) guardRoot) appTag salt)
      leafIdx.toNat

/-- Input opening `v` (amount `inVal`) is the trace's own words from gadget base `b`, in the order
`evmJsInputW` allocates them: the dummy flag is word `b` (word `b + 1` is its complement), then
`skSpend`, `guardRoot`, `asset`, the amount's high and low words, `appTag`, `salt`, `leafIdx` at
`b + 2 ..< b + 24`. The commitment `evmNoteCommit` the input spends is therefore a function of
these trace words. -/
def EvmJsInputAt (w : Nat → BitVec 64) (b : Nat) {d : Nat}
    {poolRoot poolScope txAsset nf : List (BitVec 64)} {inVal : Nat}
    (v : ValidEvmJsInput d poolRoot poolScope txAsset nf inVal) : Prop :=
  (v.isDummy = false → w b = 0#64) ∧ (v.isDummy = true → w b = BitVec.allOnes 64) ∧
  v.skSpend = wordsAt w (b + 2) 4 ∧ v.guardRoot = wordsAt w (b + 6) 4 ∧
  v.asset = wordsAt w (b + 10) 4 ∧
  inVal = (w (b + 14)).toNat * 2 ^ 64 + (w (b + 15)).toNat ∧
  v.appTag = wordsAt w (b + 16) 4 ∧ v.salt = wordsAt w (b + 20) 3 ∧ v.leafIdx = w (b + 23)

theorem allocPrivW128_run {s s' : SlabSt} {x : W128} (e : (x, s') = allocPrivW128.run s) :
    x.hi = ⟨s.nextWord⟩ ∧ x.lo = ⟨s.nextWord + 1⟩ ∧ s'.nextWord = s.nextWord + 2 :=
  ⟨congrArg (fun p => p.1.hi) e, congrArg (fun p => p.1.lo) e,
    congrArg (fun p => p.2.nextWord) e⟩

/-- A valid vault spend of `poolRoot` under `poolScope` with outputs `cmOut0, cmOut1, cmOut2` and
public withdrawal `pubOut` of `pubAsset`. -/
structure ValidPool5JoinSplitEvm (d : Nat)
    (poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset pubOut recipient memoHash :
      List (BitVec 64)) : Type where
  txAsset      : List (BitVec 64)
  inVal0       : Nat
  inVal1       : Nat
  in0          : ValidEvmJsInput d poolRoot poolScope txAsset nf0 inVal0
  in1          : ValidEvmJsInput d poolRoot poolScope txAsset nf1 inVal1
  outVal0      : Nat
  outOwner0    : List (BitVec 64)
  outAppTag0   : List (BitVec 64)
  outSalt0     : List (BitVec 64)
  outVal1      : Nat
  outOwner1    : List (BitVec 64)
  outSalt1     : List (BitVec 64)
  outVal2      : Nat
  outOwner2    : List (BitVec 64)
  outSalt2     : List (BitVec 64)
  pubOutVal    : Nat
  htxAsset     : txAsset.length = 4
  houtOwner0   : outOwner0.length = 4
  houtAppTag0  : outAppTag0.length = 4
  houtSalt0    : outSalt0.length = 3
  houtOwner1   : outOwner1.length = 4
  houtSalt1    : outSalt1.length = 3
  houtOwner2   : outOwner2.length = 4
  houtSalt2    : outSalt2.length = 3
  houtLt       : outVal0 < 2 ^ 128 ∧ outVal1 < 2 ^ 128 ∧ outVal2 < 2 ^ 128 ∧ pubOutVal < 2 ^ 128
  hnfDistinct  : nf0 ≠ nf1
  hconserve    : inVal0 + inVal1 = outVal0 + outVal1 + outVal2 + pubOutVal
  hinNoOverflow : inVal0 + inVal1 < 2 ^ 128
  hcmOut0      : cmOut0 = evmNoteCommit txAsset outVal0 outOwner0 outAppTag0 outSalt0
  hcmOut1      : cmOut1 = evmNoteCommit txAsset outVal1 outOwner1 (List.replicate 4 0#64) outSalt1
  hcmOut2      : cmOut2 = evmNoteCommit txAsset outVal2 outOwner2 (List.replicate 4 0#64) outSalt2
  hpubOut      : pubOut = u256OfU128Words pubOutVal
  hpubAssetOn  : pubOutVal ≠ 0 → pubAsset = txAsset
  hpubAssetOff : pubOutVal = 0 → pubAsset = List.replicate 4 0#64

def allocEvmJsPub : SlabM EvmJsPubWires := do
  let poolScope ← allocPubVec 4
  let poolRoot  ← allocPubVec 4
  let nf0       ← allocPubVec 4
  let nf1       ← allocPubVec 4
  let cmOut0    ← allocPubVec 4
  let cmOut1    ← allocPubVec 4
  let cmOut2    ← allocPubVec 4
  let pubAsset  ← allocPubVec 4
  let pubOut    ← allocPubVec 4
  let recipient ← allocPubVec 4
  let memoHash  ← allocPubVec 4
  return { poolScope, poolRoot, nf0, nf1, cmOut0, cmOut1, cmOut2, pubAsset, pubOut, recipient,
           memoHash }

theorem allocEvmJsPub_pubSound (w : Nat → BitVec 64) :
    SlabSoundPub w allocEvmJsPub (fun p => p.toPubIo w) (fun _ => True) where
  pub_map s := by
    simp [allocEvmJsPub, allocPubVec, EvmJsPubWires.toPubIo, mkEvmJsPubIo, List.append_assoc]
  sound := ⟨fun _ _ => trivial⟩

/-! ## 5. The circuit -/

/-- One input slot. `k0`: its first `KECCAK256` slot (note: `k0, k0 + 1`; node `t`: `k0 + 2 + t`);
`t0`: its first `TurboSHAKE256` slot (`pkPrf, ownerRoot, nf`). -/
def evmJsInputW (K : K256Hash) (T : JsHash) (k0 t0 d : Nat)
    (poolRoot poolScope txAsset pubNf : WVec 4) : SlabM W128 := do
  let isDummy   ← allocPrivWord
  let isReal    ← allocPrivWord
  let skSpend   ← allocPrivVec 4
  let guardRoot ← allocPrivVec 4
  let asset     ← allocPrivVec 4
  let amt       ← allocPrivW128
  let appTag    ← allocPrivVec 4
  let salt      ← allocPrivVec 3
  let leafIdx   ← allocPrivWord
  assertBoolW isDummy
  emitRow (SlabAndRow.eqLin isReal.lin isDummy.lin.not)
  assertZeroWhenMaskAllOnesW isDummy amt.hi
  assertZeroWhenMaskAllOnesW isDummy amt.lo
  assertGatedEqVec isReal asset txAsset
  assertZeroWhenMaskAllOnesVec isReal appTag
  let pkPrf     ← T.hash (t0 + 0) pk5Tag skSpend
  let ownerRoot ← T.hash (t0 + 1) own5Tag (pkPrf ++w guardRoot)
  let amtBe     ← u128BeW amt
  let cmIn      ← K.hash k0 drgpn5kTag (asset ++w amtBe ++w ownerRoot ++w appTag ++w salt)
  let nfCalc    ← T.hash (t0 + 2) nf5Tag
    (skSpend ++w cmIn ++w WVec.ofSingle leafIdx ++w poolScope)
  assertEqVec pubNf nfCalc
  assertLeafIdxW isDummy leafIdx (2 * d)
  let calcRoot  ← foldRangeM d cmIn
    (fun t cur => quadMerkleStepWithW (fun m => K.hash (k0 + 2 + t) drgqn5kTag m) leafIdx t cur)
  assertGatedEqVec isReal calcRoot poolRoot
  return amt

@[simp] theorem evmJsInputW_pubIoRev (K : K256Hash) (T : JsHash) (k0 t0 d : Nat)
    (poolRoot poolScope txAsset pubNf : WVec 4) (s : SlabSt) :
    ((evmJsInputW K T k0 t0 d poolRoot poolScope txAsset pubNf).run s).2.pubIoRev =
      s.pubIoRev := by
  have hstep : ∀ (li : WWord) t (acc : WVec 4) (s : SlabSt),
      ((quadMerkleStepWithW (fun m => K.hash (k0 + 2 + t) drgqn5kTag m) li t acc).run s).2.pubIoRev =
        s.pubIoRev := fun li t acc s =>
    quadMerkleStepWithW_pubIoRev _ (fun m s => K.hash_pubIoRev _ drgqn5kTag m s) li t acc s
  simp [evmJsInputW, K.hash_pubIoRev, T.hash_pubIoRev, hstep, foldRangeM_pubIoRev,
    assertZeroWhenMaskAllOnesVec_pubIoRev]

/-- Input-slot soundness from the gadget's entry state `s`: the slot decodes to a valid opening
that is the trace's own words from `s.nextWord` (`EvmJsInputAt`). -/
theorem evmJsInputW_soundAt (w : Nat → BitVec 64) (K : K256Hash) (T : JsHash)
    (k0 t0 d kSlots tSlots : Nat)
    (hK : K.Sound w kSlots) (hT : T.Sound w tSlots)
    (hk : k0 + 2 + d ≤ kSlots) (ht : t0 + 3 ≤ tSlots) (hd : 2 * d < 64)
    (poolRoot poolScope txAsset pubNf : WVec 4) (s : SlabSt) :
    SlabSoundAt w s (evmJsInputW K T k0 t0 d poolRoot poolScope txAsset pubNf)
      (fun amt => ∃ v : ValidEvmJsInput d (poolRoot.vals w) (poolScope.vals w)
        (txAsset.vals w) (pubNf.vals w) (amt.val w), EvmJsInputAt w s.nextWord v) := by
  unfold evmJsInputW
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s) fun isDummy s1 e1 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s1) fun isReal s2 e2 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s2) fun skSpend s3 e3 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s3) fun guardRoot s4 e4 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s4) fun asset s5 e5 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivW128_sound w) s5) fun amt s6 e6 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s6) fun appTag s7 e7 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 3) s7) fun salt s8 e8 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s8) fun leafIdx s9 e9 _ => ?_
  obtain ⟨pD, n1⟩ := allocPrivWord_run e1
  obtain ⟨-, n2⟩ := allocPrivWord_run e2
  obtain ⟨pSk, n3⟩ := allocPrivVec_run w e3
  obtain ⟨pGuard, n4⟩ := allocPrivVec_run w e4
  obtain ⟨pAsset, n5⟩ := allocPrivVec_run w e5
  obtain ⟨pHi, pLo, n6⟩ := allocPrivW128_run e6
  obtain ⟨pApp, n7⟩ := allocPrivVec_run w e7
  obtain ⟨pSalt, n8⟩ := allocPrivVec_run w e8
  obtain ⟨pLeaf, -⟩ := allocPrivWord_run e9
  have qD : isDummy.val w = w s.nextWord := by rw [pD]; rfl
  have qSk : skSpend.vals w = wordsAt w (s.nextWord + 2) 4 := by
    rw [pSk, show s2.nextWord = s.nextWord + 2 by omega]
  have qGuard : guardRoot.vals w = wordsAt w (s.nextWord + 6) 4 := by
    rw [pGuard, show s3.nextWord = s.nextWord + 6 by omega]
  have qAsset : asset.vals w = wordsAt w (s.nextWord + 10) 4 := by
    rw [pAsset, show s4.nextWord = s.nextWord + 10 by omega]
  have qAmt : amt.val w = (w (s.nextWord + 14)).toNat * 2 ^ 64 + (w (s.nextWord + 15)).toNat := by
    unfold W128.val
    rw [pHi, pLo, show s5.nextWord = s.nextWord + 14 by omega]
    rfl
  have qApp : appTag.vals w = wordsAt w (s.nextWord + 16) 4 := by
    rw [pApp, show s6.nextWord = s.nextWord + 16 by omega]
  have qSalt : salt.vals w = wordsAt w (s.nextWord + 20) 3 := by
    rw [pSalt, show s7.nextWord = s.nextWord + 20 by omega]
  have qLeaf : leafIdx.val w = w (s.nextWord + 23) := by
    rw [pLeaf, show s8.nextWord = s.nextWord + 23 by omega]
    rfl
  apply SlabSound.at
  apply (assertBoolW_sound w isDummy).step; intro _ hBool
  apply (emitRow_sound w _).step; intro _ hRealRow
  apply (assertZeroWhenMaskAllOnesW_sound w isDummy amt.hi).step; intro _ hDumHi
  apply (assertZeroWhenMaskAllOnesW_sound w isDummy amt.lo).step; intro _ hDumLo
  apply (assertGatedEqVec_sound w isReal asset txAsset).step; intro _ hAssetEq
  apply (assertZeroWhenMaskAllOnesVec_sound w isReal appTag).step; intro _ hAppZero
  apply (hT (t0 + 0) (by omega) pk5Tag skSpend (by decide)).step; intro pkPrf hPk
  apply (hT (t0 + 1) (by omega) own5Tag (pkPrf ++w guardRoot) (by decide)).step; intro ownerRoot hOwn
  apply (u128BeW_sound w amt).step; intro amtBe hAmtBe
  apply (hK k0 drgpn5kTag (asset ++w amtBe ++w ownerRoot ++w appTag ++w salt)
    (by rw [note_blocks]; omega)).step; intro cmIn hCmIn
  apply (hT (t0 + 2) (by omega) nf5Tag
    (skSpend ++w cmIn ++w WVec.ofSingle leafIdx ++w poolScope) (by decide)).step; intro nfCalc hNfCalc
  apply (assertEqVec_sound w pubNf nfCalc).step; intro _ hNfEq
  apply (assertLeafIdxW_sound w isDummy leafIdx (2 * d) (by omega)).step
  intro _ ⟨hIdxReal, hIdxDummy⟩
  apply (quadMerkleClimbWithW_soundK w d hd (fun t m => K.hash (k0 + 2 + t) drgqn5kTag m)
    (fun t htd m => hK (k0 + 2 + t) drgqn5kTag m (by rw [node_blocks]; omega)) leafIdx cmIn).step
  intro calcRoot ⟨ps, hplen, hpwf, hpcur, hpmod⟩
  apply (assertGatedEqVec_sound w isReal calcRoot poolRoot).step; intro _ hRootEq
  apply SlabSound.pure
  have hPkEq : pkPrf.vals w = pkPrf5 (skSpend.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, pkPrf5] using hPk
  have hOwnEq : ownerRoot.vals w = ownerRoot5 (pkPrf5 (skSpend.vals w)) (guardRoot.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, ownerRoot5, hPkEq] using hOwn
  have hCmInEq : cmIn.vals w = evmNoteCommit (asset.vals w) (amt.val w)
      (ownerRoot5 (pkPrf5 (skSpend.vals w)) (guardRoot.vals w)) (appTag.vals w) (salt.vals w) := by
    rw [hCmIn]
    simp only [WVec.vals_append, hAmtBe, hOwnEq, evmNoteCommit, evmNoteWords, List.append_assoc]
  have hNfFinal : pubNf.vals w = note5Nullifier (skSpend.vals w)
      (evmNoteCommit (asset.vals w) (amt.val w)
        (ownerRoot5 (pkPrf5 (skSpend.vals w)) (guardRoot.vals w)) (appTag.vals w) (salt.vals w))
      (leafIdx.val w) (poolScope.vals w) := by
    rw [hNfEq, hNfCalc, turboShake1Block32_eq_hash32Lo]
    simp [note5Nullifier, hCmInEq, List.append_assoc]
  have hRealEq : isReal.val w = ~~~ isDummy.val w := by
    rw [eqLin_sat_iff, eval_not, WWord.eval_lin, WWord.eval_lin] at hRealRow
    exact hRealRow
  rcases hBool with hNotDum | hIsDum
  · have hRealOn : isReal.val w = BitVec.allOnes 64 := by rw [hRealEq, hNotDum, BitVec.not_zero]
    have hLeafLt2d := hIdxReal hNotDum
    have hLeafLt4d : (leafIdx.val w).toNat < 4 ^ d := by
      rw [four_pow_eq_two_pow]; exact hLeafLt2d
    have hMem : EvmQuadMemberAt d (poolRoot.vals w)
        (evmNoteCommit (asset.vals w) (amt.val w)
          (ownerRoot5 (pkPrf5 (skSpend.vals w)) (guardRoot.vals w)) (appTag.vals w) (salt.vals w))
        (leafIdx.val w).toNat := by
      refine ⟨ps, hplen, hpwf, ?_, ?_⟩
      · rw [← hCmInEq, ← hpcur, hRootEq hRealOn]
      · rw [← hpmod, Nat.mod_eq_of_lt hLeafLt2d]
    refine ⟨⟨false, skSpend.vals w, guardRoot.vals w, asset.vals w, appTag.vals w, salt.vals w,
      leafIdx.val w, skSpend.vals_length w, guardRoot.vals_length w,
      asset.vals_length w, appTag.vals_length w, salt.vals_length w, amt.val_lt w,
      (fun _ => hLeafLt4d), (fun h => nomatch h), (fun h => nomatch h),
      (fun _ => hAssetEq hRealOn), (fun _ => hAppZero hRealOn), hNfFinal, (fun _ => hMem)⟩, ?_⟩
    exact ⟨fun _ => qD.symm.trans hNotDum, fun h => Bool.noConfusion h, qSk, qGuard, qAsset, qAmt,
      qApp, qSalt, qLeaf⟩
  · have hZero : amt.val w = 0 := by
      unfold W128.val
      rw [hDumHi hIsDum, hDumLo hIsDum]
      rfl
    refine ⟨⟨true, skSpend.vals w, guardRoot.vals w, asset.vals w, appTag.vals w, salt.vals w,
      leafIdx.val w, skSpend.vals_length w, guardRoot.vals_length w,
      asset.vals_length w, appTag.vals_length w, salt.vals_length w, amt.val_lt w,
      (fun h => nomatch h), (fun _ => hIdxDummy hIsDum), (fun _ => hZero), (fun h => nomatch h),
      (fun h => nomatch h), hNfFinal, (fun h => nomatch h)⟩, ?_⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => qD.symm.trans hIsDum, qSk, qGuard, qAsset, qAmt,
      qApp, qSalt, qLeaf⟩

/-- `appTag = 0` when `standard`. -/
def stdAppTagW (standard : Bool) (appTag : WVec 4) : SlabM Unit :=
  if standard then assertZeroVec appTag else pure ()

@[simp] theorem stdAppTagW_pubIoRev (standard : Bool) (appTag : WVec 4) (s : SlabSt) :
    ((stdAppTagW standard appTag).run s).2.pubIoRev = s.pubIoRev := by
  cases standard <;> simp [stdAppTagW]

/-- One output note into `pubCm`. `standard = true` pins its `appTag` to zero. -/
def evmJsOutputW (K : K256Hash) (k0 : Nat) (standard : Bool) (txAsset pubCm : WVec 4) :
    SlabM (W128 × WVec 4 × WVec 4 × WVec 3) := do
  let amt    ← allocPrivW128
  let owner  ← allocPrivVec 4
  let appTag ← allocPrivVec 4
  stdAppTagW standard appTag
  let salt   ← allocPrivVec 3
  let amtBe  ← u128BeW amt
  let cm     ← K.hash k0 drgpn5kTag (txAsset ++w amtBe ++w owner ++w appTag ++w salt)
  assertEqVec pubCm cm
  return (amt, owner, appTag, salt)

@[simp] theorem evmJsOutputW_pubIoRev (K : K256Hash) (k0 : Nat) (standard : Bool)
    (txAsset pubCm : WVec 4) (s : SlabSt) :
    ((evmJsOutputW K k0 standard txAsset pubCm).run s).2.pubIoRev = s.pubIoRev := by
  simp [evmJsOutputW, K.hash_pubIoRev]

theorem evmJsOutputW_sound (w : Nat → BitVec 64) (K : K256Hash) (kSlots k0 : Nat)
    (hK : K.Sound w kSlots) (hk : k0 + 2 ≤ kSlots) (standard : Bool) (txAsset pubCm : WVec 4) :
    SlabSound w (evmJsOutputW K k0 standard txAsset pubCm)
      (fun r => pubCm.vals w = evmNoteCommit (txAsset.vals w) (r.1.val w) (r.2.1.vals w)
          (r.2.2.1.vals w) (r.2.2.2.vals w) ∧
        (standard = true → r.2.2.1.vals w = List.replicate 4 0#64)) := by
  unfold evmJsOutputW
  apply (allocPrivW128_sound w).step; intro amt _
  apply (allocPrivVec_sound w 4).step; intro owner _
  apply (allocPrivVec_sound w 4).step; intro appTag _
  have hStd : SlabSound w (stdAppTagW standard appTag)
      (fun _ => standard = true → appTag.vals w = List.replicate 4 0#64) := by
    unfold stdAppTagW
    cases standard
    · exact SlabSound.pure w () (fun h => nomatch h)
    · exact (assertZeroVec_sound w appTag).weaken fun _ h _ => h
  apply hStd.step; intro _ hApp
  apply (allocPrivVec_sound w 3).step; intro salt _
  apply (u128BeW_sound w amt).step; intro amtBe hAmtBe
  apply (hK k0 drgpn5kTag (txAsset ++w amtBe ++w owner ++w appTag ++w salt)
    (by rw [note_blocks]; omega)).step; intro cm hCm
  apply (assertEqVec_sound w pubCm cm).step; intro _ hEq
  apply SlabSound.pure
  refine ⟨?_, hApp⟩
  rw [hEq, hCm]
  simp only [WVec.vals_append, hAmtBe, evmNoteCommit, evmNoteWords, List.append_assoc]

/-- First two and last two words of a 4-word vector. -/
def WVec.take2 (v : WVec 4) : WVec 2 := ⟨v.words.take 2, by simp [v.len_eq]⟩
def WVec.drop2 (v : WVec 4) : WVec 2 := ⟨v.words.drop 2, by simp [v.len_eq]⟩

theorem WVec.take2_drop2_vals (v : WVec 4) (w : Nat → BitVec 64) :
    v.vals w = (WVec.take2 v).vals w ++ (WVec.drop2 v).vals w := by
  simp [WVec.take2, WVec.drop2, WVec.vals]

/-- Private body: two inputs, three outputs, the public withdrawal and 128-bit conservation. -/
def pool5JoinSplitEvmBody (K : K256Hash) (T : JsHash) (d : Nat) (pub : EvmJsPubWires) :
    SlabM EvmJsPubWires := do
  let txAsset ← allocPrivVec 4
  let inVal0  ← evmJsInputW K T 0 0 d pub.poolRoot pub.poolScope txAsset pub.nf0
  let inVal1  ← evmJsInputW K T (2 + d) 3 d pub.poolRoot pub.poolScope txAsset pub.nf1
  assertNeqVec4 pub.nf0 pub.nf1
  let out0 ← evmJsOutputW K (2 * (2 + d)) false txAsset pub.cmOut0
  let out1 ← evmJsOutputW K (2 * (2 + d) + 2) true txAsset pub.cmOut1
  let out2 ← evmJsOutputW K (2 * (2 + d) + 4) true txAsset pub.cmOut2
  let pubOut   ← allocPrivW128
  let pubOutBe ← u128BeW pubOut
  assertZeroVec (WVec.take2 pub.pubOut)
  assertEqVec (WVec.drop2 pub.pubOut) pubOutBe
  let inSum  ← add128W inVal0 inVal1
  let o01    ← add128W out0.1 out1.1
  let o012   ← add128W o01 out2.1
  let outSum ← add128W o012 pubOut
  assertEqW inSum.hi outSum.hi
  assertEqW inSum.lo outSum.lo
  let hasPub ← nonZero128MaskW pubOut
  assertGatedEqVec hasPub pub.pubAsset txAsset
  assertZeroWhenMaskZeroVec hasPub pub.pubAsset
  return pub

theorem pool5JoinSplitEvmBody_pubIoRev (K : K256Hash) (T : JsHash) (d : Nat)
    (pub : EvmJsPubWires) (s : SlabSt) :
    ((pool5JoinSplitEvmBody K T d pub).run s).2.pubIoRev = s.pubIoRev := by
  simp [pool5JoinSplitEvmBody]

theorem pool5JoinSplitEvmBody_fst (K : K256Hash) (T : JsHash) (d : Nat) (pub : EvmJsPubWires)
    (s : SlabSt) : ((pool5JoinSplitEvmBody K T d pub).run s).1 = pub := by
  simp [pool5JoinSplitEvmBody]

/-- First word of input `1`'s gadget when `pool5JoinSplitEvmBody K T d pub` runs from `s`: the
state the builder reaches after `txAsset` and input `0`. Input `0`'s gadget starts at
`s.nextWord + 4`. -/
def evmJsIn1Base (K : K256Hash) (T : JsHash) (d : Nat) (pub : EvmJsPubWires) (s : SlabSt) : Nat :=
  ((evmJsInputW K T 0 0 d pub.poolRoot pub.poolScope ((allocPrivVec 4).run s).1 pub.nf0).run
    ((allocPrivVec 4).run s).2).2.nextWord

/-- Body soundness from the entry state `s`: a valid vault spend whose two input openings are the
trace's own words, input `0` from `s.nextWord + 4` and input `1` from `evmJsIn1Base K T d pub s`. -/
theorem pool5JoinSplitEvmBody_soundAt (w : Nat → BitVec 64) (K : K256Hash) (T : JsHash) (d : Nat)
    (hd : 2 * d < 64) (hK : K.Sound w (evmJsK256Slots d)) (hT : T.Sound w evmJsTsSlots)
    (pub : EvmJsPubWires) (s : SlabSt) :
    SlabSoundAt w s (pool5JoinSplitEvmBody K T d pub)
      (fun out => out = pub ∧
        ∃ V : ValidPool5JoinSplitEvm d (pub.poolScope.vals w) (pub.poolRoot.vals w)
          (pub.nf0.vals w) (pub.nf1.vals w) (pub.cmOut0.vals w) (pub.cmOut1.vals w)
          (pub.cmOut2.vals w) (pub.pubAsset.vals w) (pub.pubOut.vals w) (pub.recipient.vals w)
          (pub.memoHash.vals w),
          EvmJsInputAt w (s.nextWord + 4) V.in0 ∧
            EvmJsInputAt w (evmJsIn1Base K T d pub s) V.in1) := by
  unfold pool5JoinSplitEvmBody
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s) fun txAsset s1 e1 _ => ?_
  refine SlabSoundAt.bind (evmJsInputW_soundAt w K T 0 0 d _ _ hK hT
    (by unfold evmJsK256Slots; omega) (by unfold evmJsTsSlots; omega) hd
    pub.poolRoot pub.poolScope txAsset pub.nf0 s1) fun inVal0 s2 e2 ⟨v0, hv0⟩ => ?_
  refine SlabSoundAt.bind (evmJsInputW_soundAt w K T (2 + d) 3 d _ _ hK hT
    (by unfold evmJsK256Slots; omega) (by unfold evmJsTsSlots; omega) hd
    pub.poolRoot pub.poolScope txAsset pub.nf1 s2) fun inVal1 s3 _ ⟨v1, hv1⟩ => ?_
  have hb0 : s1.nextWord = s.nextWord + 4 := (allocPrivVec_run w e1).2
  have hb1 : evmJsIn1Base K T d pub s = s2.nextWord := by
    unfold evmJsIn1Base
    rw [← e1]
    dsimp only
    rw [← e2]
  rw [hb0] at hv0
  rw [← hb1] at hv1
  apply SlabSound.at
  apply (assertNeqVec4_sound w pub.nf0 pub.nf1).step; intro _ hNfNeq
  apply (evmJsOutputW_sound w K _ _ hK (by unfold evmJsK256Slots; omega) false txAsset
    pub.cmOut0).step; intro out0 ⟨hCm0, _⟩
  apply (evmJsOutputW_sound w K _ _ hK (by unfold evmJsK256Slots; omega) true txAsset
    pub.cmOut1).step; intro out1 ⟨hCm1, hApp1⟩
  apply (evmJsOutputW_sound w K _ _ hK (by unfold evmJsK256Slots; omega) true txAsset
    pub.cmOut2).step; intro out2 ⟨hCm2, hApp2⟩
  apply (allocPrivW128_sound w).step; intro pubOut _
  apply (u128BeW_sound w pubOut).step; intro pubOutBe hPubBe
  apply (assertZeroVec_sound w (WVec.take2 pub.pubOut)).step; intro _ hPad
  apply (assertEqVec_sound w (WVec.drop2 pub.pubOut) pubOutBe).step; intro _ hBe
  apply (add128W_sound w inVal0 inVal1).step; intro inSum hIn
  apply (add128W_sound w out0.1 out1.1).step; intro o01 hO01
  apply (add128W_sound w o01 out2.1).step; intro o012 hO012
  apply (add128W_sound w o012 pubOut).step; intro outSum hOut
  apply (assertEqW_sound w inSum.hi outSum.hi).step; intro _ hHi
  apply (assertEqW_sound w inSum.lo outSum.lo).step; intro _ hLo
  apply (nonZero128MaskW_sound w pubOut).step; intro hasPub hMask
  apply (assertGatedEqVec_sound w hasPub pub.pubAsset txAsset).step; intro _ hPubOn
  apply (assertZeroWhenMaskZeroVec_sound w hasPub pub.pubAsset).step; intro _ hPubOff
  apply SlabSound.pure
  have hSumEq : inSum.val w = outSum.val w := by
    unfold W128.val; rw [hHi, hLo]
  have hConserve : inVal0.val w + inVal1.val w =
      out0.1.val w + out1.1.val w + out2.1.val w + pubOut.val w := by
    rw [hIn, hSumEq, ← hOut, ← hO012, ← hO01]
  have hNoOv : inVal0.val w + inVal1.val w < 2 ^ 128 := by
    rw [hIn]; exact inSum.val_lt w
  have hPubOutEq : pub.pubOut.vals w = u256OfU128Words (pubOut.val w) := by
    rw [WVec.take2_drop2_vals, hPad, hBe, hPubBe]
    rfl
  have hAssetOn : pubOut.val w ≠ 0 → pub.pubAsset.vals w = txAsset.vals w := by
    intro hne
    exact hPubOn (by rw [hMask, if_neg hne])
  have hAssetOff : pubOut.val w = 0 → pub.pubAsset.vals w = List.replicate 4 0#64 := by
    intro hz
    exact hPubOff (by rw [hMask, if_pos hz])
  have hCm1' : pub.cmOut1.vals w = evmNoteCommit (txAsset.vals w) (out1.1.val w)
      (out1.2.1.vals w) (List.replicate 4 0#64) (out1.2.2.2.vals w) := by
    rw [hCm1, hApp1 rfl]
  have hCm2' : pub.cmOut2.vals w = evmNoteCommit (txAsset.vals w) (out2.1.val w)
      (out2.2.1.vals w) (List.replicate 4 0#64) (out2.2.2.2.vals w) := by
    rw [hCm2, hApp2 rfl]
  exact ⟨rfl, ⟨txAsset.vals w, inVal0.val w, inVal1.val w, v0, v1,
    out0.1.val w, out0.2.1.vals w, out0.2.2.1.vals w, out0.2.2.2.vals w,
    out1.1.val w, out1.2.1.vals w, out1.2.2.2.vals w,
    out2.1.val w, out2.2.1.vals w, out2.2.2.2.vals w, pubOut.val w,
    txAsset.vals_length w, out0.2.1.vals_length w, out0.2.2.1.vals_length w,
    out0.2.2.2.vals_length w, out1.2.1.vals_length w, out1.2.2.2.vals_length w,
    out2.2.1.vals_length w, out2.2.2.2.vals_length w,
    ⟨out0.1.val_lt w, out1.1.val_lt w, out2.1.val_lt w, pubOut.val_lt w⟩,
    hNfNeq, hConserve, hNoOv, hCm0, hCm1', hCm2', hPubOutEq, hAssetOn, hAssetOff⟩, hv0, hv1⟩

/-- Complete `SlabM` program: the `44` public words, then the body. -/
def pool5JoinSplitEvmM (K : K256Hash) (T : JsHash) (d : Nat) : SlabM EvmJsPubWires := do
  let pub ← allocEvmJsPub
  pool5JoinSplitEvmBody K T d pub

/-- The flat (`WPRG` v1) EVM JoinSplit at 4-ary depth `d`. -/
def pool5JoinSplitEvmCircuit (d : Nat) : SlabCircuit :=
  SlabM.build (pool5JoinSplitEvmM k256FlatHash jsFlatHash d)

/-- The public words of the program, from the empty state. -/
def evmJsPub : EvmJsPubWires := (allocEvmJsPub.run SlabSt.empty).1

/-- The state the body starts from: after the `44` public words. -/
def evmJsBodyEntry : SlabSt := (allocEvmJsPub.run SlabSt.empty).2

theorem evmJsBodyEntry_nextWord : evmJsBodyEntry.nextWord = 44 := rfl

/-- The whole program from the empty state: a valid vault spend whose input openings are the
trace's words from `48` (input `0`) and from `evmJsIn1Base K T d evmJsPub evmJsBodyEntry`
(input `1`). -/
theorem pool5JoinSplitEvmM_soundAt (w : Nat → BitVec 64) (K : K256Hash) (T : JsHash) (d : Nat)
    (hd : 2 * d < 64) (hK : K.Sound w (evmJsK256Slots d)) (hT : T.Sound w evmJsTsSlots) :
    SlabSoundAt w SlabSt.empty (pool5JoinSplitEvmM K T d)
      (fun out => ∃ V : ValidPool5JoinSplitEvm d (out.poolScope.vals w) (out.poolRoot.vals w)
          (out.nf0.vals w) (out.nf1.vals w) (out.cmOut0.vals w) (out.cmOut1.vals w)
          (out.cmOut2.vals w) (out.pubAsset.vals w) (out.pubOut.vals w) (out.recipient.vals w)
          (out.memoHash.vals w),
        EvmJsInputAt w 48 V.in0 ∧
          EvmJsInputAt w (evmJsIn1Base K T d evmJsPub evmJsBodyEntry) V.in1) := by
  unfold pool5JoinSplitEvmM
  refine SlabSoundAt.bind (SlabSound.at (allocEvmJsPub_pubSound w).sound SlabSt.empty)
    fun pub s e _ => ?_
  have hpub : pub = evmJsPub := congrArg Prod.fst e
  have hs : s = evmJsBodyEntry := congrArg Prod.snd e
  subst hpub hs
  intro hrows
  obtain ⟨hout, V, h0, h1⟩ :=
    pool5JoinSplitEvmBody_soundAt w K T d hd hK hT evmJsPub evmJsBodyEntry hrows
  rw [hout]
  rw [evmJsBodyEntry_nextWord] at h0
  exact ⟨V, h0, h1⟩

/-- The public handles carry the statement words, field by field. -/
theorem evmJsPubIo_eq (w : Nat → BitVec 64)
    (poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset pubOut recipient memoHash :
      List (BitVec 64))
    (h1 : poolScope.length = 4) (h2 : poolRoot.length = 4) (h3 : nf0.length = 4)
    (h4 : nf1.length = 4) (h5 : cmOut0.length = 4) (h6 : cmOut1.length = 4)
    (h7 : cmOut2.length = 4) (h8 : pubAsset.length = 4) (h9 : pubOut.length = 4)
    (h10 : recipient.length = 4)
    (out : EvmJsPubWires)
    (hio : mkEvmJsPubIo poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset pubOut recipient
      memoHash = out.toPubIo w) :
    poolScope = out.poolScope.vals w ∧ poolRoot = out.poolRoot.vals w ∧ nf0 = out.nf0.vals w ∧
      nf1 = out.nf1.vals w ∧ cmOut0 = out.cmOut0.vals w ∧ cmOut1 = out.cmOut1.vals w ∧
      cmOut2 = out.cmOut2.vals w ∧ pubAsset = out.pubAsset.vals w ∧ pubOut = out.pubOut.vals w ∧
      recipient = out.recipient.vals w ∧ memoHash = out.memoHash.vals w := by
  unfold EvmJsPubWires.toPubIo mkEvmJsPubIo at hio
  obtain ⟨g10, eMemo⟩ := List.append_inj hio (by simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10])
  obtain ⟨g9, eRec⟩ := List.append_inj g10 (by simp [h1, h2, h3, h4, h5, h6, h7, h8, h9])
  obtain ⟨g8, ePub⟩ := List.append_inj g9 (by simp [h1, h2, h3, h4, h5, h6, h7, h8])
  obtain ⟨g7, eAsset⟩ := List.append_inj g8 (by simp [h1, h2, h3, h4, h5, h6, h7])
  obtain ⟨g6, eCm2⟩ := List.append_inj g7 (by simp [h1, h2, h3, h4, h5, h6])
  obtain ⟨g5, eCm1⟩ := List.append_inj g6 (by simp [h1, h2, h3, h4, h5])
  obtain ⟨g4, eCm0⟩ := List.append_inj g5 (by simp [h1, h2, h3, h4])
  obtain ⟨g3, eNf1⟩ := List.append_inj g4 (by simp [h1, h2, h3])
  obtain ⟨g2, eNf0⟩ := List.append_inj g3 (by simp [h1, h2])
  obtain ⟨eScope, eRoot⟩ := List.append_inj g2 (by simp [h1])
  exact ⟨eScope, eRoot, eNf0, eNf1, eCm0, eCm1, eCm2, eAsset, ePub, eRec, eMemo⟩

/-- The program's public words are the statement: `SlabSoundPub` with no private claim. -/
theorem pool5JoinSplitEvmM_pubSound (w : Nat → BitVec 64) (K : K256Hash) (T : JsHash) (d : Nat) :
    SlabSoundPub w (pool5JoinSplitEvmM K T d) (fun out => out.toPubIo w) (fun _ => True) := by
  unfold pool5JoinSplitEvmM
  exact (allocEvmJsPub_pubSound w).then_priv
    (fun pub s => pool5JoinSplitEvmBody_pubIoRev K T d pub s)
    (fun pub s => by rw [pool5JoinSplitEvmBody_fst])
    (fun _ _ => ⟨fun _ _ => trivial⟩)

/-- **Soundness of the flat EVM JoinSplit (no hash assumption).** A satisfying trace for the
statement `mkEvmJsPubIo ...` is a valid vault spend of that statement whose two input openings
(dummy flag, `skSpend`, `guardRoot`, `asset`, amount, `appTag`, `salt`, `leafIdx`) are the trace's
own words: input `0` from word `48`, input `1` from where the builder places its gadget. -/
theorem pool5JoinSplitEvmCircuit_sat_implies_valid (d : Nat) (hd : 2 * d < 64)
    (poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset pubOut recipient memoHash :
      List (BitVec 64))
    (h1 : poolScope.length = 4) (h2 : poolRoot.length = 4) (h3 : nf0.length = 4)
    (h4 : nf1.length = 4) (h5 : cmOut0.length = 4) (h6 : cmOut1.length = 4)
    (h7 : cmOut2.length = 4) (h8 : pubAsset.length = 4) (h9 : pubOut.length = 4)
    (h10 : recipient.length = 4)
    (w : Nat → BitVec 64)
    (hsat : (pool5JoinSplitEvmCircuit d).Sat
      (mkEvmJsPubIo poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset pubOut recipient
        memoHash) w) :
    ∃ V : ValidPool5JoinSplitEvm d poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset
      pubOut recipient memoHash,
      EvmJsInputAt w 48 V.in0 ∧
        EvmJsInputAt w (evmJsIn1Base k256FlatHash jsFlatHash d evmJsPub evmJsBodyEntry) V.in1 := by
  obtain ⟨hio, -⟩ := SlabM.run_sound (pool5JoinSplitEvmM_pubSound w k256FlatHash jsFlatHash d) hsat
  have hpos := SlabM.run_soundAt (pool5JoinSplitEvmM_soundAt w k256FlatHash jsFlatHash d hd
    (k256FlatHash_sound w _) (jsFlatHash_sound w _)) hsat
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ :=
    evmJsPubIo_eq w poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset pubOut recipient
      memoHash h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ hio
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  exact hpos

/-! ### Falsifiability teeth -/

/-- Two inputs never share a nullifier. -/
theorem tooth_evm_joinsplit_same_nullifier_unsat (d : Nat) (hd : 2 * d < 64)
    (poolScope poolRoot nf cmOut0 cmOut1 cmOut2 pubAsset pubOut recipient memoHash :
      List (BitVec 64))
    (h1 : poolScope.length = 4) (h2 : poolRoot.length = 4) (h3 : nf.length = 4)
    (h5 : cmOut0.length = 4) (h6 : cmOut1.length = 4) (h7 : cmOut2.length = 4)
    (h8 : pubAsset.length = 4) (h9 : pubOut.length = 4) (h10 : recipient.length = 4)
    (w : Nat → BitVec 64) :
    ¬ (pool5JoinSplitEvmCircuit d).Sat
      (mkEvmJsPubIo poolScope poolRoot nf nf cmOut0 cmOut1 cmOut2 pubAsset pubOut recipient
        memoHash) w := fun hsat => by
  obtain ⟨v, -⟩ := pool5JoinSplitEvmCircuit_sat_implies_valid d hd poolScope poolRoot nf nf cmOut0
    cmOut1 cmOut2 pubAsset pubOut recipient memoHash h1 h2 h3 h3 h5 h6 h7 h8 h9 h10 w hsat
  exact v.hnfDistinct rfl

/-- The `uint256` field `pubOut` holds a `uint128`: any non-zero byte among its first 16 makes
the statement unsatisfiable. -/
theorem tooth_evm_joinsplit_pub_out_over_u128_unsat (d : Nat) (hd : 2 * d < 64)
    (poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset recipient memoHash :
      List (BitVec 64)) (p0 p1 p2 p3 : BitVec 64) (hhigh : p0 ≠ 0#64 ∨ p1 ≠ 0#64)
    (h1 : poolScope.length = 4) (h2 : poolRoot.length = 4) (h3 : nf0.length = 4)
    (h4 : nf1.length = 4) (h5 : cmOut0.length = 4) (h6 : cmOut1.length = 4)
    (h7 : cmOut2.length = 4) (h8 : pubAsset.length = 4) (h10 : recipient.length = 4)
    (w : Nat → BitVec 64) :
    ¬ (pool5JoinSplitEvmCircuit d).Sat
      (mkEvmJsPubIo poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset [p0, p1, p2, p3]
        recipient memoHash) w := fun hsat => by
  obtain ⟨v, -⟩ := pool5JoinSplitEvmCircuit_sat_implies_valid d hd poolScope poolRoot nf0 nf1 cmOut0
    cmOut1 cmOut2 pubAsset [p0, p1, p2, p3] recipient memoHash h1 h2 h3 h4 h5 h6 h7 h8 rfl h10 w
    hsat
  have h := v.hpubOut
  simp only [u256OfU128Words, List.cons_append, List.nil_append, List.cons.injEq] at h
  rcases hhigh with hp | hp
  · exact hp h.1
  · exact hp h.2.1

/-! ## 6. Emission -/

private def encodeJoinSplitEvmWprg (c : SlabCircuit) : ByteArray :=
  encodeSlabCircuitWprg c 44 0 44

/-- Canonical `WPRG` v1 bytes of `pool5JoinSplitEvmCircuit d` (`44` public words at offset `0`). -/
def pool5JoinSplitEvmWprg (d : Nat) : ByteArray :=
  encodeJoinSplitEvmWprg (pool5JoinSplitEvmCircuit d)

def emitPool5JoinSplitEvmWprg (d : Nat) (outPath : String) : IO Unit := do
  let c := pool5JoinSplitEvmCircuit d
  let bytes := encodeJoinSplitEvmWprg c
  IO.FS.writeBinFile outPath bytes
  IO.println s!"pool5-joinsplit-evm d={d} wprg: words={c.numWords} pubIo={c.pubIoWords.length} andRows={c.andRows.length} terms={wprgTotalTerms c} bytes={bytes.size}"

end PanZk.Pool.Pool5JoinSplitEvm

#assert_std_axioms
  PanZk.Pool.Pool5JoinSplitEvm.evmNote_msg_bytes
  PanZk.Pool.Pool5JoinSplitEvm.quadMerkleStepWithW_soundK
  PanZk.Pool.Pool5JoinSplitEvm.quadMerkleClimbWithW_soundK
  PanZk.Pool.Pool5JoinSplitEvm.evmJsInputW_soundAt
  PanZk.Pool.Pool5JoinSplitEvm.evmJsOutputW_sound
  PanZk.Pool.Pool5JoinSplitEvm.pool5JoinSplitEvmBody_soundAt
  PanZk.Pool.Pool5JoinSplitEvm.pool5JoinSplitEvmM_soundAt
  PanZk.Pool.Pool5JoinSplitEvm.pool5JoinSplitEvmCircuit_sat_implies_valid
  PanZk.Pool.Pool5JoinSplitEvm.tooth_evm_joinsplit_same_nullifier_unsat
  PanZk.Pool.Pool5JoinSplitEvm.tooth_evm_joinsplit_pub_out_over_u128_unsat
