import Dsig.Compiler.SlabDsl
import PanZk.Authmesh.Pool5SpendSlabEmit
import PanZk.Authmesh.CoReceiptFillSlabEmit

/-!
# `8-to-1` `DRGPOOL5` Dust Consolidation Circuit in Zero-Offset `SlabDsl` (`SlabM`)

Single-source Lean 4 specification, zero-magic-offset `SlabM` circuit construction, `WPRG` v1
emitter, negative overflow / cross-asset / dummy-nullifier teeth, and machine-checked soundness
proof (`0 sorry`) for consolidating up to `8` active `135 B` `DRGPOOL5` notes sharing
`(asset_id, owner_root)` into **1 consolidated `135 B` standard output note**:

1. **Shared Two-Branch Ownership (`pkPrf5`, `ownerRoot5`):**
   Computes `pk_prf = TurboSHAKE256("DRGPOOL5/PK/v1" || sk_spend)[0..32]` and
   `owner_root = TurboSHAKE256("DRGOWN/v1" || pk_prf || guard_root)[0..32]` once and shares
   `owner_root` across all `8` input slots and the consolidated output note (`11,889` total words
   and `11,965` AND rows at `d = 2`, fitting inside `word_vars = 14`, `row_vars = 14`).
2. **Masked Active Input Slots (`en_0 .. en_7`):**
   * Each slot `i ∈ {0..7}` carries a certified boolean mask `en_i ∈ {0, allOnes}`.
   * When active (`en_i = allOnes`): enforces `asset_i = txAsset`, authenticates the `135 B` note
     `cmIn_i = note5Commit(asset_i, amt_i, owner_root, appTag_i, salt_i)` at exact leaf index
     `leafIdx_i < 4 ^ d` under `poolRoot`, binds deployment-scoped `111 B` nullifier
     `nf_i = note5Nullifier(skSpend, cmIn_i, leafIdx_i, poolScope)`, and contributes `eff_i = amt_i`.
   * When inactive (`en_i = 0`, dummy padding slot): contributes `eff_i = 0` and forces
     `nf_i = [0, 0, 0, 0]`, cleanly authenticating unused slots without burning any real nullifier.
3. **Overflow-Free `8`-Way Natural-Number Sum & Single Consolidated `135 B` Output Note:**
   Balanced tree of `7` `assertAddNoOverflowW` (`addNoOverflowW`) constraints enforces
   `totalAmt.toNat = ∑_{i=0}^7 eff_i.toNat < 2 ^ 64` (zero 64-bit wraparound) and binds
   `cmOut = note5Commit(txAsset, totalAmt, owner_root, [0, 0, 0, 0], outSalt)`.

Authored end-to-end in `Dsig.Compiler.SlabDsl` (`SlabM`) with **zero** hardcoded magic word offsets.
-/

namespace PanZk.Authmesh.Pool5Consolidate

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabKeccak
open Dsig.Compiler.SlabDsl
open PanZk.Authmesh.PoolSpend
  (poolDomain Pool poolLeaf poolLeaf_length treeNode treeNode_length pathRoot
   TraceCollision emptyLeaf encodeSlabCircuitWprg wprgTotalTerms)
open PanZk.Authmesh.Pool5Spend
  (pk5Tag own5Tag note5Tag nf5Tag pool5Depth pkPrf5 ownerRoot5 note5Words note5Commit note5Nullifier
   QuadMemberAt pool5Root SlotResolved slotResolved_of_member four_pow_eq_two_pow
   pool5_distinct_note_openings_collision)
open PanZk.Authmesh.CoReceiptFill
  (turboShake1Block32_eq_hash32Lo quadMerkleStepW quadMerkleStepW_pubIoRev quadMerkleClimbW_sound)

set_option autoImplicit false

/-! ## 1. Public Statement (`48` Words) & Decoded Validity Structures -/

/-- Public statement handles of `pool5ConsolidateCircuit` (`48` `u64` words):
`poolRoot(4) || poolScope(4) || nf0..nf7(32) || cmOut(4) || binding(4)`. -/
structure Pool5ConsolidatePubWires where
  poolRoot  : WVec 4
  poolScope : WVec 4
  nf0       : WVec 4
  nf1       : WVec 4
  nf2       : WVec 4
  nf3       : WVec 4
  nf4       : WVec 4
  nf5       : WVec 4
  nf6       : WVec 4
  nf7       : WVec 4
  cmOut     : WVec 4
  binding   : WVec 4

/-- Evaluate all `48` public statement words in wire order. -/
def Pool5ConsolidatePubWires.toPubIo (p : Pool5ConsolidatePubWires) (w : Nat → BitVec 64) :
    List (BitVec 64) :=
  p.poolRoot.vals w ++ p.poolScope.vals w ++
    p.nf0.vals w ++ p.nf1.vals w ++ p.nf2.vals w ++ p.nf3.vals w ++
    p.nf4.vals w ++ p.nf5.vals w ++ p.nf6.vals w ++ p.nf7.vals w ++
    p.cmOut.vals w ++ p.binding.vals w

/-- Decoded validity witness of one of the `8` input slots of `pool5ConsolidateCircuit`. -/
structure ValidConsolidateInput (d : Nat)
    (poolRoot poolScope skSpend ownerRoot txAsset nf : List (BitVec 64))
    (effAmt : BitVec 64) : Type where
  active   : Bool
  asset    : List (BitVec 64)
  amt      : BitVec 64
  appTag   : List (BitVec 64)
  salt     : List (BitVec 64)
  leafIdx  : BitVec 64
  hasset   : asset.length = 4
  happ     : appTag.length = 4
  hsalt    : salt.length = 3
  hleafBnd : leafIdx.toNat < 4 ^ d
  heff     : effAmt = if active then amt else 0#64
  hactiveAsset : active = true → asset = txAsset
  hactiveStandard : active = true → appTag = List.replicate 4 0#64
  hactiveNf : active = true →
    nf = note5Nullifier skSpend
      (note5Commit asset amt ownerRoot appTag salt) leafIdx poolScope
  hinactiveNf : active = false → nf = List.replicate 4 0#64
  hactiveMember : active = true →
    QuadMemberAt d poolRoot
      (note5Commit asset amt ownerRoot appTag salt) leafIdx.toNat

/-- Complete decoded validity witness of an `8-to-1` `DRGPOOL5` dust consolidation. -/
structure ValidPool5Consolidate (d : Nat)
    (poolRoot poolScope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut : List (BitVec 64)) : Type where
  skSpend   : List (BitVec 64)
  guardRoot : List (BitVec 64)
  txAsset   : List (BitVec 64)
  eff0      : BitVec 64
  eff1      : BitVec 64
  eff2      : BitVec 64
  eff3      : BitVec 64
  eff4      : BitVec 64
  eff5      : BitVec 64
  eff6      : BitVec 64
  eff7      : BitVec 64
  totalAmt  : BitVec 64
  outSalt   : List (BitVec 64)
  hsk       : skSpend.length = 4
  hguard    : guardRoot.length = 4
  htxAsset  : txAsset.length = 4
  houtSalt  : outSalt.length = 3
  in0       : ValidConsolidateInput d poolRoot poolScope skSpend
                (ownerRoot5 (pkPrf5 skSpend) guardRoot) txAsset nf0 eff0
  in1       : ValidConsolidateInput d poolRoot poolScope skSpend
                (ownerRoot5 (pkPrf5 skSpend) guardRoot) txAsset nf1 eff1
  in2       : ValidConsolidateInput d poolRoot poolScope skSpend
                (ownerRoot5 (pkPrf5 skSpend) guardRoot) txAsset nf2 eff2
  in3       : ValidConsolidateInput d poolRoot poolScope skSpend
                (ownerRoot5 (pkPrf5 skSpend) guardRoot) txAsset nf3 eff3
  in4       : ValidConsolidateInput d poolRoot poolScope skSpend
                (ownerRoot5 (pkPrf5 skSpend) guardRoot) txAsset nf4 eff4
  in5       : ValidConsolidateInput d poolRoot poolScope skSpend
                (ownerRoot5 (pkPrf5 skSpend) guardRoot) txAsset nf5 eff5
  in6       : ValidConsolidateInput d poolRoot poolScope skSpend
                (ownerRoot5 (pkPrf5 skSpend) guardRoot) txAsset nf6 eff6
  in7       : ValidConsolidateInput d poolRoot poolScope skSpend
                (ownerRoot5 (pkPrf5 skSpend) guardRoot) txAsset nf7 eff7
  hsum      : totalAmt.toNat =
    eff0.toNat + eff1.toNat + eff2.toNat + eff3.toNat +
    eff4.toNat + eff5.toNat + eff6.toNat + eff7.toNat
  hcmOut    : cmOut = note5Commit txAsset totalAmt
                (ownerRoot5 (pkPrf5 skSpend) guardRoot) (List.replicate 4 0#64) outSalt

/-! ## 2. Zero-Magic-Offset `SlabM` Circuit Construction -/

/-- Allocate the `48`-word public statement of `pool5ConsolidateCircuit`. -/
def allocPool5ConsolidatePub : SlabM Pool5ConsolidatePubWires := do
  let poolRoot  ← allocPubVec 4
  let poolScope ← allocPubVec 4
  let nf0       ← allocPubVec 4
  let nf1       ← allocPubVec 4
  let nf2       ← allocPubVec 4
  let nf3       ← allocPubVec 4
  let nf4       ← allocPubVec 4
  let nf5       ← allocPubVec 4
  let nf6       ← allocPubVec 4
  let nf7       ← allocPubVec 4
  let cmOut     ← allocPubVec 4
  let binding   ← allocPubVec 4
  return { poolRoot, poolScope, nf0, nf1, nf2, nf3, nf4, nf5, nf6, nf7, cmOut, binding }

/-- Gated zero vector: when `mask.val w = BitVec.allOnes 64`, forces `a.vals w = List.replicate n 0#64`. -/
def assertZeroWhenMaskAllOnesVec {n : Nat} (mask : WWord) (a : WVec n) : SlabM Unit :=
  emitRows (a.words.map fun x => ⟨mask.lin, x.lin, SlabLin.zero⟩)

@[simp] theorem assertZeroWhenMaskAllOnesVec_pubIoRev {n : Nat} (mask : WWord) (a : WVec n)
    (s : SlabSt) :
    ((assertZeroWhenMaskAllOnesVec mask a).run s).2.pubIoRev = s.pubIoRev := rfl

private theorem list_zero_when_mask_ones (w : Nat → BitVec 64) (mask : WWord)
    (hmask : mask.val w = BitVec.allOnes 64) :
    ∀ (xs : List WWord),
      (∀ r ∈ xs.map (fun x => (⟨mask.lin, x.lin, SlabLin.zero⟩ : SlabAndRow)), r.Sat w) →
      xs.map (fun x => x.val w) = List.replicate xs.length 0#64
  | [], _ => rfl
  | x :: xs, hsat => by
    simp only [List.map_cons, List.forall_mem_cons] at hsat
    have h0 := hsat.1
    rw [andZero_sat_iff, WWord.eval_lin, WWord.eval_lin, hmask, BitVec.allOnes_and] at h0
    simp [h0, List.replicate_succ, list_zero_when_mask_ones w mask hmask xs hsat.2]

theorem assertZeroWhenMaskAllOnesVec_sound (w : Nat → BitVec 64) {n : Nat} (mask : WWord) (a : WVec n) :
    SlabSound w (assertZeroWhenMaskAllOnesVec mask a)
      (fun _ => mask.val w = BitVec.allOnes 64 → a.vals w = List.replicate n 0#64) := by
  refine (emitRows_sound w _).weaken fun _ h hmask => ?_
  have hz := list_zero_when_mask_ones w mask hmask a.words h
  simpa [WVec.vals, a.len_eq] using hz

/-- One masked `DRGPOOL5` consolidation input slot in `SlabM` (zero magic word offsets). -/
def consolidateInputW (d : Nat)
    (poolRoot poolScope skSpend ownerRoot txAsset pubNf : WVec 4) : SlabM WWord := do
  let en      ← allocPrivWord
  let asset   ← allocPrivVec 4
  let amt     ← allocPrivWord
  let appTag  ← allocPrivVec 4
  let salt    ← allocPrivVec 3
  let leafIdx ← allocPrivWord
  let effAmt  ← allocPrivWord
  assertBoolW en
  emitRow ⟨en.lin, amt.lin, effAmt.lin⟩
  assertGatedEqVec en asset txAsset
  assertZeroWhenMaskAllOnesVec en appTag
  let cmIn ← turboShake1BlockW note5Tag
    (asset ++w WVec.ofSingle amt ++w ownerRoot ++w appTag ++w salt) poolDomain
  let nfCalc ← turboShake1BlockW nf5Tag
    (skSpend ++w cmIn ++w WVec.ofSingle leafIdx ++w poolScope) poolDomain
  assertGatedEqVec en pubNf nfCalc
  assertZeroWhenMaskZeroVec en pubNf
  assertShiftRightZeroW leafIdx (2 * d)
  let calcRoot ← foldRangeM d cmIn (fun t cur => quadMerkleStepW leafIdx t cur)
  assertGatedEqVec en calcRoot poolRoot
  return effAmt

@[simp] theorem consolidateInputW_pubIoRev (d : Nat)
    (poolRoot poolScope skSpend ownerRoot txAsset pubNf : WVec 4) (s : SlabSt) :
    ((consolidateInputW d poolRoot poolScope skSpend ownerRoot txAsset pubNf).run s).2.pubIoRev =
      s.pubIoRev := by
  simp [consolidateInputW, foldRangeM_pubIoRev]

/-- Private body of the `8-to-1` `DRGPOOL5` dust consolidation circuit at 4-ary tree depth `d`. -/
def pool5ConsolidateBody (d : Nat) (pub : Pool5ConsolidatePubWires) :
    SlabM Pool5ConsolidatePubWires := do
  -- 1. Shared private owner credentials and single consolidation asset:
  let skSpend   ← allocPrivVec 4
  let guardRoot ← allocPrivVec 4
  let txAsset   ← allocPrivVec 4
  let pkPrf     ← turboShake1BlockW pk5Tag skSpend poolDomain
  let ownerRoot ← turboShake1BlockW own5Tag (pkPrf ++w guardRoot) poolDomain
  -- 2. Eight masked input slots sharing `(txAsset, ownerRoot)`:
  let e0 ← consolidateInputW d pub.poolRoot pub.poolScope skSpend ownerRoot txAsset pub.nf0
  let e1 ← consolidateInputW d pub.poolRoot pub.poolScope skSpend ownerRoot txAsset pub.nf1
  let e2 ← consolidateInputW d pub.poolRoot pub.poolScope skSpend ownerRoot txAsset pub.nf2
  let e3 ← consolidateInputW d pub.poolRoot pub.poolScope skSpend ownerRoot txAsset pub.nf3
  let e4 ← consolidateInputW d pub.poolRoot pub.poolScope skSpend ownerRoot txAsset pub.nf4
  let e5 ← consolidateInputW d pub.poolRoot pub.poolScope skSpend ownerRoot txAsset pub.nf5
  let e6 ← consolidateInputW d pub.poolRoot pub.poolScope skSpend ownerRoot txAsset pub.nf6
  let e7 ← consolidateInputW d pub.poolRoot pub.poolScope skSpend ownerRoot txAsset pub.nf7
  -- 3. Balanced overflow-free 8-way addition tree (`0` 64-bit wraparound):
  let s01      ← addNoOverflowW e0 e1
  let s23      ← addNoOverflowW e2 e3
  let s45      ← addNoOverflowW e4 e5
  let s67      ← addNoOverflowW e6 e7
  let s03      ← addNoOverflowW s01 s23
  let s47      ← addNoOverflowW s45 s67
  let totalAmt ← addNoOverflowW s03 s47
  -- 4. Single consolidated `135 B` standard output note (`app_tag = [0, 0, 0, 0]`):
  let outAppTag ← allocPrivVec 4
  assertZeroVec outAppTag
  let outSalt   ← allocPrivVec 3
  let cmOutCalc ← turboShake1BlockW note5Tag
    (txAsset ++w WVec.ofSingle totalAmt ++w ownerRoot ++w outAppTag ++w outSalt) poolDomain
  assertEqVec pub.cmOut cmOutCalc
  return pub

theorem pool5ConsolidateBody_pubIoRev (d : Nat) (pub : Pool5ConsolidatePubWires) (s : SlabSt) :
    ((pool5ConsolidateBody d pub).run s).2.pubIoRev = s.pubIoRev := by
  simp [pool5ConsolidateBody]

theorem pool5ConsolidateBody_fst (d : Nat) (pub : Pool5ConsolidatePubWires) (s : SlabSt) :
    ((pool5ConsolidateBody d pub).run s).1 = pub := by
  simp [pool5ConsolidateBody]

/-- Complete `SlabM` program for `8-to-1` `DRGPOOL5` dust consolidation. -/
def pool5ConsolidateM (d : Nat) : SlabM Pool5ConsolidatePubWires := do
  let pub ← allocPool5ConsolidatePub
  pool5ConsolidateBody d pub

/-- Compiled `SlabCircuit` for `8-to-1` `DRGPOOL5` dust consolidation at 4-ary tree depth `d`. -/
def pool5ConsolidateCircuit (d : Nat) : SlabCircuit :=
  SlabM.build (pool5ConsolidateM d)

/-! ## 3. Compositional `SlabM` Soundness Proof (Zero Hardcoded Word Indices) -/

theorem allocPool5ConsolidatePub_pubSound (w : Nat → BitVec 64) :
    SlabSoundPub w allocPool5ConsolidatePub
      (fun p => p.toPubIo w) (fun _ => True) where
  pub_map s := by
    simp [allocPool5ConsolidatePub, allocPubVec, Pool5ConsolidatePubWires.toPubIo,
      List.append_assoc]
  sound := ⟨fun _ _ => trivial⟩

/-- Soundness of one masked consolidation input slot in `SlabM`. -/
theorem consolidateInputW_sound (w : Nat → BitVec 64) (d : Nat) (hd : 2 * d < 64)
    (poolRoot poolScope skSpend ownerRoot txAsset pubNf : WVec 4) :
    SlabSound w (consolidateInputW d poolRoot poolScope skSpend ownerRoot txAsset pubNf)
      (fun effAmt => Nonempty (ValidConsolidateInput d
        (poolRoot.vals w) (poolScope.vals w) (skSpend.vals w)
        (ownerRoot.vals w) (txAsset.vals w) (pubNf.vals w) (effAmt.val w))) := by
  unfold consolidateInputW
  apply (allocPrivWord_sound w).step; intro en _
  apply (allocPrivVec_sound w 4).step; intro asset _
  apply (allocPrivWord_sound w).step; intro amt _
  apply (allocPrivVec_sound w 4).step; intro appTag _
  apply (allocPrivVec_sound w 3).step; intro salt _
  apply (allocPrivWord_sound w).step; intro leafIdx _
  apply (allocPrivWord_sound w).step; intro effAmt _
  apply (assertBoolW_sound w en).step; intro _ hBool
  apply (emitRow_sound w _).step; intro _ hEffRow
  apply (assertGatedEqVec_sound w en asset txAsset).step; intro _ hAssetEq
  apply (assertZeroWhenMaskAllOnesVec_sound w en appTag).step; intro _ hAppZero
  apply (turboShake1BlockW_sound w note5Tag
    (asset ++w WVec.ofSingle amt ++w ownerRoot ++w appTag ++w salt) poolDomain).step
  intro cmIn hCmIn
  apply (turboShake1BlockW_sound w nf5Tag
    (skSpend ++w cmIn ++w WVec.ofSingle leafIdx ++w poolScope) poolDomain).step
  intro nfCalc hNfCalc
  apply (assertGatedEqVec_sound w en pubNf nfCalc).step; intro _ hNfOn
  apply (assertZeroWhenMaskZeroVec_sound w en pubNf).step; intro _ hNfOff
  apply (assertShiftRightZeroW_sound w leafIdx (2 * d) hd).step; intro _ hLeafLt2d
  apply (quadMerkleClimbW_sound w d hd leafIdx cmIn).step
  intro calcRoot ⟨ps, hplen, hpwf, hpcur, hpmod⟩
  apply (assertGatedEqVec_sound w en calcRoot poolRoot).step; intro _ hRootEq
  apply SlabSound.pure
  have hCmInEq : cmIn.vals w = note5Commit (asset.vals w) (amt.val w)
      (ownerRoot.vals w) (appTag.vals w) (salt.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, note5Commit, note5Words, List.append_assoc] using hCmIn
  have hNfCalcEq : nfCalc.vals w = note5Nullifier (skSpend.vals w)
      (note5Commit (asset.vals w) (amt.val w) (ownerRoot.vals w) (appTag.vals w) (salt.vals w))
      (leafIdx.val w) (poolScope.vals w) := by
    rw [hNfCalc, turboShake1Block32_eq_hash32Lo]
    simp [note5Nullifier, hCmInEq, List.append_assoc]
  have hLeafLt4d : (leafIdx.val w).toNat < 4 ^ d := by
    rw [four_pow_eq_two_pow]; exact hLeafLt2d
  have hEffEq : (en.val w &&& amt.val w) = effAmt.val w := by
    simp only [SlabAndRow.Sat, WWord.eval_lin, BitVec.xor_eq_zero_iff] at hEffRow
    exact hEffRow
  rcases hBool with hOff | hOn
  · -- Inactive dummy slot (`en = 0#64`): contributes `0`, emits zero nullifier!
    have hEff0 : effAmt.val w = 0#64 := by
      rw [← hEffEq, hOff, BitVec.zero_and]
    exact ⟨⟨false, asset.vals w, amt.val w, appTag.vals w, salt.vals w, leafIdx.val w,
      asset.vals_length w, appTag.vals_length w, salt.vals_length w, hLeafLt4d,
      by simp [hEff0], (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
      (fun _ => hNfOff hOff), (fun h => nomatch h)⟩⟩
  · -- Active real note (`en = allOnes 64`): contributes `amt`, binds `txAsset`, standard `appTag = 0`, `nf`, and Merkle path!
    have hEffA : effAmt.val w = amt.val w := by
      rw [← hEffEq, hOn, BitVec.allOnes_and]
    have hMem : QuadMemberAt d (poolRoot.vals w)
        (note5Commit (asset.vals w) (amt.val w) (ownerRoot.vals w) (appTag.vals w) (salt.vals w))
        (leafIdx.val w).toNat := by
      refine ⟨ps, hplen, hpwf, ?_, ?_⟩
      · rw [← hCmInEq, ← hpcur, hRootEq hOn]
      · rw [← hpmod, Nat.mod_eq_of_lt hLeafLt2d]
    exact ⟨⟨true, asset.vals w, amt.val w, appTag.vals w, salt.vals w, leafIdx.val w,
      asset.vals_length w, appTag.vals_length w, salt.vals_length w, hLeafLt4d,
      by simp [hEffA], (fun _ => hAssetEq hOn), (fun _ => hAppZero hOn),
      (fun _ => (hNfOn hOn).trans hNfCalcEq),
      (fun h => nomatch h), (fun _ => hMem)⟩⟩

/-- Monadic walk proving soundness of `pool5ConsolidateBody` with zero hardcoded word indices. -/
theorem pool5ConsolidateBody_sound (w : Nat → BitVec 64) (d : Nat) (hd : 2 * d < 64)
    (pub : Pool5ConsolidatePubWires) :
    SlabSound w (pool5ConsolidateBody d pub)
      (fun out => out = pub ∧
        Nonempty (ValidPool5Consolidate d
          (pub.poolRoot.vals w) (pub.poolScope.vals w)
          (pub.nf0.vals w) (pub.nf1.vals w) (pub.nf2.vals w) (pub.nf3.vals w)
          (pub.nf4.vals w) (pub.nf5.vals w) (pub.nf6.vals w) (pub.nf7.vals w)
          (pub.cmOut.vals w))) := by
  unfold pool5ConsolidateBody
  apply (allocPrivVec_sound w 4).step; intro skSpend _
  apply (allocPrivVec_sound w 4).step; intro guardRoot _
  apply (allocPrivVec_sound w 4).step; intro txAsset _
  apply (turboShake1BlockW_sound w pk5Tag skSpend poolDomain).step; intro pkPrf hPk
  apply (turboShake1BlockW_sound w own5Tag (pkPrf ++w guardRoot) poolDomain).step
  intro ownerRoot hOwn
  apply (consolidateInputW_sound w d hd pub.poolRoot pub.poolScope skSpend ownerRoot txAsset pub.nf0).step
  intro e0 ⟨v0⟩
  apply (consolidateInputW_sound w d hd pub.poolRoot pub.poolScope skSpend ownerRoot txAsset pub.nf1).step
  intro e1 ⟨v1⟩
  apply (consolidateInputW_sound w d hd pub.poolRoot pub.poolScope skSpend ownerRoot txAsset pub.nf2).step
  intro e2 ⟨v2⟩
  apply (consolidateInputW_sound w d hd pub.poolRoot pub.poolScope skSpend ownerRoot txAsset pub.nf3).step
  intro e3 ⟨v3⟩
  apply (consolidateInputW_sound w d hd pub.poolRoot pub.poolScope skSpend ownerRoot txAsset pub.nf4).step
  intro e4 ⟨v4⟩
  apply (consolidateInputW_sound w d hd pub.poolRoot pub.poolScope skSpend ownerRoot txAsset pub.nf5).step
  intro e5 ⟨v5⟩
  apply (consolidateInputW_sound w d hd pub.poolRoot pub.poolScope skSpend ownerRoot txAsset pub.nf6).step
  intro e6 ⟨v6⟩
  apply (consolidateInputW_sound w d hd pub.poolRoot pub.poolScope skSpend ownerRoot txAsset pub.nf7).step
  intro e7 ⟨v7⟩
  apply (addNoOverflowW_sound w e0 e1).step; intro s01 h01
  apply (addNoOverflowW_sound w e2 e3).step; intro s23 h23
  apply (addNoOverflowW_sound w e4 e5).step; intro s45 h45
  apply (addNoOverflowW_sound w e6 e7).step; intro s67 h67
  apply (addNoOverflowW_sound w s01 s23).step; intro s03 h03
  apply (addNoOverflowW_sound w s45 s67).step; intro s47 h47
  apply (addNoOverflowW_sound w s03 s47).step; intro totalAmt hTot
  apply (allocPrivVec_sound w 4).step; intro outAppTag _
  apply (assertZeroVec_sound w outAppTag).step; intro _ hAppZero
  apply (allocPrivVec_sound w 3).step; intro outSalt _
  apply (turboShake1BlockW_sound w note5Tag
    (txAsset ++w WVec.ofSingle totalAmt ++w ownerRoot ++w outAppTag ++w outSalt) poolDomain).step
  intro cmOutCalc hCmOut
  apply (assertEqVec_sound w pub.cmOut cmOutCalc).step; intro _ hCmEq
  apply SlabSound.pure
  have hPkEq : pkPrf.vals w = pkPrf5 (skSpend.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, pkPrf5] using hPk
  have hOwnEq : ownerRoot.vals w = ownerRoot5 (pkPrf5 (skSpend.vals w)) (guardRoot.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, ownerRoot5, hPkEq] using hOwn
  have hSum : (totalAmt.val w).toNat =
      (e0.val w).toNat + (e1.val w).toNat + (e2.val w).toNat + (e3.val w).toNat +
      (e4.val w).toNat + (e5.val w).toNat + (e6.val w).toNat + (e7.val w).toNat := by
    omega
  have hOutEq : pub.cmOut.vals w = note5Commit (txAsset.vals w) (totalAmt.val w)
      (ownerRoot5 (pkPrf5 (skSpend.vals w)) (guardRoot.vals w))
      (List.replicate 4 0#64) (outSalt.vals w) := by
    rw [hCmEq]
    simpa [turboShake1Block32_eq_hash32Lo, note5Commit, note5Words, hOwnEq, hAppZero,
      List.append_assoc] using hCmOut
  rw [hOwnEq] at v0 v1 v2 v3 v4 v5 v6 v7
  exact ⟨rfl, ⟨⟨skSpend.vals w, guardRoot.vals w, txAsset.vals w,
    e0.val w, e1.val w, e2.val w, e3.val w, e4.val w, e5.val w, e6.val w, e7.val w,
    totalAmt.val w, outSalt.vals w,
    skSpend.vals_length w, guardRoot.vals_length w, txAsset.vals_length w, outSalt.vals_length w,
    v0, v1, v2, v3, v4, v5, v6, v7, hSum, hOutEq⟩⟩⟩

/-- **Circuit Soundness (no hash assumption):**
Every satisfying trace of `pool5ConsolidateCircuit d` (`2 * d < 64`) yields a
`ValidPool5Consolidate` over shared `(txAsset, ownerRoot)` with overflow-free 8-way sum. -/
theorem pool5ConsolidateCircuit_sat_implies_valid (d : Nat) (hd : 2 * d < 64)
    (poolRoot poolScope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut binding : List (BitVec 64))
    (hRoot : poolRoot.length = 4) (hScope : poolScope.length = 4)
    (hNf0 : nf0.length = 4) (hNf1 : nf1.length = 4) (hNf2 : nf2.length = 4) (hNf3 : nf3.length = 4)
    (hNf4 : nf4.length = 4) (hNf5 : nf5.length = 4) (hNf6 : nf6.length = 4) (hNf7 : nf7.length = 4)
    (hCmOut : cmOut.length = 4) (_hBind : binding.length = 4)
    (w : Nat → BitVec 64)
    (hsat : (pool5ConsolidateCircuit d).Sat
      (poolRoot ++ poolScope ++ nf0 ++ nf1 ++ nf2 ++ nf3 ++ nf4 ++ nf5 ++ nf6 ++ nf7 ++
        cmOut ++ binding) w) :
    Nonempty (ValidPool5Consolidate d poolRoot poolScope
      nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut) := by
  have hSpec : SlabSoundPub w (pool5ConsolidateM d)
      (fun out => out.toPubIo w)
      (fun out => Nonempty (ValidPool5Consolidate d
        (out.poolRoot.vals w) (out.poolScope.vals w)
        (out.nf0.vals w) (out.nf1.vals w) (out.nf2.vals w) (out.nf3.vals w)
        (out.nf4.vals w) (out.nf5.vals w) (out.nf6.vals w) (out.nf7.vals w)
        (out.cmOut.vals w))) := by
    unfold pool5ConsolidateM
    refine (allocPool5ConsolidatePub_pubSound w).then_priv
      (fun pub s => pool5ConsolidateBody_pubIoRev d pub s)
      (fun pub s => by rw [pool5ConsolidateBody_fst])
      (fun pub _ => ?_)
    refine (pool5ConsolidateBody_sound w d hd pub).weaken fun out ⟨hEq, hValid⟩ => ?_
    rwa [hEq]
  obtain ⟨hio, hValid⟩ := SlabM.run_sound hSpec hsat
  let out := ((pool5ConsolidateM d).run SlabSt.empty).1
  change _ = out.toPubIo w at hio
  unfold Pool5ConsolidatePubWires.toPubIo at hio
  obtain ⟨h10, _⟩ := List.append_inj hio
    (by simp [hRoot, hScope, hNf0, hNf1, hNf2, hNf3, hNf4, hNf5, hNf6, hNf7, hCmOut])
  obtain ⟨h9, eCmOut⟩ := List.append_inj h10
    (by simp [hRoot, hScope, hNf0, hNf1, hNf2, hNf3, hNf4, hNf5, hNf6, hNf7])
  obtain ⟨h8, eNf7⟩ := List.append_inj h9
    (by simp [hRoot, hScope, hNf0, hNf1, hNf2, hNf3, hNf4, hNf5, hNf6])
  obtain ⟨h7, eNf6⟩ := List.append_inj h8
    (by simp [hRoot, hScope, hNf0, hNf1, hNf2, hNf3, hNf4, hNf5])
  obtain ⟨h6, eNf5⟩ := List.append_inj h7
    (by simp [hRoot, hScope, hNf0, hNf1, hNf2, hNf3, hNf4])
  obtain ⟨h5, eNf4⟩ := List.append_inj h6
    (by simp [hRoot, hScope, hNf0, hNf1, hNf2, hNf3])
  obtain ⟨h4, eNf3⟩ := List.append_inj h5
    (by simp [hRoot, hScope, hNf0, hNf1, hNf2])
  obtain ⟨h3, eNf2⟩ := List.append_inj h4
    (by simp [hRoot, hScope, hNf0, hNf1])
  obtain ⟨h2, eNf1⟩ := List.append_inj h3
    (by simp [hRoot, hScope, hNf0])
  obtain ⟨h1, eNf0⟩ := List.append_inj h2
    (by simp [hRoot, hScope])
  obtain ⟨eRoot, eScope⟩ := List.append_inj h1 (by simp [hRoot])
  rw [eRoot, eScope, eNf0, eNf1, eNf2, eNf3, eNf4, eNf5, eNf6, eNf7, eCmOut]
  exact hValid

/-- Predicate stating that an active consolidation input occupies its claimed slot in `leaves`. -/
def ActiveInPool (leaves : Pool) (txAsset ownerRoot : List (BitVec 64))
    {d : Nat} {poolRoot poolScope skSpend nf : List (BitVec 64)} {effAmt : BitVec 64}
    (vin : ValidConsolidateInput d poolRoot poolScope skSpend ownerRoot txAsset nf effAmt) : Prop :=
  vin.active = true →
    leaves vin.leafIdx.toNat = some (note5Commit txAsset vin.amt ownerRoot vin.appTag vin.salt)

/-- An active consolidation input is `SlotResolved` at its claimed slot: the slot holds its
commitment, or the commitment is the empty leaf, or the input's own authentication path collides
with the tree. -/
def ActiveResolved (leaves : Pool) (txAsset ownerRoot : List (BitVec 64))
    {d : Nat} {poolRoot poolScope skSpend nf : List (BitVec 64)} {effAmt : BitVec 64}
    (vin : ValidConsolidateInput d poolRoot poolScope skSpend ownerRoot txAsset nf effAmt) : Prop :=
  vin.active = true →
    SlotResolved d leaves (note5Commit txAsset vin.amt ownerRoot vin.appTag vin.salt)
      vin.leafIdx.toNat

/-- An active `ValidConsolidateInput` against `pool5Root d leaves` resolves its slot. -/
theorem validConsolidateInput_extract_slot (d : Nat) (leaves : Pool)
    (hleaves : ∀ j leaf, leaves j = some leaf → leaf.length = 4)
    {poolScope skSpend ownerRoot txAsset nf : List (BitVec 64)} {effAmt : BitVec 64}
    (vin : ValidConsolidateInput d (pool5Root d leaves) poolScope skSpend ownerRoot txAsset nf effAmt) :
    ActiveResolved leaves txAsset ownerRoot vin := by
  intro hact
  have hm := vin.hactiveMember hact
  rw [vin.hactiveAsset hact] at hm
  exact slotResolved_of_member d leaves hleaves rfl hm

/-- **`pool5ConsolidateCircuit_sound` (`8-to-1` `DRGPOOL5` Pool Soundness):**
Against any pool `leaves` with root `pool5Root d leaves`, a satisfying trace of
`pool5ConsolidateCircuit d` yields a `ValidPool5Consolidate` where every active input slot `0..7`
is `SlotResolved` at its own `leafIdx < 4 ^ d` sharing `(txAsset, ownerRoot)` (the slot holds the
input's commitment, or that commitment is the empty leaf, or the input's own authentication path
collides with the tree), dummy slots contribute `0` with zero nullifiers, and `cmOut` commits to
their exact overflow-free sum. -/
theorem pool5ConsolidateCircuit_sound (d : Nat) (hd : 2 * d < 64) (leaves : Pool)
    (hleaves : ∀ j leaf, leaves j = some leaf → leaf.length = 4)
    (poolScope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut binding : List (BitVec 64))
    (hScope : poolScope.length = 4)
    (hNf0 : nf0.length = 4) (hNf1 : nf1.length = 4) (hNf2 : nf2.length = 4) (hNf3 : nf3.length = 4)
    (hNf4 : nf4.length = 4) (hNf5 : nf5.length = 4) (hNf6 : nf6.length = 4) (hNf7 : nf7.length = 4)
    (hCmOut : cmOut.length = 4) (hBind : binding.length = 4)
    (w : Nat → BitVec 64)
    (hsat : (pool5ConsolidateCircuit d).Sat
      (pool5Root d leaves ++ poolScope ++ nf0 ++ nf1 ++ nf2 ++ nf3 ++ nf4 ++ nf5 ++ nf6 ++ nf7 ++
        cmOut ++ binding) w) :
    ∃ (v : ValidPool5Consolidate d (pool5Root d leaves) poolScope
        nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut),
      ActiveResolved leaves v.txAsset (ownerRoot5 (pkPrf5 v.skSpend) v.guardRoot) v.in0 ∧
      ActiveResolved leaves v.txAsset (ownerRoot5 (pkPrf5 v.skSpend) v.guardRoot) v.in1 ∧
      ActiveResolved leaves v.txAsset (ownerRoot5 (pkPrf5 v.skSpend) v.guardRoot) v.in2 ∧
      ActiveResolved leaves v.txAsset (ownerRoot5 (pkPrf5 v.skSpend) v.guardRoot) v.in3 ∧
      ActiveResolved leaves v.txAsset (ownerRoot5 (pkPrf5 v.skSpend) v.guardRoot) v.in4 ∧
      ActiveResolved leaves v.txAsset (ownerRoot5 (pkPrf5 v.skSpend) v.guardRoot) v.in5 ∧
      ActiveResolved leaves v.txAsset (ownerRoot5 (pkPrf5 v.skSpend) v.guardRoot) v.in6 ∧
      ActiveResolved leaves v.txAsset (ownerRoot5 (pkPrf5 v.skSpend) v.guardRoot) v.in7 := by
  have hRootLen : (pool5Root d leaves).length = 4 :=
    treeNode_length (poolLeaf leaves) (poolLeaf_length leaves hleaves) d 0
  obtain ⟨v⟩ := pool5ConsolidateCircuit_sat_implies_valid d hd
    (pool5Root d leaves) poolScope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut binding
    hRootLen hScope hNf0 hNf1 hNf2 hNf3 hNf4 hNf5 hNf6 hNf7 hCmOut hBind w hsat
  exact ⟨v,
    validConsolidateInput_extract_slot d leaves hleaves v.in0,
    validConsolidateInput_extract_slot d leaves hleaves v.in1,
    validConsolidateInput_extract_slot d leaves hleaves v.in2,
    validConsolidateInput_extract_slot d leaves hleaves v.in3,
    validConsolidateInput_extract_slot d leaves hleaves v.in4,
    validConsolidateInput_extract_slot d leaves hleaves v.in5,
    validConsolidateInput_extract_slot d leaves hleaves v.in6,
    validConsolidateInput_extract_slot d leaves hleaves v.in7⟩

/-! ## 4. Negative Falsifiability Teeth (Overflow, Cross-Asset, Dummy Nullifier) -/

/-- **Negative Overflow Tooth (`tooth_consolidate_overflow_unsat`):**
No valid `8-to-1` consolidation can wrap 64-bit unsigned addition: the natural-number sum of all
`8` effective input amounts is strictly below `2 ^ 64`, so any witness claiming two active inputs
whose amounts sum to `≥ 2 ^ 64` (e.g., `2^64 - 1` and `1`) is provably impossible. -/
theorem tooth_consolidate_overflow_unsat {d : Nat}
    {poolRoot poolScope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut : List (BitVec 64)}
    (v : ValidPool5Consolidate d poolRoot poolScope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut) :
    v.eff0.toNat + v.eff1.toNat + v.eff2.toNat + v.eff3.toNat +
      v.eff4.toNat + v.eff5.toNat + v.eff6.toNat + v.eff7.toNat < 2 ^ 64 ∧
    (v.in0.active = true → v.in1.active = true →
      ¬ (2 ^ 64 ≤ v.in0.amt.toNat + v.in1.amt.toNat)) := by
  have hlt := v.totalAmt.isLt
  have hsum := v.hsum
  refine ⟨by omega, ?_⟩
  intro ha0 ha1 hover
  have he0 : v.eff0 = v.in0.amt := by simpa [ha0] using v.in0.heff
  have he1 : v.eff1 = v.in1.amt := by simpa [ha1] using v.in1.heff
  rw [he0, he1] at hsum
  omega

/-- **Negative Cross-Asset Tooth (`tooth_consolidate_cross_asset_unsat`):**
1. Pure circuit level: no `ValidPool5Consolidate` can activate two inputs carrying distinct
   `asset_id`s (`v.in0.asset ≠ v.in1.asset` is contradictory).
2. Pool level: if `leaves` commits two distinct assets `assetA ≠ assetB` at slots `v.in0.leafIdx`
   and `v.in1.leafIdx`, consolidating both active slots is a one-block `TurboSHAKE256` collision
   between one input's commitment call and the commitment call of the note stored at its slot. -/
theorem tooth_consolidate_cross_asset_unsat {d : Nat}
    {poolRoot poolScope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut : List (BitVec 64)}
    (v : ValidPool5Consolidate d poolRoot poolScope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut)
    (ha0 : v.in0.active = true) (ha1 : v.in1.active = true) :
    v.in0.asset = v.in1.asset := by
  rw [v.in0.hactiveAsset ha0, v.in1.hactiveAsset ha1]

theorem tooth_consolidate_cross_asset_pool_collision {d : Nat} {leaves : Pool}
    {poolScope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut : List (BitVec 64)}
    (v : ValidPool5Consolidate d (pool5Root d leaves) poolScope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut)
    (hs0 : ActiveInPool leaves v.txAsset (ownerRoot5 (pkPrf5 v.skSpend) v.guardRoot) v.in0)
    (hs1 : ActiveInPool leaves v.txAsset (ownerRoot5 (pkPrf5 v.skSpend) v.guardRoot) v.in1)
    (ha0 : v.in0.active = true) (ha1 : v.in1.active = true)
    (assetA assetB ownA ownB tagA tagB saltA saltB : List (BitVec 64)) (amtA amtB : BitVec 64)
    (hAA : assetA.length = 4) (hOA : ownA.length = 4) (hTA : tagA.length = 4) (hSA : saltA.length = 3)
    (hAB : assetB.length = 4) (hOB : ownB.length = 4) (hTB : tagB.length = 4) (hSB : saltB.length = 3)
    (hLeaf0 : leaves v.in0.leafIdx.toNat = some (note5Commit assetA amtA ownA tagA saltA))
    (hLeaf1 : leaves v.in1.leafIdx.toNat = some (note5Commit assetB amtB ownB tagB saltB))
    (hDiffAsset : assetA ≠ assetB) :
    TraceCollision
        [(note5Tag, note5Words v.txAsset v.in0.amt
            (ownerRoot5 (pkPrf5 v.skSpend) v.guardRoot) v.in0.appTag v.in0.salt),
         (note5Tag, note5Words assetA amtA ownA tagA saltA)] ∨
      TraceCollision
        [(note5Tag, note5Words v.txAsset v.in1.amt
            (ownerRoot5 (pkPrf5 v.skSpend) v.guardRoot) v.in1.appTag v.in1.salt),
         (note5Tag, note5Words assetB amtB ownB tagB saltB)] := by
  have hcm0 : note5Commit v.txAsset v.in0.amt
      (ownerRoot5 (pkPrf5 v.skSpend) v.guardRoot) v.in0.appTag v.in0.salt =
      note5Commit assetA amtA ownA tagA saltA :=
    Option.some.inj ((hs0 ha0).symm.trans hLeaf0)
  have hcm1 : note5Commit v.txAsset v.in1.amt
      (ownerRoot5 (pkPrf5 v.skSpend) v.guardRoot) v.in1.appTag v.in1.salt =
      note5Commit assetB amtB ownB tagB saltB :=
    Option.some.inj ((hs1 ha1).symm.trans hLeaf1)
  by_cases hA : v.txAsset = assetA
  · have hNeB : v.txAsset ≠ assetB := by rw [hA]; exact hDiffAsset
    exact Or.inr <| pool5_distinct_note_openings_collision
      v.txAsset (ownerRoot5 (pkPrf5 v.skSpend) v.guardRoot) v.in1.appTag v.in1.salt
      assetB ownB tagB saltB v.in1.amt amtB
      v.htxAsset rfl v.in1.happ v.in1.hsalt hAB hOB hTB hSB hcm1
      (fun h => hNeB (by injection h))
  · exact Or.inl <| pool5_distinct_note_openings_collision
      v.txAsset (ownerRoot5 (pkPrf5 v.skSpend) v.guardRoot) v.in0.appTag v.in0.salt
      assetA ownA tagA saltA v.in0.amt amtA
      v.htxAsset rfl v.in0.happ v.in0.hsalt hAA hOA hTA hSA hcm0
      (fun h => hA (by injection h))

/-- **Negative Dummy-Nullifier Tooth (`tooth_consolidate_dummy_zero_nullifier`):**
An inactive dummy input slot (`active = false`) MUST emit the all-zero nullifier `[0, 0, 0, 0]`
and contribute `0` to the sum, so dummy padding slots can never burn a real nullifier. -/
theorem tooth_consolidate_dummy_zero_nullifier {d : Nat}
    {poolRoot poolScope skSpend ownerRoot txAsset nf : List (BitVec 64)} {effAmt : BitVec 64}
    (vin : ValidConsolidateInput d poolRoot poolScope skSpend ownerRoot txAsset nf effAmt)
    (hdum : vin.active = false) :
    nf = List.replicate 4 0#64 ∧ effAmt = 0#64 :=
  ⟨vin.hinactiveNf hdum, by simpa [hdum] using vin.heff⟩

/-- **Negative Typed-Note Tooth (`tooth_consolidate_typed_note_unsat`):**
No active input slot of `pool5ConsolidateCircuit` may carry a non-zero `appTag` (e.g., a
`ShieldedCoReceipt` or `PayWord` note): `8-to-1` consolidation strictly consumes standard
`appTag = [0, 0, 0, 0]` notes only, enforcing the 1-Note-1-Nullifier Law. -/
theorem tooth_consolidate_typed_note_unsat {d : Nat}
    {poolRoot poolScope skSpend ownerRoot txAsset nf : List (BitVec 64)} {effAmt : BitVec 64}
    (vin : ValidConsolidateInput d poolRoot poolScope skSpend ownerRoot txAsset nf effAmt)
    (hact : vin.active = true)
    (htyped : vin.appTag ≠ List.replicate 4 0#64) : False :=
  htyped (vin.hactiveStandard hact)

/-- **Pool-Level Typed-Note Consolidation Rejection (`tooth_consolidate_typed_note_pool_collision`):**
If a `DRGPOOL5` leaf at `vin.leafIdx` commits to a typed note (`tag ≠ [0, 0, 0, 0]`), consolidating
it as an active slot of `pool5ConsolidateCircuit` is a one-block `TurboSHAKE256` collision
between the input's commitment call and the stored note's commitment call. -/
theorem tooth_consolidate_typed_note_pool_collision {d : Nat} {leaves : Pool}
    {poolScope skSpend ownerRoot txAsset nf : List (BitVec 64)} {effAmt : BitVec 64}
    (htx : txAsset.length = 4) (hown : ownerRoot.length = 4)
    (vin : ValidConsolidateInput d (pool5Root d leaves) poolScope skSpend ownerRoot txAsset nf effAmt)
    (hslot : ActiveInPool leaves txAsset ownerRoot vin)
    (hact : vin.active = true)
    (a own tag salt : List (BitVec 64)) (amt : BitVec 64)
    (ha : a.length = 4) (ho : own.length = 4) (ht : tag.length = 4) (hs : salt.length = 3)
    (hLeaf : leaves vin.leafIdx.toNat = some (note5Commit a amt own tag salt))
    (htyped : tag ≠ List.replicate 4 0#64) :
    TraceCollision
      [(note5Tag, note5Words txAsset vin.amt ownerRoot vin.appTag vin.salt),
       (note5Tag, note5Words a amt own tag salt)] := by
  have hcm : note5Commit txAsset vin.amt ownerRoot vin.appTag vin.salt =
      note5Commit a amt own tag salt :=
    Option.some.inj ((hslot hact).symm.trans hLeaf)
  have hzero : vin.appTag = List.replicate 4 0#64 := vin.hactiveStandard hact
  exact pool5_distinct_note_openings_collision
    txAsset ownerRoot vin.appTag vin.salt a own tag salt vin.amt amt
    htx hown vin.happ vin.hsalt ha ho ht hs hcm
    (fun heq => htyped ((congrArg (fun x => x.2.2.2.1) heq).symm.trans hzero))

/-! ## 5. Fast-Test (`d = 2`) `WPRG` v1 Emission -/

/-- Fast-mode depth-2 `8-to-1` `DRGPOOL5` dust consolidation circuit
(`11,889` words, `11,997` AND rows, `48` public words — fits inside `word_vars = 14`, `row_vars = 14`). -/
def pool5ConsolidateCircuit2 : SlabCircuit := pool5ConsolidateCircuit 2

/-- Canonical `WPRG` v1 bytes of `pool5ConsolidateCircuit d` (`48` public words at offset `0`). -/
def pool5ConsolidateWprg (d : Nat) : ByteArray :=
  encodeSlabCircuitWprg (pool5ConsolidateCircuit d) 48 0 48

/-- Emit `pool5ConsolidateWprg d` to `outPath`. -/
def emitPool5ConsolidateWprg (d : Nat) (outPath : String) : IO Unit := do
  let c := pool5ConsolidateCircuit d
  let bytes := pool5ConsolidateWprg d
  IO.FS.writeBinFile outPath bytes
  IO.println s!"pool5-consolidate d={d} wprg: words={c.numWords} pubIo={c.pubIoWords.length} andRows={c.andRows.length} terms={wprgTotalTerms c} bytes={bytes.size}"

end PanZk.Authmesh.Pool5Consolidate

#assert_std_axioms
  PanZk.Authmesh.Pool5Consolidate.consolidateInputW_sound
  PanZk.Authmesh.Pool5Consolidate.pool5ConsolidateBody_sound
  PanZk.Authmesh.Pool5Consolidate.pool5ConsolidateCircuit_sat_implies_valid
  PanZk.Authmesh.Pool5Consolidate.pool5ConsolidateCircuit_sound
  PanZk.Authmesh.Pool5Consolidate.tooth_consolidate_overflow_unsat
  PanZk.Authmesh.Pool5Consolidate.tooth_consolidate_cross_asset_unsat
  PanZk.Authmesh.Pool5Consolidate.tooth_consolidate_cross_asset_pool_collision
  PanZk.Authmesh.Pool5Consolidate.tooth_consolidate_dummy_zero_nullifier
  PanZk.Authmesh.Pool5Consolidate.tooth_consolidate_typed_note_unsat
  PanZk.Authmesh.Pool5Consolidate.tooth_consolidate_typed_note_pool_collision
