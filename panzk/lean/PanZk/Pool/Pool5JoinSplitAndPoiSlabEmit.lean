import Dsig.Compiler.SlabDsl
import PanZk.Pool.Pool5SpendSlabEmit
import PanZk.Pool.CoReceiptFillSlabEmit
import PanZk.Pool.Pool5ConsolidateSlabEmit
import PanZk.Authmesh.UniformBlindVcSlabEmit
import PanZk.Keccak.KeccakChunkBank

/-!
# Law #1 `DRGPOOL5` `2-in / 2-out` Gasless JoinSplit + Zero-Wait Association-Set PoI + Scoped `vk_audit`

The specifications, the `SlabM` circuits, their `WPRG` v1 and `SLBC` v2 (`UniformRowBlock` Keccak
bank) emitters, their soundness proofs and teeth, for three parts of the shielded pool:

1. **Gasless `2-in / 2-out` `Pool5JoinSplit` (`pool5JoinSplitCircuit d`, flat `WPRG` v1, and
   `pool5JoinSplitBankedCircuit d stride counts`, `SLBC` v2 with a `KeccakChunkBank`; one body,
   one statement `ValidPool5JoinSplit`):**
   * Consumes **2** shielded `135 B` `DRGPOOL5` inputs (`in0`, `in1`). Either slot may be a
     zero-value dummy note (`isDummy = allOnes → amt = 0`) that STILL derives a fresh
     `111 B` `note5Nullifier` from a random salt while skipping Merkle-root membership, keeping
     1-note and 2-note spends indistinguishable on the wire. A dummy's leaf index has bit `63`
     set, so its nullifier is that of no tree slot (`pool5_dummy_nullifier_collision`).
   * Enforces the 1-Note-1-Nullifier Law (`appTag = [0, 0, 0, 0]` on every real input),
     strictly distinct input nullifiers (`nf0 ≠ nf1`), and overflow-free 64-bit natural-number
     conservation:
     `inVal0 + inVal1 = outNoteVal0 + outNoteVal1 + publicWithdrawAmount + relayerFee < 2 ^ 64`.
   * Deterministically binds `(recipient, relayer, relayerFee, publicWithdrawAmount,
     targetChainScope, memoHash)` in-circuit into `relayerRecipientBinding`, preventing untrusted
     gas relayers from redirecting funds, stealing fees, replaying across chains, or inflating
     `relayerFee`.
   * Allows arbitrary `outAppTag0` on `outNote0` (enabling atomic merge + relayer fee + shielded
     change in `outNote1` + typed `ShieldedCoReceipt` / `PayWord` note creation in `outNote0` in
     one proof) while enforcing `outAppTag1 = [0, 0, 0, 0]` on standard change `outNote1`.
   * Emits salted `DRGLINK/BUS/v1` port commitments `(poiLinkCommit0, poiLinkCommit1)` binding
     `(cmIn_i, leafIdx_i, poolScope, dummyFlag_i)` for zero-wait Proof-of-Innocence composition.

2. **Zero-Wait Cryptographic Proof-of-Innocence (`pool5AssociationProofCircuit d`):**
   * Compact `SLBC` v2 circuit (`UniformRowBlock` Keccak bank of `3 + 2 * d` permutations)
     linking to `Pool5JoinSplit` via `DRGLINK/BUS/v1` (`poiLinkCommit`).
   * Supports venue/user-selected `modeMask ∈ {0 = CleanInclusion, 1 = BadGapExclusion, 2 = Both}`:
     - **Inclusion:** proves `assocCleanLeaf(depositLeafIdx, noteCm)` is a member of any chosen
       4-ary clean-deposits tree `cleanAssocRoot` without revealing `depositLeafIdx` or `noteCm`.
     - **Exclusion:** proves `assocGapLeaf(badGapLo, badGapHi)` is a member of a sorted-gap
       bad-deposits tree `badGapRoot` with strict containment
       `badGapLo < depositLeafIdx + 1 < badGapHi` (shifting by `+ 1` so leaf index `0` fits
       inside `(0, badGapHi)` cleanly).
     - Dummy JoinSplit slots (`dummyFlag = 1`, bound inside `poiLinkCommit`) pass cleanly without
       leaking whether a transaction spent 1 or 2 real notes.

3. **Scoped Read-Only FaceID-PRF Viewing Key (`vk_audit`):**
   * Formalizes domain separation between `"DRGPOOL5/VIEW-AUDIT/v1"` (`vk_audit`) and spend
     derivation (`"DRGPOOL5/SPEND-KEY/v1"` and `"DRGPOOL5/SPEND/v1"`), proving
     `tooth_viewing_key_cannot_derive_nullifier`: `vk_audit` carries zero spend or
     nullifier-derivation authority without a concrete two-query `TurboSHAKE256` collision.
-/

namespace PanZk.Pool.Pool5JoinSplitAndPoi

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabKeccak
open Dsig.Compiler.SlabDsl
open PanZk.Pool.PoolSpend
  (hash32Lo nodeTag poolDomain QuadStep StepWF pathRoot treeNode treeNode_length
   Pool poolLeaf poolLeaf_length SpongeQuery TraceCollision TraceCollision.pair emptyLeaf
   encodeSlabCircuitWprg wprgTotalTerms)
open PanZk.Pool.Pool5Spend
  (pk5Tag own5Tag note5Tag nf5Tag pool5Depth pkPrf5 ownerRoot5 note5Words note5Commit
   note5Nullifier QuadMemberAt pool5Root SlotResolved slotResolved_of_member four_pow_eq_two_pow
   pool5Note_msg_bytes pool5Nullifier_msg_bytes ownerRoot5_msg_bytes
   pool5_distinct_note_openings_collision assertLeafIdxW assertLeafIdxW_pubIoRev
   assertLeafIdxW_sound)
open PanZk.Pool.CoReceiptFill
  (busPortLinkTag turboShake1Block32_eq_hash32Lo StrictOneHot3 assertStrictOneHot3
   assertStrictOneHot3_pubIoRev assertStrictOneHot3_sound assertGatedEqConstW
   assertGatedEqConstW_pubIoRev assertGatedEqConstW_sound assertNonZeroVec4
   assertNonZeroVec4_pubIoRev assertNonZeroVec4_sound quadMerkleStepW
   quadMerkleStepW_pubIoRev quadMerkleClimbW_sound)
open PanZk.Pool.Pool5Consolidate
  (assertZeroWhenMaskAllOnesVec assertZeroWhenMaskAllOnesVec_pubIoRev
   assertZeroWhenMaskAllOnesVec_sound)
open PanZk.Pool.Pool5Spend.SlabAt
open PanZk.Authmesh.UniformBlindVc
  (keccakBankBlock keccakBankBlock_sat_slot allocKeccakBank allocKeccakBank_pubIoRev
   allocKeccakBank_sound absorbIntoSlotW absorbIntoSlotW_pubIoRev absorbIntoSlotW_sound
   quadMerkleStepSlotW quadMerkleStepSlotW_pubIoRev quadMerkleStepSlotW_adv quadMerkleClimbSlotW_sound)
open PanZk.Keccak.KeccakChunkBank
  (BankSlotOk bankBlocks bankBlocks_sat stdChunks stdChunks_cover stdChunks_capWords bankCapWords
   allocKeccakBankS absorbIntoBankSlotW absorbIntoBankSlotW_sound quadMerkleStepWithW
   quadMerkleStepWithW_pubIoRev quadMerkleClimbWithW_sound pow2Split pow2Split_sum)

set_option autoImplicit false

/-! ## 1. Domain Tags & Pure Cryptographic Specifications -/

/-- `"DRGJS5/ROUTE/v1"` (`15` bytes): `15 + 96 = 111 B ≤ 135 B` (1 `Keccak-p[1600,12]` block). -/
def jsRouteTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x4A, 0x53, 0x35, 0x2F, 0x52, 0x4F, 0x55, 0x54, 0x45, 0x2F, 0x76, 0x31]

/-- `"DRGJS5/BIND/v1"` (`14` bytes): `14 + 80 = 94 B ≤ 135 B` (1 `Keccak-p[1600,12]` block). -/
def jsBindTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x4A, 0x53, 0x35, 0x2F, 0x42, 0x49, 0x4E, 0x44, 0x2F, 0x76, 0x31]

/-- `"DRGPOI/CLN/v1"` (`13` bytes): `13 + 40 = 53 B ≤ 135 B` (1 block). -/
def poiCleanLeafTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x50, 0x4F, 0x49, 0x2F, 0x43, 0x4C, 0x4E, 0x2F, 0x76, 0x31]

/-- `"DRGPOI/GAP/v1"` (`13` bytes): `13 + 16 = 29 B ≤ 135 B` (1 block). -/
def poiGapLeafTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x50, 0x4F, 0x49, 0x2F, 0x47, 0x41, 0x50, 0x2F, 0x76, 0x31]

/-- `"DRGPOOL5/VIEW-AUDIT/v1"` (`22` bytes): `22 + 32 = 54 B ≤ 135 B` (1 block). -/
def viewAuditTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x50, 0x4F, 0x4F, 0x4C, 0x35, 0x2F,
   0x56, 0x49, 0x45, 0x57, 0x2D, 0x41, 0x55, 0x44, 0x49, 0x54, 0x2F, 0x76, 0x31]

/-- `"DRGPOOL5/SPEND-KEY/v1"` (`21` bytes): `21 + 32 = 53 B ≤ 135 B` (1 block). -/
def spendKeyTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x50, 0x4F, 0x4F, 0x4C, 0x35, 0x2F,
   0x53, 0x50, 0x45, 0x4E, 0x44, 0x2D, 0x4B, 0x45, 0x59, 0x2F, 0x76, 0x31]

/-- `"DRGPOOL5/SPEND/v1"` (`17` bytes): legacy spend-key tag (`17 + 32 = 49 B ≤ 135 B`). -/
def spendKeyV1Tag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x50, 0x4F, 0x4F, 0x4C, 0x35, 0x2F,
   0x53, 0x50, 0x45, 0x4E, 0x44, 0x2F, 0x76, 0x31]

/-- Canonical `DRGLINK/BUS/v1` schema identifier for `Pool5JoinSplit ↔ Pool5AssociationProof`. -/
def poiBusSchemaV1 : BitVec 64 := 0x504F493500000001#64

/-- Intermediate routing hash binding `(recipient, relayer, targetChainScope)` (`111 B`, 1 block). -/
def joinSplitRouteHash (recipient relayer targetChainScope : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo jsRouteTag (recipient ++ relayer ++ targetChainScope)

/-- Deterministic in-circuit gasless relayer + recipient + chain-scope + memo binding
(`94 B` outer block over `joinSplitRouteHash`). -/
def joinSplitBinding (recipient relayer : List (BitVec 64))
    (relayerFee publicWithdrawAmount : BitVec 64)
    (targetChainScope memoHash : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo jsBindTag
    (joinSplitRouteHash recipient relayer targetChainScope ++
      [relayerFee, publicWithdrawAmount] ++ memoHash)

/-- Canonical 10-word (`80 B`) `DRGLINK/BUS/v1` PoI link payload:
`noteCm (32 B) || depositLeafIdx (8 B) || poolScope (32 B) || dummyFlag (8 B)`. -/
def poiBusWords (noteCm : List (BitVec 64)) (depositLeafIdx : BitVec 64)
    (poolScope : List (BitVec 64)) (dummyFlag : BitVec 64) : List (BitVec 64) :=
  noteCm ++ [depositLeafIdx] ++ poolScope ++ [dummyFlag]

/-- Salted `134 B` 1-block `DRGLINK/BUS/v1` commitment linking `Pool5JoinSplit` to
`Pool5AssociationProof`. -/
def poiBusCommit (busSchema : BitVec 64) (noteCm : List (BitVec 64))
    (depositLeafIdx : BitVec 64) (poolScope : List (BitVec 64))
    (dummyFlag : BitVec 64) (busSalt : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo busPortLinkTag
    ([busSchema] ++ poiBusWords noteCm depositLeafIdx poolScope dummyFlag ++ busSalt)

/-- Clean-deposits association-set leaf (`53 B`, 1 block). -/
def assocCleanLeaf (depositLeafIdx : BitVec 64) (noteCm : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo poiCleanLeafTag ([depositLeafIdx] ++ noteCm)

/-- Sorted-gap bad-deposits tree leaf (`29 B`, 1 block), representing open interval `(lo, hi)`
over shifted deposit keys `depositLeafIdx + 1`. -/
def assocGapLeaf (badGapLo badGapHi : BitVec 64) : List (BitVec 64) :=
  hash32Lo poiGapLeafTag [badGapLo, badGapHi]

/-- Domain-separated read-only audit viewing key derived from the FaceID WebAuthn PRF root. -/
def vkAuditFromPrf (sPrf : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo viewAuditTag sPrf

/-- Domain-separated spend key derived from the FaceID WebAuthn PRF root (`DRGPOOL5/SPEND-KEY/v1`). -/
def skSpendFromPrf (sPrf : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo spendKeyTag sPrf

/-- Legacy spend key derived from the FaceID WebAuthn PRF root (`DRGPOOL5/SPEND/v1`). -/
def skSpendV1FromPrf (sPrf : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo spendKeyV1Tag sPrf

theorem joinSplitRouteHash_msg_bytes (recipient relayer targetChainScope : List (BitVec 64))
    (hr : recipient.length = 4) (hl : relayer.length = 4) (hc : targetChainScope.length = 4) :
    jsRouteTag.length + 8 * (recipient ++ relayer ++ targetChainScope).length = 111 := by
  have htag : jsRouteTag.length = 15 := rfl
  simp only [List.length_append]
  omega

theorem joinSplitBinding_msg_bytes (routeHash memoHash : List (BitVec 64))
    (relayerFee publicWithdrawAmount : BitVec 64)
    (hroute : routeHash.length = 4) (hmemo : memoHash.length = 4) :
    jsBindTag.length + 8 * (routeHash ++ [relayerFee, publicWithdrawAmount] ++ memoHash).length = 94 := by
  have htag : jsBindTag.length = 14 := rfl
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem poiBusCommit_msg_bytes (busSchema depositLeafIdx dummyFlag : BitVec 64)
    (noteCm poolScope busSalt : List (BitVec 64))
    (hcm : noteCm.length = 4) (hsc : poolScope.length = 4) (hsalt : busSalt.length = 4) :
    busPortLinkTag.length +
      8 * ([busSchema] ++ poiBusWords noteCm depositLeafIdx poolScope dummyFlag ++ busSalt).length = 134 := by
  have htag : busPortLinkTag.length = 14 := rfl
  simp only [poiBusWords, List.length_append, List.length_cons, List.length_nil]
  omega

theorem assocCleanLeaf_msg_bytes (depositLeafIdx : BitVec 64) (noteCm : List (BitVec 64))
    (hcm : noteCm.length = 4) :
    poiCleanLeafTag.length + 8 * ([depositLeafIdx] ++ noteCm).length = 53 := by
  have htag : poiCleanLeafTag.length = 13 := rfl
  simp only [List.length_append, List.length_singleton]
  omega

theorem assocGapLeaf_msg_bytes (badGapLo badGapHi : BitVec 64) :
    poiGapLeafTag.length + 8 * ([badGapLo, badGapHi] : List (BitVec 64)).length = 29 := rfl

/-! ## 2. Local `SlabM` Helpers (`assertZeroWhenMaskAllOnesW`, `assertNeqVec4`, `assertGatedLtW`) -/

/-- Mask-gated zero word: when `mask = allOnes`, forces `x = 0#64`. -/
def assertZeroWhenMaskAllOnesW (mask x : WWord) : SlabM Unit :=
  emitRow ⟨mask.lin, x.lin, SlabLin.zero⟩

@[simp] theorem assertZeroWhenMaskAllOnesW_pubIoRev (mask x : WWord) (s : SlabSt) :
    ((assertZeroWhenMaskAllOnesW mask x).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertZeroWhenMaskAllOnesW_sound (w : Nat → BitVec 64) (mask x : WWord) :
    SlabSound w (assertZeroWhenMaskAllOnesW mask x)
      (fun _ => mask.val w = BitVec.allOnes 64 → x.val w = 0#64) := by
  refine (emitRow_sound w _).weaken fun _ h hm => ?_
  rw [andZero_sat_iff, WWord.eval_lin, WWord.eval_lin, hm, BitVec.allOnes_and] at h
  exact h

/-- Constrain two 4-word vectors to be distinct (`a.vals w ≠ b.vals w`). -/
def assertNeqVec4 (a b : WVec 4) : SlabM Unit := do
  let diff ← allocPrivVec 4
  emitRows (((a.words.zip b.words).zip diff.words).map fun ((aw, bw), dw) =>
    SlabAndRow.eqLin dw.lin (aw.lin.xor bw.lin))
  assertNonZeroVec4 diff

@[simp] theorem assertNeqVec4_pubIoRev (a b : WVec 4) (s : SlabSt) :
    ((assertNeqVec4 a b).run s).2.pubIoRev = s.pubIoRev := by
  simp [assertNeqVec4]

theorem assertNeqVec4_sound (w : Nat → BitVec 64) (a b : WVec 4) :
    SlabSound w (assertNeqVec4 a b) (fun _ => a.vals w ≠ b.vals w) := by
  unfold assertNeqVec4
  apply (allocPrivVec_sound w 4).step; intro diff _
  apply (emitRows_sound w _).step; intro _ hxor
  refine (assertNonZeroVec4_sound w diff).weaken fun _ hnz hab => ?_
  rcases a with ⟨aws, ha⟩
  rcases b with ⟨bws, hb⟩
  rcases diff with ⟨dws, hd⟩
  rcases aws with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> try cases ha
  rcases bws with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> try cases hb
  rcases dws with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | _⟩⟩⟩⟩ <;> try cases hd
  simp only [WVec.vals, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hab
  obtain ⟨e0, e1, e2, e3⟩ := hab
  simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hxor
  obtain ⟨h0, h1, h2, h3⟩ := hxor
  rw [eqLin_sat_iff, eval_xor, WWord.eval_lin, WWord.eval_lin, WWord.eval_lin, e0, BitVec.xor_self] at h0
  rw [eqLin_sat_iff, eval_xor, WWord.eval_lin, WWord.eval_lin, WWord.eval_lin, e1, BitVec.xor_self] at h1
  rw [eqLin_sat_iff, eval_xor, WWord.eval_lin, WWord.eval_lin, WWord.eval_lin, e2, BitVec.xor_self] at h2
  rw [eqLin_sat_iff, eval_xor, WWord.eval_lin, WWord.eval_lin, WWord.eval_lin, e3, BitVec.xor_self] at h3
  apply hnz
  simp only [WVec.vals, List.map_cons, List.map_nil, List.replicate_succ, List.replicate_zero,
    h0, h1, h2, h3]

/-- Mask-gated strict `<`: when `mask = allOnes`, enforces `(a.val w).toNat < (b.val w).toNat`
(1 carry word, 2 AND rows). -/
def assertGatedLtW (mask a b : WWord) : SlabM Unit := do
  let c ← allocPrivWord
  emitRows [carryRow a.lin b.lin.not (SlabLin.const 1#64) c.idx,
            topBitRow (.sel mask.idx) c.idx 0#64]

@[simp] theorem assertGatedLtW_pubIoRev (mask a b : WWord) (s : SlabSt) :
    ((assertGatedLtW mask a b).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertGatedLtW_sound (w : Nat → BitVec 64) (mask a b : WWord) :
    SlabSound w (assertGatedLtW mask a b)
      (fun _ => mask.val w = BitVec.allOnes 64 → (a.val w).toNat < (b.val w).toNat) := by
  unfold assertGatedLtW
  apply (allocPrivWord_sound w).step; intro c _
  refine (emitRows_sound w _).weaken fun _ h hm => ?_
  have hAtom := Atom.compile_sound (.sel mask.idx) c.idx (.lt (.word a.idx) (.word b.idx)) [] w h
    (by simp [Atom.compile]) hm
  simpa [Atom.Holds, Op.val, Op.lin, eval_word, WWord.val] using hAtom

/-! ## 3. Law #1 `2-in / 2-out` Gasless `Pool5JoinSplit` (`pool5JoinSplitCircuit`)

One body (`pool5JoinSplitBody H d`) builds both JoinSplit circuits. It is generic over its hash
back end `H : JsHash`, which computes the body's `jsKeccakSlots d = 14 + 2 d` one-block
`TurboSHAKE256` calls:

* `jsFlatHash` emits every call inline (325 words, 325 rows): `pool5JoinSplitCircuit d`, the
  `WPRG` v1 circuit. `lake exe pool5-emit` writes its bytes, which
  `dreggference-wire` ships as `pool5_joinsplit_d*.wprg.gz`.
* `jsBankHash base stride` absorbs call `slot` into bank slot `base + slot * stride`, whose chi
  rows live in `KeccakChunkBank` blocks: `pool5JoinSplitBankedCircuit d stride counts`, the
  `SLBC` v2 circuit the Solana `SLIR` verifier lowers.

Slot layout: input `i ∈ {0, 1}` uses slots `i * (5 + d) + (0: pkPrf, 1: ownerRoot, 2: cmIn,
3: nf, 4: poiLink, 5 + t: Merkle step t)`; then `cmOut0`, `cmOut1`, `routeHash`, `binding`. -/

/-- Where a JoinSplit body computes its one-block `TurboSHAKE256` calls: call number `slot` is
`hash slot pfx msg`. -/
structure JsHash where
  hash : Nat → {n : Nat} → List UInt8 → WVec n → SlabM (WVec 4)
  hash_pubIoRev : ∀ (slot : Nat) {n : Nat} (pfx : List UInt8) (msg : WVec n) (s : SlabSt),
    ((hash slot pfx msg).run s).2.pubIoRev = s.pubIoRev

/-- `H` computes every call `slot < slots` of a message of at most 135 bytes. -/
def JsHash.Sound (H : JsHash) (w : Nat → BitVec 64) (slots : Nat) : Prop :=
  ∀ slot, slot < slots → ∀ {n : Nat} (pfx : List UInt8) (msg : WVec n),
    pfx.length + 8 * n ≤ 135 →
    SlabSound w (H.hash slot pfx msg)
      (fun out => out.vals w = turboShake1Block32 pfx (msg.vals w) poolDomain)

/-- Inline back end: each call allocates and constrains its own 325-word permutation. -/
def jsFlatHash : JsHash where
  hash := fun _ {_} pfx msg => turboShake1BlockW pfx msg poolDomain
  hash_pubIoRev := fun _ {_} _ _ _ => rfl

theorem jsFlatHash_sound (w : Nat → BitVec 64) (slots : Nat) : jsFlatHash.Sound w slots :=
  fun _ _ {_} pfx msg _ => turboShake1BlockW_sound w pfx msg poolDomain

/-- Bank back end: call `slot` absorbs into the bank slot at `base + slot * stride`. -/
def jsBankHash (base stride : Nat) : JsHash where
  hash := fun slot {_} pfx msg => absorbIntoBankSlotW (base + slot * stride) pfx msg poolDomain
  hash_pubIoRev := fun _ {_} _ _ _ => rfl

theorem jsBankHash_sound (w : Nat → BitVec 64) (base stride slots : Nat)
    (hbank : ∀ idx, idx < slots → BankSlotOk w bankCapWords (base + idx * stride)) :
    (jsBankHash base stride).Sound w slots :=
  fun slot hslot {_} pfx msg hlen =>
    absorbIntoBankSlotW_sound w _ pfx msg poolDomain hlen (hbank slot hslot)

/-- One-block `TurboSHAKE256` calls of `pool5JoinSplitBody d`. -/
def jsKeccakSlots (d : Nat) : Nat := 2 * (5 + d) + 4

/-- Public statement handles of `pool5JoinSplitCircuit` (`42` `u64` words):
`poolRoot(4) || poolScope(4) || nf0(4) || nf1(4) || cmOut0(4) || cmOut1(4) || pubAsset(4) ||
 publicWithdrawAmount(1) || relayerFee(1) || relayerRecipientBinding(4) ||
 poiLinkCommit0(4) || poiLinkCommit1(4)`. -/
structure Pool5JoinSplitPubWires where
  poolRoot                : WVec 4
  poolScope               : WVec 4
  nf0                     : WVec 4
  nf1                     : WVec 4
  cmOut0                  : WVec 4
  cmOut1                  : WVec 4
  pubAsset                : WVec 4
  publicWithdrawAmount    : WWord
  relayerFee              : WWord
  relayerRecipientBinding : WVec 4
  poiLinkCommit0          : WVec 4
  poiLinkCommit1          : WVec 4

/-- Canonical `42`-word public statement encoding for `pool5JoinSplitCircuit`. -/
def mkJoinSplitPubIo (poolRoot poolScope nf0 nf1 cmOut0 cmOut1 pubAsset : List (BitVec 64))
    (publicWithdrawAmount relayerFee : BitVec 64)
    (relayerRecipientBinding poiLinkCommit0 poiLinkCommit1 : List (BitVec 64)) : List (BitVec 64) :=
  poolRoot ++ poolScope ++ nf0 ++ nf1 ++ cmOut0 ++ cmOut1 ++ pubAsset ++
    [publicWithdrawAmount, relayerFee] ++
    relayerRecipientBinding ++ poiLinkCommit0 ++ poiLinkCommit1

def Pool5JoinSplitPubWires.toPubIo (p : Pool5JoinSplitPubWires) (w : Nat → BitVec 64) :
    List (BitVec 64) :=
  mkJoinSplitPubIo (p.poolRoot.vals w) (p.poolScope.vals w) (p.nf0.vals w) (p.nf1.vals w)
    (p.cmOut0.vals w) (p.cmOut1.vals w) (p.pubAsset.vals w)
    (p.publicWithdrawAmount.val w) (p.relayerFee.val w)
    (p.relayerRecipientBinding.vals w) (p.poiLinkCommit0.vals w) (p.poiLinkCommit1.vals w)

/-- Decoded validity witness of one input slot of `pool5JoinSplitCircuit`. -/
structure ValidJoinSplitInput (d : Nat)
    (poolRoot poolScope txAsset nf poiLinkCommit : List (BitVec 64))
    (inVal : BitVec 64) : Type where
  isDummy       : Bool
  skSpend       : List (BitVec 64)
  guardRoot     : List (BitVec 64)
  asset         : List (BitVec 64)
  appTag        : List (BitVec 64)
  salt          : List (BitVec 64)
  leafIdx       : BitVec 64
  busSalt       : List (BitVec 64)
  hsk           : skSpend.length = 4
  hguard        : guardRoot.length = 4
  hasset        : asset.length = 4
  happ          : appTag.length = 4
  hsalt         : salt.length = 3
  hbusSalt      : busSalt.length = 4
  hleafBnd      : isDummy = false → leafIdx.toNat < 4 ^ d
  hdummyIdx     : isDummy = true → 2 ^ 63 ≤ leafIdx.toNat
  hdummyZero    : isDummy = true → inVal = 0#64
  hrealAsset    : isDummy = false → asset = txAsset
  hrealStandard : isDummy = false → appTag = List.replicate 4 0#64
  hnf           : nf = note5Nullifier skSpend
    (note5Commit asset inVal (ownerRoot5 (pkPrf5 skSpend) guardRoot) appTag salt)
    leafIdx poolScope
  hpoiLink      : poiLinkCommit = poiBusCommit poiBusSchemaV1
    (note5Commit asset inVal (ownerRoot5 (pkPrf5 skSpend) guardRoot) appTag salt)
    leafIdx poolScope (if isDummy then 1#64 else 0#64) busSalt
  hrealMember   : isDummy = false →
    QuadMemberAt d poolRoot
      (note5Commit asset inVal (ownerRoot5 (pkPrf5 skSpend) guardRoot) appTag salt)
      leafIdx.toNat

/-- Input opening `v` (value `inVal`) is the trace's own words from gadget base `b`, in the order
`joinSplitInputW` allocates them: the dummy flag is word `b` (`b + 1` its low bit, `b + 2` its
complement), then `skSpend` at `b + 3`, `guardRoot` at `b + 7`, `asset` at `b + 11`, the amount at
`b + 15`, `appTag` at `b + 16`, `salt` at `b + 20`, `leafIdx` at `b + 23` and `busSalt` at `b + 24`.
The commitment the input spends is therefore a function of these trace words. -/
def JsInputAt (w : Nat → BitVec 64) (b : Nat) {d : Nat}
    {poolRoot poolScope txAsset nf poiLinkCommit : List (BitVec 64)} {inVal : BitVec 64}
    (v : ValidJoinSplitInput d poolRoot poolScope txAsset nf poiLinkCommit inVal) : Prop :=
  (v.isDummy = false → w b = 0#64) ∧ (v.isDummy = true → w b = BitVec.allOnes 64) ∧
  v.skSpend = wordsAt w (b + 3) 4 ∧ v.guardRoot = wordsAt w (b + 7) 4 ∧
  v.asset = wordsAt w (b + 11) 4 ∧ inVal = w (b + 15) ∧
  v.appTag = wordsAt w (b + 16) 4 ∧ v.salt = wordsAt w (b + 20) 3 ∧ v.leafIdx = w (b + 23) ∧
  v.busSalt = wordsAt w (b + 24) 4

/-- Complete decoded validity witness of a `2-in / 2-out` gasless `Pool5JoinSplit`. -/
structure ValidPool5JoinSplit (d : Nat)
    (poolRoot poolScope nf0 nf1 cmOut0 cmOut1 pubAsset : List (BitVec 64))
    (publicWithdrawAmount relayerFee : BitVec 64)
    (relayerRecipientBinding poiLinkCommit0 poiLinkCommit1 : List (BitVec 64)) : Type where
  txAsset          : List (BitVec 64)
  inVal0           : BitVec 64
  inVal1           : BitVec 64
  in0              : ValidJoinSplitInput d poolRoot poolScope txAsset nf0 poiLinkCommit0 inVal0
  in1              : ValidJoinSplitInput d poolRoot poolScope txAsset nf1 poiLinkCommit1 inVal1
  outVal0          : BitVec 64
  outOwner0        : List (BitVec 64)
  outAppTag0       : List (BitVec 64)
  outSalt0         : List (BitVec 64)
  outVal1          : BitVec 64
  outOwner1        : List (BitVec 64)
  outSalt1         : List (BitVec 64)
  recipient        : List (BitVec 64)
  relayer          : List (BitVec 64)
  targetChainScope : List (BitVec 64)
  memoHash         : List (BitVec 64)
  htxAsset         : txAsset.length = 4
  houtOwner0       : outOwner0.length = 4
  houtAppTag0      : outAppTag0.length = 4
  houtSalt0        : outSalt0.length = 3
  houtOwner1       : outOwner1.length = 4
  houtSalt1        : outSalt1.length = 3
  hrecipient       : recipient.length = 4
  hrelayer         : relayer.length = 4
  htargetChain     : targetChainScope.length = 4
  hmemoHash        : memoHash.length = 4
  hnfDistinct      : nf0 ≠ nf1
  hconserve        : inVal0.toNat + inVal1.toNat =
    outVal0.toNat + outVal1.toNat + publicWithdrawAmount.toNat + relayerFee.toNat
  hinNoOverflow    : inVal0.toNat + inVal1.toNat < 2 ^ 64
  hcmOut0          : cmOut0 = note5Commit txAsset outVal0 outOwner0 outAppTag0 outSalt0
  hcmOut1          : cmOut1 = note5Commit txAsset outVal1 outOwner1 (List.replicate 4 0#64) outSalt1
  hpubAssetOn      : (publicWithdrawAmount ≠ 0#64 ∨ relayerFee ≠ 0#64) → pubAsset = txAsset
  hpubAssetOff     : (publicWithdrawAmount = 0#64 ∧ relayerFee = 0#64) →
    pubAsset = List.replicate 4 0#64
  hbinding         : relayerRecipientBinding =
    joinSplitBinding recipient relayer relayerFee publicWithdrawAmount targetChainScope memoHash

/-- Allocate all `42` public words of `pool5JoinSplitCircuit`. -/
def allocPool5JoinSplitPub : SlabM Pool5JoinSplitPubWires := do
  let poolRoot                ← allocPubVec 4
  let poolScope               ← allocPubVec 4
  let nf0                     ← allocPubVec 4
  let nf1                     ← allocPubVec 4
  let cmOut0                  ← allocPubVec 4
  let cmOut1                  ← allocPubVec 4
  let pubAsset                ← allocPubVec 4
  let publicWithdrawAmount    ← allocPubWord
  let relayerFee              ← allocPubWord
  let relayerRecipientBinding ← allocPubVec 4
  let poiLinkCommit0          ← allocPubVec 4
  let poiLinkCommit1          ← allocPubVec 4
  return { poolRoot, poolScope, nf0, nf1, cmOut0, cmOut1, pubAsset,
           publicWithdrawAmount, relayerFee, relayerRecipientBinding,
           poiLinkCommit0, poiLinkCommit1 }

theorem allocPool5JoinSplitPub_pubSound (w : Nat → BitVec 64) :
    SlabSoundPub w allocPool5JoinSplitPub (fun p => p.toPubIo w) (fun _ => True) where
  pub_map s := by
    simp [allocPool5JoinSplitPub, allocPubVec, allocPubWord, Pool5JoinSplitPubWires.toPubIo,
      mkJoinSplitPubIo, WWord.val, List.append_assoc]
  sound := ⟨fun _ _ => trivial⟩

/-- One `DRGPOOL5` JoinSplit input slot in zero-offset `SlabM`. Dummy inputs (`isDummy = allOnes`)
enforce `amt = 0`, take a leaf index with bit `63` set (`assertLeafIdxW`; a real index is below
`4 ^ d`), still emit a pseudorandom `note5Nullifier` (indistinguishable from real spends, and no
tree slot's: `pool5_dummy_nullifier_collision`), bind `dummyFlag = 1` in `poiLinkCommit`, and
skip the pool Merkle root check. -/
def joinSplitInputW (H : JsHash) (s0 d : Nat)
    (poolRoot poolScope txAsset : WVec 4) (poiSchemaW : WWord)
    (pubNf pubPoiLink : WVec 4) : SlabM WWord := do
  let isDummy   ← allocPrivWord
  let dummyFlag ← allocPrivWord
  let isReal    ← allocPrivWord
  let skSpend   ← allocPrivVec 4
  let guardRoot ← allocPrivVec 4
  let asset     ← allocPrivVec 4
  let amt       ← allocPrivWord
  let appTag    ← allocPrivVec 4
  let salt      ← allocPrivVec 3
  let leafIdx   ← allocPrivWord
  let busSalt   ← allocPrivVec 4
  assertBoolW isDummy
  emitRow ⟨isDummy.lin, SlabLin.const 1#64, dummyFlag.lin⟩
  emitRow (SlabAndRow.eqLin isReal.lin isDummy.lin.not)
  assertZeroWhenMaskAllOnesW isDummy amt
  assertGatedEqVec isReal asset txAsset
  assertZeroWhenMaskAllOnesVec isReal appTag
  let pkPrf     ← H.hash (s0 + 0) pk5Tag skSpend
  let ownerRoot ← H.hash (s0 + 1) own5Tag (pkPrf ++w guardRoot)
  let cmIn      ← H.hash (s0 + 2) note5Tag
    (asset ++w WVec.ofSingle amt ++w ownerRoot ++w appTag ++w salt)
  let nfCalc    ← H.hash (s0 + 3) nf5Tag
    (skSpend ++w cmIn ++w WVec.ofSingle leafIdx ++w poolScope)
  assertEqVec pubNf nfCalc
  let poiCalc   ← H.hash (s0 + 4) busPortLinkTag
    (WVec.ofSingle poiSchemaW ++w cmIn ++w WVec.ofSingle leafIdx ++w poolScope ++w
      WVec.ofSingle dummyFlag ++w busSalt)
  assertEqVec pubPoiLink poiCalc
  assertLeafIdxW isDummy leafIdx (2 * d)
  let calcRoot  ← foldRangeM d cmIn
    (fun t cur => quadMerkleStepWithW (fun m => H.hash (s0 + 5 + t) nodeTag m) leafIdx t cur)
  assertGatedEqVec isReal calcRoot poolRoot
  return amt

@[simp] theorem joinSplitInputW_pubIoRev (H : JsHash) (s0 d : Nat)
    (poolRoot poolScope txAsset : WVec 4) (poiSchemaW : WWord)
    (pubNf pubPoiLink : WVec 4) (s : SlabSt) :
    ((joinSplitInputW H s0 d poolRoot poolScope txAsset poiSchemaW pubNf pubPoiLink).run s).2.pubIoRev =
      s.pubIoRev := by
  have hstep : ∀ (li : WWord) t (acc : WVec 4) (s : SlabSt),
      ((quadMerkleStepWithW (fun m => H.hash (s0 + 5 + t) nodeTag m) li t acc).run s).2.pubIoRev =
        s.pubIoRev := fun li t acc s =>
    quadMerkleStepWithW_pubIoRev _ (fun m s => H.hash_pubIoRev _ nodeTag m s) li t acc s
  simp [joinSplitInputW, H.hash_pubIoRev, hstep, foldRangeM_pubIoRev]

/-- Input-slot soundness from the gadget's entry state `s`: the slot decodes to a valid opening
that is the trace's own words from `s.nextWord` (`JsInputAt`). -/
theorem joinSplitInputW_soundAt (w : Nat → BitVec 64) (H : JsHash) (s0 slots d : Nat)
    (hH : H.Sound w slots) (hslots : s0 + 5 + d ≤ slots) (hd : 2 * d < 64)
    (poolRoot poolScope txAsset : WVec 4) (poiSchemaW : WWord)
    (hSchema : poiSchemaW.val w = poiBusSchemaV1)
    (pubNf pubPoiLink : WVec 4) (s : SlabSt) :
    SlabSoundAt w s (joinSplitInputW H s0 d poolRoot poolScope txAsset poiSchemaW pubNf pubPoiLink)
      (fun amt => ∃ v : ValidJoinSplitInput d
        (poolRoot.vals w) (poolScope.vals w) (txAsset.vals w)
        (pubNf.vals w) (pubPoiLink.vals w) (amt.val w), JsInputAt w s.nextWord v) := by
  unfold joinSplitInputW
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s) fun isDummy s1 e1 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s1) fun dummyFlag s2 e2 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s2) fun isReal s3 e3 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s3) fun skSpend s4 e4 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s4) fun guardRoot s5 e5 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s5) fun asset s6 e6 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s6) fun amt s7 e7 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s7) fun appTag s8 e8 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 3) s8) fun salt s9 e9 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s9) fun leafIdx s10 e10 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s10) fun busSalt s11 e11 _ => ?_
  obtain ⟨pD, n1⟩ := allocPrivWord_run e1
  obtain ⟨-, n2⟩ := allocPrivWord_run e2
  obtain ⟨-, n3⟩ := allocPrivWord_run e3
  obtain ⟨pSk, n4⟩ := allocPrivVec_run w e4
  obtain ⟨pGuard, n5⟩ := allocPrivVec_run w e5
  obtain ⟨pAsset, n6⟩ := allocPrivVec_run w e6
  obtain ⟨pAmt, n7⟩ := allocPrivWord_run e7
  obtain ⟨pApp, n8⟩ := allocPrivVec_run w e8
  obtain ⟨pSalt, n9⟩ := allocPrivVec_run w e9
  obtain ⟨pLeaf, n10⟩ := allocPrivWord_run e10
  obtain ⟨pBus, -⟩ := allocPrivVec_run w e11
  have qD : isDummy.val w = w s.nextWord := by rw [pD]; rfl
  have qSk : skSpend.vals w = wordsAt w (s.nextWord + 3) 4 := by
    rw [pSk, show s3.nextWord = s.nextWord + 3 by omega]
  have qGuard : guardRoot.vals w = wordsAt w (s.nextWord + 7) 4 := by
    rw [pGuard, show s4.nextWord = s.nextWord + 7 by omega]
  have qAsset : asset.vals w = wordsAt w (s.nextWord + 11) 4 := by
    rw [pAsset, show s5.nextWord = s.nextWord + 11 by omega]
  have qAmt : amt.val w = w (s.nextWord + 15) := by
    rw [pAmt, show s6.nextWord = s.nextWord + 15 by omega]; rfl
  have qApp : appTag.vals w = wordsAt w (s.nextWord + 16) 4 := by
    rw [pApp, show s7.nextWord = s.nextWord + 16 by omega]
  have qSalt : salt.vals w = wordsAt w (s.nextWord + 20) 3 := by
    rw [pSalt, show s8.nextWord = s.nextWord + 20 by omega]
  have qLeaf : leafIdx.val w = w (s.nextWord + 23) := by
    rw [pLeaf, show s9.nextWord = s.nextWord + 23 by omega]; rfl
  have qBus : busSalt.vals w = wordsAt w (s.nextWord + 24) 4 := by
    rw [pBus, show s10.nextWord = s.nextWord + 24 by omega]
  apply SlabSound.at
  apply (assertBoolW_sound w isDummy).step; intro _ hBool
  apply (emitRow_sound w _).step; intro _ hFlagRow
  apply (emitRow_sound w _).step; intro _ hRealRow
  apply (assertZeroWhenMaskAllOnesW_sound w isDummy amt).step; intro _ hDumZero
  apply (assertGatedEqVec_sound w isReal asset txAsset).step; intro _ hAssetEq
  apply (assertZeroWhenMaskAllOnesVec_sound w isReal appTag).step; intro _ hAppZero
  apply (hH (s0 + 0) (by omega) pk5Tag skSpend (by decide)).step; intro pkPrf hPk
  apply (hH (s0 + 1) (by omega) own5Tag (pkPrf ++w guardRoot) (by decide)).step; intro ownerRoot hOwn
  apply (hH (s0 + 2) (by omega) note5Tag
    (asset ++w WVec.ofSingle amt ++w ownerRoot ++w appTag ++w salt) (by decide)).step; intro cmIn hCmIn
  apply (hH (s0 + 3) (by omega) nf5Tag
    (skSpend ++w cmIn ++w WVec.ofSingle leafIdx ++w poolScope) (by decide)).step; intro nfCalc hNfCalc
  apply (assertEqVec_sound w pubNf nfCalc).step; intro _ hNfEq
  apply (hH (s0 + 4) (by omega) busPortLinkTag
    (WVec.ofSingle poiSchemaW ++w cmIn ++w WVec.ofSingle leafIdx ++w poolScope ++w
      WVec.ofSingle dummyFlag ++w busSalt) (by decide)).step; intro poiCalc hPoiCalc
  apply (assertEqVec_sound w pubPoiLink poiCalc).step; intro _ hPoiEq
  apply (assertLeafIdxW_sound w isDummy leafIdx (2 * d) (by omega)).step
  intro _ ⟨hIdxReal, hIdxDummy⟩
  apply (quadMerkleClimbWithW_sound w d hd (fun t m => H.hash (s0 + 5 + t) nodeTag m)
    (fun t ht m => hH (s0 + 5 + t) (by omega) nodeTag m (by decide)) leafIdx cmIn).step
  intro calcRoot ⟨ps, hplen, hpwf, hpcur, hpmod⟩
  apply (assertGatedEqVec_sound w isReal calcRoot poolRoot).step; intro _ hRootEq
  apply SlabSound.pure
  have hPkEq : pkPrf.vals w = pkPrf5 (skSpend.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, pkPrf5] using hPk
  have hOwnEq : ownerRoot.vals w = ownerRoot5 (pkPrf5 (skSpend.vals w)) (guardRoot.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, ownerRoot5, hPkEq] using hOwn
  have hCmInEq : cmIn.vals w = note5Commit (asset.vals w) (amt.val w)
      (ownerRoot5 (pkPrf5 (skSpend.vals w)) (guardRoot.vals w)) (appTag.vals w) (salt.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, note5Commit, note5Words, hOwnEq, List.append_assoc] using hCmIn
  have hNfFinal : pubNf.vals w = note5Nullifier (skSpend.vals w)
      (note5Commit (asset.vals w) (amt.val w)
        (ownerRoot5 (pkPrf5 (skSpend.vals w)) (guardRoot.vals w)) (appTag.vals w) (salt.vals w))
      (leafIdx.val w) (poolScope.vals w) := by
    rw [hNfEq, hNfCalc, turboShake1Block32_eq_hash32Lo]
    simp [note5Nullifier, hCmInEq, List.append_assoc]
  have hFlagEq : (isDummy.val w &&& 1#64) = dummyFlag.val w := by
    simp only [SlabAndRow.Sat, eval_const, WWord.eval_lin, BitVec.xor_eq_zero_iff] at hFlagRow
    exact hFlagRow
  have hRealEq : isReal.val w = ~~~ isDummy.val w := by
    rw [eqLin_sat_iff, eval_not, WWord.eval_lin, WWord.eval_lin] at hRealRow
    exact hRealRow
  rcases hBool with hNotDum | hIsDum
  · have hRealOn : isReal.val w = BitVec.allOnes 64 := by rw [hRealEq, hNotDum, BitVec.not_zero]
    have hLeafLt2d := hIdxReal hNotDum
    have hLeafLt4d : (leafIdx.val w).toNat < 4 ^ d := by
      rw [four_pow_eq_two_pow]; exact hLeafLt2d
    have hFlag0 : dummyFlag.val w = 0#64 := by rw [← hFlagEq, hNotDum, BitVec.zero_and]
    have hPoiFinal : pubPoiLink.vals w = poiBusCommit poiBusSchemaV1
        (note5Commit (asset.vals w) (amt.val w)
          (ownerRoot5 (pkPrf5 (skSpend.vals w)) (guardRoot.vals w)) (appTag.vals w) (salt.vals w))
        (leafIdx.val w) (poolScope.vals w) 0#64 (busSalt.vals w) := by
      rw [hPoiEq, hPoiCalc, turboShake1Block32_eq_hash32Lo]
      simp [poiBusCommit, poiBusWords, hSchema, hCmInEq, hFlag0, List.append_assoc]
    have hMem : QuadMemberAt d (poolRoot.vals w)
        (note5Commit (asset.vals w) (amt.val w)
          (ownerRoot5 (pkPrf5 (skSpend.vals w)) (guardRoot.vals w)) (appTag.vals w) (salt.vals w))
        (leafIdx.val w).toNat := by
      refine ⟨ps, hplen, hpwf, ?_, ?_⟩
      · rw [← hCmInEq, ← hpcur, hRootEq hRealOn]
      · rw [← hpmod, Nat.mod_eq_of_lt hLeafLt2d]
    refine ⟨⟨false, skSpend.vals w, guardRoot.vals w, asset.vals w, appTag.vals w, salt.vals w,
      leafIdx.val w, busSalt.vals w, skSpend.vals_length w, guardRoot.vals_length w,
      asset.vals_length w, appTag.vals_length w, salt.vals_length w, busSalt.vals_length w,
      (fun _ => hLeafLt4d), (fun h => nomatch h), (fun h => nomatch h),
      (fun _ => hAssetEq hRealOn), (fun _ => hAppZero hRealOn),
      hNfFinal, by simpa using hPoiFinal, (fun _ => hMem)⟩, ?_⟩
    exact ⟨fun _ => qD.symm.trans hNotDum, fun h => Bool.noConfusion h, qSk, qGuard, qAsset, qAmt,
      qApp, qSalt, qLeaf, qBus⟩
  · have hFlag1 : dummyFlag.val w = 1#64 := by rw [← hFlagEq, hIsDum, BitVec.allOnes_and]
    have hPoiFinal : pubPoiLink.vals w = poiBusCommit poiBusSchemaV1
        (note5Commit (asset.vals w) (amt.val w)
          (ownerRoot5 (pkPrf5 (skSpend.vals w)) (guardRoot.vals w)) (appTag.vals w) (salt.vals w))
        (leafIdx.val w) (poolScope.vals w) 1#64 (busSalt.vals w) := by
      rw [hPoiEq, hPoiCalc, turboShake1Block32_eq_hash32Lo]
      simp [poiBusCommit, poiBusWords, hSchema, hCmInEq, hFlag1, List.append_assoc]
    refine ⟨⟨true, skSpend.vals w, guardRoot.vals w, asset.vals w, appTag.vals w, salt.vals w,
      leafIdx.val w, busSalt.vals w, skSpend.vals_length w, guardRoot.vals_length w,
      asset.vals_length w, appTag.vals_length w, salt.vals_length w, busSalt.vals_length w,
      (fun h => nomatch h), (fun _ => hIdxDummy hIsDum), (fun _ => hDumZero hIsDum),
      (fun h => nomatch h), (fun h => nomatch h),
      hNfFinal, by simpa using hPoiFinal, (fun h => nomatch h)⟩, ?_⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => qD.symm.trans hIsDum, qSk, qGuard, qAsset, qAmt,
      qApp, qSalt, qLeaf, qBus⟩

/-- Private body of the `2-in / 2-out` gasless `Pool5JoinSplit` circuit at 4-ary depth `d`, with
hash back end `H`. -/
def pool5JoinSplitBody (H : JsHash) (d : Nat) (pub : Pool5JoinSplitPubWires) :
    SlabM Pool5JoinSplitPubWires := do
  let txAsset    ← allocPrivVec 4
  let poiSchemaW ← allocPrivWord
  assertEqConstW poiSchemaW poiBusSchemaV1
  -- 1. Two shielded input slots (either may be zero-value dummy with fresh random nullifier):
  let inVal0 ← joinSplitInputW H 0 d pub.poolRoot pub.poolScope txAsset poiSchemaW
    pub.nf0 pub.poiLinkCommit0
  let inVal1 ← joinSplitInputW H (5 + d) d pub.poolRoot pub.poolScope txAsset poiSchemaW
    pub.nf1 pub.poiLinkCommit1
  assertNeqVec4 pub.nf0 pub.nf1
  -- 2. Output 0 (optional typed `appTag`, e.g. standard `[0; 4]` or atomic `CoReceipt` / `PayWord`):
  let outVal0    ← allocPrivWord
  let outOwner0  ← allocPrivVec 4
  let outAppTag0 ← allocPrivVec 4
  let outSalt0   ← allocPrivVec 3
  let cmOut0Calc ← H.hash (2 * (5 + d)) note5Tag
    (txAsset ++w WVec.ofSingle outVal0 ++w outOwner0 ++w outAppTag0 ++w outSalt0)
  assertEqVec pub.cmOut0 cmOut0Calc
  -- 3. Output 1 (standard shielded change / recipient note with `appTag = [0; 4]`):
  let outVal1    ← allocPrivWord
  let outOwner1  ← allocPrivVec 4
  let outAppTag1 ← allocPrivVec 4
  assertZeroVec outAppTag1
  let outSalt1   ← allocPrivVec 3
  let cmOut1Calc ← H.hash (2 * (5 + d) + 1) note5Tag
    (txAsset ++w WVec.ofSingle outVal1 ++w outOwner1 ++w outAppTag1 ++w outSalt1)
  assertEqVec pub.cmOut1 cmOut1Calc
  -- 4. Overflow-free 64-bit conservation & public asset gating:
  let inSum        ← addNoOverflowW inVal0 inVal1
  let outNotesSum  ← addNoOverflowW outVal0 outVal1
  let pubAndFeeSum ← addNoOverflowW pub.publicWithdrawAmount pub.relayerFee
  assertAddNoOverflowW outNotesSum pubAndFeeSum inSum
  let hasPubFlow   ← isNonZeroMaskW pubAndFeeSum
  assertGatedEqVec hasPubFlow pub.pubAsset txAsset
  assertZeroWhenMaskZeroVec hasPubFlow pub.pubAsset
  -- 5. Deterministic gasless relayer + recipient + chain-scope + memo binding:
  let recipient        ← allocPrivVec 4
  let relayer          ← allocPrivVec 4
  let targetChainScope ← allocPrivVec 4
  let memoHash         ← allocPrivVec 4
  let routeHash ← H.hash (2 * (5 + d) + 2) jsRouteTag (recipient ++w relayer ++w targetChainScope)
  let bindCalc  ← H.hash (2 * (5 + d) + 3) jsBindTag
    (routeHash ++w WVec.ofSingle pub.relayerFee ++w WVec.ofSingle pub.publicWithdrawAmount ++w memoHash)
  assertEqVec pub.relayerRecipientBinding bindCalc
  return pub

theorem pool5JoinSplitBody_pubIoRev (H : JsHash) (d : Nat) (pub : Pool5JoinSplitPubWires)
    (s : SlabSt) :
    ((pool5JoinSplitBody H d pub).run s).2.pubIoRev = s.pubIoRev := by
  simp [pool5JoinSplitBody, H.hash_pubIoRev]

theorem pool5JoinSplitBody_fst (H : JsHash) (d : Nat) (pub : Pool5JoinSplitPubWires) (s : SlabSt) :
    ((pool5JoinSplitBody H d pub).run s).1 = pub := by
  simp [pool5JoinSplitBody]

/-- Complete `SlabM` program for `2-in / 2-out` gasless `Pool5JoinSplit` with hash back end `H`. -/
def pool5JoinSplitM (H : JsHash) (d : Nat) : SlabM Pool5JoinSplitPubWires := do
  let pub ← allocPool5JoinSplitPub
  pool5JoinSplitBody H d pub

/-- Compiled flat (`WPRG` v1) `SlabCircuit` for `2-in / 2-out` gasless `Pool5JoinSplit` at 4-ary
depth `d`. -/
def pool5JoinSplitCircuit (d : Nat) : SlabCircuit :=
  SlabM.build (pool5JoinSplitM jsFlatHash d)

/-- First word of input `1`'s gadget when `pool5JoinSplitBody H d pub` runs from `s`: the state
the builder reaches after `txAsset`, the schema word and input `0`. Input `0`'s gadget starts at
`s.nextWord + 5`. -/
def jsIn1Base (H : JsHash) (d : Nat) (pub : Pool5JoinSplitPubWires) (s : SlabSt) : Nat :=
  ((joinSplitInputW H 0 d pub.poolRoot pub.poolScope ((allocPrivVec 4).run s).1
      (allocPrivWord.run ((allocPrivVec 4).run s).2).1 pub.nf0 pub.poiLinkCommit0).run
    ((assertEqConstW (allocPrivWord.run ((allocPrivVec 4).run s).2).1 poiBusSchemaV1).run
      (allocPrivWord.run ((allocPrivVec 4).run s).2).2).2).2.nextWord

/-- Body soundness from the entry state `s`: a valid JoinSplit whose two input openings are the
trace's own words, input `0` from `s.nextWord + 5` and input `1` from `jsIn1Base H d pub s`. -/
theorem pool5JoinSplitBody_soundAt (w : Nat → BitVec 64) (H : JsHash) (d : Nat) (hd : 2 * d < 64)
    (hH : H.Sound w (jsKeccakSlots d)) (pub : Pool5JoinSplitPubWires) (s : SlabSt) :
    SlabSoundAt w s (pool5JoinSplitBody H d pub)
      (fun out => out = pub ∧
        ∃ V : ValidPool5JoinSplit d
          (pub.poolRoot.vals w) (pub.poolScope.vals w) (pub.nf0.vals w) (pub.nf1.vals w)
          (pub.cmOut0.vals w) (pub.cmOut1.vals w) (pub.pubAsset.vals w)
          (pub.publicWithdrawAmount.val w) (pub.relayerFee.val w)
          (pub.relayerRecipientBinding.vals w) (pub.poiLinkCommit0.vals w) (pub.poiLinkCommit1.vals w),
          JsInputAt w (s.nextWord + 5) V.in0 ∧ JsInputAt w (jsIn1Base H d pub s) V.in1) := by
  unfold pool5JoinSplitBody
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s) fun txAsset s1 e1 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s1) fun poiSchemaW s2 e2 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertEqConstW_sound w poiSchemaW poiBusSchemaV1) s2)
    fun _ s3 e3 hSchema => ?_
  refine SlabSoundAt.bind (joinSplitInputW_soundAt w H 0 (jsKeccakSlots d) d hH
    (by unfold jsKeccakSlots; omega) hd pub.poolRoot pub.poolScope txAsset poiSchemaW hSchema
    pub.nf0 pub.poiLinkCommit0 s3) fun inVal0 s4 e4 ⟨v0, hv0⟩ => ?_
  refine SlabSoundAt.bind (joinSplitInputW_soundAt w H (5 + d) (jsKeccakSlots d) d hH
    (by unfold jsKeccakSlots; omega) hd pub.poolRoot pub.poolScope txAsset poiSchemaW hSchema
    pub.nf1 pub.poiLinkCommit1 s4) fun inVal1 s5 _ ⟨v1, hv1⟩ => ?_
  have hb0 : s3.nextWord = s.nextWord + 5 := by
    have h1 := (allocPrivVec_run w e1).2
    have h2 := (allocPrivWord_run e2).2
    have h3 : s3.nextWord = s2.nextWord := congrArg (fun p => p.2.nextWord) e3
    omega
  have hb1 : jsIn1Base H d pub s = s4.nextWord := by
    unfold jsIn1Base
    rw [← e1]
    dsimp only
    rw [← e2]
    dsimp only
    rw [← e3]
    dsimp only
    rw [← e4]
  rw [hb0] at hv0
  rw [← hb1] at hv1
  apply SlabSound.at
  apply (assertNeqVec4_sound w pub.nf0 pub.nf1).step; intro _ hNfNeq
  apply (allocPrivWord_sound w).step; intro outVal0 _
  apply (allocPrivVec_sound w 4).step; intro outOwner0 _
  apply (allocPrivVec_sound w 4).step; intro outAppTag0 _
  apply (allocPrivVec_sound w 3).step; intro outSalt0 _
  apply (hH (2 * (5 + d)) (by unfold jsKeccakSlots; omega) note5Tag
    (txAsset ++w WVec.ofSingle outVal0 ++w outOwner0 ++w outAppTag0 ++w outSalt0) (by decide)).step
  intro cmOut0Calc hCm0
  apply (assertEqVec_sound w pub.cmOut0 cmOut0Calc).step; intro _ hCm0Eq
  apply (allocPrivWord_sound w).step; intro outVal1 _
  apply (allocPrivVec_sound w 4).step; intro outOwner1 _
  apply (allocPrivVec_sound w 4).step; intro outAppTag1 _
  apply (assertZeroVec_sound w outAppTag1).step; intro _ hApp1Zero
  apply (allocPrivVec_sound w 3).step; intro outSalt1 _
  apply (hH (2 * (5 + d) + 1) (by unfold jsKeccakSlots; omega) note5Tag
    (txAsset ++w WVec.ofSingle outVal1 ++w outOwner1 ++w outAppTag1 ++w outSalt1) (by decide)).step
  intro cmOut1Calc hCm1
  apply (assertEqVec_sound w pub.cmOut1 cmOut1Calc).step; intro _ hCm1Eq
  apply (addNoOverflowW_sound w inVal0 inVal1).step; intro inSum hInSum
  apply (addNoOverflowW_sound w outVal0 outVal1).step; intro outNotesSum hOutSum
  apply (addNoOverflowW_sound w pub.publicWithdrawAmount pub.relayerFee).step; intro pubAndFeeSum hPfSum
  apply (assertAddNoOverflowW_sound w outNotesSum pubAndFeeSum inSum).step; intro _ hBal
  apply (isNonZeroMaskW_sound w pubAndFeeSum).step; intro hasPubFlow hMask
  apply (assertGatedEqVec_sound w hasPubFlow pub.pubAsset txAsset).step; intro _ hPubOn
  apply (assertZeroWhenMaskZeroVec_sound w hasPubFlow pub.pubAsset).step; intro _ hPubOff
  apply (allocPrivVec_sound w 4).step; intro recipient _
  apply (allocPrivVec_sound w 4).step; intro relayer _
  apply (allocPrivVec_sound w 4).step; intro targetChainScope _
  apply (allocPrivVec_sound w 4).step; intro memoHash _
  apply (hH (2 * (5 + d) + 2) (by unfold jsKeccakSlots; omega) jsRouteTag
    (recipient ++w relayer ++w targetChainScope) (by decide)).step
  intro routeHash hRoute
  apply (hH (2 * (5 + d) + 3) (by unfold jsKeccakSlots; omega) jsBindTag
    (routeHash ++w WVec.ofSingle pub.relayerFee ++w WVec.ofSingle pub.publicWithdrawAmount ++w memoHash)
    (by decide)).step; intro bindCalc hBind
  apply (assertEqVec_sound w pub.relayerRecipientBinding bindCalc).step; intro _ hBindEq
  apply SlabSound.pure
  have hConserve : (inVal0.val w).toNat + (inVal1.val w).toNat =
      (outVal0.val w).toNat + (outVal1.val w).toNat +
      (pub.publicWithdrawAmount.val w).toNat + (pub.relayerFee.val w).toNat := by omega
  have hNoOv : (inVal0.val w).toNat + (inVal1.val w).toNat < 2 ^ 64 := by
    have := (inSum.val w).isLt; omega
  have hOut0 : pub.cmOut0.vals w = note5Commit (txAsset.vals w) (outVal0.val w)
      (outOwner0.vals w) (outAppTag0.vals w) (outSalt0.vals w) := by
    rw [hCm0Eq]; simpa [turboShake1Block32_eq_hash32Lo, note5Commit, note5Words, List.append_assoc] using hCm0
  have hOut1 : pub.cmOut1.vals w = note5Commit (txAsset.vals w) (outVal1.val w)
      (outOwner1.vals w) (List.replicate 4 0#64) (outSalt1.vals w) := by
    rw [hCm1Eq]
    simpa [turboShake1Block32_eq_hash32Lo, note5Commit, note5Words, hApp1Zero, List.append_assoc] using hCm1
  have hAssetOn : (pub.publicWithdrawAmount.val w ≠ 0#64 ∨ pub.relayerFee.val w ≠ 0#64) →
      pub.pubAsset.vals w = txAsset.vals w := by
    intro hne
    have hnz : pubAndFeeSum.val w ≠ 0#64 := by
      intro hz
      have h0 : (pubAndFeeSum.val w).toNat = 0 := by rw [hz]; rfl
      rcases hne with hw | hf
      · exact hw (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_zero]; omega))
      · exact hf (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_zero]; omega))
    exact hPubOn (by simpa [hnz] using hMask)
  have hAssetOff : (pub.publicWithdrawAmount.val w = 0#64 ∧ pub.relayerFee.val w = 0#64) →
      pub.pubAsset.vals w = List.replicate 4 0#64 := by
    intro ⟨hw, hf⟩
    have hz : pubAndFeeSum.val w = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      have hw0 : (pub.publicWithdrawAmount.val w).toNat = 0 := by rw [hw]; rfl
      have hf0 : (pub.relayerFee.val w).toNat = 0 := by rw [hf]; rfl
      rw [BitVec.toNat_zero]
      omega
    exact hPubOff (by simpa [hz] using hMask)
  have hRouteEq : routeHash.vals w =
      joinSplitRouteHash (recipient.vals w) (relayer.vals w) (targetChainScope.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, joinSplitRouteHash, List.append_assoc] using hRoute
  have hBindFinal : pub.relayerRecipientBinding.vals w =
      joinSplitBinding (recipient.vals w) (relayer.vals w)
        (pub.relayerFee.val w) (pub.publicWithdrawAmount.val w)
        (targetChainScope.vals w) (memoHash.vals w) := by
    rw [hBindEq, hBind, turboShake1Block32_eq_hash32Lo]
    simp [joinSplitBinding, hRouteEq, List.append_assoc]
  exact ⟨rfl, ⟨txAsset.vals w, inVal0.val w, inVal1.val w, v0, v1,
    outVal0.val w, outOwner0.vals w, outAppTag0.vals w, outSalt0.vals w,
    outVal1.val w, outOwner1.vals w, outSalt1.vals w,
    recipient.vals w, relayer.vals w, targetChainScope.vals w, memoHash.vals w,
    txAsset.vals_length w, outOwner0.vals_length w, outAppTag0.vals_length w, outSalt0.vals_length w,
    outOwner1.vals_length w, outSalt1.vals_length w, recipient.vals_length w, relayer.vals_length w,
    targetChainScope.vals_length w, memoHash.vals_length w,
    hNfNeq, hConserve, hNoOv, hOut0, hOut1, hAssetOn, hAssetOff, hBindFinal⟩, hv0, hv1⟩

/-- The public handles carry the `42` statement words, field by field. -/
theorem joinSplitPubIo_eq (w : Nat → BitVec 64)
    (poolRoot poolScope nf0 nf1 cmOut0 cmOut1 pubAsset : List (BitVec 64))
    (publicWithdrawAmount relayerFee : BitVec 64)
    (relayerRecipientBinding poiLinkCommit0 poiLinkCommit1 : List (BitVec 64))
    (hRoot : poolRoot.length = 4) (hScope : poolScope.length = 4)
    (hNf0 : nf0.length = 4) (hNf1 : nf1.length = 4)
    (hCm0 : cmOut0.length = 4) (hCm1 : cmOut1.length = 4)
    (hPubA : pubAsset.length = 4) (hBind : relayerRecipientBinding.length = 4)
    (hPoi0 : poiLinkCommit0.length = 4) (out : Pool5JoinSplitPubWires)
    (hio : mkJoinSplitPubIo poolRoot poolScope nf0 nf1 cmOut0 cmOut1 pubAsset
      publicWithdrawAmount relayerFee relayerRecipientBinding poiLinkCommit0 poiLinkCommit1 =
      out.toPubIo w) :
    poolRoot = out.poolRoot.vals w ∧ poolScope = out.poolScope.vals w ∧
      nf0 = out.nf0.vals w ∧ nf1 = out.nf1.vals w ∧ cmOut0 = out.cmOut0.vals w ∧
      cmOut1 = out.cmOut1.vals w ∧ pubAsset = out.pubAsset.vals w ∧
      publicWithdrawAmount = out.publicWithdrawAmount.val w ∧ relayerFee = out.relayerFee.val w ∧
      relayerRecipientBinding = out.relayerRecipientBinding.vals w ∧
      poiLinkCommit0 = out.poiLinkCommit0.vals w ∧ poiLinkCommit1 = out.poiLinkCommit1.vals w := by
  unfold Pool5JoinSplitPubWires.toPubIo mkJoinSplitPubIo at hio
  obtain ⟨h10, ePoi1⟩ := List.append_inj hio
    (by simp [hRoot, hScope, hNf0, hNf1, hCm0, hCm1, hPubA, hBind, hPoi0])
  obtain ⟨h9, ePoi0⟩ := List.append_inj h10
    (by simp [hRoot, hScope, hNf0, hNf1, hCm0, hCm1, hPubA, hBind])
  obtain ⟨h8, eBind⟩ := List.append_inj h9
    (by simp [hRoot, hScope, hNf0, hNf1, hCm0, hCm1, hPubA])
  obtain ⟨h7, eVals⟩ := List.append_inj h8
    (by simp [hRoot, hScope, hNf0, hNf1, hCm0, hCm1, hPubA])
  obtain ⟨h6, ePubA⟩ := List.append_inj h7
    (by simp [hRoot, hScope, hNf0, hNf1, hCm0, hCm1])
  obtain ⟨h5, eCm1⟩ := List.append_inj h6
    (by simp [hRoot, hScope, hNf0, hNf1, hCm0])
  obtain ⟨h4, eCm0⟩ := List.append_inj h5
    (by simp [hRoot, hScope, hNf0, hNf1])
  obtain ⟨h3, eNf1⟩ := List.append_inj h4
    (by simp [hRoot, hScope, hNf0])
  obtain ⟨h2, eNf0⟩ := List.append_inj h3
    (by simp [hRoot, hScope])
  obtain ⟨eRoot, eScope⟩ := List.append_inj h2 (by simp [hRoot])
  have eWithdraw : publicWithdrawAmount = out.publicWithdrawAmount.val w := (List.cons.inj eVals).1
  have eFee : relayerFee = out.relayerFee.val w := (List.cons.inj (List.cons.inj eVals).2).1
  exact ⟨eRoot, eScope, eNf0, eNf1, eCm0, eCm1, ePubA, eWithdraw, eFee, eBind, ePoi0, ePoi1⟩

/-- The public handles of `pool5JoinSplitM` and the state its body starts from (after the `42`
public words). -/
def jsPub : Pool5JoinSplitPubWires := (allocPool5JoinSplitPub.run SlabSt.empty).1

def jsBodyEntry : SlabSt := (allocPool5JoinSplitPub.run SlabSt.empty).2

theorem jsBodyEntry_nextWord : jsBodyEntry.nextWord = 42 := rfl

/-- The program's public words are the statement: `SlabSoundPub` with no private claim. -/
theorem pool5JoinSplitM_pubSound (w : Nat → BitVec 64) (H : JsHash) (d : Nat) :
    SlabSoundPub w (pool5JoinSplitM H d) (fun out => out.toPubIo w) (fun _ => True) := by
  unfold pool5JoinSplitM
  exact (allocPool5JoinSplitPub_pubSound w).then_priv
    (fun pub s => pool5JoinSplitBody_pubIoRev H d pub s)
    (fun pub s => by rw [pool5JoinSplitBody_fst])
    (fun _ _ => ⟨fun _ _ => trivial⟩)

/-- The whole program from the empty state: a valid JoinSplit whose input openings are the
trace's words from `47` (input `0`) and from `jsIn1Base H d jsPub jsBodyEntry` (input `1`). -/
theorem pool5JoinSplitM_soundAt (w : Nat → BitVec 64) (H : JsHash) (d : Nat) (hd : 2 * d < 64)
    (hH : H.Sound w (jsKeccakSlots d)) :
    SlabSoundAt w SlabSt.empty (pool5JoinSplitM H d)
      (fun out => ∃ V : ValidPool5JoinSplit d
          (out.poolRoot.vals w) (out.poolScope.vals w) (out.nf0.vals w) (out.nf1.vals w)
          (out.cmOut0.vals w) (out.cmOut1.vals w) (out.pubAsset.vals w)
          (out.publicWithdrawAmount.val w) (out.relayerFee.val w)
          (out.relayerRecipientBinding.vals w) (out.poiLinkCommit0.vals w) (out.poiLinkCommit1.vals w),
        JsInputAt w 47 V.in0 ∧ JsInputAt w (jsIn1Base H d jsPub jsBodyEntry) V.in1) := by
  unfold pool5JoinSplitM
  refine SlabSoundAt.bind (SlabSound.at (allocPool5JoinSplitPub_pubSound w).sound SlabSt.empty)
    fun pub s e _ => ?_
  have hpub : pub = jsPub := congrArg Prod.fst e
  have hs : s = jsBodyEntry := congrArg Prod.snd e
  subst hpub hs
  intro hrows
  obtain ⟨hout, V, h0, h1⟩ := pool5JoinSplitBody_soundAt w H d hd hH jsPub jsBodyEntry hrows
  rw [hout]
  rw [jsBodyEntry_nextWord] at h0
  exact ⟨V, h0, h1⟩

/-- **Circuit Soundness (`pool5JoinSplitCircuit_sat_implies_valid`, no hash assumption).** A
satisfying trace is a valid JoinSplit of its statement whose two input openings are the trace's own
words: input `0` from word `47`, input `1` from where the builder places its gadget. -/
theorem pool5JoinSplitCircuit_sat_implies_valid (d : Nat) (hd : 2 * d < 64)
    (poolRoot poolScope nf0 nf1 cmOut0 cmOut1 pubAsset : List (BitVec 64))
    (publicWithdrawAmount relayerFee : BitVec 64)
    (relayerRecipientBinding poiLinkCommit0 poiLinkCommit1 : List (BitVec 64))
    (hRoot : poolRoot.length = 4) (hScope : poolScope.length = 4)
    (hNf0 : nf0.length = 4) (hNf1 : nf1.length = 4)
    (hCm0 : cmOut0.length = 4) (hCm1 : cmOut1.length = 4)
    (hPubA : pubAsset.length = 4) (hBind : relayerRecipientBinding.length = 4)
    (hPoi0 : poiLinkCommit0.length = 4) (_hPoi1 : poiLinkCommit1.length = 4)
    (w : Nat → BitVec 64)
    (hsat : (pool5JoinSplitCircuit d).Sat
      (mkJoinSplitPubIo poolRoot poolScope nf0 nf1 cmOut0 cmOut1 pubAsset
        publicWithdrawAmount relayerFee relayerRecipientBinding poiLinkCommit0 poiLinkCommit1) w) :
    ∃ V : ValidPool5JoinSplit d poolRoot poolScope nf0 nf1 cmOut0 cmOut1 pubAsset
      publicWithdrawAmount relayerFee relayerRecipientBinding poiLinkCommit0 poiLinkCommit1,
      JsInputAt w 47 V.in0 ∧ JsInputAt w (jsIn1Base jsFlatHash d jsPub jsBodyEntry) V.in1 := by
  obtain ⟨hio, -⟩ := SlabM.run_sound (pool5JoinSplitM_pubSound w jsFlatHash d) hsat
  have hpos := SlabM.run_soundAt
    (pool5JoinSplitM_soundAt w jsFlatHash d hd (jsFlatHash_sound w _)) hsat
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ :=
    joinSplitPubIo_eq w poolRoot poolScope nf0 nf1 cmOut0 cmOut1 pubAsset
      publicWithdrawAmount relayerFee relayerRecipientBinding poiLinkCommit0 poiLinkCommit1
      hRoot hScope hNf0 hNf1 hCm0 hCm1 hPubA hBind hPoi0 _ hio
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  exact hpos

/-! ### Banked `SLBC` v2 `Pool5JoinSplit` (`pool5JoinSplitBankedCircuit`) -/

/-- `SlabM` program of the banked JoinSplit: the `42` public words, a bank of `counts.sum` Keccak
slots `stride` words apart, then the body with `jsBankHash`. Returns the public handles and the
bank base word. -/
def pool5JoinSplitBankedM (d stride : Nat) (counts : List Nat) :
    SlabM (Pool5JoinSplitPubWires × Nat) := do
  let pub ← allocPool5JoinSplitPub
  let base ← allocKeccakBankS stride counts.sum
  let out ← pool5JoinSplitBody (jsBankHash base stride) d pub
  return (out, base)

/-- Banked `SLBC` v2 `Pool5JoinSplit` at 4-ary depth `d`: the body's flat rows plus the
`KeccakChunkBank` blocks of sub-banks `counts` (`stdChunks` per sub-bank) at slot stride
`stride`. -/
def pool5JoinSplitBankedCircuit (d stride : Nat) (counts : List Nat) : SlabCircuit :=
  let r := (pool5JoinSplitBankedM d stride counts).run SlabSt.empty
  { r.2.toCircuit with blocks := bankBlocks r.1.2 stride stdChunks counts }

/-- The state the banked body starts from: after the `42` public words and the Keccak bank. -/
def jsBankedBodyEntry (stride : Nat) (counts : List Nat) : SlabSt :=
  ((allocKeccakBankS stride counts.sum).run (allocPool5JoinSplitPub.run SlabSt.empty).2).2

/-- The bank's base word in the banked program. -/
def jsBankedBase (stride : Nat) (counts : List Nat) : Nat :=
  ((allocKeccakBankS stride counts.sum).run (allocPool5JoinSplitPub.run SlabSt.empty).2).1

/-- **Banked Circuit Soundness (`pool5JoinSplitBankedCircuit_sat_implies_valid`, no hash
assumption).** Any stride and any sub-bank split with at least `jsKeccakSlots d` slots. The two
input openings are the trace's own words, from `5` words after the bank and from where the builder
places input `1`. -/
theorem pool5JoinSplitBankedCircuit_sat_implies_valid (d stride : Nat) (counts : List Nat)
    (hd : 2 * d < 64) (hcounts : jsKeccakSlots d ≤ counts.sum)
    (poolRoot poolScope nf0 nf1 cmOut0 cmOut1 pubAsset : List (BitVec 64))
    (publicWithdrawAmount relayerFee : BitVec 64)
    (relayerRecipientBinding poiLinkCommit0 poiLinkCommit1 : List (BitVec 64))
    (hRoot : poolRoot.length = 4) (hScope : poolScope.length = 4)
    (hNf0 : nf0.length = 4) (hNf1 : nf1.length = 4)
    (hCm0 : cmOut0.length = 4) (hCm1 : cmOut1.length = 4)
    (hPubA : pubAsset.length = 4) (hBind : relayerRecipientBinding.length = 4)
    (hPoi0 : poiLinkCommit0.length = 4) (_hPoi1 : poiLinkCommit1.length = 4)
    (w : Nat → BitVec 64)
    (hsat : (pool5JoinSplitBankedCircuit d stride counts).Sat
      (mkJoinSplitPubIo poolRoot poolScope nf0 nf1 cmOut0 cmOut1 pubAsset
        publicWithdrawAmount relayerFee relayerRecipientBinding poiLinkCommit0 poiLinkCommit1) w) :
    ∃ V : ValidPool5JoinSplit d poolRoot poolScope nf0 nf1 cmOut0 cmOut1 pubAsset
      publicWithdrawAmount relayerFee relayerRecipientBinding poiLinkCommit0 poiLinkCommit1,
      JsInputAt w ((jsBankedBodyEntry stride counts).nextWord + 5) V.in0 ∧
        JsInputAt w (jsIn1Base (jsBankHash (jsBankedBase stride counts) stride) d jsPub
          (jsBankedBodyEntry stride counts)) V.in1 := by
  rw [sat_iff_blocks] at hsat
  obtain ⟨hio_raw, hblks, hand_raw, hmul_raw, _⟩ := hsat
  let rM := (pool5JoinSplitBankedM d stride counts).run SlabSt.empty
  have hbank : ∀ idx, idx < counts.sum → BankSlotOk w bankCapWords (rM.1.2 + idx * stride) := by
    intro idx hidx
    have h := bankBlocks_sat stride stdChunks stdChunks_cover w counts rM.1.2 hblks idx hidx
    rwa [stdChunks_capWords] at h
  have hH : (jsBankHash rM.1.2 stride).Sound w (jsKeccakSlots d) :=
    jsBankHash_sound w rM.1.2 stride _ fun idx hidx => hbank idx (by omega)
  have hrows : rM.2.RowsSat w := (toCircuit_rows_iff w rM.2).1 ⟨hand_raw, hmul_raw⟩
  have hpubStep : (allocPool5JoinSplitPub.run SlabSt.empty).2.pubIoRev.reverse.map w =
      (allocPool5JoinSplitPub.run SlabSt.empty).1.toPubIo w := by
    have hp := (allocPool5JoinSplitPub_pubSound w).pub_map SlabSt.empty
    simpa [SlabSt.empty] using hp
  have hrM_base : rM.1.2 =
      ((allocKeccakBankS stride counts.sum).run (allocPool5JoinSplitPub.run SlabSt.empty).2).1 := rfl
  have hrM_pub : rM.1.1 = (allocPool5JoinSplitPub.run SlabSt.empty).1 := by
    simp [rM, pool5JoinSplitBankedM, pool5JoinSplitBody_fst]
  have hrM_ioRev : rM.2.pubIoRev = (allocPool5JoinSplitPub.run SlabSt.empty).2.pubIoRev := by
    simp [rM, pool5JoinSplitBankedM, pool5JoinSplitBody_pubIoRev]
  have hio : mkJoinSplitPubIo poolRoot poolScope nf0 nf1 cmOut0 cmOut1 pubAsset
      publicWithdrawAmount relayerFee relayerRecipientBinding poiLinkCommit0 poiLinkCommit1 =
      rM.1.1.toPubIo w := by
    have h1 : (pool5JoinSplitBankedCircuit d stride counts).pubIoWords = rM.2.pubIoRev.reverse := rfl
    rw [h1, hrM_ioRev, hpubStep, ← hrM_pub] at hio_raw
    exact hio_raw
  have hbodySat :
      ((pool5JoinSplitBody (jsBankHash rM.1.2 stride) d rM.1.1).run
        ((allocKeccakBankS stride counts.sum).run (allocPool5JoinSplitPub.run SlabSt.empty).2).2).2.RowsSat w := by
    rw [hrM_pub, hrM_base]
    simpa [rM, pool5JoinSplitBankedM] using hrows
  have ⟨_, V, hv0, hv1⟩ := pool5JoinSplitBody_soundAt w (jsBankHash rM.1.2 stride) d hd hH rM.1.1
    _ hbodySat
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ :=
    joinSplitPubIo_eq w poolRoot poolScope nf0 nf1 cmOut0 cmOut1 pubAsset
      publicWithdrawAmount relayerFee relayerRecipientBinding poiLinkCommit0 poiLinkCommit1
      hRoot hScope hNf0 hNf1 hCm0 hCm1 hPubA hBind hPoi0 _ hio
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  exact ⟨V, hv0, hv1⟩

/-- Real JoinSplit input resolves its slot in `leaves` (`SlotResolved`). -/
def JoinSplitInputResolved (leaves : Pool) {d : Nat}
    {poolRoot poolScope txAsset nf poiLinkCommit : List (BitVec 64)} {inVal : BitVec 64}
    (vin : ValidJoinSplitInput d poolRoot poolScope txAsset nf poiLinkCommit inVal) : Prop :=
  vin.isDummy = false →
    SlotResolved d leaves
      (note5Commit vin.asset inVal (ownerRoot5 (pkPrf5 vin.skSpend) vin.guardRoot) vin.appTag vin.salt)
      vin.leafIdx.toNat

/-- **Pool-Level Soundness (`pool5JoinSplitCircuit_sound`).** -/
theorem pool5JoinSplitCircuit_sound (d : Nat) (hd : 2 * d < 64) (leaves : Pool)
    (hleaves : ∀ j leaf, leaves j = some leaf → leaf.length = 4)
    (poolScope nf0 nf1 cmOut0 cmOut1 pubAsset : List (BitVec 64))
    (publicWithdrawAmount relayerFee : BitVec 64)
    (relayerRecipientBinding poiLinkCommit0 poiLinkCommit1 : List (BitVec 64))
    (hScope : poolScope.length = 4) (hNf0 : nf0.length = 4) (hNf1 : nf1.length = 4)
    (hCm0 : cmOut0.length = 4) (hCm1 : cmOut1.length = 4) (hPubA : pubAsset.length = 4)
    (hBind : relayerRecipientBinding.length = 4)
    (hPoi0 : poiLinkCommit0.length = 4) (hPoi1 : poiLinkCommit1.length = 4)
    (w : Nat → BitVec 64)
    (hsat : (pool5JoinSplitCircuit d).Sat
      (mkJoinSplitPubIo (pool5Root d leaves) poolScope nf0 nf1 cmOut0 cmOut1 pubAsset
        publicWithdrawAmount relayerFee relayerRecipientBinding poiLinkCommit0 poiLinkCommit1) w) :
    ∃ (v : ValidPool5JoinSplit d (pool5Root d leaves) poolScope nf0 nf1 cmOut0 cmOut1 pubAsset
        publicWithdrawAmount relayerFee relayerRecipientBinding poiLinkCommit0 poiLinkCommit1),
      JsInputAt w 47 v.in0 ∧ JsInputAt w (jsIn1Base jsFlatHash d jsPub jsBodyEntry) v.in1 ∧
      JoinSplitInputResolved leaves v.in0 ∧ JoinSplitInputResolved leaves v.in1 := by
  have hRootLen : (pool5Root d leaves).length = 4 :=
    treeNode_length (poolLeaf leaves) (poolLeaf_length leaves hleaves) d 0
  obtain ⟨v, hv0, hv1⟩ := pool5JoinSplitCircuit_sat_implies_valid d hd
    (pool5Root d leaves) poolScope nf0 nf1 cmOut0 cmOut1 pubAsset
    publicWithdrawAmount relayerFee relayerRecipientBinding poiLinkCommit0 poiLinkCommit1
    hRootLen hScope hNf0 hNf1 hCm0 hCm1 hPubA hBind hPoi0 hPoi1 w hsat
  exact ⟨v, hv0, hv1,
    fun hreal => slotResolved_of_member d leaves hleaves rfl (v.in0.hrealMember hreal),
    fun hreal => slotResolved_of_member d leaves hleaves rfl (v.in1.hrealMember hreal)⟩

/-- **Pool-Level Soundness of the banked circuit (`pool5JoinSplitBankedCircuit_sound`).** -/
theorem pool5JoinSplitBankedCircuit_sound (d stride : Nat) (counts : List Nat) (hd : 2 * d < 64)
    (hcounts : jsKeccakSlots d ≤ counts.sum) (leaves : Pool)
    (hleaves : ∀ j leaf, leaves j = some leaf → leaf.length = 4)
    (poolScope nf0 nf1 cmOut0 cmOut1 pubAsset : List (BitVec 64))
    (publicWithdrawAmount relayerFee : BitVec 64)
    (relayerRecipientBinding poiLinkCommit0 poiLinkCommit1 : List (BitVec 64))
    (hScope : poolScope.length = 4) (hNf0 : nf0.length = 4) (hNf1 : nf1.length = 4)
    (hCm0 : cmOut0.length = 4) (hCm1 : cmOut1.length = 4) (hPubA : pubAsset.length = 4)
    (hBind : relayerRecipientBinding.length = 4)
    (hPoi0 : poiLinkCommit0.length = 4) (hPoi1 : poiLinkCommit1.length = 4)
    (w : Nat → BitVec 64)
    (hsat : (pool5JoinSplitBankedCircuit d stride counts).Sat
      (mkJoinSplitPubIo (pool5Root d leaves) poolScope nf0 nf1 cmOut0 cmOut1 pubAsset
        publicWithdrawAmount relayerFee relayerRecipientBinding poiLinkCommit0 poiLinkCommit1) w) :
    ∃ (v : ValidPool5JoinSplit d (pool5Root d leaves) poolScope nf0 nf1 cmOut0 cmOut1 pubAsset
        publicWithdrawAmount relayerFee relayerRecipientBinding poiLinkCommit0 poiLinkCommit1),
      JsInputAt w ((jsBankedBodyEntry stride counts).nextWord + 5) v.in0 ∧
      JsInputAt w (jsIn1Base (jsBankHash (jsBankedBase stride counts) stride) d jsPub
        (jsBankedBodyEntry stride counts)) v.in1 ∧
      JoinSplitInputResolved leaves v.in0 ∧ JoinSplitInputResolved leaves v.in1 := by
  have hRootLen : (pool5Root d leaves).length = 4 :=
    treeNode_length (poolLeaf leaves) (poolLeaf_length leaves hleaves) d 0
  obtain ⟨v, hv0, hv1⟩ := pool5JoinSplitBankedCircuit_sat_implies_valid d stride counts hd hcounts
    (pool5Root d leaves) poolScope nf0 nf1 cmOut0 cmOut1 pubAsset
    publicWithdrawAmount relayerFee relayerRecipientBinding poiLinkCommit0 poiLinkCommit1
    hRootLen hScope hNf0 hNf1 hCm0 hCm1 hPubA hBind hPoi0 hPoi1 w hsat
  exact ⟨v, hv0, hv1,
    fun hreal => slotResolved_of_member d leaves hleaves rfl (v.in0.hrealMember hreal),
    fun hreal => slotResolved_of_member d leaves hleaves rfl (v.in1.hrealMember hreal)⟩

/-- Slot stride of the emitted banked JoinSplit circuits: `336 = 16 * 21` (odd part `21 ≤ 94`).
At `d = 16`, `46` slots take `15,456` words and the circuit `16,258 ≤ 2 ^ 14`. -/
def jsBankStride : Nat := 336

/-- Sub-banks of the emitted banked JoinSplit circuits: the binary digits of `jsKeccakSlots d`
(`d = 12`: `38 = 32 + 4 + 2`; `d = 16`: `46 = 32 + 8 + 4 + 2`), so no slot is padding. -/
def jsBankCounts (d : Nat) : List Nat := pow2Split (jsKeccakSlots d)

theorem jsBankCounts_sum (d : Nat) (hd : 2 * d < 64) : (jsBankCounts d).sum = jsKeccakSlots d :=
  pow2Split_sum _ (by unfold jsKeccakSlots; omega)

/-- The emitted banked JoinSplit circuit at depth `d`. -/
def pool5JoinSplitBankedStd (d : Nat) : SlabCircuit :=
  pool5JoinSplitBankedCircuit d jsBankStride (jsBankCounts d)

/-! ## 4. Zero-Wait Association-Set Proof-of-Innocence (`pool5AssociationProofCircuit`, `SLBC` v2) -/

/-- Total 1-block `Keccak-p[1600,12]` slots in `pool5AssociationProofCircuit d`:
slot `0` (`poiBusCommit`), slot `1` (`assocCleanLeaf`), slots `2 ..< 2 + d` (clean 4-ary path),
slot `2 + d` (`assocGapLeaf`), slots `3 + d ..< 3 + 2 * d` (bad-gap 4-ary path). -/
def poiKeccakSlotCount (d : Nat) : Nat := 3 + 2 * d

/-- Public statement handles of `pool5AssociationProofCircuit` (`18` `u64` words):
`poolScope(4) || busSchema(1) || poiLinkCommit(4) || cleanAssocRoot(4) || badGapRoot(4) || modeMask(1)`. -/
structure Pool5PoiPubWires where
  poolScope      : WVec 4
  busSchema      : WWord
  poiLinkCommit  : WVec 4
  cleanAssocRoot : WVec 4
  badGapRoot     : WVec 4
  modeMask       : WWord

/-- Canonical `18`-word public statement encoding for `pool5AssociationProofCircuit`. -/
def mkPoiPubIo (poolScope : List (BitVec 64)) (busSchema : BitVec 64)
    (poiLinkCommit cleanAssocRoot badGapRoot : List (BitVec 64)) (modeMask : BitVec 64) :
    List (BitVec 64) :=
  poolScope ++ [busSchema] ++ poiLinkCommit ++ cleanAssocRoot ++ badGapRoot ++ [modeMask]

/-- Compare both verified PoI statements against the scope and ordered links of a
verified JoinSplit. Roots and mode come from the verifier's association policy.
The generic standalone circuit remains schema-parametric. -/
def checkJoinSplitPoiV1 (scope link0 link1 clean gap : List (BitVec 64))
    (mode : BitVec 64) (words0 words1 : List (BitVec 64)) : Bool :=
  decide (
    (scope.length = 4 ∧ link0.length = 4 ∧ link1.length = 4 ∧ clean.length = 4 ∧ gap.length = 4) ∧
    mode.toNat ≤ 2 ∧
    words0 = mkPoiPubIo scope poiBusSchemaV1 link0 clean gap mode ∧
    words1 = mkPoiPubIo scope poiBusSchemaV1 link1 clean gap mode)

/-- Specialize independently verified association proofs to the ordered v1 inputs. -/
theorem checkJoinSplitPoiV1_sound {scope link0 link1 clean gap : List (BitVec 64)}
    {mode : BitVec 64} {words0 words1 : List (BitVec 64)}
    (Verified0 Verified1 : List (BitVec 64) → Prop)
    (hv0 : Verified0 words0) (hv1 : Verified1 words1)
    (h : checkJoinSplitPoiV1 scope link0 link1 clean gap mode words0 words1 = true) :
    (scope.length = 4 ∧ link0.length = 4 ∧ link1.length = 4 ∧ clean.length = 4 ∧ gap.length = 4) ∧
    Verified0 (mkPoiPubIo scope poiBusSchemaV1 link0 clean gap mode) ∧
    Verified1 (mkPoiPubIo scope poiBusSchemaV1 link1 clean gap mode) := by
  simp only [checkJoinSplitPoiV1, decide_eq_true_eq] at h
  obtain ⟨lens, _, eq0, eq1⟩ := h
  exact ⟨lens, eq0 ▸ hv0, eq1 ▸ hv1⟩

def Pool5PoiPubWires.toPubIo (p : Pool5PoiPubWires) (w : Nat → BitVec 64) : List (BitVec 64) :=
  mkPoiPubIo (p.poolScope.vals w) (p.busSchema.val w)
    (p.poiLinkCommit.vals w) (p.cleanAssocRoot.vals w) (p.badGapRoot.vals w) (p.modeMask.val w)

/-- Decoded semantic witness of a satisfying `pool5AssociationProofCircuit d` execution. -/
structure ValidPool5AssociationProof (d : Nat)
    (poolScope : List (BitVec 64)) (busSchema : BitVec 64)
    (poiLinkCommit cleanAssocRoot badGapRoot : List (BitVec 64)) (modeMask : BitVec 64) : Type where
  isDummy        : Bool
  noteCm         : List (BitVec 64)
  depositLeafIdx : BitVec 64
  busSalt        : List (BitVec 64)
  assocLeafIdx   : BitVec 64
  gapSlotIdx     : BitVec 64
  badGapLo       : BitVec 64
  badGapHi       : BitVec 64
  hcmLen         : noteCm.length = 4
  hbusSaltLen    : busSalt.length = 4
  hmodeValid     : modeMask = 0#64 ∨ modeMask = 1#64 ∨ modeMask = 2#64
  hpoiLink       : poiLinkCommit = poiBusCommit busSchema noteCm depositLeafIdx poolScope
    (if isDummy then 1#64 else 0#64) busSalt
  hassocBnd      : assocLeafIdx.toNat < 4 ^ d
  hgapBnd        : gapSlotIdx.toNat < 4 ^ d
  hkeyNoOv       : depositLeafIdx.toNat + 1 < 2 ^ 64
  hcleanMember   : isDummy = false → (modeMask = 0#64 ∨ modeMask = 2#64) →
    QuadMemberAt d cleanAssocRoot (assocCleanLeaf depositLeafIdx noteCm) assocLeafIdx.toNat
  hgapLoLt       : isDummy = false → (modeMask = 1#64 ∨ modeMask = 2#64) →
    badGapLo.toNat < depositLeafIdx.toNat + 1
  hgapHiGt       : isDummy = false → (modeMask = 1#64 ∨ modeMask = 2#64) →
    depositLeafIdx.toNat + 1 < badGapHi.toNat
  hgapMember     : isDummy = false → (modeMask = 1#64 ∨ modeMask = 2#64) →
    QuadMemberAt d badGapRoot (assocGapLeaf badGapLo badGapHi) gapSlotIdx.toNat

/-- Allocate all `18` public words of `pool5AssociationProofCircuit`. -/
def allocPool5PoiPub : SlabM Pool5PoiPubWires := do
  let poolScope      ← allocPubVec 4
  let busSchema      ← allocPubWord
  let poiLinkCommit  ← allocPubVec 4
  let cleanAssocRoot ← allocPubVec 4
  let badGapRoot     ← allocPubVec 4
  let modeMask       ← allocPubWord
  return { poolScope, busSchema, poiLinkCommit, cleanAssocRoot, badGapRoot, modeMask }

theorem allocPool5PoiPub_pubSound (w : Nat → BitVec 64) :
    SlabSoundPub w allocPool5PoiPub (fun p => p.toPubIo w) (fun _ => True) where
  pub_map s := by
    simp [allocPool5PoiPub, allocPubVec, allocPubWord, Pool5PoiPubWires.toPubIo,
      mkPoiPubIo, WWord.val, List.append_assoc]
  sound := ⟨fun _ _ => trivial⟩

/-- Private body of `pool5AssociationProofCircuit d` wired to the contiguous `UniformRowBlock`
Keccak bank at `keccakBase` (`3 + 2 * d` permutations). -/
def pool5AssociationProofBody (d keccakBase : Nat) (pub : Pool5PoiPubWires) :
    SlabM Pool5PoiPubWires := do
  -- 1. Strict 3-way mode selector (`0 = CleanInclusion`, `1 = BadGapExclusion`, `2 = Both`) + dummy mask:
  let mInc        ← allocPrivWord
  let mExc        ← allocPrivWord
  let mBoth       ← allocPrivWord
  assertStrictOneHot3 mInc mExc mBoth
  assertGatedEqConstW mInc pub.modeMask 0#64
  assertGatedEqConstW mExc pub.modeMask 1#64
  assertGatedEqConstW mBoth pub.modeMask 2#64
  let isDummyMask ← allocPrivWord
  assertBoolW isDummyMask
  let dummyFlag   ← allocPrivWord
  emitRow ⟨isDummyMask.lin, SlabLin.const 1#64, dummyFlag.lin⟩
  let needClean   ← allocPrivWord
  emitRow ⟨isDummyMask.lin.not, mInc.lin.xor mBoth.lin, needClean.lin⟩
  let needGap     ← allocPrivWord
  emitRow ⟨isDummyMask.lin.not, mExc.lin.xor mBoth.lin, needGap.lin⟩
  -- 2. Private deposit witness & `DRGLINK/BUS/v1` binding (slot 0):
  let noteCm         ← allocPrivVec 4
  let depositLeafIdx ← allocPrivWord
  let busSalt        ← allocPrivVec 4
  let poiCalc ← absorbIntoSlotW (keccakBase + 0 * 325) busPortLinkTag
    (WVec.ofSingle pub.busSchema ++w noteCm ++w WVec.ofSingle depositLeafIdx ++w
      pub.poolScope ++w WVec.ofSingle dummyFlag ++w busSalt) poolDomain
  assertEqVec pub.poiLinkCommit poiCalc
  -- 3. Branch A: Clean association-set 4-ary Merkle inclusion (slots `1 ..< 2 + d`):
  let assocLeafIdx ← allocPrivWord
  assertShiftRightZeroW assocLeafIdx (2 * d)
  let cleanLeaf ← absorbIntoSlotW (keccakBase + 1 * 325) poiCleanLeafTag
    (WVec.ofSingle depositLeafIdx ++w noteCm) poolDomain
  let cleanRootCalc ← foldRangeM d cleanLeaf
    (fun t cur => quadMerkleStepSlotW (keccakBase + (2 + t) * 325) assocLeafIdx t cur)
  assertGatedEqVec needClean cleanRootCalc pub.cleanAssocRoot
  -- 4. Branch B: Sorted-gap bad-deposits exclusion (`badGapLo < depositLeafIdx + 1 < badGapHi`):
  let oneW ← allocPrivWord
  assertEqConstW oneW 1#64
  let depositKey ← addNoOverflowW depositLeafIdx oneW
  let badGapLo   ← allocPrivWord
  let badGapHi   ← allocPrivWord
  assertGatedLtW needGap badGapLo depositKey
  assertGatedLtW needGap depositKey badGapHi
  let gapSlotIdx ← allocPrivWord
  assertShiftRightZeroW gapSlotIdx (2 * d)
  let gapLeaf ← absorbIntoSlotW (keccakBase + (2 + d) * 325) poiGapLeafTag
    (WVec.ofSingle badGapLo ++w WVec.ofSingle badGapHi) poolDomain
  let gapRootCalc ← foldRangeM d gapLeaf
    (fun t cur => quadMerkleStepSlotW (keccakBase + (3 + d + t) * 325) gapSlotIdx t cur)
  assertGatedEqVec needGap gapRootCalc pub.badGapRoot
  return pub

theorem pool5AssociationProofBody_pubIoRev (d keccakBase : Nat) (pub : Pool5PoiPubWires)
    (s : SlabSt) :
    ((pool5AssociationProofBody d keccakBase pub).run s).2.pubIoRev = s.pubIoRev := by
  simp [pool5AssociationProofBody, foldRangeM_pubIoRev]

theorem pool5AssociationProofBody_fst (d keccakBase : Nat) (pub : Pool5PoiPubWires) (s : SlabSt) :
    ((pool5AssociationProofBody d keccakBase pub).run s).1 = pub := by
  simp [pool5AssociationProofBody]

/-- Complete zero-offset `SlabM` program returning `(pubWires, keccakBase)` for `Pool5` PoI. -/
def pool5AssociationProofM (d : Nat) : SlabM (Pool5PoiPubWires × Nat) := do
  let pub ← allocPool5PoiPub
  let keccakBase ← allocKeccakBank (poiKeccakSlotCount d)
  let pubOut ← pool5AssociationProofBody d keccakBase pub
  return (pubOut, keccakBase)

/-- Compact `SLBC` v2 `SlabCircuit` for `pool5AssociationProofCircuit d` (`1` `UniformRowBlock`
covering all `3 + 2 * d` `Keccak-p[1600,12]` permutations). -/
def pool5AssociationProofCircuit (d : Nat) : SlabCircuit :=
  let r := (pool5AssociationProofM d).run SlabSt.empty
  { r.2.toCircuit with blocks := [keccakBankBlock r.1.2 (poiKeccakSlotCount d)] }

/-- The association proof's openings `v` are the trace's own words from the body's first word `b`,
in the order `pool5AssociationProofBody` allocates them at tree depth `d`: the dummy mask is word
`b + 3`, the deposit's `noteCm` words `b + 7 ..< b + 11`, `depositLeafIdx` word `b + 11`,
`busSalt` words `b + 12 ..< b + 16`, `assocLeafIdx` word `b + 16`; after the `20 * d` words of the
clean-tree climb come `badGapLo` (`b + 19 + 20 * d`), `badGapHi` (`b + 20 + 20 * d`) and
`gapSlotIdx` (`b + 23 + 20 * d`). The bus commitment, the clean leaf and the gap leaf the proof
checks are therefore functions of these trace words. -/
def PoiOpeningAt (w : Nat → BitVec 64) (b : Nat) {d : Nat} {poolScope : List (BitVec 64)}
    {busSchema : BitVec 64} {poiLinkCommit cleanAssocRoot badGapRoot : List (BitVec 64)}
    {modeMask : BitVec 64}
    (v : ValidPool5AssociationProof d poolScope busSchema poiLinkCommit cleanAssocRoot badGapRoot
      modeMask) : Prop :=
  (v.isDummy = false → w (b + 3) = 0#64) ∧ (v.isDummy = true → w (b + 3) = BitVec.allOnes 64) ∧
  v.noteCm = wordsAt w (b + 7) 4 ∧ v.depositLeafIdx = w (b + 11) ∧
  v.busSalt = wordsAt w (b + 12) 4 ∧ v.assocLeafIdx = w (b + 16) ∧
  v.badGapLo = w (b + 19 + 20 * d) ∧ v.badGapHi = w (b + 20 + 20 * d) ∧
  v.gapSlotIdx = w (b + 23 + 20 * d)

/-- Body soundness from the entry state `s`: a valid association proof whose openings are the
trace's own words from `s.nextWord` (`PoiOpeningAt`). -/
theorem pool5AssociationProofBody_soundAt (w : Nat → BitVec 64) (d keccakBase : Nat)
    (hd : 2 * d < 64)
    (hbank : ∀ idx, idx < poiKeccakSlotCount d →
      ∀ r ∈ emitTurboShake12OneBlock (keccakBase + idx * 325), r.Sat w)
    (pub : Pool5PoiPubWires) (s : SlabSt) :
    SlabSoundAt w s (pool5AssociationProofBody d keccakBase pub)
      (fun out => out = pub ∧
        ∃ v : ValidPool5AssociationProof d
          (pub.poolScope.vals w) (pub.busSchema.val w)
          (pub.poiLinkCommit.vals w) (pub.cleanAssocRoot.vals w)
          (pub.badGapRoot.vals w) (pub.modeMask.val w),
          PoiOpeningAt w s.nextWord v) := by
  unfold pool5AssociationProofBody
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s) fun mInc s1 e1 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s1) fun mExc s2 e2 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s2) fun mBoth s3 e3 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertStrictOneHot3_sound w mInc mExc mBoth) s3)
    fun _ s4 e4 hModeOH => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertGatedEqConstW_sound w mInc pub.modeMask 0#64) s4)
    fun _ s5 e5 hM0 => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertGatedEqConstW_sound w mExc pub.modeMask 1#64) s5)
    fun _ s6 e6 hM1 => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertGatedEqConstW_sound w mBoth pub.modeMask 2#64) s6)
    fun _ s7 e7 hM2 => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s7) fun isDummyMask s8 e8 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertBoolW_sound w isDummyMask) s8)
    fun _ s9 e9 hDumBool => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s9) fun dummyFlag s10 e10 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (emitRow_sound w _) s10) fun _ s11 e11 hFlagRow => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s11) fun needClean s12 e12 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (emitRow_sound w _) s12) fun _ s13 e13 hNeedCleanRow => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s13) fun needGap s14 e14 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (emitRow_sound w _) s14) fun _ s15 e15 hNeedGapRow => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s15) fun noteCm s16 e16 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s16)
    fun depositLeafIdx s17 e17 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s17) fun busSalt s18 e18 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (absorbIntoSlotW_sound w _ busPortLinkTag
    (WVec.ofSingle pub.busSchema ++w noteCm ++w WVec.ofSingle depositLeafIdx ++w
      pub.poolScope ++w WVec.ofSingle dummyFlag ++w busSalt) poolDomain
    (hbank 0 (by unfold poiKeccakSlotCount; omega))) s18) fun poiCalc s19 e19 hPoiCalc => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertEqVec_sound w pub.poiLinkCommit poiCalc) s19)
    fun _ s20 e20 hPoiEq => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s20)
    fun assocLeafIdx s21 e21 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertShiftRightZeroW_sound w assocLeafIdx (2 * d) hd) s21)
    fun _ s22 e22 hAssocLt => ?_
  refine SlabSoundAt.bind (SlabSound.at (absorbIntoSlotW_sound w _ poiCleanLeafTag
    (WVec.ofSingle depositLeafIdx ++w noteCm) poolDomain
    (hbank 1 (by unfold poiKeccakSlotCount; omega))) s22) fun cleanLeaf s23 e23 hCleanLeaf => ?_
  refine SlabSoundAt.bind (SlabSound.at (quadMerkleClimbSlotW_sound w keccakBase
    (poiKeccakSlotCount d) 2 d hd (by unfold poiKeccakSlotCount; omega) hbank assocLeafIdx
    cleanLeaf) s23) fun cleanRootCalc s24 e24 ⟨psC, hclen, hcwf, hcroot, hcmod⟩ => ?_
  refine SlabSoundAt.bind (SlabSound.at
    (assertGatedEqVec_sound w needClean cleanRootCalc pub.cleanAssocRoot) s24)
    fun _ s25 e25 hCleanEq => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s25) fun oneW s26 e26 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertEqConstW_sound w oneW 1#64) s26)
    fun _ s27 e27 hOne => ?_
  refine SlabSoundAt.bind (SlabSound.at (addNoOverflowW_sound w depositLeafIdx oneW) s27)
    fun depositKey s28 e28 hDepKey => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s28) fun badGapLo s29 e29 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s29) fun badGapHi s30 e30 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertGatedLtW_sound w needGap badGapLo depositKey) s30)
    fun _ s31 e31 hLoLt => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertGatedLtW_sound w needGap depositKey badGapHi) s31)
    fun _ s32 e32 hHiGt => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s32) fun gapSlotIdx s33 e33 _ => ?_
  have n4 : s4.nextWord = s3.nextWord := congrArg (fun p => p.2.nextWord) e4
  have n5 : s5.nextWord = s4.nextWord := congrArg (fun p => p.2.nextWord) e5
  have n6 : s6.nextWord = s5.nextWord := congrArg (fun p => p.2.nextWord) e6
  have n7 : s7.nextWord = s6.nextWord := congrArg (fun p => p.2.nextWord) e7
  have n9 : s9.nextWord = s8.nextWord := congrArg (fun p => p.2.nextWord) e9
  have n11 : s11.nextWord = s10.nextWord := congrArg (fun p => p.2.nextWord) e11
  have n13 : s13.nextWord = s12.nextWord := congrArg (fun p => p.2.nextWord) e13
  have n15 : s15.nextWord = s14.nextWord := congrArg (fun p => p.2.nextWord) e15
  have n19 : s19.nextWord = s18.nextWord := congrArg (fun p => p.2.nextWord) e19
  have n20 : s20.nextWord = s19.nextWord := congrArg (fun p => p.2.nextWord) e20
  have n22 : s22.nextWord = s21.nextWord := congrArg (fun p => p.2.nextWord) e22
  have n23 : s23.nextWord = s22.nextWord := congrArg (fun p => p.2.nextWord) e23
  have n24 : s24.nextWord = s23.nextWord + d * 20 :=
    (foldRangeM_adv d cleanLeaf _ fun t cur =>
      quadMerkleStepSlotW_adv (keccakBase + (2 + t) * 325) assocLeafIdx t cur).of_run e24
  have n25 : s25.nextWord = s24.nextWord := congrArg (fun p => p.2.nextWord) e25
  have n27 : s27.nextWord = s26.nextWord := congrArg (fun p => p.2.nextWord) e27
  have n28 : s28.nextWord = s27.nextWord + 1 := congrArg (fun p => p.2.nextWord) e28
  have n31 : s31.nextWord = s30.nextWord + 1 := congrArg (fun p => p.2.nextWord) e31
  have n32 : s32.nextWord = s31.nextWord + 1 := congrArg (fun p => p.2.nextWord) e32
  have m1 := (allocPrivWord_run e1).2
  have m2 := (allocPrivWord_run e2).2
  have m3 := (allocPrivWord_run e3).2
  obtain ⟨pDum, m8⟩ := allocPrivWord_run e8
  have m10 := (allocPrivWord_run e10).2
  have m12 := (allocPrivWord_run e12).2
  have m14 := (allocPrivWord_run e14).2
  obtain ⟨pCm, m16⟩ := allocPrivVec_run w e16
  obtain ⟨pDep, m17⟩ := allocPrivWord_run e17
  obtain ⟨pBus, m18⟩ := allocPrivVec_run w e18
  obtain ⟨pAssoc, m21⟩ := allocPrivWord_run e21
  have m26 := (allocPrivWord_run e26).2
  obtain ⟨pLo, m29⟩ := allocPrivWord_run e29
  obtain ⟨pHi, m30⟩ := allocPrivWord_run e30
  obtain ⟨pGap, -⟩ := allocPrivWord_run e33
  have qDum : isDummyMask.val w = w (s.nextWord + 3) := by
    rw [pDum, show s7.nextWord = s.nextWord + 3 by omega]; rfl
  have qCm : noteCm.vals w = wordsAt w (s.nextWord + 7) 4 := by
    rw [pCm, show s15.nextWord = s.nextWord + 7 by omega]
  have qDep : depositLeafIdx.val w = w (s.nextWord + 11) := by
    rw [pDep, show s16.nextWord = s.nextWord + 11 by omega]; rfl
  have qBus : busSalt.vals w = wordsAt w (s.nextWord + 12) 4 := by
    rw [pBus, show s17.nextWord = s.nextWord + 12 by omega]
  have qAssoc : assocLeafIdx.val w = w (s.nextWord + 16) := by
    rw [pAssoc, show s20.nextWord = s.nextWord + 16 by omega]; rfl
  have qLo : badGapLo.val w = w (s.nextWord + 19 + 20 * d) := by
    rw [pLo, show s28.nextWord = s.nextWord + 19 + 20 * d by omega]; rfl
  have qHi : badGapHi.val w = w (s.nextWord + 20 + 20 * d) := by
    rw [pHi, show s29.nextWord = s.nextWord + 20 + 20 * d by omega]; rfl
  have qGap : gapSlotIdx.val w = w (s.nextWord + 23 + 20 * d) := by
    rw [pGap, show s32.nextWord = s.nextWord + 23 + 20 * d by omega]; rfl
  apply SlabSound.at
  apply (assertShiftRightZeroW_sound w gapSlotIdx (2 * d) hd).step; intro _ hGapLt
  apply (absorbIntoSlotW_sound w _ poiGapLeafTag
    (WVec.ofSingle badGapLo ++w WVec.ofSingle badGapHi) poolDomain
    (hbank (2 + d) (by unfold poiKeccakSlotCount; omega))).step; intro gapLeaf hGapLeaf
  apply (quadMerkleClimbSlotW_sound w keccakBase (poiKeccakSlotCount d) (3 + d) d hd
    (by unfold poiKeccakSlotCount; omega) hbank gapSlotIdx gapLeaf).step
  intro gapRootCalc ⟨psG, hglen, hgwf, hgroot, hgmod⟩
  apply (assertGatedEqVec_sound w needGap gapRootCalc pub.badGapRoot).step; intro _ hGapEq
  apply SlabSound.pure
  have hFlagEq : (isDummyMask.val w &&& 1#64) = dummyFlag.val w := by
    simp only [SlabAndRow.Sat, eval_const, WWord.eval_lin, BitVec.xor_eq_zero_iff] at hFlagRow
    exact hFlagRow
  have hNeedCleanEq : (~~~ isDummyMask.val w &&& (mInc.val w ^^^ mBoth.val w)) = needClean.val w := by
    simp only [SlabAndRow.Sat, eval_not, eval_xor, WWord.eval_lin, BitVec.xor_eq_zero_iff] at hNeedCleanRow
    exact hNeedCleanRow
  have hNeedGapEq : (~~~ isDummyMask.val w &&& (mExc.val w ^^^ mBoth.val w)) = needGap.val w := by
    simp only [SlabAndRow.Sat, eval_not, eval_xor, WWord.eval_lin, BitVec.xor_eq_zero_iff] at hNeedGapRow
    exact hNeedGapRow
  have hModeValid : pub.modeMask.val w = 0#64 ∨ pub.modeMask.val w = 1#64 ∨ pub.modeMask.val w = 2#64 := by
    rcases hModeOH with ⟨h0, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2⟩
    · exact Or.inl (hM0 h0)
    · exact Or.inr (Or.inl (hM1 h1))
    · exact Or.inr (Or.inr (hM2 h2))
  have hCleanLeafEq : cleanLeaf.vals w = assocCleanLeaf (depositLeafIdx.val w) (noteCm.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, assocCleanLeaf] using hCleanLeaf
  have hGapLeafEq : gapLeaf.vals w = assocGapLeaf (badGapLo.val w) (badGapHi.val w) := by
    simpa [turboShake1Block32_eq_hash32Lo, assocGapLeaf] using hGapLeaf
  have hDepKeyNat : (depositKey.val w).toNat = (depositLeafIdx.val w).toNat + 1 := by
    have h1 : (oneW.val w).toNat = 1 := by rw [hOne]; rfl
    omega
  have hKeyNoOv : (depositLeafIdx.val w).toNat + 1 < 2 ^ 64 := by
    have := (depositKey.val w).isLt; omega
  have hAssoc4 : (assocLeafIdx.val w).toNat < 4 ^ d := by rw [four_pow_eq_two_pow]; exact hAssocLt
  have hGap4 : (gapSlotIdx.val w).toNat < 4 ^ d := by rw [four_pow_eq_two_pow]; exact hGapLt
  have hWantClean : (pub.modeMask.val w = 0#64 ∨ pub.modeMask.val w = 2#64) →
      mInc.val w ^^^ mBoth.val w = BitVec.allOnes 64 := by
    intro hm
    rcases hModeOH with ⟨h0, _, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, _, h2⟩
    · rw [h0, h2, BitVec.xor_zero]
    · have hm1 := hM1 h1; rw [hm1] at hm
      rcases hm with h | h <;> exact absurd h (by decide)
    · rw [h0, h2, BitVec.zero_xor]
  have hWantGap : (pub.modeMask.val w = 1#64 ∨ pub.modeMask.val w = 2#64) →
      mExc.val w ^^^ mBoth.val w = BitVec.allOnes 64 := by
    intro hm
    rcases hModeOH with ⟨h0, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · have hm0 := hM0 h0; rw [hm0] at hm
      rcases hm with h | h <;> exact absurd h (by decide)
    · rw [h1, h2, BitVec.xor_zero]
    · rw [h1, h2, BitVec.zero_xor]
  rcases hDumBool with hNotDum | hIsDum
  · have hFlag0 : dummyFlag.val w = 0#64 := by rw [← hFlagEq, hNotDum, BitVec.zero_and]
    have hPoiFinal : pub.poiLinkCommit.vals w = poiBusCommit (pub.busSchema.val w)
        (noteCm.vals w) (depositLeafIdx.val w) (pub.poolScope.vals w) 0#64 (busSalt.vals w) := by
      rw [hPoiEq, hPoiCalc, turboShake1Block32_eq_hash32Lo]
      simp [poiBusCommit, poiBusWords, hFlag0, List.append_assoc]
    have hNC : (pub.modeMask.val w = 0#64 ∨ pub.modeMask.val w = 2#64) →
        needClean.val w = BitVec.allOnes 64 := fun hm => by
      rw [← hNeedCleanEq, hNotDum, BitVec.not_zero, hWantClean hm, BitVec.allOnes_and]
    have hNG : (pub.modeMask.val w = 1#64 ∨ pub.modeMask.val w = 2#64) →
        needGap.val w = BitVec.allOnes 64 := fun hm => by
      rw [← hNeedGapEq, hNotDum, BitVec.not_zero, hWantGap hm, BitVec.allOnes_and]
    refine ⟨rfl, ⟨false, noteCm.vals w, depositLeafIdx.val w, busSalt.vals w,
      assocLeafIdx.val w, gapSlotIdx.val w, badGapLo.val w, badGapHi.val w,
      noteCm.vals_length w, busSalt.vals_length w, hModeValid, by simpa using hPoiFinal,
      hAssoc4, hGap4, hKeyNoOv, ?_, ?_, ?_, ?_⟩,
      fun _ => qDum.symm.trans hNotDum, fun h => Bool.noConfusion h, qCm, qDep, qBus, qAssoc,
      qLo, qHi, qGap⟩
    · intro _ hm
      refine ⟨psC, hclen, hcwf, ?_, ?_⟩
      · rw [← hCleanLeafEq, ← hcroot, hCleanEq (hNC hm)]
      · rw [← hcmod, Nat.mod_eq_of_lt hAssocLt]
    · intro _ hm; have := hLoLt (hNG hm); omega
    · intro _ hm; have := hHiGt (hNG hm); omega
    · intro _ hm
      refine ⟨psG, hglen, hgwf, ?_, ?_⟩
      · rw [← hGapLeafEq, ← hgroot, hGapEq (hNG hm)]
      · rw [← hgmod, Nat.mod_eq_of_lt hGapLt]
  · have hFlag1 : dummyFlag.val w = 1#64 := by rw [← hFlagEq, hIsDum, BitVec.allOnes_and]
    have hPoiFinal : pub.poiLinkCommit.vals w = poiBusCommit (pub.busSchema.val w)
        (noteCm.vals w) (depositLeafIdx.val w) (pub.poolScope.vals w) 1#64 (busSalt.vals w) := by
      rw [hPoiEq, hPoiCalc, turboShake1Block32_eq_hash32Lo]
      simp [poiBusCommit, poiBusWords, hFlag1, List.append_assoc]
    exact ⟨rfl, ⟨true, noteCm.vals w, depositLeafIdx.val w, busSalt.vals w,
      assocLeafIdx.val w, gapSlotIdx.val w, badGapLo.val w, badGapHi.val w,
      noteCm.vals_length w, busSalt.vals_length w, hModeValid, by simpa using hPoiFinal,
      hAssoc4, hGap4, hKeyNoOv, (fun h _ => nomatch h), (fun h _ => nomatch h),
      (fun h _ => nomatch h), (fun h _ => nomatch h)⟩,
      fun h => Bool.noConfusion h, fun _ => qDum.symm.trans hIsDum, qCm, qDep, qBus, qAssoc,
      qLo, qHi, qGap⟩

/-- The state `pool5AssociationProofM d` runs its body from: after the `18` public words and the
`poiKeccakSlotCount d` bank slots. -/
def poiBodyEntry (d : Nat) : SlabSt :=
  ((allocKeccakBank (poiKeccakSlotCount d)).run (allocPool5PoiPub.run SlabSt.empty).2).2

theorem poiBodyEntry_nextWord (d : Nat) :
    (poiBodyEntry d).nextWord = 18 + 325 * poiKeccakSlotCount d := by
  show 18 + poiKeccakSlotCount d * 325 = _
  rw [Nat.mul_comm]

/-- **Circuit Soundness (`pool5AssociationProofCircuit_sat_implies_valid`, no hash assumption).**
A satisfying trace is a valid association proof of its statement whose openings are the trace's
own words (`PoiOpeningAt`) from the body's first word, `18 + 325 * poiKeccakSlotCount d`. -/
theorem pool5AssociationProofCircuit_sat_implies_valid (d : Nat) (hd : 2 * d < 64)
    (poolScope : List (BitVec 64)) (busSchema : BitVec 64)
    (poiLinkCommit cleanAssocRoot badGapRoot : List (BitVec 64)) (modeMask : BitVec 64)
    (hScope : poolScope.length = 4) (hPoi : poiLinkCommit.length = 4)
    (hClean : cleanAssocRoot.length = 4) (hGap : badGapRoot.length = 4)
    (w : Nat → BitVec 64)
    (hsat : (pool5AssociationProofCircuit d).Sat
      (mkPoiPubIo poolScope busSchema poiLinkCommit cleanAssocRoot badGapRoot modeMask) w) :
    ∃ v : ValidPool5AssociationProof d poolScope busSchema poiLinkCommit
      cleanAssocRoot badGapRoot modeMask,
      PoiOpeningAt w (18 + 325 * poiKeccakSlotCount d) v := by
  rw [sat_iff_blocks] at hsat
  obtain ⟨hio_raw, hblks, hand_raw, hmul_raw, _⟩ := hsat
  let rM := (pool5AssociationProofM d).run SlabSt.empty
  have hblk : (keccakBankBlock rM.1.2 (poiKeccakSlotCount d)).Sat [] w :=
    hblks _ (List.mem_singleton.2 rfl)
  have hbank : ∀ idx, idx < poiKeccakSlotCount d →
      ∀ r ∈ emitTurboShake12OneBlock (rM.1.2 + idx * 325), r.Sat w :=
    fun idx hidx => keccakBankBlock_sat_slot rM.1.2 (poiKeccakSlotCount d) idx hidx w hblk
  have hrows : rM.2.RowsSat w := (toCircuit_rows_iff w rM.2).1 ⟨hand_raw, hmul_raw⟩
  have hpubStep : (allocPool5PoiPub.run SlabSt.empty).2.pubIoRev.reverse.map w =
      (allocPool5PoiPub.run SlabSt.empty).1.toPubIo w := by
    have hp := (allocPool5PoiPub_pubSound w).pub_map SlabSt.empty
    simpa [SlabSt.empty] using hp
  have hrM_eq : rM.1.2 =
      ((allocKeccakBank (poiKeccakSlotCount d)).run (allocPool5PoiPub.run SlabSt.empty).2).1 := by
    simp [rM, pool5AssociationProofM]
  have hrM_pub : rM.1.1 = (allocPool5PoiPub.run SlabSt.empty).1 := by
    simp [rM, pool5AssociationProofM, pool5AssociationProofBody_fst]
  have hrM_ioRev : rM.2.pubIoRev = (allocPool5PoiPub.run SlabSt.empty).2.pubIoRev := by
    simp [rM, pool5AssociationProofM, pool5AssociationProofBody_pubIoRev]
  have hio : mkPoiPubIo poolScope busSchema poiLinkCommit cleanAssocRoot badGapRoot modeMask =
      rM.1.1.toPubIo w := by
    have h1 : (pool5AssociationProofCircuit d).pubIoWords = rM.2.pubIoRev.reverse := rfl
    rw [h1, hrM_ioRev, hpubStep, ← hrM_pub] at hio_raw
    exact hio_raw
  have hbodySat :
      ((pool5AssociationProofBody d rM.1.2 rM.1.1).run
        ((allocKeccakBank (poiKeccakSlotCount d)).run
          (allocPool5PoiPub.run SlabSt.empty).2).2).2.RowsSat w := by
    rw [hrM_pub, hrM_eq]
    simpa [rM, pool5AssociationProofM] using hrows
  have ⟨_, V, hV⟩ := pool5AssociationProofBody_soundAt w d rM.1.2 hd hbank rM.1.1 _ hbodySat
  rw [show ((allocKeccakBank (poiKeccakSlotCount d)).run
      (allocPool5PoiPub.run SlabSt.empty).2).2.nextWord = 18 + 325 * poiKeccakSlotCount d from
    poiBodyEntry_nextWord d] at hV
  let out := rM.1.1
  change mkPoiPubIo _ _ _ _ _ _ = out.toPubIo w at hio
  unfold mkPoiPubIo Pool5PoiPubWires.toPubIo at hio
  obtain ⟨h4, eModeL⟩ := List.append_inj hio (by simp [hScope, hPoi, hClean, hGap])
  obtain ⟨h3, eGap⟩ := List.append_inj h4 (by simp [hScope, hPoi, hClean])
  obtain ⟨h2, eClean⟩ := List.append_inj h3 (by simp [hScope, hPoi])
  obtain ⟨h1, ePoi⟩ := List.append_inj h2 (by simp [hScope])
  obtain ⟨eScope, eSchL⟩ := List.append_inj h1 (by simp [hScope])
  have eSch : busSchema = out.busSchema.val w := (List.cons.inj eSchL).1
  have eMode : modeMask = out.modeMask.val w := (List.cons.inj eModeL).1
  rw [eScope, eSch, ePoi, eClean, eGap, eMode]
  exact ⟨V, hV⟩

/-- Two satisfying traces checked against the same JoinSplit and policy yield the
v1 witnesses required by `tooth_poi_cannot_forge_dummy_for_real_input`, each with its openings at
its own trace's words. -/
theorem pool5AssociationProofCircuit_joinSplitV1 {d : Nat} (hd : 2 * d < 64)
    {scope link0 link1 clean gap : List (BitVec 64)}
    {mode : BitVec 64} {words0 words1 : List (BitVec 64)} {w0 w1 : Nat → BitVec 64}
    (hs0 : (pool5AssociationProofCircuit d).Sat words0 w0)
    (hs1 : (pool5AssociationProofCircuit d).Sat words1 w1)
    (h : checkJoinSplitPoiV1 scope link0 link1 clean gap mode words0 words1 = true) :
    (∃ v0 : ValidPool5AssociationProof d scope poiBusSchemaV1 link0 clean gap mode,
      PoiOpeningAt w0 (18 + 325 * poiKeccakSlotCount d) v0) ∧
    (∃ v1 : ValidPool5AssociationProof d scope poiBusSchemaV1 link1 clean gap mode,
      PoiOpeningAt w1 (18 + 325 * poiKeccakSlotCount d) v1) := by
  obtain ⟨⟨hs, hl0, hl1, hc, hg⟩, sat0, sat1⟩ := checkJoinSplitPoiV1_sound
    (fun io => (pool5AssociationProofCircuit d).Sat io w0)
    (fun io => (pool5AssociationProofCircuit d).Sat io w1) hs0 hs1 h
  exact ⟨pool5AssociationProofCircuit_sat_implies_valid d hd scope poiBusSchemaV1 link0 clean gap
      mode hs hl0 hc hg w0 sat0,
    pool5AssociationProofCircuit_sat_implies_valid d hd scope poiBusSchemaV1 link1 clean gap
      mode hs hl1 hc hg w1 sat1⟩

/-- **Tree-Level Soundness (`pool5AssociationProofCircuit_sound`):**
Against any clean association-set tree `cleanLeaves` (`pool5Root d cleanLeaves`) and any sorted-gap
bad-deposits tree `badGapLeaves` (`pool5Root d badGapLeaves`), every satisfying trace yields a
`ValidPool5AssociationProof` whose openings are the trace's own words (`PoiOpeningAt`, from word
`18 + 325 * poiKeccakSlotCount d`) and whose active branch(es) are `SlotResolved` in their
respective trees: the slot holds the leaf, or the leaf is the empty leaf, or a path from it reaches
the root at its index and every such path, the trace's own included, has two colliding node calls. -/
theorem pool5AssociationProofCircuit_sound (d : Nat) (hd : 2 * d < 64)
    (cleanLeaves badGapLeaves : Pool)
    (hclean : ∀ j leaf, cleanLeaves j = some leaf → leaf.length = 4)
    (hgap : ∀ j leaf, badGapLeaves j = some leaf → leaf.length = 4)
    (poolScope poiLinkCommit : List (BitVec 64)) (busSchema modeMask : BitVec 64)
    (hScope : poolScope.length = 4) (hPoi : poiLinkCommit.length = 4)
    (w : Nat → BitVec 64)
    (hsat : (pool5AssociationProofCircuit d).Sat
      (mkPoiPubIo poolScope busSchema poiLinkCommit
        (pool5Root d cleanLeaves) (pool5Root d badGapLeaves) modeMask) w) :
    ∃ (v : ValidPool5AssociationProof d poolScope busSchema poiLinkCommit
        (pool5Root d cleanLeaves) (pool5Root d badGapLeaves) modeMask),
      PoiOpeningAt w (18 + 325 * poiKeccakSlotCount d) v ∧
      (v.isDummy = false → (modeMask = 0#64 ∨ modeMask = 2#64) →
        SlotResolved d cleanLeaves (assocCleanLeaf v.depositLeafIdx v.noteCm) v.assocLeafIdx.toNat) ∧
      (v.isDummy = false → (modeMask = 1#64 ∨ modeMask = 2#64) →
        SlotResolved d badGapLeaves (assocGapLeaf v.badGapLo v.badGapHi) v.gapSlotIdx.toNat) := by
  have hCLen : (pool5Root d cleanLeaves).length = 4 :=
    treeNode_length (poolLeaf cleanLeaves) (poolLeaf_length cleanLeaves hclean) d 0
  have hGLen : (pool5Root d badGapLeaves).length = 4 :=
    treeNode_length (poolLeaf badGapLeaves) (poolLeaf_length badGapLeaves hgap) d 0
  obtain ⟨v, hv⟩ := pool5AssociationProofCircuit_sat_implies_valid d hd poolScope busSchema
    poiLinkCommit (pool5Root d cleanLeaves) (pool5Root d badGapLeaves) modeMask hScope hPoi hCLen
    hGLen w hsat
  exact ⟨v, hv,
    fun hr hm => slotResolved_of_member d cleanLeaves hclean rfl (v.hcleanMember hr hm),
    fun hr hm => slotResolved_of_member d badGapLeaves hgap rfl (v.hgapMember hr hm)⟩

/-! ## 5. Negative Falsifiability Teeth (Finite-Trace `TraceCollision` Only) -/

/-- **Negative Duplicate-Nullifier Tooth (`tooth_joinsplit_distinct_nullifiers_unsat`):**
A `Pool5JoinSplit` statement with `nf0 = nf1` is unconditionally unsatisfiable for every trace `w`. -/
theorem tooth_joinsplit_distinct_nullifiers_unsat (d : Nat) (hd : 2 * d < 64)
    (poolRoot poolScope nf cmOut0 cmOut1 pubAsset : List (BitVec 64))
    (publicWithdrawAmount relayerFee : BitVec 64)
    (relayerRecipientBinding poiLinkCommit0 poiLinkCommit1 : List (BitVec 64))
    (hRoot : poolRoot.length = 4) (hScope : poolScope.length = 4) (hNf : nf.length = 4)
    (hCm0 : cmOut0.length = 4) (hCm1 : cmOut1.length = 4) (hPubA : pubAsset.length = 4)
    (hBind : relayerRecipientBinding.length = 4)
    (hPoi0 : poiLinkCommit0.length = 4) (hPoi1 : poiLinkCommit1.length = 4)
    (w : Nat → BitVec 64) :
    ¬ (pool5JoinSplitCircuit d).Sat
      (mkJoinSplitPubIo poolRoot poolScope nf nf cmOut0 cmOut1 pubAsset
        publicWithdrawAmount relayerFee relayerRecipientBinding poiLinkCommit0 poiLinkCommit1) w := by
  intro hsat
  obtain ⟨v, -⟩ := pool5JoinSplitCircuit_sat_implies_valid d hd
    poolRoot poolScope nf nf cmOut0 cmOut1 pubAsset
    publicWithdrawAmount relayerFee relayerRecipientBinding poiLinkCommit0 poiLinkCommit1
    hRoot hScope hNf hNf hCm0 hCm1 hPubA hBind hPoi0 hPoi1 w hsat
  exact v.hnfDistinct rfl

/-- **Negative Duplicate-Nullifier Tooth, banked (`tooth_joinsplit_banked_distinct_nullifiers_unsat`).** -/
theorem tooth_joinsplit_banked_distinct_nullifiers_unsat (d stride : Nat) (counts : List Nat)
    (hd : 2 * d < 64) (hcounts : jsKeccakSlots d ≤ counts.sum)
    (poolRoot poolScope nf cmOut0 cmOut1 pubAsset : List (BitVec 64))
    (publicWithdrawAmount relayerFee : BitVec 64)
    (relayerRecipientBinding poiLinkCommit0 poiLinkCommit1 : List (BitVec 64))
    (hRoot : poolRoot.length = 4) (hScope : poolScope.length = 4) (hNf : nf.length = 4)
    (hCm0 : cmOut0.length = 4) (hCm1 : cmOut1.length = 4) (hPubA : pubAsset.length = 4)
    (hBind : relayerRecipientBinding.length = 4)
    (hPoi0 : poiLinkCommit0.length = 4) (hPoi1 : poiLinkCommit1.length = 4)
    (w : Nat → BitVec 64) :
    ¬ (pool5JoinSplitBankedCircuit d stride counts).Sat
      (mkJoinSplitPubIo poolRoot poolScope nf nf cmOut0 cmOut1 pubAsset
        publicWithdrawAmount relayerFee relayerRecipientBinding poiLinkCommit0 poiLinkCommit1) w := by
  intro hsat
  obtain ⟨v, -⟩ := pool5JoinSplitBankedCircuit_sat_implies_valid d stride counts hd hcounts
    poolRoot poolScope nf nf cmOut0 cmOut1 pubAsset
    publicWithdrawAmount relayerFee relayerRecipientBinding poiLinkCommit0 poiLinkCommit1
    hRoot hScope hNf hNf hCm0 hCm1 hPubA hBind hPoi0 hPoi1 w hsat
  exact v.hnfDistinct rfl

/-- **Negative Gasless Relayer Tamper Tooth (`tooth_joinsplit_relayer_tamper_collision`):**
If a user pins `relayerRecipientBinding = joinSplitBinding r0 rel0 fee0 w0 chain0 memo0`, then
ANY valid `Pool5JoinSplit` whose `(recipient, relayer, relayerFee, publicWithdrawAmount,
targetChainScope, memoHash)` differs from `(r0, rel0, fee0, w0, chain0, memo0)` (redirecting
recipient, hijacking relayer, inflating `relayerFee`, changing withdrawal, replaying on another
chain, or tampering `memoHash`) yields a concrete two-query finite `TraceCollision`. -/
theorem tooth_joinsplit_relayer_tamper_collision {d : Nat}
    {poolRoot poolScope nf0 nf1 cmOut0 cmOut1 pubAsset : List (BitVec 64)}
    {publicWithdrawAmount relayerFee : BitVec 64}
    {poiLinkCommit0 poiLinkCommit1 : List (BitVec 64)}
    (r0 rel0 chain0 memo0 : List (BitVec 64)) (fee0 w0 : BitVec 64)
    (hr0 : r0.length = 4) (hrel0 : rel0.length = 4)
    (hch0 : chain0.length = 4) (hmemo0 : memo0.length = 4)
    (v : ValidPool5JoinSplit d poolRoot poolScope nf0 nf1 cmOut0 cmOut1 pubAsset
      publicWithdrawAmount relayerFee
      (joinSplitBinding r0 rel0 fee0 w0 chain0 memo0) poiLinkCommit0 poiLinkCommit1)
    (htamper : (v.recipient, v.relayer, relayerFee, publicWithdrawAmount,
        v.targetChainScope, v.memoHash) ≠ (r0, rel0, fee0, w0, chain0, memo0)) :
    TraceCollision
        [(jsBindTag, joinSplitRouteHash v.recipient v.relayer v.targetChainScope ++
            [relayerFee, publicWithdrawAmount] ++ v.memoHash),
         (jsBindTag, joinSplitRouteHash r0 rel0 chain0 ++ [fee0, w0] ++ memo0)] ∨
      TraceCollision
        [(jsRouteTag, v.recipient ++ v.relayer ++ v.targetChainScope),
         (jsRouteTag, r0 ++ rel0 ++ chain0)] := by
  have hbind : hash32Lo jsBindTag
      (joinSplitRouteHash v.recipient v.relayer v.targetChainScope ++
        [relayerFee, publicWithdrawAmount] ++ v.memoHash) =
      hash32Lo jsBindTag (joinSplitRouteHash r0 rel0 chain0 ++ [fee0, w0] ++ memo0) :=
    v.hbinding.symm
  by_cases houter :
      joinSplitRouteHash v.recipient v.relayer v.targetChainScope ++
        [relayerFee, publicWithdrawAmount] ++ v.memoHash =
      joinSplitRouteHash r0 rel0 chain0 ++ [fee0, w0] ++ memo0
  · obtain ⟨hpre, ememo⟩ := List.append_inj houter (by simp [joinSplitRouteHash, hash32Lo])
    obtain ⟨eroute, evals⟩ := List.append_inj hpre (by simp [joinSplitRouteHash, hash32Lo])
    have efee : relayerFee = fee0 := (List.cons.inj evals).1
    have ew : publicWithdrawAmount = w0 := (List.cons.inj (List.cons.inj evals).2).1
    have hinnerNe : v.recipient ++ v.relayer ++ v.targetChainScope ≠ r0 ++ rel0 ++ chain0 := by
      intro heq
      obtain ⟨hrr, ech⟩ := List.append_inj heq (by simp [v.hrecipient, v.hrelayer, hr0, hrel0])
      obtain ⟨er, erel⟩ := List.append_inj hrr (by simp [v.hrecipient, hr0])
      exact htamper (by simp only [Prod.mk.injEq]; exact ⟨er, erel, efee, ew, ech, ememo⟩)
    have lb1 := joinSplitRouteHash_msg_bytes v.recipient v.relayer v.targetChainScope
      v.hrecipient v.hrelayer v.htargetChain
    have lb2 := joinSplitRouteHash_msg_bytes r0 rel0 chain0 hr0 hrel0 hch0
    exact Or.inr (TraceCollision.pair (by omega) (by omega) hinnerNe eroute)
  · have lb1 := joinSplitBinding_msg_bytes
      (joinSplitRouteHash v.recipient v.relayer v.targetChainScope) v.memoHash
      relayerFee publicWithdrawAmount rfl v.hmemoHash
    have lb2 := joinSplitBinding_msg_bytes
      (joinSplitRouteHash r0 rel0 chain0) memo0 fee0 w0 rfl hmemo0
    exact Or.inl (TraceCollision.pair (by omega) (by omega) houter hbind)

/-- **Negative Invalid-Mode Tooth (`tooth_poi_invalid_mode_unsat`):**
Any `modeMask ∉ {0, 1, 2}` is unconditionally unsatisfiable in `pool5AssociationProofCircuit`. -/
theorem tooth_poi_invalid_mode_unsat (d : Nat) (hd : 2 * d < 64)
    (poolScope : List (BitVec 64)) (busSchema : BitVec 64)
    (poiLinkCommit cleanAssocRoot badGapRoot : List (BitVec 64)) (modeMask : BitVec 64)
    (hScope : poolScope.length = 4) (hPoi : poiLinkCommit.length = 4)
    (hClean : cleanAssocRoot.length = 4) (hGap : badGapRoot.length = 4)
    (hBadMode : modeMask ≠ 0#64 ∧ modeMask ≠ 1#64 ∧ modeMask ≠ 2#64)
    (w : Nat → BitVec 64) :
    ¬ (pool5AssociationProofCircuit d).Sat
      (mkPoiPubIo poolScope busSchema poiLinkCommit cleanAssocRoot badGapRoot modeMask) w := by
  intro hsat
  obtain ⟨v, -⟩ := pool5AssociationProofCircuit_sat_implies_valid d hd
    poolScope busSchema poiLinkCommit cleanAssocRoot badGapRoot modeMask
    hScope hPoi hClean hGap w hsat
  rcases v.hmodeValid with h0 | h1 | h2
  · exact hBadMode.1 h0
  · exact hBadMode.2.1 h1
  · exact hBadMode.2.2 h2

/-- **One link, one deposit (`poi_link_same_input`).** A JoinSplit input and an association proof
with one `DRGLINK/BUS/v1` commitment, under the v1 schema and one scope, speak of the same deposit:
the association proof's note commitment, leaf index, dummy flag and salt are the input's, or the
two link calls are a `TraceCollision`. -/
theorem poi_link_same_input {dJs dPoi : Nat}
    {poolRoot poolScope txAsset nf poiLinkCommit cleanAssocRoot badGapRoot : List (BitVec 64)}
    {inVal modeMask : BitVec 64}
    (hScope : poolScope.length = 4)
    (vin : ValidJoinSplitInput dJs poolRoot poolScope txAsset nf poiLinkCommit inVal)
    (vpoi : ValidPool5AssociationProof dPoi poolScope poiBusSchemaV1 poiLinkCommit
      cleanAssocRoot badGapRoot modeMask) :
    (vpoi.noteCm = note5Commit vin.asset inVal
        (ownerRoot5 (pkPrf5 vin.skSpend) vin.guardRoot) vin.appTag vin.salt ∧
      vpoi.depositLeafIdx = vin.leafIdx ∧ vpoi.isDummy = vin.isDummy ∧
      vpoi.busSalt = vin.busSalt) ∨
    TraceCollision
      [(busPortLinkTag, [poiBusSchemaV1] ++
          poiBusWords (note5Commit vin.asset inVal
            (ownerRoot5 (pkPrf5 vin.skSpend) vin.guardRoot) vin.appTag vin.salt)
            vin.leafIdx poolScope (if vin.isDummy then 1#64 else 0#64) ++ vin.busSalt),
       (busPortLinkTag, [poiBusSchemaV1] ++
          poiBusWords vpoi.noteCm vpoi.depositLeafIdx poolScope
            (if vpoi.isDummy then 1#64 else 0#64) ++ vpoi.busSalt)] := by
  have heq : hash32Lo busPortLinkTag ([poiBusSchemaV1] ++
        poiBusWords (note5Commit vin.asset inVal
          (ownerRoot5 (pkPrf5 vin.skSpend) vin.guardRoot) vin.appTag vin.salt)
          vin.leafIdx poolScope (if vin.isDummy then 1#64 else 0#64) ++ vin.busSalt) =
      hash32Lo busPortLinkTag ([poiBusSchemaV1] ++
        poiBusWords vpoi.noteCm vpoi.depositLeafIdx poolScope
          (if vpoi.isDummy then 1#64 else 0#64) ++ vpoi.busSalt) :=
    vin.hpoiLink.symm.trans vpoi.hpoiLink
  by_cases hmsg : [poiBusSchemaV1] ++
        poiBusWords (note5Commit vin.asset inVal
          (ownerRoot5 (pkPrf5 vin.skSpend) vin.guardRoot) vin.appTag vin.salt)
          vin.leafIdx poolScope (if vin.isDummy then 1#64 else 0#64) ++ vin.busSalt =
      [poiBusSchemaV1] ++
        poiBusWords vpoi.noteCm vpoi.depositLeafIdx poolScope
          (if vpoi.isDummy then 1#64 else 0#64) ++ vpoi.busSalt
  · left
    unfold poiBusWords at hmsg
    obtain ⟨hpre, hsalt⟩ := List.append_inj hmsg
      (by simp [note5Commit, hash32Lo, vpoi.hcmLen, hScope])
    obtain ⟨_, hmid⟩ := List.append_inj hpre (by simp)
    obtain ⟨h3, hflagL⟩ := List.append_inj hmid
      (by simp [note5Commit, hash32Lo, vpoi.hcmLen, hScope])
    obtain ⟨h2, _⟩ := List.append_inj h3 (by simp [note5Commit, hash32Lo, vpoi.hcmLen])
    obtain ⟨hcm, hidxL⟩ := List.append_inj h2 (by simp [note5Commit, hash32Lo, vpoi.hcmLen])
    have hflag : (if vin.isDummy then 1#64 else 0#64 : BitVec 64) =
        (if vpoi.isDummy then 1#64 else 0#64) := (List.cons.inj hflagL).1
    have hdum : vpoi.isDummy = vin.isDummy := by
      cases h1 : vin.isDummy <;> cases h2 : vpoi.isDummy <;>
        first | rfl | (rw [h1, h2] at hflag; exact absurd hflag (by decide))
    exact ⟨hcm.symm, ((List.cons.inj hidxL).1).symm, hdum, hsalt.symm⟩
  · right
    have lb1 := poiBusCommit_msg_bytes poiBusSchemaV1 vin.leafIdx
      (if vin.isDummy then 1#64 else 0#64)
      (note5Commit vin.asset inVal (ownerRoot5 (pkPrf5 vin.skSpend) vin.guardRoot) vin.appTag vin.salt)
      poolScope vin.busSalt rfl hScope vin.hbusSalt
    have lb2 := poiBusCommit_msg_bytes poiBusSchemaV1 vpoi.depositLeafIdx
      (if vpoi.isDummy then 1#64 else 0#64)
      vpoi.noteCm poolScope vpoi.busSalt vpoi.hcmLen hScope vpoi.hbusSaltLen
    exact TraceCollision.pair (by omega) (by omega) hmsg heq

/-- **What an association proof says of a real input (`joinSplit_real_input_associated`).** For a
real JoinSplit input and an association proof with its link: in the modes that ask for it, the
clean tree holds `assocCleanLeaf` of the input's own leaf index and commitment, and a gap leaf of
the gap tree encloses the input's own key `leafIdx + 1`; or the two link calls are a
`TraceCollision`. -/
theorem joinSplit_real_input_associated {dJs dPoi : Nat}
    {poolRoot poolScope txAsset nf poiLinkCommit cleanAssocRoot badGapRoot : List (BitVec 64)}
    {inVal modeMask : BitVec 64}
    (hScope : poolScope.length = 4)
    (vin : ValidJoinSplitInput dJs poolRoot poolScope txAsset nf poiLinkCommit inVal)
    (vpoi : ValidPool5AssociationProof dPoi poolScope poiBusSchemaV1 poiLinkCommit
      cleanAssocRoot badGapRoot modeMask)
    (hreal : vin.isDummy = false) :
    (((modeMask = 0#64 ∨ modeMask = 2#64) →
        QuadMemberAt dPoi cleanAssocRoot
          (assocCleanLeaf vin.leafIdx (note5Commit vin.asset inVal
            (ownerRoot5 (pkPrf5 vin.skSpend) vin.guardRoot) vin.appTag vin.salt))
          vpoi.assocLeafIdx.toNat) ∧
      ((modeMask = 1#64 ∨ modeMask = 2#64) →
        vpoi.badGapLo.toNat < vin.leafIdx.toNat + 1 ∧
        vin.leafIdx.toNat + 1 < vpoi.badGapHi.toNat ∧
        QuadMemberAt dPoi badGapRoot (assocGapLeaf vpoi.badGapLo vpoi.badGapHi)
          vpoi.gapSlotIdx.toNat)) ∨
    TraceCollision
      [(busPortLinkTag, [poiBusSchemaV1] ++
          poiBusWords (note5Commit vin.asset inVal
            (ownerRoot5 (pkPrf5 vin.skSpend) vin.guardRoot) vin.appTag vin.salt)
            vin.leafIdx poolScope (if vin.isDummy then 1#64 else 0#64) ++ vin.busSalt),
       (busPortLinkTag, [poiBusSchemaV1] ++
          poiBusWords vpoi.noteCm vpoi.depositLeafIdx poolScope
            (if vpoi.isDummy then 1#64 else 0#64) ++ vpoi.busSalt)] := by
  rcases poi_link_same_input hScope vin vpoi with ⟨hcm, hidx, hdum, _⟩ | hc
  · left
    have hr : vpoi.isDummy = false := hdum.trans hreal
    refine ⟨fun hm => ?_, fun hm => ⟨?_, ?_, vpoi.hgapMember hr hm⟩⟩
    · have h := vpoi.hcleanMember hr hm
      rw [hidx, hcm] at h
      exact h
    · have h := vpoi.hgapLoLt hr hm
      rw [hidx] at h
      exact h
    · have h := vpoi.hgapHiGt hr hm
      rw [hidx] at h
      exact h
  · exact Or.inr hc

/-- **Negative Cross-Circuit Dummy-Spoof Tooth (`tooth_poi_cannot_forge_dummy_for_real_input`):**
If a real `Pool5JoinSplit` input (`vin.isDummy = false`) and a `Pool5AssociationProof`
(`vpoi.isDummy = true`) share the same `DRGLINK/BUS/v1` `poiLinkCommit` and `poiBusSchemaV1`,
they yield a concrete two-query finite `TraceCollision` on `busPortLinkTag`. -/
theorem tooth_poi_cannot_forge_dummy_for_real_input {dJs dPoi : Nat}
    {poolRoot poolScope txAsset nf poiLinkCommit cleanAssocRoot badGapRoot : List (BitVec 64)}
    {inVal modeMask : BitVec 64}
    (hScope : poolScope.length = 4)
    (vin : ValidJoinSplitInput dJs poolRoot poolScope txAsset nf poiLinkCommit inVal)
    (vpoi : ValidPool5AssociationProof dPoi poolScope poiBusSchemaV1 poiLinkCommit
      cleanAssocRoot badGapRoot modeMask)
    (hJsReal : vin.isDummy = false) (hPoiDummy : vpoi.isDummy = true) :
    TraceCollision
      [(busPortLinkTag, [poiBusSchemaV1] ++
          poiBusWords (note5Commit vin.asset inVal
            (ownerRoot5 (pkPrf5 vin.skSpend) vin.guardRoot) vin.appTag vin.salt)
            vin.leafIdx poolScope 0#64 ++ vin.busSalt),
       (busPortLinkTag, [poiBusSchemaV1] ++
          poiBusWords vpoi.noteCm vpoi.depositLeafIdx poolScope 1#64 ++ vpoi.busSalt)] := by
  have heq : hash32Lo busPortLinkTag ([poiBusSchemaV1] ++
        poiBusWords (note5Commit vin.asset inVal
          (ownerRoot5 (pkPrf5 vin.skSpend) vin.guardRoot) vin.appTag vin.salt)
          vin.leafIdx poolScope 0#64 ++ vin.busSalt) =
      hash32Lo busPortLinkTag ([poiBusSchemaV1] ++
        poiBusWords vpoi.noteCm vpoi.depositLeafIdx poolScope 1#64 ++ vpoi.busSalt) := by
    have h1 := vin.hpoiLink; rw [hJsReal] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := vpoi.hpoiLink; rw [hPoiDummy] at h2; simp only [↓reduceIte] at h2
    exact h1.symm.trans h2
  have hne : [poiBusSchemaV1] ++
        poiBusWords (note5Commit vin.asset inVal
          (ownerRoot5 (pkPrf5 vin.skSpend) vin.guardRoot) vin.appTag vin.salt)
          vin.leafIdx poolScope 0#64 ++ vin.busSalt ≠
      [poiBusSchemaV1] ++
        poiBusWords vpoi.noteCm vpoi.depositLeafIdx poolScope 1#64 ++ vpoi.busSalt := by
    intro hmsg
    unfold poiBusWords at hmsg
    obtain ⟨hpre, _⟩ := List.append_inj hmsg
      (by simp [note5Commit, hash32Lo, vpoi.hcmLen, hScope])
    obtain ⟨_, hmid⟩ := List.append_inj hpre (by simp)
    obtain ⟨_, hflagL⟩ := List.append_inj hmid
      (by simp [note5Commit, hash32Lo, vpoi.hcmLen, hScope])
    have h01 : (0#64 : BitVec 64) = 1#64 := (List.cons.inj hflagL).1
    exact absurd h01 (by decide)
  have lb1 := poiBusCommit_msg_bytes poiBusSchemaV1 vin.leafIdx 0#64
    (note5Commit vin.asset inVal (ownerRoot5 (pkPrf5 vin.skSpend) vin.guardRoot) vin.appTag vin.salt)
    poolScope vin.busSalt rfl hScope vin.hbusSalt
  have lb2 := poiBusCommit_msg_bytes poiBusSchemaV1 vpoi.depositLeafIdx 1#64
    vpoi.noteCm poolScope vpoi.busSalt vpoi.hcmLen hScope vpoi.hbusSaltLen
  exact TraceCollision.pair (by omega) (by omega) hne heq

/-- **Negative Sanctioned-Deposit Exclusion Tooth (`tooth_poi_bad_deposit_cannot_prove_exclusion`):**
If `badGapLeaves` stores a sorted-gap interval `(lo, hi)` at `v.gapSlotIdx` that excludes the
shifted key `v.depositLeafIdx.toNat + 1` (`¬ (lo.toNat < v.depositLeafIdx.toNat + 1 ∧
v.depositLeafIdx.toNat + 1 < hi.toNat)`), then proving exclusion (`modeMask ∈ {1, 2}`) for a real
note forces a concrete two-query finite `TraceCollision` on `poiGapLeafTag`. -/
theorem tooth_poi_bad_deposit_cannot_prove_exclusion {d : Nat} {badGapLeaves : Pool}
    {poolScope : List (BitVec 64)} {busSchema modeMask : BitVec 64}
    {poiLinkCommit cleanAssocRoot : List (BitVec 64)}
    (v : ValidPool5AssociationProof d poolScope busSchema poiLinkCommit
      cleanAssocRoot (pool5Root d badGapLeaves) modeMask)
    (hreal : v.isDummy = false) (hmode : modeMask = 1#64 ∨ modeMask = 2#64)
    (lo hi : BitVec 64)
    (hSlot : badGapLeaves v.gapSlotIdx.toNat = some (assocGapLeaf lo hi))
    (hOccupied : badGapLeaves v.gapSlotIdx.toNat = some (assocGapLeaf v.badGapLo v.badGapHi))
    (hBadDeposit : ¬ (lo.toNat < v.depositLeafIdx.toNat + 1 ∧ v.depositLeafIdx.toNat + 1 < hi.toNat)) :
    TraceCollision [(poiGapLeafTag, [v.badGapLo, v.badGapHi]), (poiGapLeafTag, [lo, hi])] := by
  have heq : assocGapLeaf v.badGapLo v.badGapHi = assocGapLeaf lo hi :=
    Option.some.inj (hOccupied.symm.trans hSlot)
  have hlo := v.hgapLoLt hreal hmode
  have hhi := v.hgapHiGt hreal hmode
  have hne : ([v.badGapLo, v.badGapHi] : List (BitVec 64)) ≠ [lo, hi] := by
    intro hpair
    have e1 : v.badGapLo = lo := (List.cons.inj hpair).1
    have e2 : v.badGapHi = hi := (List.cons.inj (List.cons.inj hpair).2).1
    rw [e1] at hlo
    rw [e2] at hhi
    exact hBadDeposit ⟨hlo, hhi⟩
  have lb1 := assocGapLeaf_msg_bytes v.badGapLo v.badGapHi
  have lb2 := assocGapLeaf_msg_bytes lo hi
  exact TraceCollision.pair (by omega) (by omega) hne heq

private theorem hash32Lo_out {s t : List UInt8} {a b : List (BitVec 64)}
    (h : hash32Lo s a = hash32Lo t b) :
    ∀ m < 4, turboShakeOut (s ++ a.flatMap le8) poolDomain m =
      turboShakeOut (t ++ b.flatMap le8) poolDomain m := by
  intro m hm
  simp only [hash32Lo, PoolSpend.hashOut, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  match m, hm with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

/-- **Scoped Read-Only Viewing Key Non-Spendability (`tooth_viewing_key_cannot_derive_nullifier`):**
1. For any PRF root `sPrf`, if `vkAuditFromPrf sPrf` equals `skSpendFromPrf sPrf` or
   `skSpendV1FromPrf sPrf`, then the two tagged messages, which differ, have the same first 32
   output bytes.
2. Whenever `vkAudit ≠ skSpend`:
   * Trying to derive the real note nullifier by substituting `vkAudit` for `skSpend` yields a
     concrete two-query finite `TraceCollision` on `nf5Tag`.
   * Trying to open the owner root `ownerRoot5 (pkPrf5 skSpend) guardRoot` using `vkAudit` yields
     a concrete two-query finite `TraceCollision` on `pk5Tag` or `own5Tag`. -/
theorem tooth_viewing_key_cannot_derive_nullifier
    (sPrf vkAudit skSpend cm poolScope guardRoot fakeGuard : List (BitVec 64))
    (leafIdx : BitVec 64)
    (hvk : vkAudit.length = 4) (hsk : skSpend.length = 4)
    (hcm : cm.length = 4) (hsc : poolScope.length = 4)
    (hg : guardRoot.length = 4) (hfg : fakeGuard.length = 4)
    (hDistinct : vkAudit ≠ skSpend) :
    (vkAuditFromPrf sPrf = skSpendFromPrf sPrf →
      viewAuditTag ++ sPrf.flatMap le8 ≠ spendKeyTag ++ sPrf.flatMap le8 ∧
      ∀ m < 4, turboShakeOut (viewAuditTag ++ sPrf.flatMap le8) poolDomain m =
        turboShakeOut (spendKeyTag ++ sPrf.flatMap le8) poolDomain m) ∧
    (vkAuditFromPrf sPrf = skSpendV1FromPrf sPrf →
      viewAuditTag ++ sPrf.flatMap le8 ≠ spendKeyV1Tag ++ sPrf.flatMap le8 ∧
      ∀ m < 4, turboShakeOut (viewAuditTag ++ sPrf.flatMap le8) poolDomain m =
        turboShakeOut (spendKeyV1Tag ++ sPrf.flatMap le8) poolDomain m) ∧
    (note5Nullifier vkAudit cm leafIdx poolScope = note5Nullifier skSpend cm leafIdx poolScope →
      TraceCollision
        [(nf5Tag, vkAudit ++ cm ++ [leafIdx] ++ poolScope),
         (nf5Tag, skSpend ++ cm ++ [leafIdx] ++ poolScope)]) ∧
    (ownerRoot5 (pkPrf5 vkAudit) fakeGuard = ownerRoot5 (pkPrf5 skSpend) guardRoot →
      TraceCollision [(pk5Tag, vkAudit), (pk5Tag, skSpend)] ∨
      TraceCollision
        [(own5Tag, pkPrf5 vkAudit ++ fakeGuard),
         (own5Tag, pkPrf5 skSpend ++ guardRoot)]) := by
  refine ⟨fun h => ⟨?_, hash32Lo_out h⟩, fun h => ⟨?_, hash32Lo_out h⟩, ?_, ?_⟩
  · intro heq
    have hlen := congrArg List.length heq
    simp only [List.length_append] at hlen
    have h1 : viewAuditTag.length = 22 := rfl
    have h2 : spendKeyTag.length = 21 := rfl
    omega
  · intro heq
    have hlen := congrArg List.length heq
    simp only [List.length_append] at hlen
    have h1 : viewAuditTag.length = 22 := rfl
    have h2 : spendKeyV1Tag.length = 17 := rfl
    omega
  · intro hnfEq
    have hne : vkAudit ++ cm ++ [leafIdx] ++ poolScope ≠ skSpend ++ cm ++ [leafIdx] ++ poolScope := by
      intro hmsg
      obtain ⟨h1, _⟩ := List.append_inj hmsg (by simp [hvk, hsk, hcm])
      obtain ⟨h2, _⟩ := List.append_inj h1 (by simp [hvk, hsk, hcm])
      obtain ⟨h3, _⟩ := List.append_inj h2 (by simp [hvk, hsk])
      exact hDistinct h3
    have lb1 := pool5Nullifier_msg_bytes vkAudit cm poolScope leafIdx hvk hcm hsc
    have lb2 := pool5Nullifier_msg_bytes skSpend cm poolScope leafIdx hsk hcm hsc
    exact TraceCollision.pair (by omega) (by omega) hne hnfEq
  · intro hownEq
    by_cases hpkEq : pkPrf5 vkAudit = pkPrf5 skSpend
    · have ht : pk5Tag.length = 14 := rfl
      exact Or.inl (TraceCollision.pair (by omega) (by omega) hDistinct hpkEq)
    · have hne : pkPrf5 vkAudit ++ fakeGuard ≠ pkPrf5 skSpend ++ guardRoot := by
        intro hmsg
        obtain ⟨epk, _⟩ := List.append_inj hmsg (by simp [pkPrf5, hash32Lo])
        exact hpkEq epk
      have lb1 := ownerRoot5_msg_bytes (pkPrf5 vkAudit) fakeGuard rfl hfg
      have lb2 := ownerRoot5_msg_bytes (pkPrf5 skSpend) guardRoot rfl hg
      exact Or.inr (TraceCollision.pair (by omega) (by omega) hne hownEq)

/-! ## 6. `WPRG` v1 & Compact `SLBC` v2 Emission -/

private def encodeJoinSplitWprg (c : SlabCircuit) : ByteArray :=
  encodeSlabCircuitWprg c 42 0 42

/-- Canonical `WPRG` v1 bytes of `pool5JoinSplitCircuit d` (`42` public words at offset `0`). -/
def pool5JoinSplitWprg (d : Nat) : ByteArray :=
  encodeJoinSplitWprg (pool5JoinSplitCircuit d)

/-- Canonical `SLBC` bytes of `pool5JoinSplitCircuit d`. -/
def pool5JoinSplitSlbc (d : Nat) : ByteArray :=
  encodeSlabCircuitSlbc (pool5JoinSplitCircuit d)

/-- Canonical `SLBC` v2 bytes of the banked `pool5JoinSplitBankedStd d`. -/
def pool5JoinSplitBankedSlbc (d : Nat) : ByteArray :=
  encodeSlabCircuitSlbc (pool5JoinSplitBankedStd d)

/-- Canonical compact `SLBC` v2 bytes (`1` `UniformRowBlock`) of `pool5AssociationProofCircuit d`. -/
def pool5AssociationProofSlbc (d : Nat) : ByteArray :=
  encodeSlabCircuitSlbc (pool5AssociationProofCircuit d)

-- The validity and bank-count theorems require this bit budget. Check
-- before constructing any rows or opening the destination for writing.
private def requireEmitterDepth (d : Nat) : IO Unit := do
  unless 2 * d < 64 do
    throw (IO.userError s!"Pool5 depth {d} exceeds the supported maximum of 31")

/-- Emit `pool5JoinSplitWprg d` to `outPath`. -/
def emitPool5JoinSplitWprg (d : Nat) (outPath : String) : IO Unit := do
  requireEmitterDepth d
  let c := pool5JoinSplitCircuit d
  let bytes := encodeJoinSplitWprg c
  IO.FS.writeBinFile outPath bytes
  IO.println s!"pool5-joinsplit d={d} wprg: words={c.numWords} pubIo={c.pubIoWords.length} andRows={c.andRows.length} terms={wprgTotalTerms c} bytes={bytes.size}"

/-- Emit `pool5JoinSplitSlbc d` to `outPath`. -/
def emitPool5JoinSplitSlbc (d : Nat) (outPath : String) : IO Unit := do
  requireEmitterDepth d
  let c := pool5JoinSplitCircuit d
  let bytes := encodeSlabCircuitSlbc c
  IO.FS.writeBinFile outPath bytes
  IO.println s!"pool5-joinsplit d={d} slbc: words={c.numWords} pubIo={c.pubIoWords.length} andRows={c.andRows.length} bytes={bytes.size}"

/-- Emit the banked `SLBC` v2 `pool5JoinSplitBankedSlbc d` to `outPath`. -/
def emitPool5JoinSplitBankedSlbc (d : Nat) (outPath : String) : IO Unit := do
  requireEmitterDepth d
  let c := pool5JoinSplitBankedStd d
  let bytes := encodeSlabCircuitSlbc c
  IO.FS.writeBinFile outPath bytes
  IO.println s!"pool5-joinsplit-banked d={d} slbc v2: words={c.numWords} pubIo={c.pubIoWords.length} flatAndRows={c.andRows.length} blocks={c.blocks.length} templateRows={(c.blocks.map (·.templateAndRows.length)).sum} bytes={bytes.size}"

/-- Emit compact `SLBC` v2 `pool5AssociationProofSlbc d` to `outPath`. -/
def emitPool5AssociationProofSlbc (d : Nat) (outPath : String) : IO Unit := do
  requireEmitterDepth d
  let c := pool5AssociationProofCircuit d
  let bytes := encodeSlabCircuitSlbc c
  IO.FS.writeBinFile outPath bytes
  IO.println s!"pool5-poi d={d} slbc v2: words={c.numWords} pubIo={c.pubIoWords.length} flatAndRows={c.andRows.length} blocks={c.blocks.length} totalAndRows={c.allAndRows.length} bytes={bytes.size}"

end PanZk.Pool.Pool5JoinSplitAndPoi

#assert_std_axioms
  PanZk.Pool.Pool5JoinSplitAndPoi.joinSplitRouteHash_msg_bytes
  PanZk.Pool.Pool5JoinSplitAndPoi.joinSplitBinding_msg_bytes
  PanZk.Pool.Pool5JoinSplitAndPoi.poiBusCommit_msg_bytes
  PanZk.Pool.Pool5JoinSplitAndPoi.assocCleanLeaf_msg_bytes
  PanZk.Pool.Pool5JoinSplitAndPoi.assocGapLeaf_msg_bytes
  PanZk.Pool.Pool5JoinSplitAndPoi.assertNeqVec4_sound
  PanZk.Pool.Pool5JoinSplitAndPoi.assertGatedLtW_sound
  PanZk.Pool.Pool5JoinSplitAndPoi.joinSplitInputW_soundAt
  PanZk.Pool.Pool5JoinSplitAndPoi.pool5JoinSplitBody_soundAt
  PanZk.Pool.Pool5JoinSplitAndPoi.pool5JoinSplitCircuit_sat_implies_valid
  PanZk.Pool.Pool5JoinSplitAndPoi.pool5JoinSplitCircuit_sound
  PanZk.Pool.Pool5JoinSplitAndPoi.joinSplitPubIo_eq
  PanZk.Pool.Pool5JoinSplitAndPoi.jsFlatHash_sound
  PanZk.Pool.Pool5JoinSplitAndPoi.jsBankHash_sound
  PanZk.Pool.Pool5JoinSplitAndPoi.pool5JoinSplitBankedCircuit_sat_implies_valid
  PanZk.Pool.Pool5JoinSplitAndPoi.pool5JoinSplitBankedCircuit_sound
  PanZk.Pool.Pool5JoinSplitAndPoi.jsBankCounts_sum
  PanZk.Pool.Pool5JoinSplitAndPoi.tooth_joinsplit_banked_distinct_nullifiers_unsat
  PanZk.Pool.Pool5JoinSplitAndPoi.pool5AssociationProofBody_soundAt
  PanZk.Pool.Pool5JoinSplitAndPoi.pool5AssociationProofCircuit_sat_implies_valid
  PanZk.Pool.Pool5JoinSplitAndPoi.checkJoinSplitPoiV1_sound
  PanZk.Pool.Pool5JoinSplitAndPoi.pool5AssociationProofCircuit_joinSplitV1
  PanZk.Pool.Pool5JoinSplitAndPoi.pool5AssociationProofCircuit_sound
  PanZk.Pool.Pool5JoinSplitAndPoi.tooth_joinsplit_distinct_nullifiers_unsat
  PanZk.Pool.Pool5JoinSplitAndPoi.tooth_joinsplit_relayer_tamper_collision
  PanZk.Pool.Pool5JoinSplitAndPoi.tooth_poi_invalid_mode_unsat
  PanZk.Pool.Pool5JoinSplitAndPoi.poi_link_same_input
  PanZk.Pool.Pool5JoinSplitAndPoi.joinSplit_real_input_associated
  PanZk.Pool.Pool5JoinSplitAndPoi.tooth_poi_cannot_forge_dummy_for_real_input
  PanZk.Pool.Pool5JoinSplitAndPoi.tooth_poi_bad_deposit_cannot_prove_exclusion
  PanZk.Pool.Pool5JoinSplitAndPoi.tooth_viewing_key_cannot_derive_nullifier
