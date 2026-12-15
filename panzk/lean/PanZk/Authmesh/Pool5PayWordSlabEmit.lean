import Dsig.Compiler.SlabDsl
import PanZk.Authmesh.CoReceiptFillSlabEmit

/-!
# `DRGPAYW/v1` Shielded PayWord Streaming Channel Sub-Protocol in `DRGPOOL5` (`SlabM` / `WPRG` v1)

Single-source Lean 4 specification, zero-magic-offset `SlabM` circuit construction, `WPRG` v1
emitter, negative falsifiability teeth, and machine-checked soundness proofs (`0 sorry`) collapsing
streaming `PayWord` micropayment tabs (`DTIK0001` / `DVCH0001` ticks for inference tokens &
onion relays) directly onto `DRGPOOL5`'s `135 B` `DrgPool5Note`:

1. **Exact `130-Byte` One-Block Channel `app_tag` (`payWordAppTag`):**
   `"DRGPAYW/v1" (10 B) || pay_root (32 B) || max_ticks (8 B) || unit_price (8 B)
    || expiry_slot (8 B) || payee_owner_root (32 B) || payer_refund_owner_root (32 B) = 130 B ≤ 135 B`
   absorbed in ONE `Keccak-p[1600,12]` block, with `app_tag ≠ [0; 4]` enforced in-circuit so
   channel notes are strictly domain-disjoint from standard `pool5SpendCircuit` notes.
2. **1-Note-1-Nullifier Law (`payWordChanKey`, `payWordNoteOwnerRoot`):**
   Binds `chanKey = TurboSHAKE256("DRGPAYW/CKEY/1" || appTag || chanSecret)[0..32]` (`78 B`) and
   `noteOwnerRoot = TurboSHAKE256("DRGPWOWN/1" || chanKey || payerRefundOwner)[0..32]` (`74 B`)
   directly into `cmIn = note5Commit(asset, depositAmt, noteOwnerRoot, appTag, saltIn)` (`135 B`),
   deriving one unique canonical `111 B` nullifier `nf = note5Nullifier(chanKey, cmIn, leafIdx, poolScope)`.
3. **Private Variable-Length `k`-Tick Hash Chain & Overflow-Free Split (`k ≤ max_ticks ≤ maxSteps`):**
   Verifies `payWordChain appTag tick_k k == pay_root` (`TurboSHAKE256` / `Keccak-p[1600,12]`
   domain-bound to `appTag`) via masked `maxSteps`-step iteration while simultaneously accumulating
   exact overflow-free `paid = k * unit_price` (0 `mulRows`, pure `SlabAndRow`s!) and enforcing
   `paid + refund = deposit_amt` over `Nat`.
4. **Authenticated Settler & Public Settle Mode (`settleMode ∈ {0, 1}`):**
   The prover opens `ownerRoot5 (pkPrf5 authSk) authGuard`. A tick settlement (`k > 0`,
   `settleMode = 0`) requires it to equal `payeeOwner`: only the recipient can settle ticks, so
   the payer, who knows every tick preimage and `chanSecret`, cannot front-run the recipient with
   a smaller `k`. A refund (`k = 0`, `settleMode = 1`) requires it to equal `payerRefundOwner`,
   pays the whole deposit back to the payer, and emits no payee note. `settleMode` is a public
   word: the verifier of a `settleMode = 1` statement must additionally check
   `currentSlot ≥ expirySlot`, so the payer can always recover an abandoned channel after expiry
   and never before.
5. **Zero-Graph-Leak Shielded Dual-Note Settlement (`26` Public `u64` Words):**
   Public statement exposes ONLY
   `(poolRoot, poolScope, nf, payeeProceedsCm, payerRefundCm, expirySlot, settleMode, binding)` —
   keeping `asset`, `deposit_amt`, `paid`, `refund`, `k`, `unit_price`, `pay_root`, `payee_owner_root`,
   and `payer_refund_owner_root` completely shielded inside the ZK proof!
-/

namespace PanZk.Authmesh.Pool5PayWord

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabKeccak
open Dsig.Compiler.SlabDsl
open PanZk.Authmesh.PoolSpend
  (hash32Lo nodeTag poolDomain QuadStep StepWF pathRoot treeNode treeNode_length pathIdx
   Pool poolLeaf poolLeaf_length SpongeQuery TraceCollision TraceCollision.pair
   TraceCollision.mono emptyLeaf encodeSlabCircuitWprg wprgTotalTerms)
open PanZk.Authmesh.Pool5Spend
  (pk5Tag own5Tag pkPrf5 ownerRoot5 note5Tag nf5Tag pool5Depth note5Words note5Commit
   note5Nullifier QuadMemberAt pool5Root SlotResolved slotResolved_of_member four_pow_eq_two_pow
   pool5_distinct_note_openings_collision)
open PanZk.Authmesh.CoReceiptFill
  (turboShake1Block32_eq_hash32Lo assertNonZeroVec4 assertNonZeroVec4_pubIoRev assertNonZeroVec4_sound
   selectMaskVec selectMaskVec_pubIoRev selectMaskVec_sound
   quadMerkleStepW quadMerkleStepW_pubIoRev quadMerkleClimbW_sound)

set_option autoImplicit false

/-! ## 1. Domain Tags & Pure Cryptographic Specifications -/

/-- `"DRGPWDOM/1"` (`10` bytes): `10 + 11 * 8 = 98 B ≤ 135 B` (1 block), binding all non-root
channel parameters `(maxTicks, unitPrice, expirySlot, payeeOwner, payerRefundOwner)` acyclically
so the payer derives `payRoot = H_{chanDomain}^{maxTicks}(paySeed)` BEFORE hashing `appTag`. -/
def payWordDomainTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x50, 0x57, 0x44, 0x4F, 0x4D, 0x2F, 0x31]

/-- `"DRGPAYW/v1"` (`10` bytes): `10 + 64 = 74 B ≤ 135 B` (1 `Keccak-p[1600,12]` block). -/
def payWordAppDomain : List UInt8 :=
  [0x44, 0x52, 0x47, 0x50, 0x41, 0x59, 0x57, 0x2F, 0x76, 0x31]

/-- `"DRGPAYW/CKEY/1"` (`14` bytes): `14 + 64 = 78 B ≤ 135 B` (1 block). -/
def payWordChanKeyTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x50, 0x41, 0x59, 0x57, 0x2F, 0x43, 0x4B, 0x45, 0x59, 0x2F, 0x31]

/-- `"DRGPWOWN/1"` (`10` bytes): `10 + 64 = 74 B ≤ 135 B` (1 block). -/
def payWordNoteOwnerTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x50, 0x57, 0x4F, 0x57, 0x4E, 0x2F, 0x31]

/-- `"DRGPW12\x01"` (`8` bytes): `8 + 64 = 72 B ≤ 135 B` (1 block). -/
def payWordStepTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x50, 0x57, 0x31, 0x32, 0x01]

/-- Acyclic `98 B` 1-block channel parameter domain digest binding
`(maxTicks, unitPrice, expirySlot, payeeOwner, payerRefundOwner)`. -/
def payWordChanDomain (maxTicks unitPrice expirySlot : BitVec 64)
    (payeeOwner payerRefundOwner : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo payWordDomainTag ([maxTicks, unitPrice, expirySlot] ++ payeeOwner ++ payerRefundOwner)

/-- Exact `74 B` 1-block `DRGPAYW/v1` channel `app_tag` committing to `payRoot` and `chanDomain`
(binding all 6 channel terms `(payRoot, maxTicks, unitPrice, expirySlot, payeeOwner, payerRefundOwner)`). -/
def payWordAppTag (payRoot : List (BitVec 64)) (maxTicks unitPrice expirySlot : BitVec 64)
    (payeeOwner payerRefundOwner : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo payWordAppDomain
    (payRoot ++ payWordChanDomain maxTicks unitPrice expirySlot payeeOwner payerRefundOwner)

/-- Channel-scoped settlement key (`78 B`, 1 block), isolating the payer's master `sk_spend`. -/
def payWordChanKey (appTag chanSecret : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo payWordChanKeyTag (appTag ++ chanSecret)

/-- Canonical channel note `owner_root` (`74 B`, 1 block), binding both `chanKey` and `payerRefundOwner`. -/
def payWordNoteOwnerRoot (chanKey payerRefundOwner : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo payWordNoteOwnerTag (chanKey ++ payerRefundOwner)

/-- One `Keccak-p[1600,12]` (`TurboSHAKE256`) PayWord hash-chain step domain-bound to `chanDomain` (`72 B`). -/
def payWordStep12 (chanDomain cur : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo payWordStepTag (chanDomain ++ cur)

/-- `k`-fold `TurboSHAKE256` PayWord hash chain: `H^k(start)` domain-bound to `chanDomain`. -/
def payWordChain (chanDomain start : List (BitVec 64)) : Nat → List (BitVec 64)
  | 0 => start
  | n + 1 => payWordStep12 chanDomain (payWordChain chanDomain start n)

theorem payWordChain_add (chanDomain start : List (BitVec 64)) (a b : Nat) :
    payWordChain chanDomain (payWordChain chanDomain start a) b = payWordChain chanDomain start (a + b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [payWordChain, ih]
    rfl

theorem payWordChanDomain_msg_bytes (payeeOwner payerRefundOwner : List (BitVec 64))
    (maxTicks unitPrice expirySlot : BitVec 64)
    (hp : payeeOwner.length = 4) (hf : payerRefundOwner.length = 4) :
    payWordDomainTag.length +
      8 * ([maxTicks, unitPrice, expirySlot] ++ payeeOwner ++ payerRefundOwner).length = 98 := by
  have htag : payWordDomainTag.length = 10 := rfl
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem payWordAppTag_msg_bytes (payRoot chanDomain : List (BitVec 64))
    (hr : payRoot.length = 4) (hd : chanDomain.length = 4) :
    payWordAppDomain.length + 8 * (payRoot ++ chanDomain).length = 74 := by
  have htag : payWordAppDomain.length = 10 := rfl
  simp only [List.length_append]
  omega

theorem payWordChanKey_msg_bytes (appTag chanSecret : List (BitVec 64))
    (ha : appTag.length = 4) (hc : chanSecret.length = 4) :
    payWordChanKeyTag.length + 8 * (appTag ++ chanSecret).length = 78 := by
  have htag : payWordChanKeyTag.length = 14 := rfl
  simp only [List.length_append]
  omega

theorem payWordNoteOwnerRoot_msg_bytes (chanKey payerRefundOwner : List (BitVec 64))
    (hk : chanKey.length = 4) (hf : payerRefundOwner.length = 4) :
    payWordNoteOwnerTag.length + 8 * (chanKey ++ payerRefundOwner).length = 74 := by
  have htag : payWordNoteOwnerTag.length = 10 := rfl
  simp only [List.length_append]
  omega

theorem payWordStep12_msg_bytes (appTag cur : List (BitVec 64))
    (ha : appTag.length = 4) (hc : cur.length = 4) :
    payWordStepTag.length + 8 * (appTag ++ cur).length = 72 := by
  have htag : payWordStepTag.length = 8 := rfl
  simp only [List.length_append]
  omega

/-! ## 2. Local `SlabM` Helpers (`isLtConstMaskW`, `assertLeConstW`, `maskWordW`) -/

private theorem sar63_of_srl63_loc (v : BitVec 64) :
    v.sshiftRight 63 = if (v >>> 63).toNat = 1 then BitVec.allOnes 64 else 0#64 := by
  have hmsb : (v >>> 63).toNat = v.msb.toNat := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have := v.isLt
    have : v.toNat / 2 ^ 63 < 2 := by omega
    by_cases hh : v.toNat / 2 ^ 63 % 2 = 1 <;> simp [hh] <;> omega
  rw [hmsb]
  cases hm : v.msb
  · simp only [Bool.toNat_false, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight]
    by_cases hi0 : i = 0
    · subst hi0; simpa [BitVec.msb_eq_getLsbD_last] using hm
    · simp [show ¬ (63 + i < 64) by omega, show ¬ (64 ≤ i) by omega, hm]
  · simp only [Bool.toNat_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_allOnes, decide_eq_true hi]
    by_cases hi0 : i = 0
    · subst hi0; simpa [BitVec.msb_eq_getLsbD_last] using hm
    · simp [show ¬ (63 + i < 64) by omega, show ¬ (64 ≤ i) by omega, hm]

/-- Compute exact certified boolean mask `m` such that:
`m.val w = BitVec.allOnes 64` iff `c.toNat < (x.val w).toNat`, and `0#64` otherwise
(2 auto-allocated private words, 2 AND rows). -/
def isLtConstMaskW (c : BitVec 64) (x : WWord) : SlabM WWord := do
  let carry ← allocPrivWord
  let m ← allocPrivWord
  emitRows
    [ carryRow (SlabLin.const c) x.lin.not (SlabLin.const 1#64) carry.idx
    , SlabAndRow.eqLin m.lin (SlabLin.shift carry.idx (.sar 63)).not ]
  return m

@[simp] theorem isLtConstMaskW_pubIoRev (c : BitVec 64) (x : WWord) (s : SlabSt) :
    ((isLtConstMaskW c x).run s).2.pubIoRev = s.pubIoRev := rfl

theorem isLtConstMaskW_sound (w : Nat → BitVec 64) (c : BitVec 64) (x : WWord) :
    SlabSound w (isLtConstMaskW c x)
      (fun m => m.val w = if c.toNat < (x.val w).toNat then BitVec.allOnes 64 else 0#64) := by
  unfold isLtConstMaskW
  apply (allocPrivWord_sound w).step; intro carry _
  apply (allocPrivWord_sound w).step; intro m _
  apply (emitRows_sound w _).step; intro _ hrows
  apply SlabSound.pure
  have hcr := hrows _ List.mem_cons_self
  have hmr := hrows _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hc := (carryRow_spec (by rw [eval_const]; exact one_bits) hcr).1
  rw [eval_const, eval_not, WWord.eval_lin, eval_const,
    show ((1#64 : BitVec 64).getLsbD 0).toNat = 1 from rfl] at hc
  have hlt := lt_iff_no_carry hc
  rw [eqLin_sat_iff, WWord.eval_lin, eval_not, eval_shift] at hmr
  have hsar : (SlabShiftOp.sar 63).eval (w carry.idx) = (w carry.idx).sshiftRight 63 := rfl
  rw [hsar, sar63_of_srl63_loc] at hmr
  rw [hmr]
  by_cases hcmp : c.toNat < (x.val w).toNat
  · have h0 : (w carry.idx >>> 63).toNat = 0 := hlt.2 hcmp
    simp [hcmp, h0]
  · have hne0 : (w carry.idx >>> 63).toNat ≠ 0 := fun h0 => hcmp (hlt.1 h0)
    have h1 : (w carry.idx >>> 63).toNat = 1 := by
      rw [hc] at hne0 ⊢
      split at hne0 <;> simp_all
    simp [hcmp, h1]

/-- Constrain `(x.val w).toNat ≤ c.toNat` (1 carry word, 2 AND rows). -/
def assertLeConstW (x : WWord) (c : BitVec 64) : SlabM Unit := do
  let carry ← allocPrivWord
  emitRows
    [ carryRow (SlabLin.const c) x.lin.not (SlabLin.const 1#64) carry.idx
    , topBitRow .always carry.idx 1#64 ]

@[simp] theorem assertLeConstW_pubIoRev (x : WWord) (c : BitVec 64) (s : SlabSt) :
    ((assertLeConstW x c).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertLeConstW_sound (w : Nat → BitVec 64) (x : WWord) (c : BitVec 64) :
    SlabSound w (assertLeConstW x c) (fun _ => (x.val w).toNat ≤ c.toNat) := by
  unfold assertLeConstW
  apply (allocPrivWord_sound w).step; intro carry _
  refine (emitRows_sound w _).weaken fun _ h => ?_
  have hAtom := Atom.compile_sound .always carry.idx (.le (.word x.idx) (.const c)) [] w h
    (by simp [Atom.compile]) trivial
  simpa [Atom.Holds, Op.val, Op.lin, eval_word, eval_const, WWord.val] using hAtom

/-- Elementwise mask-AND on one 64-bit word (`dst = mask &&& x`). -/
def maskWordW (mask x : WWord) : SlabM WWord := do
  let dst ← allocPrivWord
  emitRow ⟨mask.lin, x.lin, dst.lin⟩
  return dst

@[simp] theorem maskWordW_pubIoRev (mask x : WWord) (s : SlabSt) :
    ((maskWordW mask x).run s).2.pubIoRev = s.pubIoRev := rfl

theorem maskWordW_sound (w : Nat → BitVec 64) (mask x : WWord) :
    SlabSound w (maskWordW mask x)
      (fun dst =>
        (mask.val w = BitVec.allOnes 64 → dst.val w = x.val w) ∧
        (mask.val w = 0#64 → dst.val w = 0#64)) := by
  unfold maskWordW
  apply (allocPrivWord_sound w).step; intro dst _
  apply (emitRow_sound w _).step; intro _ hrow
  apply SlabSound.pure
  unfold SlabAndRow.Sat at hrow
  simp only [WWord.eval_lin] at hrow
  refine ⟨fun hm1 => ?_, fun hm0 => ?_⟩
  · rw [hm1, BitVec.allOnes_and, BitVec.xor_eq_zero_iff] at hrow; exact hrow.symm
  · rw [hm0, BitVec.zero_and, BitVec.zero_xor] at hrow; exact hrow

/-! ## 3. Public Statement (`26` Words) & Validated Settlement Witness -/

/-- Public statement handles of `pool5PayWordSettleCircuit` (`26` `u64` words — zero payer↔payee
graph or amount leaked on-chain!). `settleMode` is `0` for a recipient tick settlement and `1`
for a payer refund, which the verifier admits only once `currentSlot ≥ expirySlot`. -/
structure PayWordSettlePubWires where
  poolRoot        : WVec 4
  poolScope       : WVec 4
  nf              : WVec 4
  payeeProceedsCm : WVec 4
  payerRefundCm   : WVec 4
  expirySlot      : WWord
  settleMode      : WWord
  binding         : WVec 4

/-- Evaluate all `26` public statement words in wire order. -/
def PayWordSettlePubWires.toPubIo (p : PayWordSettlePubWires) (w : Nat → BitVec 64) :
    List (BitVec 64) :=
  p.poolRoot.vals w ++ p.poolScope.vals w ++ p.nf.vals w ++
    p.payeeProceedsCm.vals w ++ p.payerRefundCm.vals w ++
    [p.expirySlot.val w, p.settleMode.val w] ++ p.binding.vals w

/-- Decoded validity witness of a `DRGPAYW/v1` shielded PayWord channel settlement in `DRGPOOL5`. -/
structure ValidPayWordSettle (d maxSteps : Nat)
    (poolRoot poolScope nf payeeProceedsCm payerRefundCm : List (BitVec 64))
    (expirySlot settleMode : BitVec 64) : Type where
  asset            : List (BitVec 64)
  depositAmt       : BitVec 64
  saltIn           : List (BitVec 64)
  leafIdx          : BitVec 64
  chanSecret       : List (BitVec 64)
  payRoot          : List (BitVec 64)
  maxTicks         : BitVec 64
  unitPrice        : BitVec 64
  payeeOwner       : List (BitVec 64)
  payerRefundOwner : List (BitVec 64)
  k                : BitVec 64
  tickPreimage     : List (BitVec 64)
  paid             : BitVec 64
  refund           : BitVec 64
  payeeSalt        : List (BitVec 64)
  authSk           : List (BitVec 64)
  authGuard        : List (BitVec 64)
  hasset           : asset.length = 4
  hsaltIn          : saltIn.length = 3
  hchanSec         : chanSecret.length = 4
  hpayRoot         : payRoot.length = 4
  hpayeeOwn        : payeeOwner.length = 4
  hpayerOwn        : payerRefundOwner.length = 4
  htick            : tickPreimage.length = 4
  hpayeeSalt       : payeeSalt.length = 3
  hauthSk          : authSk.length = 4
  hauthGuard       : authGuard.length = 4
  happNonZero      : payWordAppTag payRoot maxTicks unitPrice expirySlot payeeOwner payerRefundOwner ≠
                       List.replicate 4 0#64
  hleafBound       : leafIdx.toNat < 4 ^ d
  hmode            : settleMode = if k = 0#64 then 1#64 else 0#64
  hauthPayee       : k ≠ 0#64 → payeeOwner = ownerRoot5 (pkPrf5 authSk) authGuard
  hauthPayer       : k = 0#64 → payerRefundOwner = ownerRoot5 (pkPrf5 authSk) authGuard
  hpricePos        : 0 < unitPrice.toNat
  hkLeMax          : k.toNat ≤ maxTicks.toNat
  hmaxLeSteps      : maxTicks.toNat ≤ maxSteps
  hchain           : payWordChain
                       (payWordChanDomain maxTicks unitPrice expirySlot payeeOwner payerRefundOwner)
                       tickPreimage k.toNat = payRoot
  hpaidMul         : paid.toNat = k.toNat * unitPrice.toNat
  hconserve        : paid.toNat + refund.toNat = depositAmt.toNat
  hmember          : QuadMemberAt d poolRoot
                       (note5Commit asset depositAmt
                         (payWordNoteOwnerRoot
                           (payWordChanKey
                             (payWordAppTag payRoot maxTicks unitPrice expirySlot payeeOwner payerRefundOwner)
                             chanSecret)
                           payerRefundOwner)
                         (payWordAppTag payRoot maxTicks unitPrice expirySlot payeeOwner payerRefundOwner)
                         saltIn)
                       leafIdx.toNat
  hnf              : nf = note5Nullifier
                       (payWordChanKey
                         (payWordAppTag payRoot maxTicks unitPrice expirySlot payeeOwner payerRefundOwner)
                         chanSecret)
                       (note5Commit asset depositAmt
                         (payWordNoteOwnerRoot
                           (payWordChanKey
                             (payWordAppTag payRoot maxTicks unitPrice expirySlot payeeOwner payerRefundOwner)
                             chanSecret)
                           payerRefundOwner)
                         (payWordAppTag payRoot maxTicks unitPrice expirySlot payeeOwner payerRefundOwner)
                         saltIn)
                       leafIdx poolScope
  hpayeeCm         : k ≠ 0#64 →
                       payeeProceedsCm = note5Commit asset paid payeeOwner (List.replicate 4 0#64) payeeSalt
  hpayeeZero       : k = 0#64 → payeeProceedsCm = List.replicate 4 0#64
  hrefundPos       : refund ≠ 0#64 →
                       payerRefundCm = note5Commit asset refund payerRefundOwner (List.replicate 4 0#64) saltIn
  hrefundZero      : refund = 0#64 → payerRefundCm = List.replicate 4 0#64

/-- The payer can enumerate every positive refund from the funded opening.
The actual tick count lies in the bounded search, even if a worker settles
a prefix. No envelope, worker secret or tick preimage enters the search. -/
theorem payword_refund_recoverable {d maxSteps : Nat}
    {root scope nf proceeds change : List (BitVec 64)} {expiry mode : BitVec 64}
    (v : ValidPayWordSettle d maxSteps root scope nf proceeds change expiry mode)
    (h : v.refund ≠ 0#64) :
    ∃ k : Nat, k ≤ v.maxTicks.toNat ∧ k ≤ maxSteps ∧
      change = note5Commit v.asset (BitVec.ofNat 64 (v.depositAmt.toNat - k * v.unitPrice.toNat))
        v.payerRefundOwner (List.replicate 4 0#64) v.saltIn := by
  refine ⟨v.k.toNat, v.hkLeMax, Nat.le_trans v.hkLeMax v.hmaxLeSteps, ?_⟩
  rw [← v.hpaidMul, ← v.hconserve, Nat.add_sub_cancel_left]
  simpa using v.hrefundPos h

/-! ## 4. Zero-Magic-Offset `SlabM` Circuit Construction -/

/-- Allocate the `26`-word public statement of `pool5PayWordSettleCircuit`. -/
def allocPayWordPub : SlabM PayWordSettlePubWires := do
  let poolRoot        ← allocPubVec 4
  let poolScope       ← allocPubVec 4
  let nf              ← allocPubVec 4
  let payeeProceedsCm ← allocPubVec 4
  let payerRefundCm   ← allocPubVec 4
  let expirySlot      ← allocPubWord
  let settleMode      ← allocPubWord
  let binding         ← allocPubVec 4
  return { poolRoot, poolScope, nf, payeeProceedsCm, payerRefundCm, expirySlot, settleMode,
           binding }

/-- One masked PayWord step: when `s < k`, hashes `cur` via `payWordStep12 appTag` and adds
`unitPrice` to `accPaid` without 64-bit overflow; otherwise leaves `(cur, accPaid)` unchanged. -/
def payWordStepW (appTag : WVec 4) (k unitPrice : WWord) (s : Nat)
    (st : WVec 4 × WWord) : SlabM (WVec 4 × WWord) := do
  let stepMask ← isLtConstMaskW (BitVec.ofNat 64 s) k
  let hashed   ← turboShake1BlockW payWordStepTag (appTag ++w st.1) poolDomain
  let nextCur  ← selectMaskVec stepMask hashed st.1
  let stepAdd  ← maskWordW stepMask unitPrice
  let nextPaid ← addNoOverflowW st.2 stepAdd
  return (nextCur, nextPaid)

@[simp] theorem payWordStepW_pubIoRev (appTag : WVec 4) (k unitPrice : WWord) (s : Nat)
    (st : WVec 4 × WWord) (stSt : SlabSt) :
    ((payWordStepW appTag k unitPrice s st).run stSt).2.pubIoRev = stSt.pubIoRev := by
  simp [payWordStepW]

/-- Private witness layout handles returned alongside `PayWordSettlePubWires` for compositional teeth. -/
structure PayWordPrivHandles where
  asset            : WVec 4
  depositAmt       : WWord
  saltIn           : WVec 3
  leafIdx          : WWord
  chanSecret       : WVec 4
  payRoot          : WVec 4
  maxTicks         : WWord
  unitPrice        : WWord
  payeeOwner       : WVec 4
  payerRefundOwner : WVec 4
  k                : WWord
  tickPreimage     : WVec 4
  refund           : WWord
  payeeSalt        : WVec 3

/-- Private body of `pool5PayWordSettleCircuit d maxSteps`. -/
def pool5PayWordBody (d maxSteps : Nat) (pub : PayWordSettlePubWires) :
    SlabM (PayWordSettlePubWires × PayWordPrivHandles) := do
  -- 1. Allocate private primary witness handles (52 words, zero magic indices):
  let asset            ← allocPrivVec 4
  let depositAmt       ← allocPrivWord
  let saltIn           ← allocPrivVec 3
  let leafIdx          ← allocPrivWord
  let chanSecret       ← allocPrivVec 4
  let payRoot          ← allocPrivVec 4
  let maxTicks         ← allocPrivWord
  let unitPrice        ← allocPrivWord
  let payeeOwner       ← allocPrivVec 4
  let payerRefundOwner ← allocPrivVec 4
  let k                ← allocPrivWord
  let tickPreimage     ← allocPrivVec 4
  let refund           ← allocPrivWord
  let payeeSalt        ← allocPrivVec 3
  let authSk           ← allocPrivVec 4
  let authGuard        ← allocPrivVec 4
  let zeroAppTag       ← allocPrivVec 4
  let zeroPaid         ← allocPrivWord
  -- 2. Zero constants, acyclic `98 B` `chanDomain`, and `74 B` `DRGPAYW/v1` `app_tag`:
  assertZeroVec zeroAppTag
  assertEqConstW zeroPaid 0#64
  let chanDomain ← turboShake1BlockW payWordDomainTag
    (WVec.ofSingle maxTicks ++w WVec.ofSingle unitPrice ++w
      WVec.ofSingle pub.expirySlot ++w payeeOwner ++w payerRefundOwner)
    poolDomain
  let appTag ← turboShake1BlockW payWordAppDomain (payRoot ++w chanDomain) poolDomain
  assertNonZeroVec4 appTag
  -- 3. Channel key, bound noteOwnerRoot, `135 B` channel note commitment, and `111 B` nullifier:
  let chanKey ← turboShake1BlockW payWordChanKeyTag (appTag ++w chanSecret) poolDomain
  let noteOwnerRoot ← turboShake1BlockW payWordNoteOwnerTag (chanKey ++w payerRefundOwner) poolDomain
  let cmIn ← turboShake1BlockW note5Tag
    (asset ++w WVec.ofSingle depositAmt ++w noteOwnerRoot ++w appTag ++w saltIn)
    poolDomain
  let nfCalc ← turboShake1BlockW nf5Tag
    (chanKey ++w cmIn ++w WVec.ofSingle leafIdx ++w pub.poolScope)
    poolDomain
  assertEqVec pub.nf nfCalc
  -- 4. Depth-`d` 4-ary `DRGPOOL5` Merkle path authenticated at exact `leafIdx`:
  assertShiftRightZeroW leafIdx (2 * d)
  let calcRoot ← foldRangeM d cmIn (fun t cur => quadMerkleStepW leafIdx t cur)
  assertEqVec pub.poolRoot calcRoot
  -- 5. Tick bounds (`k ≤ maxTicks ≤ maxSteps`, `0 < unitPrice`) and the public settle mode
  --    `settleMode = 1` iff `k = 0` (payer refund), `0` otherwise (recipient tick settlement):
  let kNz ← isNonZeroMaskW k
  emitRow ⟨kNz.lin.not, SlabLin.const 1#64, pub.settleMode.lin⟩
  assertNonZeroW unitPrice
  assertLeW k maxTicks
  assertLeConstW maxTicks (BitVec.ofNat 64 maxSteps)
  -- 5b. Settler authentication: the opened `ownerRoot5 (pkPrf5 authSk) authGuard` is the payee
  --     owner root when `k > 0` and the payer refund owner root when `k = 0`:
  let authPk ← turboShake1BlockW pk5Tag authSk poolDomain
  let authOwner ← turboShake1BlockW own5Tag (authPk ++w authGuard) poolDomain
  let expectedOwner ← selectMaskVec kNz payeeOwner payerRefundOwner
  assertEqVec expectedOwner authOwner
  -- 6. Masked `maxSteps`-step PayWord hash chain `H^k(tick_k) == payRoot` + overflow-free `paid = k * unitPrice`:
  let (finalCur, paid) ← foldRangeM maxSteps (tickPreimage, zeroPaid)
    (fun s st => payWordStepW chanDomain k unitPrice s st)
  assertEqVec finalCur payRoot
  -- 7. Exact overflow-free conservation `paid + refund = depositAmt`:
  assertAddNoOverflowW paid refund depositAmt
  -- 8. Shielded `PayeeProceedsNote(asset, paid, payeeOwner)` (none on a `k = 0` refund) & gated
  --    `PayerRefundNote(asset, refund, payerRefundOwner)`:
  let payeeCmCalc ← turboShake1BlockW note5Tag
    (asset ++w WVec.ofSingle paid ++w payeeOwner ++w zeroAppTag ++w payeeSalt)
    poolDomain
  assertGatedEqVec kNz pub.payeeProceedsCm payeeCmCalc
  assertZeroWhenMaskZeroVec kNz pub.payeeProceedsCm
  let hasRefundMask ← isNonZeroMaskW refund
  -- The payer already knows this private, per-channel salt. An independent
  -- worker-chosen salt would make the refund hostage to memo delivery.
  let refundCmCalc ← turboShake1BlockW note5Tag
    (asset ++w WVec.ofSingle refund ++w payerRefundOwner ++w zeroAppTag ++w saltIn)
    poolDomain
  assertGatedEqVec hasRefundMask pub.payerRefundCm refundCmCalc
  assertZeroWhenMaskZeroVec hasRefundMask pub.payerRefundCm
  return (pub, { asset, depositAmt, saltIn, leafIdx, chanSecret, payRoot, maxTicks, unitPrice,
                 payeeOwner, payerRefundOwner, k, tickPreimage, refund, payeeSalt })

theorem pool5PayWordBody_pubIoRev (d maxSteps : Nat) (pub : PayWordSettlePubWires) (s : SlabSt) :
    ((pool5PayWordBody d maxSteps pub).run s).2.pubIoRev = s.pubIoRev := by
  simp [pool5PayWordBody, foldRangeM_pubIoRev]

theorem pool5PayWordBody_fst_fst (d maxSteps : Nat) (pub : PayWordSettlePubWires) (s : SlabSt) :
    ((pool5PayWordBody d maxSteps pub).run s).1.1 = pub := by
  simp [pool5PayWordBody]

/-- Complete `SlabM` program for `DRGPAYW/v1` shielded PayWord channel settlement. -/
def pool5PayWordSettleM (d maxSteps : Nat) : SlabM (PayWordSettlePubWires × PayWordPrivHandles) := do
  let pub ← allocPayWordPub
  pool5PayWordBody d maxSteps pub

/-- Compiled `SlabCircuit` for `DRGPAYW/v1` shielded PayWord settlement at depth `d` and step cap `maxSteps`. -/
def pool5PayWordSettleCircuit (d maxSteps : Nat) : SlabCircuit :=
  SlabM.build (pool5PayWordSettleM d maxSteps)

/-! ## 5. Compositional `SlabM` Soundness Proofs -/

theorem allocPayWordPub_pubSound (w : Nat → BitVec 64) :
    SlabSoundPub w allocPayWordPub (fun p => p.toPubIo w) (fun _ => True) where
  pub_map s := by
    simp [allocPayWordPub, allocPubVec, allocPubWord, PayWordSettlePubWires.toPubIo,
      WWord.val, List.append_assoc]
  sound := ⟨fun _ _ => trivial⟩

theorem payWordStepW_sound (w : Nat → BitVec 64) (appTag : WVec 4) (k unitPrice : WWord)
    (s : Nat) (hs : s < 2 ^ 64) (st : WVec 4 × WWord) :
    SlabSound w (payWordStepW appTag k unitPrice s st)
      (fun out =>
        if s < (k.val w).toNat then
          out.1.vals w = payWordStep12 (appTag.vals w) (st.1.vals w) ∧
          (out.2.val w).toNat = (st.2.val w).toNat + (unitPrice.val w).toNat
        else
          out.1.vals w = st.1.vals w ∧
          (out.2.val w).toNat = (st.2.val w).toNat) := by
  unfold payWordStepW
  apply (isLtConstMaskW_sound w (BitVec.ofNat 64 s) k).step; intro stepMask hMask
  apply (turboShake1BlockW_sound w payWordStepTag (appTag ++w st.1) poolDomain).step; intro hashed hHash
  apply (selectMaskVec_sound w stepMask hashed st.1).step; intro nextCur ⟨hCur1, hCur0⟩
  apply (maskWordW_sound w stepMask unitPrice).step; intro stepAdd ⟨hAdd1, hAdd0⟩
  apply (addNoOverflowW_sound w st.2 stepAdd).step; intro nextPaid hSum
  apply SlabSound.pure
  have hsNat : (BitVec.ofNat 64 s).toNat = s := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
  rw [hsNat] at hMask
  by_cases hlt : s < (k.val w).toNat
  · simp only [hlt, ↓reduceIte] at hMask ⊢
    refine ⟨?_, ?_⟩
    · rw [hCur1 hMask]
      simpa [turboShake1Block32_eq_hash32Lo, payWordStep12] using hHash
    · rw [← hSum, hAdd1 hMask]
  · simp only [hlt, ↓reduceIte] at hMask ⊢
    refine ⟨hCur0 hMask, ?_⟩
    rw [← hSum, hAdd0 hMask, BitVec.toNat_zero, Nat.add_zero]

theorem payWordChainLoop_sound (w : Nat → BitVec 64) (maxSteps : Nat) (hSteps : maxSteps < 2 ^ 64)
    (appTag tickPreimage : WVec 4) (k unitPrice zeroPaid : WWord)
    (hZero : zeroPaid.val w = 0#64) :
    SlabSound w
      (foldRangeM maxSteps (tickPreimage, zeroPaid) (fun s st => payWordStepW appTag k unitPrice s st))
      (fun out =>
        out.1.vals w = payWordChain (appTag.vals w) (tickPreimage.vals w) (min maxSteps (k.val w).toNat) ∧
        (out.2.val w).toNat = min maxSteps (k.val w).toNat * (unitPrice.val w).toNat) := by
  refine foldRangeM_sound maxSteps (tickPreimage, zeroPaid)
    (fun s st => payWordStepW appTag k unitPrice s st)
    (fun t st =>
      st.1.vals w = payWordChain (appTag.vals w) (tickPreimage.vals w) (min t (k.val w).toNat) ∧
      (st.2.val w).toNat = min t (k.val w).toNat * (unitPrice.val w).toNat)
    ⟨rfl, by simp [hZero]⟩
    (fun s st hs ⟨hcur, hpaid⟩ => ?_)
  refine (payWordStepW_sound w appTag k unitPrice s (by omega) st).weaken fun out hstep => ?_
  by_cases hlt : s < (k.val w).toNat
  · simp only [hlt, ↓reduceIte] at hstep
    have hminS : min s (k.val w).toNat = s := Nat.min_eq_left (by omega)
    have hminS1 : min (s + 1) (k.val w).toNat = s + 1 := Nat.min_eq_left (by omega)
    rw [hminS] at hcur hpaid
    rw [hminS1]
    refine ⟨hstep.1.trans (by rw [hcur]; rfl), ?_⟩
    rw [hstep.2, hpaid, Nat.succ_mul]
  · simp only [hlt, ↓reduceIte] at hstep
    have hminS : min s (k.val w).toNat = (k.val w).toNat := Nat.min_eq_right (by omega)
    have hminS1 : min (s + 1) (k.val w).toNat = (k.val w).toNat := Nat.min_eq_right (by omega)
    rw [hminS] at hcur hpaid
    rw [hminS1]
    exact ⟨hstep.1.trans hcur, hstep.2.trans hpaid⟩

/-- Soundness of `pool5PayWordBody` returning both the `ValidPayWordSettle` witness and exact
wire-value correspondence on `PayWordPrivHandles`. -/
theorem pool5PayWordBody_sound (w : Nat → BitVec 64) (d maxSteps : Nat)
    (hd : 2 * d < 64) (hSteps : maxSteps < 2 ^ 64)
    (pub : PayWordSettlePubWires) :
    SlabSound w (pool5PayWordBody d maxSteps pub)
      (fun res => res.1 = pub ∧
        ∃ v : ValidPayWordSettle d maxSteps
          (pub.poolRoot.vals w) (pub.poolScope.vals w) (pub.nf.vals w)
          (pub.payeeProceedsCm.vals w) (pub.payerRefundCm.vals w) (pub.expirySlot.val w)
          (pub.settleMode.val w),
          v.k = res.2.k.val w ∧
          v.maxTicks = res.2.maxTicks.val w ∧
          v.unitPrice = res.2.unitPrice.val w ∧
          v.depositAmt = res.2.depositAmt.val w ∧
          v.refund = res.2.refund.val w ∧
          v.payRoot = res.2.payRoot.vals w ∧
          v.tickPreimage = res.2.tickPreimage.vals w ∧
          v.payeeOwner = res.2.payeeOwner.vals w ∧
          v.payerRefundOwner = res.2.payerRefundOwner.vals w) := by
  unfold pool5PayWordBody
  apply (allocPrivVec_sound w 4).step; intro asset _
  apply (allocPrivWord_sound w).step; intro depositAmt _
  apply (allocPrivVec_sound w 3).step; intro saltIn _
  apply (allocPrivWord_sound w).step; intro leafIdx _
  apply (allocPrivVec_sound w 4).step; intro chanSecret _
  apply (allocPrivVec_sound w 4).step; intro payRoot _
  apply (allocPrivWord_sound w).step; intro maxTicks _
  apply (allocPrivWord_sound w).step; intro unitPrice _
  apply (allocPrivVec_sound w 4).step; intro payeeOwner _
  apply (allocPrivVec_sound w 4).step; intro payerRefundOwner _
  apply (allocPrivWord_sound w).step; intro k _
  apply (allocPrivVec_sound w 4).step; intro tickPreimage _
  apply (allocPrivWord_sound w).step; intro refund _
  apply (allocPrivVec_sound w 3).step; intro payeeSalt _
  apply (allocPrivVec_sound w 4).step; intro authSk _
  apply (allocPrivVec_sound w 4).step; intro authGuard _
  apply (allocPrivVec_sound w 4).step; intro zeroAppTag _
  apply (allocPrivWord_sound w).step; intro zeroPaid _
  apply (assertZeroVec_sound w zeroAppTag).step; intro _ hZeroTag
  apply (assertEqConstW_sound w zeroPaid 0#64).step; intro _ hZeroPaid
  apply (turboShake1BlockW_sound w payWordDomainTag
    (WVec.ofSingle maxTicks ++w WVec.ofSingle unitPrice ++w
      WVec.ofSingle pub.expirySlot ++w payeeOwner ++w payerRefundOwner) poolDomain).step
  intro chanDomain hChanDom
  apply (turboShake1BlockW_sound w payWordAppDomain (payRoot ++w chanDomain) poolDomain).step
  intro appTag hAppTag
  apply (assertNonZeroVec4_sound w appTag).step; intro _ hAppNz
  apply (turboShake1BlockW_sound w payWordChanKeyTag (appTag ++w chanSecret) poolDomain).step
  intro chanKey hChanKey
  apply (turboShake1BlockW_sound w payWordNoteOwnerTag (chanKey ++w payerRefundOwner) poolDomain).step
  intro noteOwnerRoot hNoteOwn
  apply (turboShake1BlockW_sound w note5Tag
    (asset ++w WVec.ofSingle depositAmt ++w noteOwnerRoot ++w appTag ++w saltIn) poolDomain).step
  intro cmIn hCmIn
  apply (turboShake1BlockW_sound w nf5Tag
    (chanKey ++w cmIn ++w WVec.ofSingle leafIdx ++w pub.poolScope) poolDomain).step
  intro nfCalc hNfCalc
  apply (assertEqVec_sound w pub.nf nfCalc).step; intro _ hNfEq
  apply (assertShiftRightZeroW_sound w leafIdx (2 * d) hd).step; intro _ hLeafLt2d
  apply (quadMerkleClimbW_sound w d hd leafIdx cmIn).step
  intro calcRoot ⟨ps, hplen, hpwf, hpcur, hpmod⟩
  apply (assertEqVec_sound w pub.poolRoot calcRoot).step; intro _ hRootEq
  apply (isNonZeroMaskW_sound w k).step; intro kNz hKNz
  apply (emitRow_sound w _).step; intro _ hModeRow
  apply (assertNonZeroW_sound w unitPrice).step; intro _ hpriceNz
  apply (assertLeW_sound w k maxTicks).step; intro _ hkLeMax
  apply (assertLeConstW_sound w maxTicks (BitVec.ofNat 64 maxSteps)).step; intro _ hMaxLeSteps0
  apply (turboShake1BlockW_sound w pk5Tag authSk poolDomain).step; intro authPk hAuthPk
  apply (turboShake1BlockW_sound w own5Tag (authPk ++w authGuard) poolDomain).step
  intro authOwner hAuthOwner
  apply (selectMaskVec_sound w kNz payeeOwner payerRefundOwner).step
  intro expectedOwner ⟨hExpPayee, hExpPayer⟩
  apply (assertEqVec_sound w expectedOwner authOwner).step; intro _ hAuthEq
  apply (payWordChainLoop_sound w maxSteps hSteps chanDomain tickPreimage k unitPrice zeroPaid hZeroPaid).step
  intro loopOut ⟨hChainMin, hPaidMin⟩
  apply (assertEqVec_sound w loopOut.1 payRoot).step; intro _ hRootMatch
  apply (assertAddNoOverflowW_sound w loopOut.2 refund depositAmt).step; intro _ hConserve
  apply (turboShake1BlockW_sound w note5Tag
    (asset ++w WVec.ofSingle loopOut.2 ++w payeeOwner ++w zeroAppTag ++w payeeSalt) poolDomain).step
  intro payeeCmCalc hPayeeCm
  apply (assertGatedEqVec_sound w kNz pub.payeeProceedsCm payeeCmCalc).step; intro _ hPayeeOn
  apply (assertZeroWhenMaskZeroVec_sound w kNz pub.payeeProceedsCm).step; intro _ hPayeeOff
  apply (isNonZeroMaskW_sound w refund).step; intro hasRefundMask hHasRef
  apply (turboShake1BlockW_sound w note5Tag
    (asset ++w WVec.ofSingle refund ++w payerRefundOwner ++w zeroAppTag ++w saltIn) poolDomain).step
  intro refundCmCalc hRefundCm
  apply (assertGatedEqVec_sound w hasRefundMask pub.payerRefundCm refundCmCalc).step; intro _ hRefOn
  apply (assertZeroWhenMaskZeroVec_sound w hasRefundMask pub.payerRefundCm).step; intro _ hRefOff
  apply SlabSound.pure
  have hStepsNat : (BitVec.ofNat 64 maxSteps).toNat = maxSteps := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSteps]
  have hMaxLeSteps : (maxTicks.val w).toNat ≤ maxSteps := by rwa [hStepsNat] at hMaxLeSteps0
  have hMinEq : min maxSteps (k.val w).toNat = (k.val w).toNat := Nat.min_eq_right (by omega)
  have hDomEq : chanDomain.vals w =
      payWordChanDomain (maxTicks.val w) (unitPrice.val w) (pub.expirySlot.val w)
        (payeeOwner.vals w) (payerRefundOwner.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, payWordChanDomain, List.append_assoc] using hChanDom
  have hAppEq : appTag.vals w =
      payWordAppTag (payRoot.vals w) (maxTicks.val w) (unitPrice.val w) (pub.expirySlot.val w)
        (payeeOwner.vals w) (payerRefundOwner.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, payWordAppTag, hDomEq] using hAppTag
  have hCkEq : chanKey.vals w = payWordChanKey (appTag.vals w) (chanSecret.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, payWordChanKey] using hChanKey
  have hOwnEq : noteOwnerRoot.vals w = payWordNoteOwnerRoot (chanKey.vals w) (payerRefundOwner.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, payWordNoteOwnerRoot] using hNoteOwn
  have hCmInEq : cmIn.vals w =
      note5Commit (asset.vals w) (depositAmt.val w) (noteOwnerRoot.vals w) (appTag.vals w) (saltIn.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, note5Commit, note5Words, List.append_assoc] using hCmIn
  have hNfFull : pub.nf.vals w =
      note5Nullifier (chanKey.vals w) (cmIn.vals w) (leafIdx.val w) (pub.poolScope.vals w) := by
    rw [hNfEq, hNfCalc, turboShake1Block32_eq_hash32Lo]
    simp [note5Nullifier, List.append_assoc]
  have hKNz1 : k.val w ≠ 0#64 → kNz.val w = BitVec.allOnes 64 := fun h => by simp [hKNz, h]
  have hKNz0 : k.val w = 0#64 → kNz.val w = 0#64 := fun h => by simp [hKNz, h]
  have hMode : pub.settleMode.val w = if k.val w = 0#64 then 1#64 else 0#64 := by
    unfold SlabAndRow.Sat at hModeRow
    simp only [eval_not, WWord.eval_lin, eval_const] at hModeRow
    by_cases hk0 : k.val w = 0#64
    · rw [hKNz0 hk0, BitVec.not_zero, BitVec.allOnes_and, BitVec.xor_eq_zero_iff] at hModeRow
      simp only [hk0, ↓reduceIte]
      exact hModeRow.symm
    · have hz : (~~~ BitVec.allOnes 64 &&& 1#64) = 0#64 := by decide
      rw [hKNz1 hk0, hz, BitVec.zero_xor] at hModeRow
      simp only [hk0, ↓reduceIte]
      exact hModeRow
  have hAuthOwnEq : authOwner.vals w = ownerRoot5 (pkPrf5 (authSk.vals w)) (authGuard.vals w) := by
    have hpkEq : authPk.vals w = pkPrf5 (authSk.vals w) := by
      simpa [turboShake1Block32_eq_hash32Lo, pkPrf5] using hAuthPk
    simpa [turboShake1Block32_eq_hash32Lo, ownerRoot5, hpkEq] using hAuthOwner
  have hAuthPayee : k.val w ≠ 0#64 →
      payeeOwner.vals w = ownerRoot5 (pkPrf5 (authSk.vals w)) (authGuard.vals w) := fun h => by
    rw [← hAuthOwnEq, ← hAuthEq, hExpPayee (hKNz1 h)]
  have hAuthPayer : k.val w = 0#64 →
      payerRefundOwner.vals w = ownerRoot5 (pkPrf5 (authSk.vals w)) (authGuard.vals w) := fun h => by
    rw [← hAuthOwnEq, ← hAuthEq, hExpPayer (hKNz0 h)]
  have hpricePos : 0 < (unitPrice.val w).toNat := by
    rcases Nat.eq_zero_or_pos (unitPrice.val w).toNat with h0 | hp
    · exact absurd (BitVec.eq_of_toNat_eq h0) hpriceNz
    · exact hp
  have hLeafLt4d : (leafIdx.val w).toNat < 4 ^ d := by
    rw [four_pow_eq_two_pow]; exact hLeafLt2d
  have hMem : QuadMemberAt d (pub.poolRoot.vals w) (cmIn.vals w) (leafIdx.val w).toNat := by
    refine ⟨ps, hplen, hpwf, ?_, ?_⟩
    · rw [← hpcur, hRootEq]
    · rw [← hpmod, Nat.mod_eq_of_lt hLeafLt2d]
  have hChainFinal : payWordChain (chanDomain.vals w) (tickPreimage.vals w) (k.val w).toNat = payRoot.vals w := by
    rw [← hMinEq, ← hChainMin, hRootMatch]
  have hPaidFinal : (loopOut.2.val w).toNat = (k.val w).toNat * (unitPrice.val w).toNat := by
    rw [hPaidMin, hMinEq]
  have hPayeeFinal : k.val w ≠ 0#64 → pub.payeeProceedsCm.vals w =
      note5Commit (asset.vals w) (loopOut.2.val w) (payeeOwner.vals w) (List.replicate 4 0#64) (payeeSalt.vals w) := by
    intro hk
    rw [hPayeeOn (hKNz1 hk)]
    simpa [turboShake1Block32_eq_hash32Lo, note5Commit, note5Words, hZeroTag, List.append_assoc] using hPayeeCm
  have hPayeeZero : k.val w = 0#64 → pub.payeeProceedsCm.vals w = List.replicate 4 0#64 :=
    fun hk => hPayeeOff (hKNz0 hk)
  have hRefPos : refund.val w ≠ 0#64 →
      pub.payerRefundCm.vals w =
        note5Commit (asset.vals w) (refund.val w) (payerRefundOwner.vals w) (List.replicate 4 0#64) (saltIn.vals w) := by
    intro hnz
    have hm1 : hasRefundMask.val w = BitVec.allOnes 64 := by simp [hHasRef, hnz]
    rw [hRefOn hm1]
    simpa [turboShake1Block32_eq_hash32Lo, note5Commit, note5Words, hZeroTag, List.append_assoc] using hRefundCm
  have hRefZero : refund.val w = 0#64 → pub.payerRefundCm.vals w = List.replicate 4 0#64 := by
    intro hz
    have hm0 : hasRefundMask.val w = 0#64 := by simp [hHasRef, hz]
    exact hRefOff hm0
  rw [hCmInEq, hOwnEq, hCkEq, hAppEq] at hMem hNfFull
  rw [hAppEq] at hAppNz
  rw [hDomEq] at hChainFinal
  exact ⟨rfl,
    ⟨asset.vals w, depositAmt.val w, saltIn.vals w, leafIdx.val w, chanSecret.vals w,
     payRoot.vals w, maxTicks.val w, unitPrice.val w, payeeOwner.vals w, payerRefundOwner.vals w,
     k.val w, tickPreimage.vals w, loopOut.2.val w, refund.val w, payeeSalt.vals w,
     authSk.vals w, authGuard.vals w,
     asset.vals_length w, saltIn.vals_length w, chanSecret.vals_length w, payRoot.vals_length w,
     payeeOwner.vals_length w, payerRefundOwner.vals_length w, tickPreimage.vals_length w,
     payeeSalt.vals_length w, authSk.vals_length w,
     authGuard.vals_length w,
     hAppNz, hLeafLt4d, hMode, hAuthPayee, hAuthPayer, hpricePos, hkLeMax, hMaxLeSteps, hChainFinal,
     hPaidFinal, hConserve, hMem, hNfFull, hPayeeFinal, hPayeeZero, hRefPos, hRefZero⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Host gate for a receipt verified over exactly `words`. Supply the live clock and
the binding recomputed from the program, pool, expiry, mode, recipients and memo.
This models `check_onchain_invariants` and the exact public words, leaving the
receipt verifier, account digest and single-use nullifier to the host. -/
def checkPayWordHost (currentSlot expirySlot settleMode : BitVec 64)
    (root scope nf proceeds change expectedBinding words : List (BitVec 64)) : Bool :=
  let zero := List.replicate 4 0#64
  decide (
    (root.length = 4 ∧ scope.length = 4 ∧ nf.length = 4 ∧ proceeds.length = 4 ∧
      change.length = 4 ∧ expectedBinding.length = 4) ∧
    words = root ++ scope ++ nf ++ proceeds ++ change ++ [expirySlot, settleMode] ++ expectedBinding ∧
    nf ≠ zero ∧
    ((settleMode = 0#64 ∧ proceeds ≠ zero) ∨
      (settleMode = 1#64 ∧ expirySlot.toNat ≤ currentSlot.toNat ∧ proceeds = zero ∧ change ≠ zero)))

/-- Transport a verified statement to the public IO consumed by the circuit theorem.
Tick claims remain admissible after expiry while the channel is unspent. -/
theorem checkPayWordHost_sound {currentSlot expirySlot settleMode : BitVec 64}
    {root scope nf proceeds change expectedBinding words : List (BitVec 64)}
    (Verified : List (BitVec 64) → Prop) (hv : Verified words)
    (h : checkPayWordHost currentSlot expirySlot settleMode root scope nf proceeds change
      expectedBinding words = true) :
    (root.length = 4 ∧ scope.length = 4 ∧ nf.length = 4 ∧ proceeds.length = 4 ∧
      change.length = 4 ∧ expectedBinding.length = 4) ∧
    Verified (root ++ scope ++ nf ++ proceeds ++ change ++ [expirySlot, settleMode] ++ expectedBinding) ∧
    (settleMode = 1#64 → expirySlot.toNat ≤ currentSlot.toNat) := by
  simp only [checkPayWordHost, decide_eq_true_eq] at h
  obtain ⟨lens, eq, _, mode⟩ := h
  refine ⟨lens, eq ▸ hv, ?_⟩
  intro refund
  rcases mode with ⟨tick, _⟩ | ⟨_, late, _⟩
  · exact absurd (tick.symm.trans refund) (by decide)
  · exact late

/-- **Circuit Soundness (no hash assumption):**
Every satisfying trace of `pool5PayWordSettleCircuit d maxSteps` yields a `ValidPayWordSettle`. -/
theorem pool5PayWordSettleCircuit_sat_implies_valid (d maxSteps : Nat)
    (hd : 2 * d < 64) (hSteps : maxSteps < 2 ^ 64)
    (poolRoot poolScope nf payeeProceedsCm payerRefundCm binding : List (BitVec 64))
    (expirySlot settleMode : BitVec 64)
    (hRoot : poolRoot.length = 4) (hScope : poolScope.length = 4) (hNf : nf.length = 4)
    (hPayee : payeeProceedsCm.length = 4) (hRefund : payerRefundCm.length = 4)
    (_hBind : binding.length = 4)
    (w : Nat → BitVec 64)
    (hsat : (pool5PayWordSettleCircuit d maxSteps).Sat
      (poolRoot ++ poolScope ++ nf ++ payeeProceedsCm ++ payerRefundCm ++ [expirySlot, settleMode] ++ binding) w) :
    let priv := ((pool5PayWordSettleM d maxSteps).run SlabSt.empty).1.2
    ∃ v : ValidPayWordSettle d maxSteps poolRoot poolScope nf payeeProceedsCm payerRefundCm expirySlot
        settleMode,
      v.k = priv.k.val w ∧
      v.maxTicks = priv.maxTicks.val w ∧
      v.unitPrice = priv.unitPrice.val w ∧
      v.depositAmt = priv.depositAmt.val w ∧
      v.refund = priv.refund.val w ∧
      v.payRoot = priv.payRoot.vals w ∧
      v.tickPreimage = priv.tickPreimage.vals w ∧
      v.payeeOwner = priv.payeeOwner.vals w ∧
      v.payerRefundOwner = priv.payerRefundOwner.vals w := by
  have hSpec : SlabSoundPub w (pool5PayWordSettleM d maxSteps)
      (fun res => res.1.toPubIo w)
      (fun res =>
        ∃ v : ValidPayWordSettle d maxSteps
          (res.1.poolRoot.vals w) (res.1.poolScope.vals w) (res.1.nf.vals w)
          (res.1.payeeProceedsCm.vals w) (res.1.payerRefundCm.vals w) (res.1.expirySlot.val w)
          (res.1.settleMode.val w),
          v.k = res.2.k.val w ∧
          v.maxTicks = res.2.maxTicks.val w ∧
          v.unitPrice = res.2.unitPrice.val w ∧
          v.depositAmt = res.2.depositAmt.val w ∧
          v.refund = res.2.refund.val w ∧
          v.payRoot = res.2.payRoot.vals w ∧
          v.tickPreimage = res.2.tickPreimage.vals w ∧
          v.payeeOwner = res.2.payeeOwner.vals w ∧
          v.payerRefundOwner = res.2.payerRefundOwner.vals w) := by
    unfold pool5PayWordSettleM
    refine (allocPayWordPub_pubSound w).then_priv
      (fun pub s => pool5PayWordBody_pubIoRev d maxSteps pub s)
      (fun pub s => by rw [pool5PayWordBody_fst_fst])
      (fun pub _ => ?_)
    refine (pool5PayWordBody_sound w d maxSteps hd hSteps pub).weaken fun res ⟨hEq, hVal⟩ => ?_
    rwa [hEq]
  obtain ⟨hio, hVal⟩ := SlabM.run_sound hSpec hsat
  let res := ((pool5PayWordSettleM d maxSteps).run SlabSt.empty).1
  change _ = res.1.toPubIo w at hio
  unfold PayWordSettlePubWires.toPubIo at hio
  obtain ⟨h5, _⟩ := List.append_inj hio (by simp [hRoot, hScope, hNf, hPayee, hRefund])
  obtain ⟨h4, eExp⟩ := List.append_inj h5 (by simp [hRoot, hScope, hNf, hPayee, hRefund])
  obtain ⟨h3, eRef⟩ := List.append_inj h4 (by simp [hRoot, hScope, hNf, hPayee])
  obtain ⟨h2, ePayee⟩ := List.append_inj h3 (by simp [hRoot, hScope, hNf])
  obtain ⟨h1, eNf⟩ := List.append_inj h2 (by simp [hRoot, hScope])
  obtain ⟨eRoot, eScope⟩ := List.append_inj h1 (by simp [hRoot])
  have eExp' : expirySlot = res.1.expirySlot.val w := (List.cons.inj eExp).1
  have eMode' : settleMode = res.1.settleMode.val w := (List.cons.inj (List.cons.inj eExp).2).1
  rw [eRoot, eScope, eNf, ePayee, eRef, eExp', eMode']
  exact hVal

/-- Time-aware settlement over the same public words that passed the host gate. -/
theorem pool5PayWordSettleCircuit_host_sound {d maxSteps : Nat}
    (hd : 2 * d < 64) (hSteps : maxSteps < 2 ^ 64)
    {currentSlot expirySlot settleMode : BitVec 64}
    {root scope nf proceeds change expectedBinding words : List (BitVec 64)}
    {w : Nat → BitVec 64}
    (hsat : (pool5PayWordSettleCircuit d maxSteps).Sat words w)
    (h : checkPayWordHost currentSlot expirySlot settleMode root scope nf proceeds change
      expectedBinding words = true) :
    Nonempty (ValidPayWordSettle d maxSteps root scope nf proceeds change expirySlot settleMode) ∧
    (settleMode = 1#64 → expirySlot.toNat ≤ currentSlot.toNat) := by
  obtain ⟨⟨hr, hs, hn, hp, hc, hb⟩, sat, late⟩ :=
    checkPayWordHost_sound (fun io => (pool5PayWordSettleCircuit d maxSteps).Sat io w) hsat h
  obtain ⟨v, _⟩ := pool5PayWordSettleCircuit_sat_implies_valid d maxSteps hd hSteps
    root scope nf proceeds change expectedBinding expirySlot settleMode hr hs hn hp hc hb w sat
  exact ⟨⟨v⟩, late⟩

/-- **`pool5PayWordSettleCircuit_sound` (`DRGPOOL5` Pool Soundness):**
Against any `DRGPOOL5` pool `leaves` with root `pool5Root d leaves`, every satisfying trace of
`pool5PayWordSettleCircuit d maxSteps` yields an authentic `DRGPAYW/v1` channel settlement with
verified `H^k(tick_k) = payRoot`, overflow-free `paid = k * unitPrice`,
`paid + refund = depositAmt`, an authenticated settler, and a channel note commitment that is
`SlotResolved` at its own `leafIdx < 4 ^ d`: the slot holds that commitment, or the commitment is
the empty leaf, or the settlement's own authentication path collides with the tree. -/
theorem pool5PayWordSettleCircuit_sound (d maxSteps : Nat)
    (hd : 2 * d < 64) (hSteps : maxSteps < 2 ^ 64)
    (leaves : Pool) (hleaves : ∀ j leaf, leaves j = some leaf → leaf.length = 4)
    (poolScope nf payeeProceedsCm payerRefundCm binding : List (BitVec 64))
    (expirySlot settleMode : BitVec 64)
    (hScope : poolScope.length = 4) (hNf : nf.length = 4)
    (hPayee : payeeProceedsCm.length = 4) (hRefund : payerRefundCm.length = 4)
    (hBind : binding.length = 4)
    (w : Nat → BitVec 64)
    (hsat : (pool5PayWordSettleCircuit d maxSteps).Sat
      (pool5Root d leaves ++ poolScope ++ nf ++ payeeProceedsCm ++ payerRefundCm ++ [expirySlot, settleMode] ++ binding) w) :
    ∃ v : ValidPayWordSettle d maxSteps
        (pool5Root d leaves) poolScope nf payeeProceedsCm payerRefundCm expirySlot settleMode,
      SlotResolved d leaves
        (note5Commit v.asset v.depositAmt
          (payWordNoteOwnerRoot
            (payWordChanKey
              (payWordAppTag v.payRoot v.maxTicks v.unitPrice expirySlot v.payeeOwner
                v.payerRefundOwner)
              v.chanSecret)
            v.payerRefundOwner)
          (payWordAppTag v.payRoot v.maxTicks v.unitPrice expirySlot v.payeeOwner
            v.payerRefundOwner)
          v.saltIn)
        v.leafIdx.toNat := by
  have hRootLen : (pool5Root d leaves).length = 4 :=
    treeNode_length (poolLeaf leaves) (poolLeaf_length leaves hleaves) d 0
  obtain ⟨v, _⟩ := pool5PayWordSettleCircuit_sat_implies_valid d maxSteps hd hSteps
    (pool5Root d leaves) poolScope nf payeeProceedsCm payerRefundCm binding expirySlot settleMode
    hRootLen hScope hNf hPayee hRefund hBind w hsat
  exact ⟨v, slotResolved_of_member d leaves hleaves rfl v.hmember⟩

/-! ## 6. Negative Falsifiability Teeth (Forged Tick, Over-Max-Ticks, Settle Mode & Settler Authentication, Overpay, Nullifier Uniqueness) -/

/-- **Negative Tooth 1 (`tooth_payword_forged_tick_unsat`):**
Any witness whose `tickPreimage` fails `payWordChain appTag tickPreimage k = payRoot` is
**provably unsatisfiable** for `pool5PayWordSettleCircuit d maxSteps`! -/
theorem tooth_payword_forged_tick_unsat (d maxSteps : Nat)
    (hd : 2 * d < 64) (hSteps : maxSteps < 2 ^ 64)
    (poolRoot poolScope nf payeeProceedsCm payerRefundCm binding : List (BitVec 64))
    (expirySlot settleMode : BitVec 64)
    (hRoot : poolRoot.length = 4) (hScope : poolScope.length = 4) (hNf : nf.length = 4)
    (hPayee : payeeProceedsCm.length = 4) (hRefund : payerRefundCm.length = 4)
    (hBind : binding.length = 4)
    (w : Nat → BitVec 64)
    (hForged :
      let priv := ((pool5PayWordSettleM d maxSteps).run SlabSt.empty).1.2
      let chanDom := payWordChanDomain (priv.maxTicks.val w)
        (priv.unitPrice.val w) expirySlot (priv.payeeOwner.vals w) (priv.payerRefundOwner.vals w)
      payWordChain chanDom (priv.tickPreimage.vals w) (priv.k.val w).toNat ≠ priv.payRoot.vals w) :
    ¬ (pool5PayWordSettleCircuit d maxSteps).Sat
        (poolRoot ++ poolScope ++ nf ++ payeeProceedsCm ++ payerRefundCm ++ [expirySlot, settleMode] ++ binding) w := by
  intro hsat
  obtain ⟨v, hk, hmax, hpr, _, _, hprRoot, htick, hpayee, hpayer⟩ :=
    pool5PayWordSettleCircuit_sat_implies_valid d maxSteps hd hSteps
      poolRoot poolScope nf payeeProceedsCm payerRefundCm binding expirySlot settleMode
      hRoot hScope hNf hPayee hRefund hBind w hsat
  apply hForged
  rw [← hk, ← hmax, ← hpr, ← hprRoot, ← htick, ← hpayee, ← hpayer]
  exact v.hchain

/-- **Negative Tooth 2 (`tooth_payword_over_max_ticks_unsat`):**
Any witness claiming `k > maxTicks` OR `k > maxSteps` is **provably unsatisfiable**! -/
theorem tooth_payword_over_max_ticks_unsat (d maxSteps : Nat)
    (hd : 2 * d < 64) (hSteps : maxSteps < 2 ^ 64)
    (poolRoot poolScope nf payeeProceedsCm payerRefundCm binding : List (BitVec 64))
    (expirySlot settleMode : BitVec 64)
    (hRoot : poolRoot.length = 4) (hScope : poolScope.length = 4) (hNf : nf.length = 4)
    (hPayee : payeeProceedsCm.length = 4) (hRefund : payerRefundCm.length = 4)
    (hBind : binding.length = 4)
    (w : Nat → BitVec 64)
    (hOver :
      let priv := ((pool5PayWordSettleM d maxSteps).run SlabSt.empty).1.2
      (priv.maxTicks.val w).toNat < (priv.k.val w).toNat ∨ maxSteps < (priv.k.val w).toNat) :
    ¬ (pool5PayWordSettleCircuit d maxSteps).Sat
        (poolRoot ++ poolScope ++ nf ++ payeeProceedsCm ++ payerRefundCm ++ [expirySlot, settleMode] ++ binding) w := by
  intro hsat
  obtain ⟨v, hk, hmax, _⟩ :=
    pool5PayWordSettleCircuit_sat_implies_valid d maxSteps hd hSteps
      poolRoot poolScope nf payeeProceedsCm payerRefundCm binding expirySlot settleMode
      hRoot hScope hNf hPayee hRefund hBind w hsat
  have h1 := v.hkLeMax
  have h2 := v.hmaxLeSteps
  rw [hk, hmax] at h1
  rw [hmax] at h2
  rcases hOver with hlt | hlt <;> omega

/-- **Negative Tooth 3 (`tooth_payword_zero_tick_settle_unsat`):**
A zero-tick statement in settlement mode (`k = 0`, `settleMode = 0`) is **provably
unsatisfiable**: a `k = 0` trace can only carry `settleMode = 1`, which the verifier admits only
after `expirySlot`. -/
theorem tooth_payword_zero_tick_settle_unsat (d maxSteps : Nat)
    (hd : 2 * d < 64) (hSteps : maxSteps < 2 ^ 64)
    (poolRoot poolScope nf payeeProceedsCm payerRefundCm binding : List (BitVec 64))
    (expirySlot : BitVec 64)
    (hRoot : poolRoot.length = 4) (hScope : poolScope.length = 4) (hNf : nf.length = 4)
    (hPayee : payeeProceedsCm.length = 4) (hRefund : payerRefundCm.length = 4)
    (hBind : binding.length = 4)
    (w : Nat → BitVec 64)
    (hZero : (((pool5PayWordSettleM d maxSteps).run SlabSt.empty).1.2.k.val w) = 0#64) :
    ¬ (pool5PayWordSettleCircuit d maxSteps).Sat
        (poolRoot ++ poolScope ++ nf ++ payeeProceedsCm ++ payerRefundCm ++ [expirySlot, 0#64] ++
          binding) w := by
  intro hsat
  obtain ⟨v, hk, _⟩ :=
    pool5PayWordSettleCircuit_sat_implies_valid d maxSteps hd hSteps
      poolRoot poolScope nf payeeProceedsCm payerRefundCm binding expirySlot 0#64
      hRoot hScope hNf hPayee hRefund hBind w hsat
  have hmode := v.hmode
  rw [hk, hZero] at hmode
  exact absurd hmode (by decide)

/-- **Settle-mode range (`payword_settleMode_cases`):** the public `settleMode` is `0` or `1`. -/
theorem payword_settleMode_cases {d maxSteps : Nat}
    {poolRoot poolScope nf payeeCm refCm : List (BitVec 64)} {exp mode : BitVec 64}
    (v : ValidPayWordSettle d maxSteps poolRoot poolScope nf payeeCm refCm exp mode) :
    mode = 0#64 ∨ mode = 1#64 := by
  have h := v.hmode
  by_cases hk : v.k = 0#64
  · exact Or.inr (by simpa [hk] using h)
  · exact Or.inl (by simpa [hk] using h)

/-- **Recipient-Authenticated Tick Settlement (`tooth_payword_settle_authenticates_payee`):**
Every accepted `settleMode = 0` statement settles `k > 0` ticks and its prover opened the payee
owner root `payeeOwner = ownerRoot5 (pkPrf5 authSk) authGuard`. Knowing the tick preimages and
`chanSecret` (as the payer does) is not enough to settle ticks. -/
theorem tooth_payword_settle_authenticates_payee {d maxSteps : Nat}
    {poolRoot poolScope nf payeeCm refCm : List (BitVec 64)} {exp : BitVec 64}
    (v : ValidPayWordSettle d maxSteps poolRoot poolScope nf payeeCm refCm exp 0#64) :
    0 < v.k.toNat ∧ v.payeeOwner = ownerRoot5 (pkPrf5 v.authSk) v.authGuard := by
  have hk : v.k ≠ 0#64 := by
    intro hk0
    have h := v.hmode
    rw [hk0] at h
    exact absurd h (by decide)
  refine ⟨?_, v.hauthPayee hk⟩
  rcases Nat.eq_zero_or_pos v.k.toNat with h0 | hp
  · exact absurd (BitVec.eq_of_toNat_eq h0) hk
  · exact hp

/-- **Payer Refund (`tooth_payword_refund_mode`):**
Every accepted `settleMode = 1` statement has `k = 0`, pays nothing to the payee (no payee note),
returns the whole deposit to the payer, and its prover opened the payer refund owner root. The
verifier admits `settleMode = 1` only once `currentSlot ≥ expirySlot`. -/
theorem tooth_payword_refund_mode {d maxSteps : Nat}
    {poolRoot poolScope nf payeeCm refCm : List (BitVec 64)} {exp : BitVec 64}
    (v : ValidPayWordSettle d maxSteps poolRoot poolScope nf payeeCm refCm exp 1#64) :
    v.k = 0#64 ∧ v.paid = 0#64 ∧ v.refund = v.depositAmt ∧
      payeeCm = List.replicate 4 0#64 ∧
      v.payerRefundOwner = ownerRoot5 (pkPrf5 v.authSk) v.authGuard := by
  have hk : v.k = 0#64 := by
    apply Classical.byContradiction
    intro hne
    have h := v.hmode
    simp only [hne, ↓reduceIte] at h
    exact absurd h (by decide)
  have hpaid : v.paid.toNat = 0 := by
    have h := v.hpaidMul
    rw [hk] at h
    simpa using h
  have hcons := v.hconserve
  refine ⟨hk, BitVec.eq_of_toNat_eq hpaid, BitVec.eq_of_toNat_eq (by omega), v.hpayeeZero hk,
    v.hauthPayer hk⟩

/-- **Negative Tooth 4 (`tooth_payword_overpay_deposit_unsat`):**
Any witness with `k * unitPrice > depositAmt` (attempting to inflate `paid` or underflow `refund`)
is **provably unsatisfiable**! -/
theorem tooth_payword_overpay_deposit_unsat (d maxSteps : Nat)
    (hd : 2 * d < 64) (hSteps : maxSteps < 2 ^ 64)
    (poolRoot poolScope nf payeeProceedsCm payerRefundCm binding : List (BitVec 64))
    (expirySlot settleMode : BitVec 64)
    (hRoot : poolRoot.length = 4) (hScope : poolScope.length = 4) (hNf : nf.length = 4)
    (hPayee : payeeProceedsCm.length = 4) (hRefund : payerRefundCm.length = 4)
    (hBind : binding.length = 4)
    (w : Nat → BitVec 64)
    (hOver :
      let priv := ((pool5PayWordSettleM d maxSteps).run SlabSt.empty).1.2
      (priv.depositAmt.val w).toNat < (priv.k.val w).toNat * (priv.unitPrice.val w).toNat) :
    ¬ (pool5PayWordSettleCircuit d maxSteps).Sat
        (poolRoot ++ poolScope ++ nf ++ payeeProceedsCm ++ payerRefundCm ++ [expirySlot, settleMode] ++ binding) w := by
  intro hsat
  obtain ⟨v, hk, _, hpr, hdep, _⟩ :=
    pool5PayWordSettleCircuit_sat_implies_valid d maxSteps hd hSteps
      poolRoot poolScope nf payeeProceedsCm payerRefundCm binding expirySlot settleMode
      hRoot hScope hNf hPayee hRefund hBind w hsat
  have hmul := v.hpaidMul
  have hcons := v.hconserve
  rw [hk, hpr] at hmul
  rw [hdep] at hcons
  omega

/-- The four sponge calls that open two `DRGPAYW/v1` channel leaves: each side's
`noteOwnerRoot` call and each side's note-commitment call. -/
def payWordLeafQueries
    (asset1 asset2 tag1 tag2 chanSecret1 chanSecret2 payer1 payer2 salt1 salt2 : List (BitVec 64))
    (dep1 dep2 : BitVec 64) : List SpongeQuery :=
  [(payWordNoteOwnerTag, payWordChanKey tag1 chanSecret1 ++ payer1),
   (payWordNoteOwnerTag, payWordChanKey tag2 chanSecret2 ++ payer2),
   (note5Tag, note5Words asset1 dep1
      (payWordNoteOwnerRoot (payWordChanKey tag1 chanSecret1) payer1) tag1 salt1),
   (note5Tag, note5Words asset2 dep2
      (payWordNoteOwnerRoot (payWordChanKey tag2 chanSecret2) payer2) tag2 salt2)]

/-- **1-Note-1-Nullifier Uniqueness (`tooth_payword_same_leaf_same_nullifier`):**
Two valid `DRGPAYW/v1` settlements (tick settlement or refund) consuming the exact same
`DRGPOOL5` leaf at `leafIdx` emit the **exact same nullifier `nf1 = nf2`** (preventing
double-settlement of one channel note), or two of the four sponge calls that open the two
settlements' leaves collide (`payWordLeafQueries`). -/
theorem tooth_payword_same_leaf_same_nullifier {d maxSteps : Nat}
    {poolRoot1 poolRoot2 poolScope nf1 nf2 payeeCm1 payeeCm2 refCm1 refCm2 : List (BitVec 64)}
    {exp1 exp2 mode1 mode2 : BitVec 64}
    (v1 : ValidPayWordSettle d maxSteps poolRoot1 poolScope nf1 payeeCm1 refCm1 exp1 mode1)
    (v2 : ValidPayWordSettle d maxSteps poolRoot2 poolScope nf2 payeeCm2 refCm2 exp2 mode2)
    (hSameLeaf :
      let tag1 := payWordAppTag v1.payRoot v1.maxTicks v1.unitPrice exp1 v1.payeeOwner v1.payerRefundOwner
      let tag2 := payWordAppTag v2.payRoot v2.maxTicks v2.unitPrice exp2 v2.payeeOwner v2.payerRefundOwner
      note5Commit v1.asset v1.depositAmt
        (payWordNoteOwnerRoot (payWordChanKey tag1 v1.chanSecret) v1.payerRefundOwner) tag1 v1.saltIn =
      note5Commit v2.asset v2.depositAmt
        (payWordNoteOwnerRoot (payWordChanKey tag2 v2.chanSecret) v2.payerRefundOwner) tag2 v2.saltIn)
    (hSameIdx : v1.leafIdx = v2.leafIdx) :
    nf1 = nf2 ∨
      TraceCollision (payWordLeafQueries v1.asset v2.asset
        (payWordAppTag v1.payRoot v1.maxTicks v1.unitPrice exp1 v1.payeeOwner v1.payerRefundOwner)
        (payWordAppTag v2.payRoot v2.maxTicks v2.unitPrice exp2 v2.payeeOwner v2.payerRefundOwner)
        v1.chanSecret v2.chanSecret v1.payerRefundOwner v2.payerRefundOwner v1.saltIn v2.saltIn
        v1.depositAmt v2.depositAmt) := by
  let tag1 := payWordAppTag v1.payRoot v1.maxTicks v1.unitPrice exp1 v1.payeeOwner v1.payerRefundOwner
  let tag2 := payWordAppTag v2.payRoot v2.maxTicks v2.unitPrice exp2 v2.payeeOwner v2.payerRefundOwner
  let ck1 := payWordChanKey tag1 v1.chanSecret
  let ck2 := payWordChanKey tag2 v2.chanSecret
  by_cases hck : ck1 = ck2
  · left
    have h1 := v1.hnf
    have h2 := v2.hnf
    rw [h1, h2]
    change note5Nullifier ck1 _ v1.leafIdx poolScope = note5Nullifier ck2 _ v2.leafIdx poolScope
    rw [hck, hSameIdx]
    exact congrArg (fun cm => note5Nullifier ck2 cm v2.leafIdx poolScope) hSameLeaf
  · right
    let own1 := payWordNoteOwnerRoot ck1 v1.payerRefundOwner
    let own2 := payWordNoteOwnerRoot ck2 v2.payerRefundOwner
    by_cases hown : own1 = own2
    · have hmsg : ck1 ++ v1.payerRefundOwner ≠ ck2 ++ v2.payerRefundOwner := by
        intro heq
        have hckLen1 : ck1.length = 4 := rfl
        have hckLen2 : ck2.length = 4 := rfl
        obtain ⟨eck, _⟩ := List.append_inj heq (hckLen1.trans hckLen2.symm)
        exact hck eck
      have b1 := payWordNoteOwnerRoot_msg_bytes ck1 v1.payerRefundOwner rfl v1.hpayerOwn
      have b2 := payWordNoteOwnerRoot_msg_bytes ck2 v2.payerRefundOwner rfl v2.hpayerOwn
      refine (TraceCollision.pair (tag := payWordNoteOwnerTag) (by omega) (by omega) hmsg
        hown).mono fun q hq => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp [payWordLeafQueries, ck1, ck2, tag1, tag2]
    · refine (pool5_distinct_note_openings_collision
        v1.asset own1 tag1 v1.saltIn
        v2.asset own2 tag2 v2.saltIn v1.depositAmt v2.depositAmt
        v1.hasset rfl rfl v1.hsaltIn v2.hasset rfl rfl v2.hsaltIn hSameLeaf
        (fun heq => hown (congrArg (fun t => t.2.2.1) heq))).mono fun q hq => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp [payWordLeafQueries, own1, own2, ck1, ck2, tag1, tag2]

/-! ## 7. Production (`d = 12, maxSteps = 16`) & Fast-Test (`d = 2, maxSteps = 16`) `WPRG` v1 Emission -/

/-- Default maximum PayWord ticks per shielded settlement circuit (`16` steps). -/
def defaultPayWordMaxSteps : Nat := 16

/-- Fast test depth-2, 16-step `DRGPAYW/v1` PayWord settlement circuit. -/
def pool5PayWordCircuit2 : SlabCircuit := pool5PayWordSettleCircuit 2 defaultPayWordMaxSteps

/-- Production depth-12, 16-step `DRGPAYW/v1` PayWord settlement circuit (`16.7M` leaves). -/
def pool5PayWordCircuit12 : SlabCircuit := pool5PayWordSettleCircuit pool5Depth defaultPayWordMaxSteps

/-- Canonical `WPRG` v1 bytes of `pool5PayWordSettleCircuit d maxSteps` (`26` public words at offset `0`). -/
def pool5PayWordWprg (d maxSteps : Nat) : ByteArray :=
  encodeSlabCircuitWprg (pool5PayWordSettleCircuit d maxSteps) 26 0 26

/-- Emit `pool5PayWordWprg d maxSteps` to `outPath`. -/
def emitPool5PayWordWprg (d maxSteps : Nat) (outPath : String) : IO Unit := do
  unless 2 * d < 64 && maxSteps < 2 ^ 64 do
    throw (IO.userError "PayWord requires depth ≤ 31 and a 64-bit step bound")
  let c := pool5PayWordSettleCircuit d maxSteps
  let bytes := pool5PayWordWprg d maxSteps
  IO.FS.writeBinFile outPath bytes
  IO.println s!"pool5-payword d={d} maxSteps={maxSteps} wprg: words={c.numWords} pubIo={c.pubIoWords.length} andRows={c.andRows.length} terms={wprgTotalTerms c} bytes={bytes.size}"

end PanZk.Authmesh.Pool5PayWord

#assert_std_axioms
  PanZk.Authmesh.Pool5PayWord.payword_refund_recoverable
  PanZk.Authmesh.Pool5PayWord.payWordChain_add
  PanZk.Authmesh.Pool5PayWord.payWordChanDomain_msg_bytes
  PanZk.Authmesh.Pool5PayWord.payWordAppTag_msg_bytes
  PanZk.Authmesh.Pool5PayWord.payWordChanKey_msg_bytes
  PanZk.Authmesh.Pool5PayWord.payWordNoteOwnerRoot_msg_bytes
  PanZk.Authmesh.Pool5PayWord.payWordStep12_msg_bytes
  PanZk.Authmesh.Pool5PayWord.isLtConstMaskW_sound
  PanZk.Authmesh.Pool5PayWord.assertLeConstW_sound
  PanZk.Authmesh.Pool5PayWord.maskWordW_sound
  PanZk.Authmesh.Pool5PayWord.payWordStepW_sound
  PanZk.Authmesh.Pool5PayWord.payWordChainLoop_sound
  PanZk.Authmesh.Pool5PayWord.pool5PayWordBody_sound
  PanZk.Authmesh.Pool5PayWord.pool5PayWordSettleCircuit_sat_implies_valid
  PanZk.Authmesh.Pool5PayWord.checkPayWordHost_sound
  PanZk.Authmesh.Pool5PayWord.pool5PayWordSettleCircuit_host_sound
  PanZk.Authmesh.Pool5PayWord.pool5PayWordSettleCircuit_sound
  PanZk.Authmesh.Pool5PayWord.tooth_payword_forged_tick_unsat
  PanZk.Authmesh.Pool5PayWord.tooth_payword_over_max_ticks_unsat
  PanZk.Authmesh.Pool5PayWord.tooth_payword_zero_tick_settle_unsat
  PanZk.Authmesh.Pool5PayWord.payword_settleMode_cases
  PanZk.Authmesh.Pool5PayWord.tooth_payword_settle_authenticates_payee
  PanZk.Authmesh.Pool5PayWord.tooth_payword_refund_mode
  PanZk.Authmesh.Pool5PayWord.tooth_payword_same_leaf_same_nullifier
  PanZk.Authmesh.Pool5PayWord.tooth_payword_overpay_deposit_unsat
  PanZk.Authmesh.Pool5PayWord.tooth_payword_same_leaf_same_nullifier
