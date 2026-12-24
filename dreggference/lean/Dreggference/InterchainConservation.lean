-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Tactics
import Dsig.Tactics.StdAxioms

/-!
# Interchain / Multichain `DreggFi` Value Conservation & Non-Double-Settlement Invariants

A model of the `C`-chain (`chainId : Nat`) shielded pool, the cross-chain `CoReceipt` intent escrow and the
Layerless `Spine` settlement, after `Evm/DreggFiVault.lean`, `Evm/DreggFiVaultCrossChain.lean`,
`Evm/DreggFiSpineBridge.lean` and `dreggference/crates/dreggference-wire/src/interchain.rs`. No theorem ties
it to the bytes of those contracts or to that Rust.

## Main Kernel-Checked Theorems
1. **`multichain_value_conserved`**: Across any finite set of distinct chains `chains : List Nat`
   (`chains.Nodup`), any asset `asset : Nat`, and any arbitrary multi-step trace of deposits,
   local private spends, atomic flash-fills, cross-chain escrows, target-chain solver fills,
   Layerless `SpineTip` settlements, direct outbox payouts, post-expiry origin refunds, and
   monotonic clock advances:
   - every chain `c ∈ chains` preserves exact vault custody backing
     `poolLiability c asset + escrowLockedOn c asset = poolReserve c asset`;
   - the Layerless Spine preserves `spineOutboxLiability asset ≤ spineTreasury asset`;
   - global value across all `C` chains plus the Layerless Spine is strictly conserved:
     `totalChainReserves + spineTreasury + totalWithdrawn = totalDeposited`.
2. **`tooth_cannot_both_fill_target_and_refund_origin`**: of a machine whose origin refund
   (`reclaimExpiredOrigin`) *reads the target chain's fills at the same instant*, which no chain can.
   What a refund that sees its own chain alone needs of the relay and the clocks, and that it is
   enough and no less is, are in `InterchainRefund`. Across every reachable trace here, no intent
   can simultaneously have a valid pre-expiry target-chain fill and an origin-chain maker refund;
   once filled before expiry on `targetChain`, post-expiry `reclaimExpiredOrigin` is permanently
   rejected, and once refunded on `originChain`, neither target fill (even though target chain
   does not inspect origin escrow status!) nor solver settlement can ever succeed.
3. **`tooth_solver_cannot_fill_after_expiry_or_wrong_scope`**: Universal negative teeth proving
   that solver fills after `expiry` or on `targetChain ≠ e.targetChain`, premature maker refunds
   before `expiry + gracePeriod`, and settlement claims carrying wrong `fillKey`, wrong
   `targetChain`, or `fillTimestamp > expiry` are unconditionally rejected (`= none`).
-/

namespace Dreggference.InterchainConservation

open Dreggference.Tactics

set_option autoImplicit false

/-! ## 1. Multichain Shielded Pool, Cross-Chain `CoReceipt`, and Layerless `Spine` State -/

inductive EscrowStatus where
  | open
  | settledToSolver
  | refundedToMaker
  deriving DecidableEq, Repr

structure FillKey where
  intentId : Nat
  targetChain : Nat
  deriving DecidableEq, Repr

structure CrossChainEscrow where
  intentId : Nat
  originChain : Nat
  targetChain : Nat
  fillKey : FillKey
  sellAsset : Nat
  sellAmount : Nat
  buyAsset : Nat
  minBuyAmount : Nat
  expiry : Nat
  gracePeriod : Nat
  status : EscrowStatus
  deriving DecidableEq, Repr

structure TargetFillRecord where
  intentId : Nat
  targetChain : Nat
  fillKey : FillKey
  buyAsset : Nat
  buyDelivered : Nat
  fillTimestamp : Nat
  deriving DecidableEq, Repr

structure MultichainState where
  now : Nat
  poolReserve : Nat → Nat → Nat
  poolLiability : Nat → Nat → Nat
  spineTreasury : Nat → Nat
  spineOutboxLiability : Nat → Nat
  totalDeposited : Nat → Nat
  totalWithdrawn : Nat → Nat
  domainTotalInflows : Nat → Nat → Nat
  domainTotalOutflows : Nat → Nat → Nat
  domainNetDeposited : Nat → Nat → Nat
  finalizedTipRoots : List Nat
  verifiedSettlementCount : Nat
  escrows : List CrossChainEscrow
  targetFills : List TargetFillRecord
  spineFinalizedFills : List TargetFillRecord
  spentNullifiers : List (Nat × Nat)
  spentOutboxNonces : List Nat

def MultichainState.init : MultichainState where
  now := 0
  poolReserve := fun _ _ => 0
  poolLiability := fun _ _ => 0
  spineTreasury := fun _ => 0
  spineOutboxLiability := fun _ => 0
  totalDeposited := fun _ => 0
  totalWithdrawn := fun _ => 0
  domainTotalInflows := fun _ _ => 0
  domainTotalOutflows := fun _ _ => 0
  domainNetDeposited := fun _ _ => 0
  finalizedTipRoots := []
  verifiedSettlementCount := 0
  escrows := []
  targetFills := []
  spineFinalizedFills := []
  spentNullifiers := []
  spentOutboxNonces := []

def updateChainAsset (f : Nat → Nat → Nat) (c a v : Nat) : Nat → Nat → Nat :=
  fun c' a' => if c' = c ∧ a' = a then v else f c' a'

def updateAsset (f : Nat → Nat) (a v : Nat) : Nat → Nat :=
  fun a' => if a' = a then v else f a'

def escrowLockedOn (es : List CrossChainEscrow) (c a : Nat) : Nat :=
  match es with
  | [] => 0
  | e :: rest =>
      (if e.status = .open ∧ e.originChain = c ∧ e.sellAsset = a then e.sellAmount else 0) +
        escrowLockedOn rest c a

def sumChainFn (f : Nat → Nat → Nat) (chains : List Nat) (a : Nat) : Nat :=
  match chains with
  | [] => 0
  | c :: rest => f c a + sumChainFn f rest a

def totalChainReserves (st : MultichainState) (chains : List Nat) (a : Nat) : Nat :=
  sumChainFn st.poolReserve chains a

def findEscrow? (es : List CrossChainEscrow) (id : Nat) : Option CrossChainEscrow :=
  es.find? fun e => decide (e.intentId = id)

def setEscrowStatus (es : List CrossChainEscrow) (id : Nat) (stNew : EscrowStatus) :
    List CrossChainEscrow :=
  es.map fun e => if e.intentId = id then { e with status := stNew } else e

inductive InterchainAction where
  | advanceClock (delta : Nat)
  | deposit (chain asset amount : Nat)
  | localSpend (chain asset in0 in1 out0 out1 out2 pubOut nf : Nat)
  | localFlashFill (chain sellAsset buyAsset sold buyDelivered minBuy nf : Nat)
  | escrowCrossChain (intentId originChain targetChain sellAsset sellAmount buyAsset minBuy expiry grace : Nat)
  | fillTargetChain (intentId targetChain buyAsset buyDelivered : Nat)
  | finalizeSpineFill (rec : TargetFillRecord)
  | settleOriginViaSpine (intentId : Nat) (claim : TargetFillRecord)
  | reclaimExpiredOrigin (intentId : Nat)
  | spineDeposit (asset amount : Nat)
  | spineCommitOutbox (asset amount : Nat)
  | spinePayoutOutbox (asset amount nonce : Nat)
  | recordDomainInflow (domainId asset amount : Nat)
  | settleSpineTipVerified (domainId asset tipRoot statementsRoot payoutAmount : Nat) (validityProofOk : Bool)
  deriving DecidableEq, Repr

/-- Single-step state transition (`none` = rejected / reverted transaction).
    Notice `fillTargetChain` runs on `targetChain` and does NOT inspect `e.status` on `originChain`,
    relying strictly on `st.now ≤ e.expiry`, `e.targetChain = targC`, and canonical `fillKey`! -/
def stepInterchain (chains : List Nat) (st : MultichainState) :
    InterchainAction → Option MultichainState
  | .advanceClock delta =>
      some { st with now := st.now + delta }
  | .deposit c a amt =>
      if c ∈ chains ∧ 0 < amt then
        some { st with
          poolReserve := updateChainAsset st.poolReserve c a (st.poolReserve c a + amt)
          poolLiability := updateChainAsset st.poolLiability c a (st.poolLiability c a + amt)
          totalDeposited := updateAsset st.totalDeposited a (st.totalDeposited a + amt) }
      else none
  | .localSpend c a in0 in1 out0 out1 out2 pubOut nf =>
      if c ∈ chains ∧
         in0 + in1 = out0 + out1 + out2 + pubOut ∧
         pubOut ≤ st.poolLiability c a ∧
         pubOut ≤ st.poolReserve c a ∧
         (c, nf) ∉ st.spentNullifiers then
        some { st with
          poolReserve := updateChainAsset st.poolReserve c a (st.poolReserve c a - pubOut)
          poolLiability := updateChainAsset st.poolLiability c a (st.poolLiability c a - pubOut)
          totalWithdrawn := updateAsset st.totalWithdrawn a (st.totalWithdrawn a + pubOut)
          spentNullifiers := (c, nf) :: st.spentNullifiers }
      else none
  | .localFlashFill c sellA buyA sold buyDel minBuy nf =>
      if c ∈ chains ∧
         sellA ≠ buyA ∧
         0 < sold ∧
         sold ≤ st.poolLiability c sellA ∧
         sold ≤ st.poolReserve c sellA ∧
         minBuy ≤ buyDel ∧
         0 < buyDel ∧
         (c, nf) ∉ st.spentNullifiers then
        let res1 := updateChainAsset st.poolReserve c sellA (st.poolReserve c sellA - sold)
        let res2 := updateChainAsset res1 c buyA (res1 c buyA + buyDel)
        let liab1 := updateChainAsset st.poolLiability c sellA (st.poolLiability c sellA - sold)
        let liab2 := updateChainAsset liab1 c buyA (liab1 c buyA + buyDel)
        some { st with
          poolReserve := res2
          poolLiability := liab2
          totalWithdrawn := updateAsset st.totalWithdrawn sellA (st.totalWithdrawn sellA + sold)
          totalDeposited := updateAsset st.totalDeposited buyA (st.totalDeposited buyA + buyDel)
          spentNullifiers := (c, nf) :: st.spentNullifiers }
      else none
  | .escrowCrossChain id origC targC sellA sellAmt buyA minBuy exp grace =>
      if origC ∈ chains ∧
         targC ∈ chains ∧
         origC ≠ targC ∧
         0 < sellAmt ∧
         0 < minBuy ∧
         st.now < exp ∧
         sellAmt ≤ st.poolLiability origC sellA ∧
         (∀ e ∈ st.escrows, e.intentId ≠ id) ∧
         (∀ r ∈ st.targetFills, r.intentId ≠ id) ∧
         (∀ r ∈ st.spineFinalizedFills, r.intentId ≠ id) then
        let esc : CrossChainEscrow := {
          intentId := id
          originChain := origC
          targetChain := targC
          fillKey := { intentId := id, targetChain := targC }
          sellAsset := sellA
          sellAmount := sellAmt
          buyAsset := buyA
          minBuyAmount := minBuy
          expiry := exp
          gracePeriod := grace
          status := .open }
        some { st with
          poolLiability := updateChainAsset st.poolLiability origC sellA (st.poolLiability origC sellA - sellAmt)
          escrows := esc :: st.escrows }
      else none
  | .fillTargetChain id targC buyA buyDel =>
      match findEscrow? st.escrows id with
      | none => none
      | some e =>
          if targC ∈ chains ∧
             e.targetChain = targC ∧
             e.buyAsset = buyA ∧
             e.minBuyAmount ≤ buyDel ∧
             0 < buyDel ∧
             st.now ≤ e.expiry ∧
             (∀ r ∈ st.targetFills, r.fillKey ≠ e.fillKey) then
            let fillRec : TargetFillRecord := {
              intentId := id
              targetChain := targC
              fillKey := e.fillKey
              buyAsset := buyA
              buyDelivered := buyDel
              fillTimestamp := st.now }
            some { st with
              poolReserve := updateChainAsset st.poolReserve targC buyA (st.poolReserve targC buyA + buyDel)
              poolLiability := updateChainAsset st.poolLiability targC buyA (st.poolLiability targC buyA + buyDel)
              totalDeposited := updateAsset st.totalDeposited buyA (st.totalDeposited buyA + buyDel)
              targetFills := fillRec :: st.targetFills }
          else none
  | .finalizeSpineFill rec =>
      if rec ∈ st.targetFills ∧ rec ∉ st.spineFinalizedFills then
        some { st with spineFinalizedFills := rec :: st.spineFinalizedFills }
      else none
  | .settleOriginViaSpine id claim =>
      match findEscrow? st.escrows id with
      | none => none
      | some e =>
          if e.status = .open ∧
             claim ∈ st.spineFinalizedFills ∧
             claim.intentId = id ∧
             claim.targetChain = e.targetChain ∧
             claim.fillKey = e.fillKey ∧
             claim.fillTimestamp ≤ e.expiry ∧
             e.sellAmount ≤ st.poolReserve e.originChain e.sellAsset then
            some { st with
              poolReserve := updateChainAsset st.poolReserve e.originChain e.sellAsset
                (st.poolReserve e.originChain e.sellAsset - e.sellAmount)
              totalWithdrawn := updateAsset st.totalWithdrawn e.sellAsset
                (st.totalWithdrawn e.sellAsset + e.sellAmount)
              escrows := setEscrowStatus st.escrows id .settledToSolver }
          else none
  | .reclaimExpiredOrigin id =>
      match findEscrow? st.escrows id with
      | none => none
      | some e =>
          if e.status = .open ∧
             e.expiry + e.gracePeriod < st.now ∧
             (∀ r ∈ st.targetFills, r.intentId ≠ id) ∧
             (∀ r ∈ st.spineFinalizedFills, r.intentId ≠ id) then
            some { st with
              poolLiability := updateChainAsset st.poolLiability e.originChain e.sellAsset
                (st.poolLiability e.originChain e.sellAsset + e.sellAmount)
              escrows := setEscrowStatus st.escrows id .refundedToMaker }
          else none
  | .spineDeposit a amt =>
      if 0 < amt then
        some { st with
          spineTreasury := updateAsset st.spineTreasury a (st.spineTreasury a + amt)
          totalDeposited := updateAsset st.totalDeposited a (st.totalDeposited a + amt) }
      else none
  | .spineCommitOutbox a amt =>
      if st.spineOutboxLiability a + amt ≤ st.spineTreasury a then
        some { st with
          spineOutboxLiability := updateAsset st.spineOutboxLiability a (st.spineOutboxLiability a + amt) }
      else none
  | .spinePayoutOutbox a amt nonce =>
      if amt ≤ st.spineOutboxLiability a ∧
         amt ≤ st.spineTreasury a ∧
         nonce ∉ st.spentOutboxNonces then
        some { st with
          spineOutboxLiability := updateAsset st.spineOutboxLiability a (st.spineOutboxLiability a - amt)
          spineTreasury := updateAsset st.spineTreasury a (st.spineTreasury a - amt)
          totalWithdrawn := updateAsset st.totalWithdrawn a (st.totalWithdrawn a + amt)
          spentOutboxNonces := nonce :: st.spentOutboxNonces }
      else none
  | .recordDomainInflow d a amt =>
      if 0 < d ∧ 0 < amt then
        some { st with
          spineTreasury := updateAsset st.spineTreasury a (st.spineTreasury a + amt)
          totalDeposited := updateAsset st.totalDeposited a (st.totalDeposited a + amt)
          domainTotalInflows := updateChainAsset st.domainTotalInflows d a (st.domainTotalInflows d a + amt)
          domainNetDeposited := updateChainAsset st.domainNetDeposited d a (st.domainNetDeposited d a + amt) }
      else none
  | .settleSpineTipVerified d a tipRoot stmtsRoot payoutAmt proofOk =>
      if tipRoot ≠ 0 ∧
         stmtsRoot ≠ 0 ∧
         proofOk = true ∧
         st.spineOutboxLiability a + payoutAmt ≤ st.spineTreasury a ∧
         payoutAmt ≤ st.domainNetDeposited d a ∧
         (payoutAmt = 0 ∨ 0 < d) then
        some { st with
          spineOutboxLiability := updateAsset st.spineOutboxLiability a (st.spineOutboxLiability a + payoutAmt)
          domainTotalOutflows := updateChainAsset st.domainTotalOutflows d a (st.domainTotalOutflows d a + payoutAmt)
          domainNetDeposited := updateChainAsset st.domainNetDeposited d a (st.domainNetDeposited d a - payoutAmt)
          finalizedTipRoots := tipRoot :: st.finalizedTipRoots
          verifiedSettlementCount := st.verifiedSettlementCount + 1 }
      else none

def applyInterchainAction (chains : List Nat) (st : MultichainState) (act : InterchainAction) :
    MultichainState :=
  (stepInterchain chains st act).getD st

def runInterchainTrace (chains : List Nat) :
    MultichainState → List InterchainAction → MultichainState
  | st, [] => st
  | st, a :: rest => runInterchainTrace chains (applyInterchainAction chains st a) rest

/-! ## 2. List, Sum & Escrow-Map Helper Lemmas -/

private theorem sumChainFn_zero (chains : List Nat) (a : Nat) :
    sumChainFn (fun _ _ => 0) chains a = 0 := by
  induction chains with
  | nil => rfl
  | cons _ xs ih => simp [sumChainFn, ih]

private theorem sumChainFn_update_not_mem (f : Nat → Nat → Nat) (c a v : Nat) :
    ∀ (chains : List Nat), c ∉ chains →
      sumChainFn (updateChainAsset f c a v) chains a = sumChainFn f chains a
  | [], _ => rfl
  | y :: ys, hNot => by
    simp only [List.mem_cons, not_or] at hNot
    have hNe : y ≠ c := fun h => hNot.1 h.symm
    simp only [sumChainFn, updateChainAsset, hNe, false_and, ↓reduceIte]
    rw [sumChainFn_update_not_mem f c a v ys hNot.2]

private theorem sumChainFn_update_add (f : Nat → Nat → Nat) (c a delta : Nat) :
    ∀ (chains : List Nat), chains.Nodup → c ∈ chains →
      sumChainFn (updateChainAsset f c a (f c a + delta)) chains a =
        sumChainFn f chains a + delta
  | [], _, hMem => absurd hMem (by simp)
  | x :: xs, hNodup, hMem => by
    rw [List.nodup_cons] at hNodup
    simp only [sumChainFn, updateChainAsset]
    by_cases hx : x = c
    · subst hx
      simp only [and_self, ↓reduceIte]
      rw [sumChainFn_update_not_mem f x a (f x a + delta) xs hNodup.1]
      omega
    · simp only [hx, false_and, ↓reduceIte]
      have hInXs : c ∈ xs := by
        simp only [List.mem_cons] at hMem
        cases hMem with
        | inl h => exact absurd h.symm hx
        | inr h => exact h
      rw [sumChainFn_update_add f c a delta xs hNodup.2 hInXs]; omega

private theorem sumChainFn_update_sub (f : Nat → Nat → Nat) (c a delta : Nat)
    (hLe : delta ≤ f c a) :
    ∀ (chains : List Nat), chains.Nodup → c ∈ chains →
      sumChainFn (updateChainAsset f c a (f c a - delta)) chains a + delta =
        sumChainFn f chains a
  | [], _, hMem => absurd hMem (by simp)
  | x :: xs, hNodup, hMem => by
    rw [List.nodup_cons] at hNodup
    simp only [sumChainFn, updateChainAsset]
    by_cases hx : x = c
    · subst hx
      simp only [and_self, ↓reduceIte]
      rw [sumChainFn_update_not_mem f x a (f x a - delta) xs hNodup.1]
      omega
    · simp only [hx, false_and, ↓reduceIte]
      have hInXs : c ∈ xs := by
        simp only [List.mem_cons] at hMem
        cases hMem with
        | inl h => exact absurd h.symm hx
        | inr h => exact h
      have ih := sumChainFn_update_sub f c a delta hLe xs hNodup.2 hInXs
      omega

private theorem sumChainFn_update_other_asset (f : Nat → Nat → Nat) (c a a' v : Nat) (hNe : a' ≠ a) :
    ∀ (chains : List Nat), sumChainFn (updateChainAsset f c a v) chains a' = sumChainFn f chains a'
  | [] => rfl
  | x :: xs => by
    simp only [sumChainFn, updateChainAsset, hNe, and_false, ↓reduceIte]
    rw [sumChainFn_update_other_asset f c a a' v hNe xs]

private theorem findEscrow_mem {es : List CrossChainEscrow} {id : Nat} {e : CrossChainEscrow}
    (h : findEscrow? es id = some e) : e ∈ es ∧ e.intentId = id := by
  unfold findEscrow? at h
  have hMem := List.mem_of_find?_eq_some h
  have hPred := List.find?_some h
  exact ⟨hMem, of_decide_eq_true hPred⟩

private theorem map_intentId_setEscrowStatus (es : List CrossChainEscrow) (id : Nat) (stNew : EscrowStatus) :
    (setEscrowStatus es id stNew).map (·.intentId) = es.map (·.intentId) := by
  unfold setEscrowStatus
  rw [List.map_map]
  apply List.map_congr_left
  intro e _
  dsimp only [Function.comp_apply]
  split <;> rfl

private theorem setEscrowStatus_cons (hd : CrossChainEscrow) (tl : List CrossChainEscrow)
    (id : Nat) (stNew : EscrowStatus) :
    setEscrowStatus (hd :: tl) id stNew =
      (if hd.intentId = id then { hd with status := stNew } else hd) ::
        setEscrowStatus tl id stNew := rfl

private theorem setEscrowStatus_eq_self_of_not_mem {es : List CrossChainEscrow} {id : Nat}
    {stNew : EscrowStatus} (hNot : id ∉ es.map (·.intentId)) :
    setEscrowStatus es id stNew = es := by
  induction es with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hNot
    have hNe : hd.intentId ≠ id := fun h => hNot.1 h.symm
    rw [setEscrowStatus_cons, ite_eq_right hNe, ih hNot.2]

private theorem escrowLockedOn_setEscrowStatus_close
    {es : List CrossChainEscrow} {id c a : Nat} {e : CrossChainEscrow} {stNew : EscrowStatus}
    (hNodup : (es.map (·.intentId)).Nodup)
    (hMem : e ∈ es) (hId : e.intentId = id) (hOpen : e.status = .open)
    (hNewNe : stNew ≠ .open) :
    escrowLockedOn (setEscrowStatus es id stNew) c a +
      (if e.originChain = c ∧ e.sellAsset = a then e.sellAmount else 0) =
      escrowLockedOn es c a := by
  induction es with
  | nil => cases hMem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hNodup
    simp only [List.mem_cons] at hMem
    cases hMem with
    | inl hEq =>
      subst hEq
      have hNotInTl : id ∉ tl.map (·.intentId) := by rw [← hId]; exact hNodup.1
      have hTlEq : setEscrowStatus tl id stNew = tl := setEscrowStatus_eq_self_of_not_mem hNotInTl
      rw [setEscrowStatus_cons, ite_eq_left hId, hTlEq]
      simp only [escrowLockedOn, hOpen, hNewNe, true_and, false_and, ↓reduceIte]
      omega
    | inr hInTl =>
      have hIdInTl : id ∈ tl.map (·.intentId) := by
        rw [← hId]; exact List.mem_map.mpr ⟨e, hInTl, rfl⟩
      have hHdNe : hd.intentId ≠ id := fun h => hNodup.1 (h ▸ hIdInTl)
      rw [setEscrowStatus_cons, ite_eq_right hHdNe]
      have hRec := ih hNodup.2 hInTl
      simp only [escrowLockedOn]
      omega

private theorem mem_of_mem_setEscrowStatus {es : List CrossChainEscrow} {id : Nat}
    {stNew : EscrowStatus} {x : CrossChainEscrow}
    (h : x ∈ setEscrowStatus es id stNew) :
    (x ∈ es ∧ x.intentId ≠ id) ∨ (∃ e ∈ es, e.intentId = id ∧ x = { e with status := stNew }) := by
  unfold setEscrowStatus at h
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  by_cases hid : e.intentId = id
  · right; exact ⟨e, he, hid, by simp [hid]⟩
  · left; simp [hid, he]

private theorem unique_escrow_by_id {es : List CrossChainEscrow}
    (hNodup : (es.map (·.intentId)).Nodup) {e1 e2 : CrossChainEscrow}
    (h1 : e1 ∈ es) (h2 : e2 ∈ es) (hEq : e1.intentId = e2.intentId) : e1 = e2 := by
  induction es with
  | nil => cases h1
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hNodup
    simp only [List.mem_cons] at h1 h2
    cases h1 with
    | inl h1 =>
      subst h1
      cases h2 with
      | inl h2 => exact h2.symm
      | inr h2 =>
        have : e1.intentId ∈ tl.map (·.intentId) := by
          rw [hEq]; exact List.mem_map.mpr ⟨e2, h2, rfl⟩
        exact absurd this hNodup.1
    | inr h1 =>
      cases h2 with
      | inl h2 =>
        subst h2
        have : e2.intentId ∈ tl.map (·.intentId) := by
          rw [← hEq]; exact List.mem_map.mpr ⟨e1, h1, rfl⟩
        exact absurd this hNodup.1
      | inr h2 => exact ih hNodup.2 h1 h2

/-! ## 3. Core Multichain Conservation & Mutual-Exclusion Invariant -/

/-- Full inductive safety invariant across all `C` chains and the Layerless Spine. -/
structure MultichainInvariant (chains : List Nat) (st : MultichainState) : Prop where
  escrowIdsNodup : (st.escrows.map (·.intentId)).Nodup
  escrowMetaValid :
    ∀ e ∈ st.escrows,
      e.originChain ∈ chains ∧ e.targetChain ∈ chains ∧ e.originChain ≠ e.targetChain ∧
      e.fillKey = { intentId := e.intentId, targetChain := e.targetChain }
  chainBacking :
    ∀ c ∈ chains, ∀ a,
      st.poolLiability c a + escrowLockedOn st.escrows c a = st.poolReserve c a
  spineBacking :
    ∀ a, st.spineOutboxLiability a ≤ st.spineTreasury a
  globalConserved :
    ∀ a, totalChainReserves st chains a + st.spineTreasury a + st.totalWithdrawn a = st.totalDeposited a
  spineFillsSubset :
    ∀ r ∈ st.spineFinalizedFills, r ∈ st.targetFills
  targetFillsValid :
    ∀ r ∈ st.targetFills,
      ∃ e ∈ st.escrows,
        e.intentId = r.intentId ∧ e.targetChain = r.targetChain ∧
        e.fillKey = r.fillKey ∧ r.fillTimestamp ≤ e.expiry
  refundedMeansPastExpiry :
    ∀ e ∈ st.escrows, e.status = .refundedToMaker → e.expiry < st.now
  refundedExcludesFill :
    ∀ e ∈ st.escrows, e.status = .refundedToMaker →
      (∀ r ∈ st.targetFills, r.intentId ≠ e.intentId) ∧
      (∀ r ∈ st.spineFinalizedFills, r.intentId ≠ e.intentId)
  domainBalanceSheet :
    ∀ d a, st.domainTotalOutflows d a + st.domainNetDeposited d a = st.domainTotalInflows d a
  nonzeroFinalizedTips :
    ∀ r ∈ st.finalizedTipRoots, r ≠ 0

theorem multichainInvariant_init (chains : List Nat) :
    MultichainInvariant chains MultichainState.init where
  escrowIdsNodup := by simp [MultichainState.init]
  escrowMetaValid := by intro e he; cases he
  chainBacking := by intro c _ a; simp [MultichainState.init, escrowLockedOn]
  spineBacking := by intro a; simp [MultichainState.init]
  globalConserved := by intro a; simp [MultichainState.init, totalChainReserves, sumChainFn_zero]
  spineFillsSubset := by intro r hr; cases hr
  targetFillsValid := by intro r hr; cases hr
  refundedMeansPastExpiry := by intro e he; cases he
  refundedExcludesFill := by intro e he; cases he
  domainBalanceSheet := by intro d a; simp [MultichainState.init]
  nonzeroFinalizedTips := by intro r hr; cases hr

theorem stepInterchain_preserves_invariant
    {chains : List Nat} (hNodup : chains.Nodup)
    {st st' : MultichainState} {act : InterchainAction}
    (hInv : MultichainInvariant chains st)
    (hStep : stepInterchain chains st act = some st') :
    MultichainInvariant chains st' := by
  cases act with
  | advanceClock delta =>
    dsimp only [stepInterchain] at hStep
    injection hStep with hEq; subst hEq
    refine { hInv with refundedMeansPastExpiry := ?_ }
    intro e he hRef
    have := hInv.refundedMeansPastExpiry e he hRef
    dsimp only; omega
  | deposit c a amt =>
    dsimp only [stepInterchain] at hStep
    split at hStep
    · next hOk =>
      injection hStep with hEq; subst hEq
      refine { hInv with chainBacking := ?_, globalConserved := ?_ }
      · intro c' hc' a'
        unfold updateChainAsset
        have hB := hInv.chainBacking c' hc' a'
        by_cases hca : c' = c ∧ a' = a
        · obtain ⟨rfl, rfl⟩ := hca
          simp only [and_self, ↓reduceIte]; omega
        · simp only [hca, ↓reduceIte]; exact hB
      · intro a'
        unfold totalChainReserves updateAsset
        have hG := hInv.globalConserved a'
        unfold totalChainReserves at hG
        by_cases ha : a' = a
        · subst ha
          simp only [↓reduceIte]
          rw [sumChainFn_update_add st.poolReserve c a' amt chains hNodup hOk.1]
          omega
        · simp only [ha, ↓reduceIte]
          rw [sumChainFn_update_other_asset st.poolReserve c a a' _ ha chains]
          exact hG
    · cases hStep
  | localSpend c a in0 in1 out0 out1 out2 pubOut nf =>
    dsimp only [stepInterchain] at hStep
    split at hStep
    · next hOk =>
      injection hStep with hEq; subst hEq
      refine { hInv with chainBacking := ?_, globalConserved := ?_ }
      · intro c' hc' a'
        unfold updateChainAsset
        have hB := hInv.chainBacking c' hc' a'
        by_cases hca : c' = c ∧ a' = a
        · obtain ⟨rfl, rfl⟩ := hca
          simp only [and_self, ↓reduceIte]; omega
        · simp only [hca, ↓reduceIte]; exact hB
      · intro a'
        unfold totalChainReserves updateAsset
        have hG := hInv.globalConserved a'
        unfold totalChainReserves at hG
        by_cases ha : a' = a
        · subst ha
          simp only [↓reduceIte]
          have hSub := sumChainFn_update_sub st.poolReserve c a' pubOut hOk.2.2.2.1 chains hNodup hOk.1
          omega
        · simp only [ha, ↓reduceIte]
          rw [sumChainFn_update_other_asset st.poolReserve c a a' _ ha chains]
          exact hG
    · cases hStep
  | localFlashFill c sellA buyA sold buyDel minBuy nf =>
    dsimp only [stepInterchain] at hStep
    split at hStep
    · next hOk =>
      injection hStep with hEq; subst hEq
      have hNeAB : sellA ≠ buyA := hOk.2.1
      have hNeBA : buyA ≠ sellA := hNeAB.symm
      refine { hInv with chainBacking := ?_, globalConserved := ?_ }
      · intro c' hc' a'
        have hB := hInv.chainBacking c' hc' a'
        dsimp only [updateChainAsset]
        by_cases h1 : c' = c ∧ a' = buyA
        · obtain ⟨rfl, rfl⟩ := h1
          simp only [and_self, ↓reduceIte, hNeBA, and_false]; omega
        · simp only [h1, ↓reduceIte]
          by_cases h2 : c' = c ∧ a' = sellA
          · obtain ⟨rfl, rfl⟩ := h2
            simp only [and_self, ↓reduceIte]; omega
          · simp only [h2, ↓reduceIte]; exact hB
      · intro a'
        have hG := hInv.globalConserved a'
        unfold totalChainReserves at hG ⊢
        dsimp only [updateAsset]
        by_cases hBuy : a' = buyA
        · subst hBuy
          simp only [↓reduceIte, hNeBA]
          let res1 := updateChainAsset st.poolReserve c sellA (st.poolReserve c sellA - sold)
          have hRes1Eq : sumChainFn res1 chains a' = sumChainFn st.poolReserve chains a' :=
            sumChainFn_update_other_asset st.poolReserve c sellA a' _ hNeBA chains
          have hAdd := sumChainFn_update_add res1 c a' buyDel chains hNodup hOk.1
          rw [hAdd, hRes1Eq]; omega
        · by_cases hSell : a' = sellA
          · subst hSell
            simp only [↓reduceIte, hBuy]
            have hRes2Eq :
                sumChainFn
                  (updateChainAsset
                    (updateChainAsset st.poolReserve c a' (st.poolReserve c a' - sold))
                    c buyA
                    (updateChainAsset st.poolReserve c a' (st.poolReserve c a' - sold) c buyA + buyDel))
                  chains a' =
                sumChainFn (updateChainAsset st.poolReserve c a' (st.poolReserve c a' - sold)) chains a' :=
              sumChainFn_update_other_asset _ c buyA a' _ hNeAB chains
            have hSub := sumChainFn_update_sub st.poolReserve c a' sold hOk.2.2.2.2.1 chains hNodup hOk.1
            rw [hRes2Eq]; omega
          · simp only [hBuy, hSell, ↓reduceIte]
            let res1 := updateChainAsset st.poolReserve c sellA (st.poolReserve c sellA - sold)
            rw [sumChainFn_update_other_asset res1 c buyA a' _ hBuy chains]
            rw [sumChainFn_update_other_asset st.poolReserve c sellA a' _ hSell chains]
            exact hG
    · cases hStep
  | escrowCrossChain id origC targC sellA sellAmt buyA minBuy exp grace =>
    dsimp only [stepInterchain] at hStep
    split at hStep
    · next hOk =>
      injection hStep with hEq; subst hEq
      refine { hInv with
        escrowIdsNodup := ?_
        escrowMetaValid := ?_
        chainBacking := ?_
        targetFillsValid := ?_
        refundedMeansPastExpiry := ?_
        refundedExcludesFill := ?_ }
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hInv.escrowIdsNodup⟩
        intro hMem
        obtain ⟨e, he, hid⟩ := List.mem_map.mp hMem
        exact hOk.2.2.2.2.2.2.2.1 e he hid
      · intro e he
        simp only [List.mem_cons] at he
        cases he with
        | inl hEq => subst hEq; exact ⟨hOk.1, hOk.2.1, hOk.2.2.1, rfl⟩
        | inr hIn => exact hInv.escrowMetaValid e hIn
      · intro c' hc' a'
        have hB := hInv.chainBacking c' hc' a'
        simp only [escrowLockedOn, updateChainAsset, true_and]
        by_cases hca : origC = c' ∧ sellA = a'
        · obtain ⟨rfl, rfl⟩ := hca
          simp only [and_self, ↓reduceIte]
          have hLe : sellAmt ≤ st.poolLiability origC sellA := hOk.2.2.2.2.2.2.1
          omega
        · have hca' : ¬ (c' = origC ∧ a' = sellA) := fun ⟨h1, h2⟩ => hca ⟨h1.symm, h2.symm⟩
          simp only [hca, hca', ↓reduceIte]; omega
      · intro r hr
        obtain ⟨e, he, hrest⟩ := hInv.targetFillsValid r hr
        exact ⟨e, List.mem_cons_of_mem _ he, hrest⟩
      · intro e he hRef
        simp only [List.mem_cons] at he
        cases he with
        | inl hEq => subst hEq; cases hRef
        | inr hIn => exact hInv.refundedMeansPastExpiry e hIn hRef
      · intro e he hRef
        simp only [List.mem_cons] at he
        cases he with
        | inl hEq => subst hEq; cases hRef
        | inr hIn => exact hInv.refundedExcludesFill e hIn hRef
    · cases hStep
  | fillTargetChain id targC buyA buyDel =>
    dsimp only [stepInterchain] at hStep
    cases hf : findEscrow? st.escrows id with
    | none => rw [hf] at hStep; cases hStep
    | some e =>
      rw [hf] at hStep; dsimp only at hStep
      split at hStep
      · next hOk =>
        injection hStep with hEq; subst hEq
        obtain ⟨heMem, heId⟩ := findEscrow_mem hf
        refine { hInv with
          chainBacking := ?_
          globalConserved := ?_
          spineFillsSubset := ?_
          targetFillsValid := ?_
          refundedExcludesFill := ?_ }
        · intro c' hc' a'
          have hB := hInv.chainBacking c' hc' a'
          unfold updateChainAsset
          by_cases hca : c' = targC ∧ a' = buyA
          · obtain ⟨rfl, rfl⟩ := hca
            simp only [and_self, ↓reduceIte]; omega
          · simp only [hca, ↓reduceIte]; exact hB
        · intro a'
          have hG := hInv.globalConserved a'
          unfold totalChainReserves at hG ⊢
          unfold updateAsset
          by_cases ha : a' = buyA
          · subst ha
            simp only [↓reduceIte]
            rw [sumChainFn_update_add st.poolReserve targC a' buyDel chains hNodup hOk.1]
            omega
          · simp only [ha, ↓reduceIte]
            rw [sumChainFn_update_other_asset st.poolReserve targC buyA a' _ ha chains]
            exact hG
        · intro r hr
          exact List.mem_cons_of_mem _ (hInv.spineFillsSubset r hr)
        · intro r hr
          simp only [List.mem_cons] at hr
          cases hr with
          | inl hEq =>
            subst hEq
            exact ⟨e, heMem, heId, hOk.2.1, rfl, hOk.2.2.2.2.2.1⟩
          | inr hIn => exact hInv.targetFillsValid r hIn
        · intro e' he' hRef
          obtain ⟨hT, hS⟩ := hInv.refundedExcludesFill e' he' hRef
          refine ⟨?_, hS⟩
          intro r hr
          simp only [List.mem_cons] at hr
          cases hr with
          | inl hEq =>
            subst hEq
            intro hSameId
            have hEqEsc : e' = e :=
              unique_escrow_by_id hInv.escrowIdsNodup he' heMem (hSameId.symm.trans heId.symm)
            subst hEqEsc
            have hPast := hInv.refundedMeansPastExpiry e' he' hRef
            have hLeExp := hOk.2.2.2.2.2.1
            omega
          | inr hIn => exact hT r hIn
      · cases hStep
  | finalizeSpineFill rec =>
    dsimp only [stepInterchain] at hStep
    split at hStep
    · next hOk =>
      injection hStep with hEq; subst hEq
      refine { hInv with spineFillsSubset := ?_, refundedExcludesFill := ?_ }
      · intro r hr
        simp only [List.mem_cons] at hr
        cases hr with
        | inl hEq => subst hEq; exact hOk.1
        | inr hIn => exact hInv.spineFillsSubset r hIn
      · intro e he hRef
        obtain ⟨hT, hS⟩ := hInv.refundedExcludesFill e he hRef
        refine ⟨hT, ?_⟩
        intro r hr
        simp only [List.mem_cons] at hr
        cases hr with
        | inl hEq => subst hEq; exact hT r hOk.1
        | inr hIn => exact hS r hIn
    · cases hStep
  | settleOriginViaSpine id claim =>
    dsimp only [stepInterchain] at hStep
    cases hf : findEscrow? st.escrows id with
    | none => rw [hf] at hStep; cases hStep
    | some e =>
      rw [hf] at hStep; dsimp only at hStep
      split at hStep
      · next hOk =>
        injection hStep with hEq; subst hEq
        obtain ⟨heMem, heId⟩ := findEscrow_mem hf
        have hMeta := hInv.escrowMetaValid e heMem
        refine { hInv with
          escrowIdsNodup := ?_
          escrowMetaValid := ?_
          chainBacking := ?_
          globalConserved := ?_
          targetFillsValid := ?_
          refundedMeansPastExpiry := ?_
          refundedExcludesFill := ?_ }
        · rw [map_intentId_setEscrowStatus]; exact hInv.escrowIdsNodup
        · intro x hx
          cases mem_of_mem_setEscrowStatus hx with
          | inl h1 => exact hInv.escrowMetaValid x h1.1
          | inr h2 =>
            obtain ⟨e0, he0, _, rfl⟩ := h2
            exact hInv.escrowMetaValid e0 he0
        · intro c' hc' a'
          have hB := hInv.chainBacking c' hc' a'
          have hClose := escrowLockedOn_setEscrowStatus_close (c := c') (a := a')
            hInv.escrowIdsNodup heMem heId hOk.1 (by decide : EscrowStatus.settledToSolver ≠ .open)
          unfold updateChainAsset
          by_cases hca : e.originChain = c' ∧ e.sellAsset = a'
          · obtain ⟨h1, h2⟩ := hca
            rw [← h1, ← h2] at hB hClose ⊢
            simp only [and_self, ↓reduceIte] at hClose ⊢
            omega
          · have hca' : ¬ (c' = e.originChain ∧ a' = e.sellAsset) := fun ⟨h1, h2⟩ => hca ⟨h1.symm, h2.symm⟩
            simp only [hca, ↓reduceIte] at hClose
            simp only [hca', ↓reduceIte]
            omega
        · intro a'
          have hG := hInv.globalConserved a'
          unfold totalChainReserves at hG ⊢
          unfold updateAsset
          by_cases ha : a' = e.sellAsset
          · subst ha
            simp only [↓reduceIte]
            have hSub := sumChainFn_update_sub st.poolReserve e.originChain e.sellAsset e.sellAmount
              hOk.2.2.2.2.2.2 chains hNodup hMeta.1
            omega
          · simp only [ha, ↓reduceIte]
            rw [sumChainFn_update_other_asset st.poolReserve e.originChain e.sellAsset a' _ ha chains]
            exact hG
        · intro r hr
          obtain ⟨e0, he0, hr1, hr2, hr3, hr4⟩ := hInv.targetFillsValid r hr
          by_cases hid : e0.intentId = id
          · refine ⟨{ e0 with status := .settledToSolver }, ?_, hr1, hr2, hr3, hr4⟩
            unfold setEscrowStatus
            exact List.mem_map.mpr ⟨e0, he0, by simp [hid]⟩
          · refine ⟨e0, ?_, hr1, hr2, hr3, hr4⟩
            unfold setEscrowStatus
            exact List.mem_map.mpr ⟨e0, he0, by simp [hid]⟩
        · intro x hx hRef
          cases mem_of_mem_setEscrowStatus hx with
          | inl h1 => exact hInv.refundedMeansPastExpiry x h1.1 hRef
          | inr h2 => obtain ⟨_, _, _, rfl⟩ := h2; cases hRef
        · intro x hx hRef
          cases mem_of_mem_setEscrowStatus hx with
          | inl h1 => exact hInv.refundedExcludesFill x h1.1 hRef
          | inr h2 => obtain ⟨_, _, _, rfl⟩ := h2; cases hRef
      · cases hStep
  | reclaimExpiredOrigin id =>
    dsimp only [stepInterchain] at hStep
    cases hf : findEscrow? st.escrows id with
    | none => rw [hf] at hStep; cases hStep
    | some e =>
      rw [hf] at hStep; dsimp only at hStep
      split at hStep
      · next hOk =>
        injection hStep with hEq; subst hEq
        obtain ⟨heMem, heId⟩ := findEscrow_mem hf
        refine { hInv with
          escrowIdsNodup := ?_
          escrowMetaValid := ?_
          chainBacking := ?_
          targetFillsValid := ?_
          refundedMeansPastExpiry := ?_
          refundedExcludesFill := ?_ }
        · rw [map_intentId_setEscrowStatus]; exact hInv.escrowIdsNodup
        · intro x hx
          cases mem_of_mem_setEscrowStatus hx with
          | inl h1 => exact hInv.escrowMetaValid x h1.1
          | inr h2 =>
            obtain ⟨e0, he0, _, rfl⟩ := h2
            exact hInv.escrowMetaValid e0 he0
        · intro c' hc' a'
          have hB := hInv.chainBacking c' hc' a'
          have hClose := escrowLockedOn_setEscrowStatus_close (c := c') (a := a')
            hInv.escrowIdsNodup heMem heId hOk.1 (by decide : EscrowStatus.refundedToMaker ≠ .open)
          unfold updateChainAsset
          by_cases hca : e.originChain = c' ∧ e.sellAsset = a'
          · obtain ⟨h1, h2⟩ := hca
            rw [← h1, ← h2] at hB hClose ⊢
            simp only [and_self, ↓reduceIte] at hClose ⊢
            omega
          · have hca' : ¬ (c' = e.originChain ∧ a' = e.sellAsset) := fun ⟨h1, h2⟩ => hca ⟨h1.symm, h2.symm⟩
            simp only [hca, ↓reduceIte] at hClose
            simp only [hca', ↓reduceIte]
            omega
        · intro r hr
          obtain ⟨e0, he0, hr1, hr2, hr3, hr4⟩ := hInv.targetFillsValid r hr
          have hid : e0.intentId ≠ id := by
            rw [hr1]; exact hOk.2.2.1 r hr
          refine ⟨e0, ?_, hr1, hr2, hr3, hr4⟩
          unfold setEscrowStatus
          exact List.mem_map.mpr ⟨e0, he0, by simp [hid]⟩
        · intro x hx hRef
          cases mem_of_mem_setEscrowStatus hx with
          | inl h1 => exact hInv.refundedMeansPastExpiry x h1.1 hRef
          | inr h2 =>
            obtain ⟨e0, he0, hid0, rfl⟩ := h2
            have hEqEsc : e0 = e := unique_escrow_by_id hInv.escrowIdsNodup he0 heMem (hid0.trans heId.symm)
            subst hEqEsc
            have hPast := hOk.2.1
            dsimp only; omega
        · intro x hx hRef
          cases mem_of_mem_setEscrowStatus hx with
          | inl h1 => exact hInv.refundedExcludesFill x h1.1 hRef
          | inr h2 =>
            obtain ⟨e0, _, hid0, rfl⟩ := h2
            refine ⟨?_, ?_⟩
            · intro r hr; dsimp only; rw [hid0]; exact hOk.2.2.1 r hr
            · intro r hr; dsimp only; rw [hid0]; exact hOk.2.2.2 r hr
      · cases hStep
  | spineDeposit a amt =>
    dsimp only [stepInterchain] at hStep
    split at hStep
    · next hOk =>
      injection hStep with hEq; subst hEq
      refine { hInv with spineBacking := ?_, globalConserved := ?_ }
      · intro a'
        have hS := hInv.spineBacking a'
        unfold updateAsset
        by_cases ha : a' = a
        · subst ha; simp only [↓reduceIte]; omega
        · simp only [ha, ↓reduceIte]; exact hS
      · intro a'
        have hG := hInv.globalConserved a'
        unfold totalChainReserves at hG ⊢
        unfold updateAsset
        by_cases ha : a' = a
        · subst ha; simp only [↓reduceIte]; omega
        · simp only [ha, ↓reduceIte]; exact hG
    · cases hStep
  | spineCommitOutbox a amt =>
    dsimp only [stepInterchain] at hStep
    split at hStep
    · next hOk =>
      injection hStep with hEq; subst hEq
      refine { hInv with spineBacking := ?_ }
      intro a'
      have hS := hInv.spineBacking a'
      unfold updateAsset
      by_cases ha : a' = a
      · subst ha; simp only [↓reduceIte]; omega
      · simp only [ha, ↓reduceIte]; exact hS
    · cases hStep
  | spinePayoutOutbox a amt nonce =>
    dsimp only [stepInterchain] at hStep
    split at hStep
    · next hOk =>
      injection hStep with hEq; subst hEq
      refine { hInv with spineBacking := ?_, globalConserved := ?_ }
      · intro a'
        have hS := hInv.spineBacking a'
        unfold updateAsset
        by_cases ha : a' = a
        · subst ha; simp only [↓reduceIte]; omega
        · simp only [ha, ↓reduceIte]; exact hS
      · intro a'
        have hG := hInv.globalConserved a'
        unfold totalChainReserves at hG ⊢
        unfold updateAsset
        by_cases ha : a' = a
        · subst ha; simp only [↓reduceIte]; omega
        · simp only [ha, ↓reduceIte]; exact hG
    · cases hStep
  | recordDomainInflow d a amt =>
    dsimp only [stepInterchain] at hStep
    split at hStep
    · next hOk =>
      injection hStep with hEq; subst hEq
      refine { hInv with spineBacking := ?_, globalConserved := ?_, domainBalanceSheet := ?_ }
      · intro a'
        have hS := hInv.spineBacking a'
        unfold updateAsset
        by_cases ha : a' = a
        · subst ha; simp only [↓reduceIte]; omega
        · simp only [ha, ↓reduceIte]; exact hS
      · intro a'
        have hG := hInv.globalConserved a'
        unfold totalChainReserves at hG ⊢
        unfold updateAsset
        by_cases ha : a' = a
        · subst ha; simp only [↓reduceIte]; omega
        · simp only [ha, ↓reduceIte]; exact hG
      · intro d' a'
        have hD := hInv.domainBalanceSheet d' a'
        unfold updateChainAsset
        by_cases hda : d' = d ∧ a' = a
        · obtain ⟨rfl, rfl⟩ := hda
          simp only [and_self, ↓reduceIte]; omega
        · simp only [hda, ↓reduceIte]; exact hD
    · cases hStep
  | settleSpineTipVerified d a tipRoot stmtsRoot payoutAmt proofOk =>
    dsimp only [stepInterchain] at hStep
    split at hStep
    · next hOk =>
      injection hStep with hEq; subst hEq
      refine { hInv with spineBacking := ?_, domainBalanceSheet := ?_, nonzeroFinalizedTips := ?_ }
      · intro a'
        have hS := hInv.spineBacking a'
        unfold updateAsset
        by_cases ha : a' = a
        · subst ha; simp only [↓reduceIte]; exact hOk.2.2.2.1
        · simp only [ha, ↓reduceIte]; exact hS
      · intro d' a'
        have hD := hInv.domainBalanceSheet d' a'
        have hCap : payoutAmt ≤ st.domainNetDeposited d a := hOk.2.2.2.2.1
        unfold updateChainAsset
        by_cases hda : d' = d ∧ a' = a
        · obtain ⟨rfl, rfl⟩ := hda
          simp only [and_self, ↓reduceIte]; omega
        · simp only [hda, ↓reduceIte]; exact hD
      · intro r hr
        simp only [List.mem_cons] at hr
        cases hr with
        | inl hEq => subst hEq; exact hOk.1
        | inr hIn => exact hInv.nonzeroFinalizedTips r hIn
    · cases hStep

theorem runInterchainTrace_preserves_invariant
    (chains : List Nat) (hNodup : chains.Nodup) (trace : List InterchainAction) :
    ∀ {st : MultichainState},
      MultichainInvariant chains st →
      MultichainInvariant chains (runInterchainTrace chains st trace) := by
  induction trace with
  | nil => intro _ h; exact h
  | cons act rest ih =>
    intro st hInv
    unfold runInterchainTrace applyInterchainAction
    cases hStep : stepInterchain chains st act with
    | none =>
      dsimp only [Option.getD]
      exact ih hInv
    | some st' =>
      dsimp only [Option.getD]
      exact ih (stepInterchain_preserves_invariant hNodup hInv hStep)

/-! ## 4. Main Theorems & Falsifiability Teeth -/

/-- **`multichain_value_conserved`**:
Across ANY finite set of distinct chains `chains` (`C` chains: Ethereum, Base, Arbitrum, Solana,
etc.) plus the Layerless Spine, ANY asset `asset`, and ANY arbitrary sequence `trace` of deposits,
local spends, atomic flash-fills, cross-chain solver fills, `SpineTip` settlements, direct outbox
payouts, and post-expiry origin refunds, total supply is NEVER inflated:
1. Every chain `c ∈ chains` backs its shielded note liability + open escrows identically;
2. The Layerless Spine treasury covers its entire finalized outbox liability;
3. Total value across all `C` chains + Layerless Spine + withdrawals equals cumulative deposits. -/
theorem multichain_value_conserved
    (chains : List Nat) (hNodup : chains.Nodup) (trace : List InterchainAction) (asset : Nat) :
    let st := runInterchainTrace chains MultichainState.init trace
    (∀ c ∈ chains, st.poolLiability c asset + escrowLockedOn st.escrows c asset = st.poolReserve c asset) ∧
    st.spineOutboxLiability asset ≤ st.spineTreasury asset ∧
    totalChainReserves st chains asset + st.spineTreasury asset + st.totalWithdrawn asset =
      st.totalDeposited asset := by
  have hInv := runInterchainTrace_preserves_invariant chains hNodup trace (multichainInvariant_init chains)
  exact ⟨fun c hc => hInv.chainBacking c hc asset, hInv.spineBacking asset, hInv.globalConserved asset⟩

/-- **`tooth_cannot_both_fill_target_and_refund_origin`**:
Mutual exclusion of Cross-Chain Target Fill vs Origin Refund across EVERY reachable trace of this machine, whose refund
is guarded by the target chain's fills themselves (`InterchainRefund.refund_meets_no_fill` has no such guard):
1. No reachable state ever contains an escrow `e` with `e.status = .refundedToMaker` AND a target
   fill (or finalized Spine fill) `r` with `r.intentId = e.intentId`.
2. In any reachable state where a valid pre-expiry target fill `r` exists for `id`, attempting
   `reclaimExpiredOrigin id` unconditionally fails (`= none`).
3. In any reachable state where an escrow `e` has been refunded (`e.status = .refundedToMaker`),
   BOTH `fillTargetChain e.intentId ...` (even without inspecting `e.status`!) AND
   `settleOriginViaSpine e.intentId ...` unconditionally fail (`= none`). -/
theorem tooth_cannot_both_fill_target_and_refund_origin
    (chains : List Nat) (hNodup : chains.Nodup) (trace : List InterchainAction) :
    let st := runInterchainTrace chains MultichainState.init trace
    (∀ e ∈ st.escrows, e.status = .refundedToMaker →
      (∀ r ∈ st.targetFills, r.intentId ≠ e.intentId) ∧
      (∀ r ∈ st.spineFinalizedFills, r.intentId ≠ e.intentId)) ∧
    (∀ r ∈ st.targetFills, stepInterchain chains st (.reclaimExpiredOrigin r.intentId) = none) ∧
    (∀ e ∈ st.escrows, e.status = .refundedToMaker →
      (∀ targC buyA buyDel, stepInterchain chains st (.fillTargetChain e.intentId targC buyA buyDel) = none) ∧
      (∀ claim, stepInterchain chains st (.settleOriginViaSpine e.intentId claim) = none)) := by
  have hInv := runInterchainTrace_preserves_invariant chains hNodup trace (multichainInvariant_init chains)
  dsimp only
  refine ⟨hInv.refundedExcludesFill, ?_, ?_⟩
  · intro r hr
    dsimp only [stepInterchain]
    cases hf : findEscrow? (runInterchainTrace chains MultichainState.init trace).escrows r.intentId with
    | none => rfl
    | some e =>
      dsimp only
      split
      · next hOk => exact absurd rfl (hOk.2.2.1 r hr)
      · rfl
  · intro e he hRef
    have hPast := hInv.refundedMeansPastExpiry e he hRef
    refine ⟨?_, ?_⟩
    · intro targC buyA buyDel
      dsimp only [stepInterchain]
      cases hf : findEscrow? (runInterchainTrace chains MultichainState.init trace).escrows e.intentId with
      | none => rfl
      | some e' =>
        obtain ⟨he'Mem, he'Id⟩ := findEscrow_mem hf
        have hEq : e' = e := unique_escrow_by_id hInv.escrowIdsNodup he'Mem he he'Id
        subst hEq
        dsimp only
        split
        · next hOk => have := hOk.2.2.2.2.2.1; omega
        · rfl
    · intro claim
      dsimp only [stepInterchain]
      cases hf : findEscrow? (runInterchainTrace chains MultichainState.init trace).escrows e.intentId with
      | none => rfl
      | some e' =>
        obtain ⟨he'Mem, he'Id⟩ := findEscrow_mem hf
        have hEq : e' = e := unique_escrow_by_id hInv.escrowIdsNodup he'Mem he he'Id
        subst hEq
        dsimp only
        split
        · next hOk => rw [hRef] at hOk; cases hOk.1
        · rfl

/-- **`tooth_solver_cannot_fill_after_expiry_or_wrong_scope`**:
Negative teeth proving solver fills after `expiry`, solver fills on a wrong `targetChain`,
origin settlements claiming `fillTimestamp > expiry` or wrong `targetChain` / `fillKey`, and
premature maker refunds before `expiry + gracePeriod` are ALL rejected (`= none`). -/
theorem tooth_solver_cannot_fill_after_expiry_or_wrong_scope
    (chains : List Nat) (st : MultichainState) (e : CrossChainEscrow)
    (hFind : findEscrow? st.escrows e.intentId = some e) :
    (st.now > e.expiry →
      ∀ targC buyA buyDel, stepInterchain chains st (.fillTargetChain e.intentId targC buyA buyDel) = none) ∧
    (∀ targC buyA buyDel, targC ≠ e.targetChain →
      stepInterchain chains st (.fillTargetChain e.intentId targC buyA buyDel) = none) ∧
    (∀ claim : TargetFillRecord,
      (claim.fillTimestamp > e.expiry ∨ claim.targetChain ≠ e.targetChain ∨ claim.fillKey ≠ e.fillKey) →
      stepInterchain chains st (.settleOriginViaSpine e.intentId claim) = none) ∧
    (st.now ≤ e.expiry + e.gracePeriod →
      stepInterchain chains st (.reclaimExpiredOrigin e.intentId) = none) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hExp targC buyA buyDel
    dsimp only [stepInterchain]; rw [hFind]; dsimp only
    split
    · next hOk => have := hOk.2.2.2.2.2.1; omega
    · rfl
  · intro targC buyA buyDel hNe
    dsimp only [stepInterchain]; rw [hFind]; dsimp only
    split
    · next hOk => exact absurd hOk.2.1.symm hNe
    · rfl
  · intro claim hBad
    dsimp only [stepInterchain]; rw [hFind]; dsimp only
    split
    · next hOk =>
      rcases hBad with hLate | hWrongTarg | hWrongFk
      · have := hOk.2.2.2.2.2.1; omega
      · exact absurd hOk.2.2.2.1 hWrongTarg
      · exact absurd hOk.2.2.2.2.1 hWrongFk
    · rfl
  · intro hEarly
    dsimp only [stepInterchain]; rw [hFind]; dsimp only
    split
    · next hOk => have := hOk.2.1; omega
    · rfl

/-- **`pessimistic_domain_balance_sheet_conserved`**:
Across ANY finite set of distinct chains `chains` and ANY arbitrary trace `trace` (including
upfront validity settlements `settleSpineTipVerified` and external inflows `recordDomainInflow`),
for EVERY external domain `d` and asset `a`:
1. Exact per-domain balance sheet conservation holds:
   `domainTotalOutflows d a + domainNetDeposited d a = domainTotalInflows d a`;
2. No external domain can EVER authorize cumulative outflows exceeding its cumulative verified
   inflows (`domainTotalOutflows d a ≤ domainTotalInflows d a`);
3. The zero sentinel (`0x00..00`, Nomad `Replica.sol` `confirmAt[0x00..00]` bug) is NEVER present
   in `finalizedTipRoots`. -/
theorem pessimistic_domain_balance_sheet_conserved
    (chains : List Nat) (hNodup : chains.Nodup) (trace : List InterchainAction) (d a : Nat) :
    let st := runInterchainTrace chains MultichainState.init trace
    st.domainTotalOutflows d a + st.domainNetDeposited d a = st.domainTotalInflows d a ∧
    st.domainTotalOutflows d a ≤ st.domainTotalInflows d a ∧
    0 ∉ st.finalizedTipRoots := by
  have hInv := runInterchainTrace_preserves_invariant chains hNodup trace (multichainInvariant_init chains)
  dsimp only
  have hBal := hInv.domainBalanceSheet d a
  refine ⟨hBal, by omega, ?_⟩
  intro hZero
  exact hInv.nonzeroFinalizedTips 0 hZero rfl

/-- **`upfront_verified_settlement_zero_window_and_domain_isolated`**:
Constructive soundness & zero-challenge-window theorem for `settleSpineTipVerified`:
when a tip carries non-zero `tipRoot` and `statementsRoot`, an accepted upfront validity proof
(`proofOk = true`), treasury coverage, and per-domain balance backing `payoutAmt ≤ domainNetDeposited d a`,
settlement finalizes IMMEDIATELY at the exact same timestamp (`st'.now = st.now`, `0` challenge
window, `0` watcher-censorship window), registers `tipRoot ∈ st'.finalizedTipRoots`, debits
domain `d` by `payoutAmt`, and leaves every OTHER external domain `d' ≠ d` completely untouched! -/
theorem upfront_verified_settlement_zero_window_and_domain_isolated
    (chains : List Nat) (st : MultichainState)
    (d a tipRoot stmtsRoot payoutAmt : Nat)
    (hTipNz : tipRoot ≠ 0) (hStmtNz : stmtsRoot ≠ 0) (hDomPos : 0 < d)
    (hTreas : st.spineOutboxLiability a + payoutAmt ≤ st.spineTreasury a)
    (hCap : payoutAmt ≤ st.domainNetDeposited d a) :
    ∃ st' : MultichainState,
      stepInterchain chains st (.settleSpineTipVerified d a tipRoot stmtsRoot payoutAmt true) = some st' ∧
      st'.now = st.now ∧
      tipRoot ∈ st'.finalizedTipRoots ∧
      st'.verifiedSettlementCount = st.verifiedSettlementCount + 1 ∧
      st'.domainNetDeposited d a = st.domainNetDeposited d a - payoutAmt ∧
      (∀ d' a', d' ≠ d → st'.domainNetDeposited d' a' = st.domainNetDeposited d' a') := by
  dsimp only [stepInterchain]
  have hCond :
      tipRoot ≠ 0 ∧ stmtsRoot ≠ 0 ∧ true = true ∧
      st.spineOutboxLiability a + payoutAmt ≤ st.spineTreasury a ∧
      payoutAmt ≤ st.domainNetDeposited d a ∧ (payoutAmt = 0 ∨ 0 < d) :=
    ⟨hTipNz, hStmtNz, rfl, hTreas, hCap, Or.inr hDomPos⟩
  rw [ite_eq_left hCond]
  refine ⟨_, rfl, rfl, List.mem_cons_self .., rfl, ?_, ?_⟩
  · simp [updateChainAsset]
  · intro d' a' hNe
    simp [updateChainAsset, hNe]

/-- **`tooth_nomad_zero_sentinel_and_unverified_rejected`**:
Negative refuter proving that in ANY state `st`, `settleSpineTipVerified` is UNCONDITIONALLY
rejected (`= none`) whenever:
1. `tipRoot = 0` (explicit Nomad `Replica.sol` `confirmAt[0x00..00]` regression tooth!), OR
2. `statementsRoot = 0`, OR
3. `validityProofOk = false`. -/
theorem tooth_nomad_zero_sentinel_and_unverified_rejected
    (chains : List Nat) (st : MultichainState) (d a tipRoot stmtsRoot payoutAmt : Nat) (proofOk : Bool)
    (hBad : tipRoot = 0 ∨ stmtsRoot = 0 ∨ proofOk = false) :
    stepInterchain chains st (.settleSpineTipVerified d a tipRoot stmtsRoot payoutAmt proofOk) = none := by
  dsimp only [stepInterchain]
  split
  · next hOk =>
    rcases hBad with hTip0 | hStmt0 | hFalse
    · exact absurd hTip0 hOk.1
    · exact absurd hStmt0 hOk.2.1
    · rw [hFalse] at hOk; cases hOk.2.2.1
  · rfl

/-- **`tooth_pessimistic_domain_overwithdrawal_rejected`**:
Negative refuter proving blast-radius containment for pessimistic per-domain balance sheets:
1. In ANY state `st`, attempting to settle `payoutAmt > st.domainNetDeposited d a` (or with
   `d = 0 ∧ 0 < payoutAmt`) is UNCONDITIONALLY rejected (`= none`), EVEN when `validityProofOk = true`,
   `tipRoot ≠ 0`, `statementsRoot ≠ 0`, and `st.spineTreasury a ≥ st.spineOutboxLiability a + payoutAmt`
   (e.g., from OTHER domains' collateral in the shared treasury!).
2. Concrete two-domain attack witness: if Domain `2` deposits `1000` and Domain `1` deposits `100`
   into the shared Spine treasury (`spineTreasury = 1100`), a compromised Domain `1` attempting to
   withdraw `101` (`> 100`, even though `101 ≤ 1100`!) is rejected (`= none`). -/
theorem tooth_pessimistic_domain_overwithdrawal_rejected
    (chains : List Nat) (st : MultichainState) (d a tipRoot stmtsRoot payoutAmt : Nat) (proofOk : Bool)
    (hOver : st.domainNetDeposited d a < payoutAmt ∨ (d = 0 ∧ 0 < payoutAmt)) :
    stepInterchain chains st (.settleSpineTipVerified d a tipRoot stmtsRoot payoutAmt proofOk) = none := by
  dsimp only [stepInterchain]
  split
  · next hOk =>
    rcases hOver with hGt | ⟨hDom0, hPos⟩
    · have hLe := hOk.2.2.2.2.1; omega
    · rcases hOk.2.2.2.2.2 with hP0 | hDPos <;> omega
  · rfl

/-- Concrete blast-radius isolation tooth: Domain 2 deposits `1000`, Domain 1 deposits `100`;
    even with `spineTreasury = 1100` and a valid proof, Domain 1's `101`-unit over-withdrawal is
    unconditionally rejected (`= none`)! -/
theorem tooth_two_domain_blast_radius_contained (chains : List Nat) :
    let st := runInterchainTrace chains MultichainState.init
      [.recordDomainInflow 2 0 1000, .recordDomainInflow 1 0 100]
    st.spineTreasury 0 = 1100 ∧
    st.domainNetDeposited 1 0 = 100 ∧
    st.domainNetDeposited 2 0 = 1000 ∧
    stepInterchain chains st (.settleSpineTipVerified 1 0 0xABCD 0x1234 101 true) = none := by
  have h1 :
      runInterchainTrace chains MultichainState.init
        [.recordDomainInflow 2 0 1000, .recordDomainInflow 1 0 100] =
      { MultichainState.init with
        spineTreasury := updateAsset (updateAsset (fun _ => 0) 0 1000) 0 1100
        totalDeposited := updateAsset (updateAsset (fun _ => 0) 0 1000) 0 1100
        domainTotalInflows := updateChainAsset (updateChainAsset (fun _ _ => 0) 2 0 1000) 1 0 100
        domainNetDeposited := updateChainAsset (updateChainAsset (fun _ _ => 0) 2 0 1000) 1 0 100 } := by
    simp [runInterchainTrace, applyInterchainAction, stepInterchain, MultichainState.init,
          updateAsset, updateChainAsset]
  dsimp only
  rw [h1]
  refine ⟨by simp [updateAsset], by simp [updateChainAsset], by simp [updateChainAsset], ?_⟩
  apply tooth_pessimistic_domain_overwithdrawal_rejected
  left
  simp [updateChainAsset]

/-! ## 5. Asynchronous Independent-Chain 2-Phase Refund Challenge Model (`W5_09 C2`) -/

/-- Origin-chain local escrow lifecycle with 2-phase refund challenge window (`W5_09 C2`). -/
inductive AsyncEscrowStatus where
  | open
  | refundRequested (challengeDeadline : Nat)
  | settledToSolver
  | refundedToMaker
  deriving DecidableEq, Repr

/-- Independent asynchronous origin/target chain state:
    - `originClock` and `targetClock` advance independently;
    - origin chain observes ONLY `originEscrow` and `originFinalizedFills` (never `targetFills`!);
    - target chain observes ONLY `targetFills` (never `originEscrow`!). -/
structure AsyncCrossChainState where
  intentId : Nat
  expiry : Nat
  gracePeriod : Nat
  challengeWindow : Nat
  originClock : Nat
  targetClock : Nat
  originEscrow : AsyncEscrowStatus
  targetFills : List Nat          -- timestamps of target-chain fills (invisible to origin!)
  originFinalizedFills : List Nat -- target fill timestamps relayed & finalized on origin
  deriving DecidableEq, Repr

/-- Naive 1-phase origin refund (only checks origin-local clock and origin-local finalized fills;
    cannot see un-relayed `targetFills`!). -/
def asyncNaive1PhaseRefund (st : AsyncCrossChainState) : Option AsyncCrossChainState :=
  if st.originEscrow = .open ∧
     st.expiry + st.gracePeriod < st.originClock ∧
     st.originFinalizedFills = [] then
    some { st with originEscrow := .refundedToMaker }
  else none

/-- Target-chain fill (checks ONLY target-local clock `targetClock ≤ expiry` and target-local
    uniqueness; never inspects `originEscrow`!). -/
def asyncTargetFill (st : AsyncCrossChainState) : Option AsyncCrossChainState :=
  if st.targetClock ≤ st.expiry ∧ st.targetFills = [] then
    some { st with targetFills := [st.targetClock] }
  else none

/-- Relay a target fill to origin-chain Spine finality. -/
def asyncRelayFillToOrigin (st : AsyncCrossChainState) (ts : Nat) : Option AsyncCrossChainState :=
  if ts ∈ st.targetFills ∧ ts ∉ st.originFinalizedFills then
    some { st with originFinalizedFills := ts :: st.originFinalizedFills }
  else none

/-- **Phase 1 (`requestOriginRefund`)**: after `originClock > expiry + gracePeriod`, opens a refund
    challenge window `[originClock, originClock + challengeWindow]` without releasing funds. -/
def asyncRequestOriginRefund (st : AsyncCrossChainState) : Option AsyncCrossChainState :=
  if st.originEscrow = .open ∧
     st.expiry + st.gracePeriod < st.originClock ∧
     st.originFinalizedFills = [] then
    some { st with originEscrow := .refundRequested (st.originClock + st.challengeWindow) }
  else none

/-- **Origin solver settlement (`settleOriginViaSpine`)**: accepts BOTH `.open` AND
    `.refundRequested _`, so an in-flight pre-expiry target fill arriving during the challenge
    window preempts the pending refund and pays the solver! -/
def asyncSettleOriginViaSpine (st : AsyncCrossChainState) (fillTs : Nat) :
    Option AsyncCrossChainState :=
  match st.originEscrow with
  | .open | .refundRequested _ =>
      if fillTs ∈ st.originFinalizedFills ∧ fillTs ≤ st.expiry then
        some { st with originEscrow := .settledToSolver }
      else none
  | .settledToSolver | .refundedToMaker => none

/-- **Phase 2 (`finalizeOriginRefund`)**: completes maker refund strictly after
    `originClock > challengeDeadline` and ONLY if status is still `.refundRequested`. -/
def asyncFinalizeOriginRefund (st : AsyncCrossChainState) : Option AsyncCrossChainState :=
  match st.originEscrow with
  | .refundRequested dl =>
      if dl < st.originClock ∧ st.originFinalizedFills = [] then
        some { st with originEscrow := .refundedToMaker }
      else none
  | _ => none

/-- **Negative Async Race Tooth (`tooth_naive_1phase_refund_races_inflight_target_fill`):**
Under naive 1-phase origin refund (without the 2-phase challenge window), a pre-expiry target fill
(`targetClock = 900 ≤ expiry = 1000`) still in flight on the Spine coexists with a completed
origin refund at `originClock = 1601 > 1000 + 600` (`originEscrow = .refundedToMaker` AND
`targetFills = [900]`), causing solver fund loss! -/
theorem tooth_naive_1phase_refund_races_inflight_target_fill :
    let st0 : AsyncCrossChainState :=
      { intentId := 7, expiry := 1000, gracePeriod := 600, challengeWindow := 600,
        originClock := 1601, targetClock := 900, originEscrow := .open,
        targetFills := [], originFinalizedFills := [] }
    ∃ st1 st2 : AsyncCrossChainState,
      asyncTargetFill st0 = some st1 ∧
      asyncNaive1PhaseRefund st1 = some st2 ∧
      st2.targetFills = [900] ∧
      st2.originEscrow = .refundedToMaker := by
  dsimp only
  refine ⟨_, _, rfl, rfl, rfl, rfl⟩

/-- **One schedule of the 2-phase refund (`async_2phase_refund_challenge_blocks_inflight_race`):** the fill comes, the refund is requested, the fill is
relayed inside the window and settled. `InterchainRefund.refund_meets_no_fill` is of every schedule, and says what the relay owes;
`InterchainRefund.a_late_relay_loses` is the schedule in which it comes too late. For any independent-chain state `st0` where an escrow is `.open` and
no fill is finalized on origin yet:
1. Direct 1-phase finalization is unconditionally refused (`asyncFinalizeOriginRefund st0 = none`);
2. After a pre-expiry target fill (`targetClock ≤ expiry`) and Phase-1 `requestOriginRefund`
   (at `originClock > expiry + gracePeriod`), early finalization during the challenge window
   (`originClock' ≤ challengeDeadline`) is refused (`= none`);
3. When the delayed target fill is relayed to origin during the challenge window,
   `asyncSettleOriginViaSpine` SUCCEEDS even though status is `.refundRequested`, sets
   `originEscrow = .settledToSolver`, and permanently blocks `asyncFinalizeOriginRefund` at EVERY
   later origin clock `tLater`! -/
theorem async_2phase_refund_challenge_blocks_inflight_race
    (st0 : AsyncCrossChainState)
    (hOpen : st0.originEscrow = .open)
    (hNoTarget : st0.targetFills = [])
    (hNoOrig : st0.originFinalizedFills = [])
    (hTargetPre : st0.targetClock ≤ st0.expiry)
    (hOrigPast : st0.expiry + st0.gracePeriod < st0.originClock) :
    asyncFinalizeOriginRefund st0 = none ∧
    ∃ stFill stReq stRel stSet : AsyncCrossChainState,
      asyncTargetFill st0 = some stFill ∧
      asyncRequestOriginRefund stFill = some stReq ∧
      stReq.originEscrow = .refundRequested (st0.originClock + st0.challengeWindow) ∧
      (∀ tEarly, tEarly ≤ st0.originClock + st0.challengeWindow →
        asyncFinalizeOriginRefund { stReq with originClock := tEarly } = none) ∧
      asyncRelayFillToOrigin stReq st0.targetClock = some stRel ∧
      asyncSettleOriginViaSpine stRel st0.targetClock = some stSet ∧
      stSet.originEscrow = .settledToSolver ∧
      (∀ tLater, asyncFinalizeOriginRefund { stSet with originClock := tLater } = none) := by
  have hDirectNone : asyncFinalizeOriginRefund st0 = none := by
    simp [asyncFinalizeOriginRefund, hOpen]
  refine ⟨hDirectNone, ?_⟩
  let stFill : AsyncCrossChainState := { st0 with targetFills := [st0.targetClock] }
  let stReq : AsyncCrossChainState :=
    { stFill with originEscrow := .refundRequested (st0.originClock + st0.challengeWindow) }
  let stRel : AsyncCrossChainState :=
    { stReq with originFinalizedFills := [st0.targetClock] }
  let stSet : AsyncCrossChainState :=
    { stRel with originEscrow := .settledToSolver }
  refine ⟨stFill, stReq, stRel, stSet, ?_, ?_, rfl, ?_, ?_, ?_, rfl, ?_⟩
  · simp [asyncTargetFill, hTargetPre, hNoTarget, stFill]
  · simp [asyncRequestOriginRefund, stFill, hOpen, hOrigPast, hNoOrig, stReq]
  · intro tEarly hEarly
    simp only [asyncFinalizeOriginRefund, stReq]
    split
    · next hOk => omega
    · rfl
  · simp [asyncRelayFillToOrigin, stReq, stFill, hNoOrig, stRel]
  · simp [asyncSettleOriginViaSpine, stRel, stReq, stFill, hTargetPre, stSet]
  · intro tLater
    simp [asyncFinalizeOriginRefund, stSet]

/-! ## 6. Full `SpineTipFields` Lineage, Proof-Relation & Anti-Replay Model (`W5_09 H9`) -/

/-- Canonical whole-tip fields for verified Spine settlement (replaces bare unconstrained roots). -/
structure SpineTipFieldsSpec where
  height : Nat
  prevTipRoot : Nat
  tipRoot : Nat
  outboxRoot : Nat
  nftRoot : Nat
  agentStateRoot : Nat
  payoutAmount : Nat
  sourceDomainId : Nat
  deriving DecidableEq, Repr

/-- Ledger enforcing full `SpineTipFieldsSpec` height monotonicity, lineage, canonical root
    computation, admitted VK membership, a real verification relation (not a caller Boolean!),
    anti-replay, and pessimistic per-domain balance sheets (`W5_09 H9`). -/
structure VerifiedTipLedger where
  finalizedHeight : Nat
  finalizedTipRoot : Nat
  finalizedTipRoots : List Nat
  admittedVks : List Nat
  spineTreasury : Nat
  spineOutboxLiability : Nat
  domainTotalInflows : Nat → Nat
  domainTotalOutflows : Nat → Nat
  domainNetDeposited : Nat → Nat

def VerifiedTipLedger.init (genesisTip : Nat) (vks : List Nat) : VerifiedTipLedger :=
  { finalizedHeight := 0
    finalizedTipRoot := genesisTip
    finalizedTipRoots := [genesisTip]
    admittedVks := vks
    spineTreasury := 0
    spineOutboxLiability := 0
    domainTotalInflows := fun _ => 0
    domainTotalOutflows := fun _ => 0
    domainNetDeposited := fun _ => 0 }

def VerifiedTipLedger.depositDomain (st : VerifiedTipLedger) (d amt : Nat) : VerifiedTipLedger :=
  if 0 < d ∧ 0 < amt then
    { st with
      spineTreasury := st.spineTreasury + amt
      domainTotalInflows := fun x => if x = d then st.domainTotalInflows d + amt else st.domainTotalInflows x
      domainNetDeposited := fun x => if x = d then st.domainNetDeposited d + amt else st.domainNetDeposited x }
  else st

/-- Verified whole-tip settlement parameterized over canonical root function `canonicalRoot`,
    canonical statement derivation `stmtOf`, and a cryptographic verification relation `VerifyRel`
    (`vk → tipRoot → stmtsRoot → Prop`, never an unconstrained caller `Bool`!). -/
def stepVerifiedTip
    (canonicalRoot : SpineTipFieldsSpec → Nat)
    (stmtOf : SpineTipFieldsSpec → Nat)
    (VerifyRel : Nat → Nat → Nat → Prop) [∀ vk tr sr, Decidable (VerifyRel vk tr sr)]
    (st : VerifiedTipLedger) (fields : SpineTipFieldsSpec) (vk : Nat) : Option VerifiedTipLedger :=
  let stmtsRoot := stmtOf fields
  if fields.height = st.finalizedHeight + 1 ∧
     fields.prevTipRoot = st.finalizedTipRoot ∧
     fields.tipRoot = canonicalRoot fields ∧
     fields.tipRoot ≠ 0 ∧
     stmtsRoot ≠ 0 ∧
     fields.tipRoot ∉ st.finalizedTipRoots ∧
     vk ∈ st.admittedVks ∧
     VerifyRel vk fields.tipRoot stmtsRoot ∧
     st.spineOutboxLiability + fields.payoutAmount ≤ st.spineTreasury ∧
     fields.payoutAmount ≤ st.domainNetDeposited fields.sourceDomainId ∧
     (fields.payoutAmount = 0 ∨ 0 < fields.sourceDomainId) then
    let d := fields.sourceDomainId
    some { st with
      finalizedHeight := fields.height
      finalizedTipRoot := fields.tipRoot
      finalizedTipRoots := fields.tipRoot :: st.finalizedTipRoots
      spineOutboxLiability := st.spineOutboxLiability + fields.payoutAmount
      domainTotalOutflows := fun x =>
        if x = d then st.domainTotalOutflows d + fields.payoutAmount else st.domainTotalOutflows x
      domainNetDeposited := fun x =>
        if x = d then st.domainNetDeposited d - fields.payoutAmount else st.domainNetDeposited x }
  else none

/-- **Lineage, Anti-Replay & Conservation Theorem (`verified_tip_step_sound_and_no_replay`):**
Every accepted `stepVerifiedTip` transition:
1. Advances height by strictly `+1` and chains `prevTipRoot = st.finalizedTipRoot`;
2. Preserves `finalizedTipRoots.Nodup` (no tip can ever settle twice);
3. Preserves per-domain balance conservation `outflows d + net d = inflows d` and treasury backing;
4. Immediately refuses replaying the **exact same** `fields` in the post-state `st'`! -/
theorem verified_tip_step_sound_and_no_replay
    (canonicalRoot : SpineTipFieldsSpec → Nat)
    (stmtOf : SpineTipFieldsSpec → Nat)
    (VerifyRel : Nat → Nat → Nat → Prop) [∀ vk tr sr, Decidable (VerifyRel vk tr sr)]
    (st st' : VerifiedTipLedger) (fields : SpineTipFieldsSpec) (vk : Nat)
    (hNodup : st.finalizedTipRoots.Nodup)
    (hBal : ∀ d, st.domainTotalOutflows d + st.domainNetDeposited d = st.domainTotalInflows d)
    (hStep : stepVerifiedTip canonicalRoot stmtOf VerifyRel st fields vk = some st') :
    st'.finalizedHeight = st.finalizedHeight + 1 ∧
    st'.finalizedTipRoots.Nodup ∧
    st'.spineOutboxLiability ≤ st'.spineTreasury ∧
    (∀ d, st'.domainTotalOutflows d + st'.domainNetDeposited d = st'.domainTotalInflows d) ∧
    (∀ vk', stepVerifiedTip canonicalRoot stmtOf VerifyRel st' fields vk' = none) := by
  unfold stepVerifiedTip at hStep
  dsimp only at hStep
  split at hStep
  · next hOk =>
    cases hStep
    obtain ⟨hH, _, _, _, _, hNotMem, _, _, hTreas, hCap, _⟩ := hOk
    refine ⟨hH, List.nodup_cons.mpr ⟨hNotMem, hNodup⟩, hTreas, ?_, ?_⟩
    · intro d
      by_cases hEq : d = fields.sourceDomainId
      · subst hEq; simp only [↓reduceIte]; have := hBal fields.sourceDomainId; omega
      · simp only [hEq, ↓reduceIte]; exact hBal d
    · intro vk'
      unfold stepVerifiedTip
      dsimp only
      apply ite_eq_right_of_eq_false
      exact eq_false fun hRep => by have := hRep.1; omega
  · cases hStep

/-- **Negative Same-Tip Replay Tooth (`tooth_same_tip_replay_rejected`):**
Concrete `W5_09 H9` audit refuter: Domain `1` deposits `100` units, settles a valid `40`-unit
tip at height `1` (`liability = 40`, `net = 60`), and attempting to settle the exact same `40`-unit
tip a second time is UNCONDITIONALLY rejected (`= none`)! -/
theorem tooth_same_tip_replay_rejected :
    let canonicalRoot : SpineTipFieldsSpec → Nat := fun f =>
      1000003 + f.height * 31 + f.prevTipRoot * 17 + f.outboxRoot * 13 + f.payoutAmount * 7 + f.sourceDomainId
    let stmtOf : SpineTipFieldsSpec → Nat := fun f => canonicalRoot f + 99
    let VerifyRel : Nat → Nat → Nat → Prop := fun vk tr sr => vk = 0x55 ∧ sr = tr + 99
    let st0 := (VerifiedTipLedger.init 0x10 [0x55]).depositDomain 1 100
    let f1Base : SpineTipFieldsSpec :=
      { height := 1, prevTipRoot := 0x10, tipRoot := 0, outboxRoot := 0xAA,
        nftRoot := 0xBB, agentStateRoot := 0xCC, payoutAmount := 40, sourceDomainId := 1 }
    let f1 : SpineTipFieldsSpec := { f1Base with tipRoot := canonicalRoot f1Base }
    ∃ st1 : VerifiedTipLedger,
      stepVerifiedTip canonicalRoot stmtOf VerifyRel st0 f1 0x55 = some st1 ∧
      st1.spineOutboxLiability = 40 ∧
      st1.domainNetDeposited 1 = 60 ∧
      stepVerifiedTip canonicalRoot stmtOf VerifyRel st1 f1 0x55 = none := by
  dsimp only
  let canonicalRoot : SpineTipFieldsSpec → Nat := fun f =>
    1000003 + f.height * 31 + f.prevTipRoot * 17 + f.outboxRoot * 13 + f.payoutAmount * 7 + f.sourceDomainId
  let stmtOf : SpineTipFieldsSpec → Nat := fun f => canonicalRoot f + 99
  let VerifyRel : Nat → Nat → Nat → Prop := fun vk tr sr => vk = 0x55 ∧ sr = tr + 99
  let st0 := (VerifiedTipLedger.init 0x10 [0x55]).depositDomain 1 100
  let f1Base : SpineTipFieldsSpec :=
    { height := 1, prevTipRoot := 0x10, tipRoot := 0, outboxRoot := 0xAA,
      nftRoot := 0xBB, agentStateRoot := 0xCC, payoutAmount := 40, sourceDomainId := 1 }
  let f1 : SpineTipFieldsSpec := { f1Base with tipRoot := canonicalRoot f1Base }
  have hStep1 :
      stepVerifiedTip canonicalRoot stmtOf VerifyRel st0 f1 0x55 =
      some { st0 with
        finalizedHeight := f1.height
        finalizedTipRoot := f1.tipRoot
        finalizedTipRoots := f1.tipRoot :: st0.finalizedTipRoots
        spineOutboxLiability := st0.spineOutboxLiability + f1.payoutAmount
        domainTotalOutflows := fun x =>
          if x = f1.sourceDomainId then st0.domainTotalOutflows f1.sourceDomainId + f1.payoutAmount
          else st0.domainTotalOutflows x
        domainNetDeposited := fun x =>
          if x = f1.sourceDomainId then st0.domainNetDeposited f1.sourceDomainId - f1.payoutAmount
          else st0.domainNetDeposited x } := by
    unfold stepVerifiedTip
    dsimp only
    apply ite_eq_left_of_eq_true
    exact eq_true
      ⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide, ⟨rfl, rfl⟩,
       by decide, by decide, Or.inr (by decide)⟩
  have hBal0 : ∀ d, st0.domainTotalOutflows d + st0.domainNetDeposited d = st0.domainTotalInflows d := by
    intro d
    simp only [st0, VerifiedTipLedger.depositDomain, VerifiedTipLedger.init]
    by_cases h1 : d = 1
    · subst h1; simp
    · simp [h1]
  have hNoReplay :=
    (verified_tip_step_sound_and_no_replay canonicalRoot stmtOf VerifyRel st0 _ f1 0x55
      (by simp [st0, VerifiedTipLedger.depositDomain, VerifiedTipLedger.init]) hBal0 hStep1).2.2.2.2 0x55
  exact ⟨_, hStep1, rfl, rfl, hNoReplay⟩

end Dreggference.InterchainConservation

#assert_std_axioms
  Dreggference.InterchainConservation.multichainInvariant_init
  Dreggference.InterchainConservation.stepInterchain_preserves_invariant
  Dreggference.InterchainConservation.runInterchainTrace_preserves_invariant
  Dreggference.InterchainConservation.multichain_value_conserved
  Dreggference.InterchainConservation.tooth_cannot_both_fill_target_and_refund_origin
  Dreggference.InterchainConservation.tooth_solver_cannot_fill_after_expiry_or_wrong_scope
  Dreggference.InterchainConservation.pessimistic_domain_balance_sheet_conserved
  Dreggference.InterchainConservation.upfront_verified_settlement_zero_window_and_domain_isolated
  Dreggference.InterchainConservation.tooth_nomad_zero_sentinel_and_unverified_rejected
  Dreggference.InterchainConservation.tooth_pessimistic_domain_overwithdrawal_rejected
  Dreggference.InterchainConservation.tooth_naive_1phase_refund_races_inflight_target_fill
  Dreggference.InterchainConservation.async_2phase_refund_challenge_blocks_inflight_race
  Dreggference.InterchainConservation.verified_tip_step_sound_and_no_replay
  Dreggference.InterchainConservation.tooth_same_tip_replay_rejected
  Dreggference.InterchainConservation.tooth_two_domain_blast_radius_contained
  Dreggference.InterchainConservation.tooth_naive_1phase_refund_races_inflight_target_fill
  Dreggference.InterchainConservation.async_2phase_refund_challenge_blocks_inflight_race
  Dreggference.InterchainConservation.verified_tip_step_sound_and_no_replay
  Dreggference.InterchainConservation.tooth_same_tip_replay_rejected
