-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.InterchainConservation
import Dreggference.Finality.Core

/-!
An authenticated fill authorizes a particular whole tip. The lean ledger
and multichain transitions below are the existing InterchainConservation
functions. The spine liability is a direct outbox allocation. Paying a
solver from a funded escrow instead debits the origin pool. These amounts
are distinct, and the reverse-order singleton tip has zero direct payout.
-/
namespace Dreggference.Finality.Settlement
open Dreggference.InterchainConservation
set_option autoImplicit false

/-- One whole-tip ledger projects one asset. Its initial tip is retained
even when the multichain list initially contains no settled roots. -/
structure Backed (chains : List Nat) (asset genesis : Nat)
    (l : VerifiedTipLedger) (s : MultichainState) : Prop where
  inv : MultichainInvariant chains s
  unique : l.finalizedTipRoots.Nodup
  roots : l.finalizedTipRoots = s.finalizedTipRoots ++ [genesis]
  height : l.finalizedHeight = s.verifiedSettlementCount
  funds : l.spineTreasury = s.spineTreasury asset
  owed : l.spineOutboxLiability = s.spineOutboxLiability asset
  inflows : ∀ d, l.domainTotalInflows d = s.domainTotalInflows d asset
  outflows : ∀ d, l.domainTotalOutflows d = s.domainTotalOutflows d asset
  available : ∀ d, l.domainNetDeposited d = s.domainNetDeposited d asset

variable {cs : List Nat} {asset genesis : Nat} {l l' : VerifiedTipLedger}
  {s s' : MultichainState}

theorem backed_init (chains : List Nat) (asset genesis : Nat) (keys : List Nat) :
    Backed chains asset genesis (VerifiedTipLedger.init genesis keys) MultichainState.init := by
  constructor
  · exact multichainInvariant_init chains
  · simp [VerifiedTipLedger.init]
  all_goals intros; rfl

theorem Backed.balance (h : Backed cs asset genesis l s) (d : Nat) :
    l.domainTotalOutflows d + l.domainNetDeposited d = l.domainTotalInflows d := by
  rw [h.outflows, h.available, h.inflows]
  exact h.inv.domainBalanceSheet d asset

theorem backed_deposit (hc : cs.Nodup) (h : Backed cs asset genesis l s)
    (d n : Nat) (deposit : stepInterchain cs s (.recordDomainInflow d asset n) = some s') :
    Backed cs asset genesis (l.depositDomain d n) s' := by
  have hi := stepInterchain_preserves_invariant hc h.inv deposit
  simp only [stepInterchain] at deposit
  split at deposit
  · next ok =>
    cases deposit
    constructor
    · exact hi
    · simpa only [VerifiedTipLedger.depositDomain, ite_eq_left ok] using h.unique
    all_goals intros; simp [VerifiedTipLedger.depositDomain,ok,updateChainAsset,updateAsset,
      h.roots,h.height,h.funds,h.owed,h.inflows,h.outflows,h.available]
  · cases deposit

/-- Existing direct-payout projection of a verified whole tip. -/
def publish (a : Nat) (stmt : SpineTipFieldsSpec → Nat) (f : SpineTipFieldsSpec) : InterchainAction :=
  .settleSpineTipVerified f.sourceDomainId a f.tipRoot (stmt f) f.payoutAmount true

/-- After stepVerifiedTip actually succeeds, the matching multichain
publication is enabled. No separate proof-valid bit is asked of the caller. -/
theorem publish_enabled (h : Backed cs asset genesis l s)
    {root stmt : SpineTipFieldsSpec → Nat} {rel : Nat → Nat → Nat → Prop}
    [∀ k t r, Decidable (rel k t r)] {f : SpineTipFieldsSpec} {vk : Nat}
    (step : stepVerifiedTip root stmt rel l f vk = some l') :
    ∃ t, stepInterchain cs s (publish asset stmt f) = some t := by
  unfold stepVerifiedTip at step
  dsimp only at step
  split at step
  · next ok =>
    obtain ⟨_,_,_,nz,ns,_,_,_,treasury,domain,payout⟩ := ok
    rw [h.owed,h.funds] at treasury
    rw [h.available] at domain
    simp [stepInterchain,publish,nz,ns,treasury,domain,payout]
  · cases step

theorem backed_publish (hc : cs.Nodup) (h : Backed cs asset genesis l s)
    {root stmt : SpineTipFieldsSpec → Nat} {rel : Nat → Nat → Nat → Prop}
    [∀ k t r, Decidable (rel k t r)] {f : SpineTipFieldsSpec} {vk : Nat}
    (step : stepVerifiedTip root stmt rel l f vk = some l')
    (pub : stepInterchain cs s (publish asset stmt f) = some s') :
    Backed cs asset genesis l' s' ∧
    l'.spineOutboxLiability = l.spineOutboxLiability + f.payoutAmount ∧
    l'.domainNetDeposited f.sourceDomainId + f.payoutAmount = l.domainNetDeposited f.sourceDomainId ∧
    (∀ d, d ≠ f.sourceDomainId → l'.domainNetDeposited d = l.domainNetDeposited d) := by
  have hi := stepInterchain_preserves_invariant hc h.inv pub
  have hs := verified_tip_step_sound_and_no_replay root stmt rel l l' f vk h.unique h.balance step
  unfold stepVerifiedTip at step
  dsimp only at step
  simp only [publish,stepInterchain] at pub
  split at step
  · next ok =>
    split at pub
    · cases step; cases pub
      obtain ⟨height,_,_,_,_,_,_,_,_,cap,_⟩ := ok
      refine ⟨⟨hi,hs.2.1,?_,?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_⟩
      all_goals intros; simp_all only [updateChainAsset, updateAsset, h.roots,
        h.height, h.funds, h.owed, h.inflows, h.outflows, h.available,
        List.cons_append, and_true, ↓reduceIte, Nat.sub_add_cancel]
    · cases pub
  · cases step


/-- Receiver policy for a fixed asset and lane. An opening projects the
exact authenticated fill and whole tip in the context of the previous
local tip and requested intent. The application must supply the receipt
or storage opening, execution-height ancestry when needed, deployment
policy and exact outbox construction. The opaque numeric wire commitments
are never used to infer injectivity. -/
structure Rules where
  lane : Nat
  domain : Nat
  target : Nat
  asset : Nat
  vk : Nat
  canonicalRoot : SpineTipFieldsSpec → Nat
  stmtOf : SpineTipFieldsSpec → Nat
  opening : Head → Nat → Nat → Option (SpineTipFieldsSpec × TargetFillRecord)

def Bound (p : Rules) (head : Head) (priorRoot id : Nat)
    (f : SpineTipFieldsSpec) (claim : TargetFillRecord) : Prop :=
  head.lane = p.lane ∧ f.sourceDomainId = p.domain ∧
  claim.targetChain = p.target ∧ claim.intentId = id ∧
  claim.fillKey = ⟨id, p.target⟩ ∧ 0 < claim.buyDelivered ∧
  p.opening head priorRoot id = some (f, claim)

def rel (p : Rules) (head : Head) (priorRoot id : Nat) (f : SpineTipFieldsSpec)
    (claim : TargetFillRecord) (vk root statement : Nat) : Prop :=
  vk = p.vk ∧ root = f.tipRoot ∧ statement = p.stmtOf f ∧ Bound p head priorRoot id f claim

instance (p : Rules) (head : Head) (priorRoot id : Nat) (f : SpineTipFieldsSpec)
    (claim : TargetFillRecord) (vk root statement : Nat) :
    Decidable (rel p head priorRoot id f claim vk root statement) := by
  unfold rel Bound
  infer_instance

variable {auth : Authority} {prior head : Head} {p : Rules} {id vk : Nat}
  {f : SpineTipFieldsSpec} {claim : TargetFillRecord}

/-- Permit only an authenticated advance, with verification tied to the
actual step's destination. This proof argument is erased at runtime. -/
def advanceTip (p : Rules) {auth : Authority} {prior head : Head}
    (_h : Step auth prior head) (l : VerifiedTipLedger) (id : Nat)
    (f : SpineTipFieldsSpec) (claim : TargetFillRecord) (vk : Nat) :=
  stepVerifiedTip p.canonicalRoot p.stmtOf
    (rel p head l.finalizedTipRoot id f claim) l f vk

def Ready (p : Rules) (head : Head) (l : VerifiedTipLedger) (id : Nat)
    (f : SpineTipFieldsSpec) (claim : TargetFillRecord) (vk : Nat) : Prop :=
  f.height = l.finalizedHeight + 1 ∧ f.prevTipRoot = l.finalizedTipRoot ∧
  f.tipRoot = p.canonicalRoot f ∧ f.tipRoot ≠ 0 ∧ p.stmtOf f ≠ 0 ∧
  f.tipRoot ∉ l.finalizedTipRoots ∧ vk ∈ l.admittedVks ∧ vk = p.vk ∧
  Bound p head l.finalizedTipRoot id f claim ∧
  l.spineOutboxLiability + f.payoutAmount ≤ l.spineTreasury ∧
  f.payoutAmount ≤ l.domainNetDeposited f.sourceDomainId ∧
  (f.payoutAmount = 0 ∨ 0 < f.sourceDomainId)

theorem admission (adv : Step auth prior head) :
    (∃ next, advanceTip p adv l id f claim vk = some next) ↔
      Ready p head l id f claim vk := by
  unfold advanceTip stepVerifiedTip Ready
  dsimp only
  split
  · next ok =>
    simp only [rel, true_and, and_assoc] at ok
    exact ⟨fun _ => ok, fun _ => ⟨_, rfl⟩⟩
  · next no =>
    simp only [rel, true_and, and_assoc] at no
    exact ⟨(by rintro ⟨_,h⟩; cases h), fun h => (no h).elim⟩

/-- Transactional composition. No published successor is returned unless
both the checked ledger transition and escrow release succeed. -/
def settle (p : Rules) {auth : Authority} {prior head : Head}
    (adv : Step auth prior head) (cs : List Nat) (l : VerifiedTipLedger)
    (s : MultichainState) (id : Nat) (f : SpineTipFieldsSpec)
    (claim : TargetFillRecord) (vk : Nat) : Option (VerifiedTipLedger × MultichainState) := do
  let next ← advanceTip p adv l id f claim vk
  let t ← stepInterchain cs s (publish p.asset p.stmtOf f)
  let u ← stepInterchain cs t (.finalizeSpineFill claim)
  let e ← findEscrow? u.escrows id
  if e.buyAsset ≠ claim.buyAsset ∨ claim.buyDelivered < e.minBuyAmount then none else
    let settled ← stepInterchain cs u (.settleOriginViaSpine id claim)
    return (next, settled)

theorem settle_exact (adv : Step auth prior head) :
    settle p adv cs l s id f claim vk = some (l',s') ↔
      advanceTip p adv l id f claim vk = some l' ∧
      ∃ t u e, stepInterchain cs s (publish p.asset p.stmtOf f) = some t ∧
        stepInterchain cs t (.finalizeSpineFill claim) = some u ∧
        findEscrow? u.escrows id = some e ∧ e.buyAsset = claim.buyAsset ∧
        e.minBuyAmount ≤ claim.buyDelivered ∧
        stepInterchain cs u (.settleOriginViaSpine id claim) = some s' := by
  unfold settle
  simp [Option.bind_eq_some_iff]
  <;> grind


private theorem lookup_closed {es : List CrossChainEscrow} {e : CrossChainEscrow}
    (found : findEscrow? es id = some e) :
    findEscrow? (setEscrowStatus es id .settledToSolver) id =
      some { e with status := .settledToSolver } := by
  induction es with
  | nil => cases found
  | cons x xs ih =>
    by_cases same : x.intentId = id
    · simp [findEscrow?,same] at found
      subst e
      simp [findEscrow?,setEscrowStatus,same]
    · simp [findEscrow?,same] at found
      simpa [findEscrow?, setEscrowStatus,same] using ih found

private theorem locked {es : List CrossChainEscrow} {e : CrossChainEscrow}
    (mem : e ∈ es) (live : e.status = .open) :
    e.sellAmount ≤ escrowLockedOn es e.originChain e.sellAsset := by
  induction es with
  | nil => cases mem
  | cons x xs ih =>
    rw [escrowLockedOn]
    rcases List.mem_cons.mp mem with rfl|inside
    · simp [live]
    · exact Nat.le_add_left_of_le (ih inside)

theorem covered {e : CrossChainEscrow} (h : MultichainInvariant cs s)
    (found : findEscrow? s.escrows id = some e) (live : e.status = .open) :
    e.sellAmount ≤ s.poolReserve e.originChain e.sellAsset := by
  have mem := List.mem_of_find?_eq_some found
  have member : e ∈ s.escrows := mem
  rw [← h.chainBacking _ (h.escrowMetaValid e member).1]
  exact Nat.le_add_left_of_le (locked member live)

/-- Lifting an actual observation to admission. All remaining guards
are receiver policy and existing funded-escrow conditions. -/
theorem enabled (adv : Step auth prior head)
    (h : Backed cs p.asset genesis l s) (ready : Ready p head l id f claim vk)
    {e : CrossChainEscrow} (found : findEscrow? s.escrows id = some e)
    (unspent : e.status = .open)
    (fill : claim ∈ s.targetFills) (fresh : claim ∉ s.spineFinalizedFills)
    (target : claim.targetChain = e.targetChain) (key : claim.fillKey = e.fillKey)
    (time : claim.fillTimestamp ≤ e.expiry)
    (assetOk : e.buyAsset = claim.buyAsset) (amount : e.minBuyAmount ≤ claim.buyDelivered) :
    ∃ next post, settle p adv cs l s id f claim vk = some (next, post) := by
  have funded := covered h.inv found unspent
  obtain ⟨next,ledger⟩ := (admission adv).mpr ready
  obtain ⟨t,pub⟩ := publish_enabled h ledger
  obtain ⟨_,_,_,_,_,_,_,_,bound,_⟩ := ready
  have cid := bound.2.2.2.1
  have same : t.targetFills = s.targetFills ∧ t.spineFinalizedFills = s.spineFinalizedFills ∧
      t.escrows = s.escrows ∧ t.poolReserve = s.poolReserve := by
    simp only [publish,stepInterchain] at pub
    split at pub
    · cases pub; exact ⟨rfl,rfl,rfl,rfl⟩
    · cases pub
  obtain ⟨a,b,c,d⟩ := same
  let u := { t with spineFinalizedFills := claim :: t.spineFinalizedFills }
  have hx : ∃ post, stepInterchain cs u (.settleOriginViaSpine id claim) = some post := by
    simp [stepInterchain,u,c,found,unspent,target,key,time,d,funded,cid]
  obtain ⟨post,hpost⟩ := hx
  refine ⟨next,post,(settle_exact adv).mpr ⟨ledger,t,u,e,pub,?_,?_,assetOk,amount,hpost⟩⟩
  · simp [stepInterchain,a,b,fill,fresh,u]
  · exact c.symm ▸ found

/-- The core consequences of a coupled publication and escrow settlement.
    A direct liability can increase only against the selected domain.
    A solver receives the escrow amount with no subtraction from that liability. -/
structure Effects (p : Rules) (cs : List Nat) (genesis id : Nat) (claim : TargetFillRecord)
    (f : SpineTipFieldsSpec) (l : VerifiedTipLedger) (s : MultichainState)
    (l' : VerifiedTipLedger) (s' : MultichainState) : Prop where
  preserved : Backed cs p.asset genesis l' s'
  newlyFinal : claim ∈ s'.spineFinalizedFills
  liability : l'.spineOutboxLiability = l.spineOutboxLiability + f.payoutAmount
  source : l'.domainNetDeposited p.domain + f.payoutAmount = l.domainNetDeposited p.domain
  others : ∀ d, d ≠ p.domain → l'.domainNetDeposited d = l.domainNetDeposited d
  paid : ∃ e, findEscrow? s.escrows id = some e ∧ e.status = .open ∧
    claim.targetChain = e.targetChain ∧ claim.fillKey = e.fillKey ∧
    claim.buyAsset = e.buyAsset ∧ e.minBuyAmount ≤ claim.buyDelivered ∧
    claim.fillTimestamp ≤ e.expiry ∧
    findEscrow? s'.escrows id = some { e with status := .settledToSolver } ∧
    s'.totalWithdrawn e.sellAsset = s.totalWithdrawn e.sellAsset + e.sellAmount ∧
    s'.poolReserve e.originChain e.sellAsset + e.sellAmount = s.poolReserve e.originChain e.sellAsset

/-- Whole-tip publication cannot move the origin principal. Only the
subsequent claim consumes the escrow. Keep this frame separate so the
payment proof need not expand a second ledger update under every field. -/
theorem publication_frame {stmt : SpineTipFieldsSpec → Nat}
    (ok : stepInterchain cs s (publish asset stmt f) = some s') :
    s'.escrows = s.escrows ∧ s'.totalWithdrawn = s.totalWithdrawn ∧
      s'.poolReserve = s.poolReserve := by
  simp only [publish,stepInterchain] at ok
  split at ok
  · cases ok; exact ⟨rfl,rfl,rfl⟩
  · contradiction

theorem settlement_sound {adv : Step auth prior head} (hc : cs.Nodup)
    (h : Backed cs p.asset genesis l s)
    (ok : settle p adv cs l s id f claim vk = some (l',s')) :
    Ready p head l id f claim vk ∧ Effects p cs genesis id claim f l s l' s' := by
  obtain ⟨ledger,t,u,e,pub,final,found,buy,amount,paid⟩ := (settle_exact adv).mp ok
  have ready : Ready p head l id f claim vk := (admission adv).mp ⟨l',ledger⟩
  refine ⟨ready,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,bound,_⟩ := ready
  have domain := bound.2.1
  obtain ⟨hs,liability,source,others⟩ := backed_publish hc h ledger pub
  rw [domain] at source others
  have hi := stepInterchain_preserves_invariant hc
    (stepInterchain_preserves_invariant hc hs.inv final) paid
  simp only [stepInterchain,found] at paid
  split at paid
  · next payOK =>
    obtain ⟨unspent,_,_,target,key,time,funded⟩ := payOK
    cases paid
    simp only [stepInterchain] at final
    split at final
    · cases final
      refine ⟨{hs with inv := hi},List.mem_cons_self,liability,source,others,?_⟩
      obtain ⟨same,withdrawals,reserves⟩ := publication_frame pub
      refine ⟨e, same ▸ found,unspent,target,key,buy.symm,amount,time,lookup_closed found,?_,?_⟩
      · simp [updateAsset,withdrawals]
      · simpa [updateChainAsset,← reserves] using Nat.sub_add_cancel funded
    · cases final
  · cases paid


private theorem lookup_other {es : List CrossChainEscrow} {e : CrossChainEscrow}
    {j : Nat} {status : EscrowStatus} (found : findEscrow? es id = some e) (different : id ≠ j) :
    findEscrow? (setEscrowStatus es j status) id = some e := by
  induction es with
  | nil => cases found
  | cons x xs ih =>
    by_cases same : x.intentId = id
    · simp [findEscrow?,same] at found
      subst e
      simp [findEscrow?,setEscrowStatus,same,different]
    · simp [findEscrow?,same] at found
      by_cases eq : x.intentId = j <;>
        simpa [findEscrow?,setEscrowStatus,same,eq,different.symm] using ih found

/-- The settled status persists across all actions of the original machine,
including reverts, deposits, unrelated settlements and competing refunds. -/
theorem paid_persists {e : CrossChainEscrow} (found : findEscrow? s.escrows id = some e)
    (paid : e.status = .settledToSolver) (a : InterchainAction) :
    findEscrow? (applyInterchainAction cs s a).escrows id = some e := by
  have mem : e ∈ s.escrows := List.mem_of_find?_eq_some found
  have eq : e.intentId = id := by
    unfold findEscrow? at found
    have pred := List.find?_some found
    exact of_decide_eq_true pred
  unfold applyInterchainAction
  cases a with
  | escrowCrossChain j oc tc sa amt ba mn exp grace =>
    simp only [stepInterchain]
    split
    · next ok =>
      have ne : j ≠ id := by
        intro hij
        subst j
        exact ok.2.2.2.2.2.2.2.1 e mem eq
      simpa [findEscrow?,ne] using found
    · exact found
  | settleOriginViaSpine j claim =>
    by_cases same : id = j
    · subst j; simp [stepInterchain,found,paid]
    · simp only [stepInterchain]
      split
      · exact found
      · split
        · exact lookup_other found same
        · exact found
  | reclaimExpiredOrigin j =>
    by_cases same : id = j
    · subst j; simp [stepInterchain,found,paid]
    · simp only [stepInterchain]
      split
      · exact found
      · split
        · exact lookup_other found same
        · exact found
  | _ =>
    simp only [stepInterchain]
    all_goals repeat' first | exact found | split

theorem after_payment {adv : Step auth prior head} (hc : cs.Nodup)
    (h : Backed cs p.asset genesis l s)
    (ok : settle p adv cs l s id f claim vk = some (l',s')) (tail : List InterchainAction) :
    let t := runInterchainTrace cs s' tail
    MultichainInvariant cs t ∧
    (∀ replacement, stepInterchain cs t (.settleOriginViaSpine id replacement) = none) ∧
    stepInterchain cs t (.reclaimExpiredOrigin id) = none := by
  have sound := (settlement_sound hc h ok).2
  obtain ⟨e,_,_,_,_,_,_,_,closed,amounts⟩ := sound.paid
  have still : findEscrow? (runInterchainTrace cs s' tail).escrows id =
      some { e with status := .settledToSolver } := by
    clear ok sound amounts
    induction tail generalizing s' with
    | nil => exact closed
    | cons a actions ih =>
      apply ih
      exact paid_persists closed rfl a
  refine ⟨runInterchainTrace_preserves_invariant cs hc tail sound.preserved.inv, ?_, ?_⟩
  · intro replacement; simp [stepInterchain,still]
  · simp [stepInterchain,still]

/-- A chain-local operation need not update the tip ledger. Excludes all
    independent mutations of tip roots, published fills or spine funds. -/
def localOperation : InterchainAction → Bool
  | .advanceClock .. | .deposit .. | .localSpend .. | .localFlashFill ..
  | .escrowCrossChain .. | .fillTargetChain .. | .reclaimExpiredOrigin .. => true
  | _ => false

theorem backed_local {a : InterchainAction} (hc : cs.Nodup)
    (h : Backed cs asset genesis l s) (localOp : localOperation a)
    (hw : stepInterchain cs s a = some s') : Backed cs asset genesis l s' := by
  have hi := stepInterchain_preserves_invariant hc h.inv hw
  cases a <;> simp only [localOperation] at localOp <;>
    first | cases localOp | skip
  all_goals
    simp only [stepInterchain] at hw
    repeat' first | split at hw | (cases hw; exact {h with inv := hi}) | cases hw

def fillFor (e : CrossChainEscrow) (delivered stamp : Nat) : TargetFillRecord :=
  ⟨e.intentId, e.targetChain, e.fillKey, e.buyAsset, delivered, stamp⟩

/-- An actual funded origin escrow suffices. The target operation creates
    its own record and the solver is paid only for the identical opening.
    A separate reserve input and a second claim of remote validity are
    unnecessary. Neither progress nor data delivery follows without ready. -/
theorem fill_and_pay (adv : Step auth prior head) (hc : cs.Nodup)
    (h : Backed cs p.asset genesis l s) {e : CrossChainEscrow}
    (found : findEscrow? s.escrows e.intentId = some e)
    (unspent : e.status = .open)
    {delivered : Nat}
    (fill : stepInterchain cs s (.fillTargetChain e.intentId e.targetChain e.buyAsset delivered) =
      some s')
    (ready : Ready p head l e.intentId f (fillFor e delivered s.now) vk) :
    ∃ next post,
      settle p adv cs l s' e.intentId f (fillFor e delivered s.now) vk = some (next,post) ∧
      Effects p cs genesis e.intentId (fillFor e delivered s.now) f l s' next post := by
  have h' := backed_local hc h (by exact rfl : localOperation
    (.fillTargetChain e.intentId e.targetChain e.buyAsset delivered)) fill
  suffices ok : ∃ next post, settle p adv cs l s' e.intentId f (fillFor e delivered s.now) vk =
      some (next,post) by
    obtain ⟨next,post,accepted⟩ := ok
    exact ⟨next,post,accepted,(settlement_sound hc h' accepted).2⟩
  simp only [stepInterchain,found] at fill
  split at fill
  · next guards =>
    obtain ⟨_,_,_,amount,_,time,unused⟩ := guards
    cases fill
    apply enabled adv h' ready found unspent List.mem_cons_self _ rfl rfl time rfl amount
    exact fun seen => unused _ (h.inv.spineFillsSubset _ seen) rfl
  · cases fill

/-- A root already in the ledger cannot be reused, including under
    another VK or as the root of a newly constructed tip. -/
theorem replay_blocked (adv : Step auth prior head)
    (seen : f.tipRoot ∈ l.finalizedTipRoots) :
    settle p adv cs l s id f claim vk = none := by
  suffices stop : advanceTip p adv l id f claim vk = none by simp [settle,stop]
  cases hv : advanceTip p adv l id f claim vk with
  | none => rfl
  | some next =>
    have ready := (admission adv).mp ⟨next,hv⟩
    exact absurd seen ready.2.2.2.2.2.1

/-- For a fixed receiver policy, head, requested intent and ledger
    predecessor, two accepted observations agree on the entire settlement,
    even for non-injective hash models. -/
theorem unique_opening {adv : Step auth prior head}
    {m : VerifiedTipLedger} {t : MultichainState}
    {g : SpineTipFieldsSpec} {r : TargetFillRecord} {w : Nat}
    (left : settle p adv cs l s id f claim vk = some (l',s'))
    (right : settle p adv cs l s id g r w = some (m,t)) :
    f = g ∧ claim = r ∧ vk = w ∧ l' = m ∧ s' = t := by
  have lrd := (admission adv).mp ⟨_, ((settle_exact adv).mp left).1⟩
  have rrd := (admission adv).mp ⟨_, ((settle_exact adv).mp right).1⟩
  obtain ⟨_,_,_,_,_,_,_,lk,lb,_⟩ := lrd
  obtain ⟨_,_,_,_,_,_,_,rk,rb,_⟩ := rrd
  have same := Option.some.inj (lb.2.2.2.2.2.2.symm.trans rb.2.2.2.2.2.2)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  have kv := lk.trans rk.symm
  clear rk
  subst w
  exact ⟨rfl,rfl,rfl,Prod.mk.inj (Option.some.inj (left.symm.trans right))⟩


/-- Once an outbox allocation has already debited its source domain,
    actual withdrawal lowers the outstanding total and the treasury in
    lockstep. The source domain must not be charged a second time. -/
def discharge (l : VerifiedTipLedger) (n : Nat) : VerifiedTipLedger :=
  { l with spineTreasury := l.spineTreasury - n,
           spineOutboxLiability := l.spineOutboxLiability - n }

theorem backed_payout (hc : cs.Nodup) (h : Backed cs asset genesis l s)
    {amount nonce : Nat}
    (paid : stepInterchain cs s (.spinePayoutOutbox asset amount nonce) = some s') :
    Backed cs asset genesis (discharge l amount) s' ∧
    (discharge l amount).spineTreasury + amount = l.spineTreasury ∧
    (discharge l amount).spineOutboxLiability + amount = l.spineOutboxLiability ∧
    s'.totalWithdrawn asset = s.totalWithdrawn asset + amount ∧
    (∀ d, s'.domainNetDeposited d asset = s.domainNetDeposited d asset) ∧
    ∀ a n, stepInterchain cs s' (.spinePayoutOutbox a n nonce) = none := by
  have hi := stepInterchain_preserves_invariant hc h.inv paid
  simp only [stepInterchain] at paid
  split at paid
  · next ok =>
    cases paid
    obtain ⟨owed,funds,_⟩ := ok
    rw [← h.funds] at funds
    rw [← h.owed] at owed
    refine ⟨⟨hi,h.unique,h.roots,h.height,?_,?_,h.inflows,h.outflows,h.available⟩,
      Nat.sub_add_cancel funds, Nat.sub_add_cancel owed, ?_, fun _ => rfl, ?_⟩
    · simp [discharge, updateAsset,h.funds]
    · simp [discharge, updateAsset,h.owed]
    · simp [updateAsset]
    · intro a n; simp [stepInterchain]
  · cases paid

/-- A policy-fixed semantic opening relation is the application boundary.
    The receiver starts with an independently authenticated head, proves
    preservation across direct and rotating updates, and supplies extraction
    of the intended claim under a valid head. -/
theorem authenticated_effect
    {anchor : Head} (prefixChain : Chain auth anchor prior)
    (adv : Step auth prior head) (hc : cs.Nodup) (h : Backed cs p.asset genesis l s)
    (ok : settle p adv cs l s id f claim vk = some (l',s'))
    (valid : Head → Prop) (start : valid anchor)
    (preserve : ∀ {a b}, Step auth a b → valid a → valid b)
    (interprets : Head → Nat → Nat → SpineTipFieldsSpec → TargetFillRecord → Prop)
    (extract : ∀ x prev i t r, valid x → x.lane = p.lane →
      p.opening x prev i = some (t,r) → interprets x prev i t r) :
    Chain auth anchor head ∧ valid head ∧
    interprets head l.finalizedTipRoot id f claim ∧
    Effects p cs genesis id claim f l s l' s' := by
  have chain := Chain.snoc prefixChain adv
  have legal : ∀ {x}, Chain auth anchor x → valid x := by
    intro x steps
    induction steps with
    | refl => exact start
    | snoc _ step ih => exact preserve step ih
  obtain ⟨ready,effects⟩ := settlement_sound hc h ok
  obtain ⟨_,_,_,_,_,_,_,_,bound,_⟩ := ready
  exact ⟨chain, legal chain, extract _ _ _ _ _ (legal chain) bound.1 bound.2.2.2.2.2.2, effects⟩

end Dreggference.Finality.Settlement

#assert_std_axioms
  Dreggference.Finality.Settlement.backed_init
  Dreggference.Finality.Settlement.backed_deposit
  Dreggference.Finality.Settlement.backed_publish
  Dreggference.Finality.Settlement.publish_enabled
  Dreggference.Finality.Settlement.admission
  Dreggference.Finality.Settlement.settle_exact
  Dreggference.Finality.Settlement.covered
  Dreggference.Finality.Settlement.enabled
  Dreggference.Finality.Settlement.settlement_sound
  Dreggference.Finality.Settlement.paid_persists
  Dreggference.Finality.Settlement.after_payment
  Dreggference.Finality.Settlement.backed_local
  Dreggference.Finality.Settlement.fill_and_pay
  Dreggference.Finality.Settlement.replay_blocked
  Dreggference.Finality.Settlement.unique_opening
  Dreggference.Finality.Settlement.backed_payout
  Dreggference.Finality.Settlement.authenticated_effect
