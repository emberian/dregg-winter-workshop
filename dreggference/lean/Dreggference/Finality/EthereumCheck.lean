-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Finality.EthereumChain
import Dreggference.Finality.LightJson
import Dsig.Bls12381.Pairing

/-!
# Deciding `EthereumChain` on recorded beacon-API data

* `bootCheck root b` and `stepCheck s u` decide every field of `EthereumChain.Boot` and of
  `EthereumChain.Step` but the aggregate signature fact `signed`, and return the store
  `initialize_light_client_store` and `apply_light_client_update` give. `bootCheck_sound`,
  `stepCheck_sound`: an accepted bootstrap is a `Boot`; an accepted update together with the
  signature fact (for any `agg`) is a `Step`. `bootCheck_complete`, `stepCheck_complete`: they
  accept every `Boot` and `Step`.
* `signedBy n s u c` decides the signature fact for the intended instance `bls`
  (`Dsig.Bls12381.blsVerify`) with the committee `c` the caller supplies, which must be the one
  whose root the store names for the update's signature period. `chainCheck` and `receiptCheck`
  run the three in order; `receiptCheck_sound` gives `Receipt bls`.
* Decoders of the beacon API's `LightClientBootstrap` and `LightClientUpdate` JSON (Fulu) into
  `Bootstrap` and `Update`, keeping the 512 keys beside each committee root: the store and the
  relation hold roots, the signature check needs keys.
* `mainnet`: the network of Ethereum mainnet (genesis validators root and fork schedule).

The executable `eth-light-check` (`Dreggference.Finality.EthereumCheckMain`) runs them on a
recorded file.
-/

namespace Dreggference.Finality.EthereumCheck

open Lean (Json)
open Ssz EthereumChain

set_option autoImplicit false

/-! ## Deciding a bootstrap -/

def bootOk (root : Word) (b : Bootstrap) : Bool :=
  branch sha (b.header.execution.root sha) b.header.path Ssz.execution b.header.beacon.body &&
    decide (b.header.beacon.root sha = root) &&
    branch sha b.current b.currentPath Ssz.current b.header.beacon.state

/-- `initialize_light_client_store` from the trusted root `root`, or `none`. -/
def bootCheck (root : Word) (b : Bootstrap) : Option State :=
  if bootOk root b then
    some ⟨root, b.header.beacon.slot.toNat, b.header.execution.stateRoot, b.current, none⟩
  else none

/-- An accepted bootstrap opens the store `bootCheck` returns. -/
theorem bootCheck_sound {root : Word} {b : Bootstrap} {s : State} (h : bootCheck root b = some s) :
    Boot root b s := by
  unfold bootCheck at h
  split at h
  · next ok =>
    simp only [Option.some.injEq] at h
    simp only [bootOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨ok.1.1, ok.1.2, ok.2, h.symm⟩
  · cases h

/-- `bootCheck` accepts every bootstrap that opens a store. -/
theorem bootCheck_complete {root : Word} {b : Bootstrap} {s : State} (h : Boot root b s) :
    bootCheck root b = some s := by
  have ok : bootOk root b = true := by
    simp only [bootOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h.checked, h.trusted⟩, h.committee⟩
  rw [bootCheck, ite_eq_left ok, h.result]

/-! ## Deciding an update -/

/-- The next committee's root opens at index 87 of the attested state, if the update has one. -/
def nextOk (u : Update) : Bool :=
  match u.next with
  | none => true
  | some rp => branch sha rp.1 rp.2 nextCommittee u.attested.beacon.state

/-- Within the store's period, a next committee the store already knows is the update's. -/
def knownOk (s : State) (u : Update) : Bool :=
  match u.next, s.next with
  | some rp, some q => !decide (period u.attSlot = period s.slot) || decide (rp.1 = q)
  | _, _ => true

/-- Every field of `Step` but `signed` and `result`, and that the store has a committee for the
signature period. -/
def stepOk (s : State) (u : Update) : Bool :=
  branch sha (u.attested.execution.root sha) u.attested.path Ssz.execution
      u.attested.beacon.body &&
    branch sha (u.finalized.execution.root sha) u.finalized.path Ssz.execution
      u.finalized.beacon.body &&
    decide (u.finSlot ≤ u.attSlot ∧ u.attSlot < u.sigSlot) &&
    decide (s.slot < u.attSlot ∨
      (s.next = none ∧ u.next.isSome ∧ period u.attSlot = period s.slot)) &&
    branch sha (u.finalized.beacon.root sha) u.finalityPath finality u.attested.beacon.state &&
    nextOk u && knownOk s u && Quorum.quorum u.bits && (signer s u).isSome &&
    decide (s.slot < u.finSlot ∨
      (s.next = none ∧ u.next.isSome ∧ period u.finSlot = period u.attSlot)) &&
    decide (s.next = none → period u.finSlot = period s.slot)

/-- `apply_light_client_update` after validating everything but the aggregate signature. -/
def stepCheck (s : State) (u : Update) : Option State :=
  if stepOk s u then some (apply s u) else none

theorem nextOk_sound {u : Update} (h : nextOk u = true) :
    ∀ r path, u.next = some (r, path) →
      branch sha r path nextCommittee u.attested.beacon.state = true := by
  intro r path e
  simpa only [nextOk, e] using h

theorem knownOk_sound {s : State} {u : Update} (h : knownOk s u = true) :
    ∀ r path q, u.next = some (r, path) → period u.attSlot = period s.slot →
      s.next = some q → r = q := by
  intro r path q e p sq
  simpa [knownOk, e, sq, p] using h

/-- **An accepted update with its signature fact is a step.** For every aggregate fact `agg`
and network `n`: if `stepCheck` accepts `u` from `s` with result `t`, and some committee whose
root the store names for the signature period satisfies `agg` on the update's signing root,
participants and signature, then `Step agg n s u t`. The signature fact is the caller's:
`signedBy` decides it for `bls`. -/
theorem stepCheck_sound {agg : Aggregate} {n : Network} {s t : State} {u : Update}
    (h : stepCheck s u = some t)
    (signed : ∃ c : Committee, signer s u = some (c.root sha) ∧
      agg (u.signingRoot n).toList (participants c u.bits) u.signature) :
    Step agg n s u t := by
  unfold stepCheck at h
  split at h
  · next ok =>
    simp only [Option.some.injEq] at h
    simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hf⟩, ho⟩, hr⟩, hb⟩, hn⟩, hk⟩, hq⟩, _⟩, hv⟩, hkn⟩ := ok
    exact { attested := ha, finalized := hf, order := ho, relevant := hr, finalBranch := hb,
            nextBranch := nextOk_sound hn, nextKnown := knownOk_sound hk, supermajority := hq,
            signed := signed, advances := hv, known := hkn, result := h.symm }
  · cases h

/-- `stepCheck` accepts every step. -/
theorem stepCheck_complete {agg : Aggregate} {n : Network} {s t : State} {u : Update}
    (h : Step agg n s u t) : stepCheck s u = some t := by
  have hn : nextOk u = true := by
    unfold nextOk
    split
    · rfl
    · next rp e => exact h.nextBranch rp.1 rp.2 e
  have hk : knownOk s u = true := by
    unfold knownOk
    split
    · next rp q e sq =>
      by_cases p : period u.attSlot = period s.slot
      · simp [p, h.nextKnown rp.1 rp.2 q e p sq]
      · simp [p]
    · rfl
  have hs : (signer s u).isSome = true := by
    obtain ⟨c, e, _⟩ := h.signed
    rw [e]; rfl
  have ok : stepOk s u = true := by
    simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.attested, h.finalized⟩, h.order⟩, h.relevant⟩, h.finalBranch⟩, hn⟩, hk⟩,
      h.supermajority⟩, hs⟩, h.advances⟩, h.known⟩
  rw [stepCheck, ite_eq_left ok, h.result]

/-! ## The aggregate signature under `bls` -/

/-- The store names `c` for the update's signature period and `blsVerify` accepts the update's
aggregate under the keys of `c` at the participating positions. -/
def signedBy (n : Network) (s : State) (u : Update) (c : Committee) : Bool :=
  decide (signer s u = some (c.root sha)) &&
    Dsig.Bls12381.blsVerify (u.signingRoot n).toList (participants c u.bits) u.signature

theorem step_bls {n : Network} {s t : State} {u : Update} {c : Committee}
    (h : stepCheck s u = some t) (sig : signedBy n s u c = true) : Step bls n s u t := by
  simp only [signedBy, Bool.and_eq_true, decide_eq_true_eq] at sig
  exact stepCheck_sound h ⟨c, sig.1, sig.2⟩

/-- Updates in order, each with the committee the caller holds for its signature period. -/
def chainCheck (n : Network) : State → List (Update × Committee) → Option State
  | s, [] => some s
  | s, (u, c) :: rest =>
    match stepCheck s u with
    | some m => if signedBy n s u c then chainCheck n m rest else none
    | none => none

theorem chain_cons {agg : Aggregate} {n : Network} {s m t : State} {u : Update}
    {us : List Update} (st : Step agg n s u m) (h : Chain agg n m us t) :
    Chain agg n s (u :: us) t := by
  induction h with
  | nil => exact Chain.snoc (Chain.nil s) st
  | snoc _ st' ih => exact Chain.snoc ih st'

theorem chainCheck_sound {n : Network} {ps : List (Update × Committee)} :
    ∀ {s t : State}, chainCheck n s ps = some t → Chain bls n s (ps.map Prod.fst) t := by
  induction ps with
  | nil =>
    intro s t h
    simp only [chainCheck, Option.some.injEq] at h
    subst h
    exact Chain.nil s
  | cons p rest ih =>
    intro s t h
    obtain ⟨u, c⟩ := p
    simp only [chainCheck] at h
    split at h
    · next m hm =>
      split at h
      · next sig => exact chain_cons (step_bls hm sig) (ih h)
      · cases h
    · cases h

/-- A bootstrap from the trusted root, then the updates. -/
def receiptCheck (n : Network) (root : Word) (b : Bootstrap) (ps : List (Update × Committee)) :
    Option State :=
  (bootCheck root b).bind fun s => chainCheck n s ps

/-- **An accepted bootstrap and chain of updates is a receipt under `bls`.** -/
theorem receiptCheck_sound {n : Network} {root : Word} {b : Bootstrap}
    {ps : List (Update × Committee)} {t : State} (h : receiptCheck n root b ps = some t) :
    Receipt bls n root (ps.map Prod.fst) t := by
  unfold receiptCheck at h
  cases hb : bootCheck root b with
  | none => rw [hb] at h; cases h
  | some s =>
    rw [hb] at h
    exact ⟨b, s, bootCheck_sound hb, chainCheck_sound h⟩

/-! ## Ethereum mainnet -/

/-- A 32-byte word from its big-endian value. -/
def wordOf (v : Nat) : Word := Vector.ofFn fun i => UInt8.ofNat (v >>> (8 * (31 - i.val)))

/-- Mainnet: the genesis validators root and the fork versions of the beacon API's fork schedule
(Altair at epoch 74240 through Fulu at 411392), each read as a little-endian word. -/
def mainnet : Network where
  genesis := wordOf 0x4b363db94e286120d76eb905340fdd4e54bfe9f06bf33ff6cf5ad27f511bfe95
  version e :=
    if 411392 ≤ e then 6 else if 364032 ≤ e then 5 else if 269568 ≤ e then 4
    else if 194048 ≤ e then 3 else if 144896 ≤ e then 2 else if 74240 ≤ e then 1 else 0

/-! ## Decoding recorded beacon-API JSON -/

open LightJson

/-- A `LightClientBootstrap` (Fulu) and the keys of its current committee. -/
def bootstrap (j : Json) : Check (Bootstrap × Committee) := do
  let d ← fulu j
  let h ← lightHeader (← field d "header")
  let c ← committee (← field d "current_sync_committee")
  let path ← words (← field d "current_sync_committee_branch")
  pure (⟨h, c.root sha, path⟩, c)

/-- A `LightClientUpdate` or `LightClientFinalityUpdate` (Fulu) and the keys of its next
committee. A missing or all-zero next-committee branch is an update without a next committee
(`is_sync_committee_update`). -/
def update (j : Json) : Check (Update × Option Committee) := do
  let d ← fulu j
  let attested ← lightHeader (← field d "attested_header")
  let finalized ← lightHeader (← field d "finalized_header")
  let finalityPath ← words (← field d "finality_branch")
  let next ← match d.getObjVal? "next_sync_committee_branch" with
    | .error _ => pure none
    | .ok b => do
      let path ← words b
      if path.all (· == zero) then pure none
      else pure (some (← committee (← field d "next_sync_committee"), path))
  let aggregate ← field d "sync_aggregate"
  let bits ← bitmap (← field aggregate "sync_committee_bits")
  let signature ← vector 96 (← field aggregate "sync_committee_signature")
  let signatureSlot ← u64 (← field d "signature_slot")
  pure (⟨attested, finalized, finalityPath, next.map fun (c, path) => (c.root sha, path), bits,
    signature.toList, signatureSlot⟩, next.map Prod.fst)

end Dreggference.Finality.EthereumCheck
