-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.Ssz
import Dreggference.Finality.Quorum
import Dsig.Bls12381.Statement

/-!
# An Ethereum light client as the relation a proof establishes

The sync-committee protocol of the consensus specification (`altair/light-client/sync-protocol.md`
with the Capella header and the Electra generalized indices, unchanged in Fulu), stated over
SHA-256 (`Ssz.sha`) and SSZ (`Ssz.Header`, `Ssz.Payload`, `Ssz.Committee`, `Ssz.branch`).

**Held by the verifier.** A trusted beacon block root (`Receipt`'s `root`: the weak-subjectivity
checkpoint, as `initialize_light_client_store` takes it) and the network (`Network`: the genesis
validators root and the fork version of each epoch). Nothing else: the checkpoint's header, slot
and sync committee are opened inside the proof against the root (`Boot`).

**Established inside the proof, per update (`Step`, `validate_light_client_update` followed by
the full-update branch of `process_light_client_update`).**
* both light-client headers are valid: the execution payload header opens at index 25 of the
  block body (`Ssz.LightHeader.checked`);
* `finalized slot ≤ attested slot < signature slot`, the signature period is the store's or,
  with the next committee known, the one after; the update is relevant;
* the finalized header's root opens at index 169 (`finalized_checkpoint.root`) of the attested
  state, and the next committee's root, if the update carries one, at index 87;
* at least 342 of the 512 positions participate (`Quorum.quorum`, the supermajority
  `3 · count ≥ 2 · 512`), and the aggregate signature fact holds for the signing root of the
  attested header under the sync-committee domain of the signature slot's fork, and the keys of
  the store's committee for that period at those positions, opened against its root;
* the store advances as `apply_light_client_update` does (`apply`): the finalized header (and
  with it the execution state root) when the update's is later, the committees on a rotation.

The signature fact is a parameter `agg : Aggregate`. Its intended instance is `bls`, the
executable `Dsig.Bls12381.blsVerify` (`FastAggregateVerify` with proof of possession); until the
sidecar lane's pairing circuit discharges it, a step proof leaves it as the named hypothesis of
the step (`EthereumStep`).

**What a receipt says without any assumption on Ethereum (`receipt_opens`, `execution_binds`).**
Its final state's execution state root is the `state_root` of the execution payload header of a
beacon header whose root is the state's finalized root; two receipts with the same finalized root
have the same slot and execution state root, or a SHA-256 collision is exhibited.

**What a receipt says about Ethereum (`receipt_final`, `finalized_binds`).** Under the light
client's assumptions, made explicit here:
* `Beacon`: the canonical beacon chain from the Altair fork on, its finalized headers and its sync
  committees; the state of a canonical header holds its period's committee (index 86), the next
  period's (index 87) and a finalized checkpoint (index 169); finalized headers are canonical, and
  two finalized headers at one slot are equal (Casper FFG's safety, `Fork.Consensus`);
* `Honest`: BLS aggregate signatures with proof of possession are unforgeable (an accepted
  aggregate means every honest participant signed), every sync committee has fewer than 342
  faulty positions (at least 171 honest), and an honest validator signs, under a sync-committee
  domain of the network, only roots of canonical headers;
* the trusted root is the root of a finalized header (weak subjectivity).

Then the final state's finalized header is a finalized header of the canonical chain, at the
state's slot, and its execution state root that header's payload's (`receipt_final`); two receipts
from the same checkpoint at the same slot have the same finalized root and execution state root
(`finalized_binds`). Each conclusion is "or a SHA-256 collision is exhibited": no property of the
hash is assumed. The proof uses one honest signer per update (`Quorum.honest_support`).

**Not established.** The verifier's clock: the specification also asserts
`current_slot ≥ signature_slot`; a verifier compares the receipt's slot with its own clock and
trust window. The optimistic header and the force-update path after `UPDATE_TIMEOUT` (liveness,
not safety) are left out, and so is a genesis-slot finalized header. This is the Fulu layout:
under Gloas the light-client header carries only the execution block hash.
-/

namespace Dreggference.Finality.EthereumChain

open Ssz

set_option autoImplicit false

abbrev Bytes := List UInt8

/-- `compute_sync_committee_period_at_slot`: 256 epochs of 32 slots. -/
def period (slot : Nat) : Nat := slot / 8192

/-- `compute_epoch_at_slot`. -/
def epoch (slot : Nat) : Nat := slot / 32

theorem period_mono {a b : Nat} (h : a ≤ b) : period a ≤ period b := Nat.div_le_div_right h

/-- What the verifier fixes for a network: the genesis validators root and the fork version of
every epoch (`compute_fork_version`, a four-byte version read as a little-endian word). -/
structure Network where
  genesis : Word
  version : Nat → UInt64

/-- The sync-committee domain at an epoch. -/
def Network.domainAt (n : Network) (e : Nat) : Word := domain sha (n.version e) n.genesis

/-- The domain an update's aggregate is checked under: the fork of the epoch of the slot before
the signature slot. -/
def Network.domainFor (n : Network) (signatureSlot : Nat) : Word :=
  n.domainAt (epoch (max signatureSlot 1 - 1))

/-- A `LightClientUpdate`. The next committee is carried as its root and branch
(`next_sync_committee_branch`), `none` for an update without one. -/
structure Update where
  attested : LightHeader
  finalized : LightHeader
  finalityPath : List Word
  next : Option (Word × List Word)
  bits : Quorum.Bitmap
  signature : Bytes
  signatureSlot : UInt64

def Update.attSlot (u : Update) : Nat := u.attested.beacon.slot.toNat
def Update.finSlot (u : Update) : Nat := u.finalized.beacon.slot.toNat
def Update.sigSlot (u : Update) : Nat := u.signatureSlot.toNat

/-- `compute_signing_root(attested_header.beacon, domain)`. -/
def Update.signingRoot (n : Network) (u : Update) : Word :=
  sha (u.attested.beacon.root sha) (n.domainFor u.sigSlot)

/-- The participating keys, in position order, as bytes. -/
def participants (c : Committee) (bits : Quorum.Bitmap) : List Bytes :=
  (Quorum.participants c.keys bits).map Vector.toList

/-- An aggregate signature fact: `agg msg keys sig`. -/
abbrev Aggregate := Bytes → List Bytes → Bytes → Prop

/-- The intended instance: `FastAggregateVerify` of BLS12-381 with proof of possession, the
executable specification of the sidecar lane. -/
def bls : Aggregate := fun msg keys sig => Dsig.Bls12381.blsVerify msg keys sig = true

/-- The light-client store, by roots: the finalized header's root and slot, its execution state
root, and the roots of the current and (when known) next sync committees. -/
structure State where
  finalized : Word
  slot : Nat
  stateRoot : Word
  current : Word
  next : Option Word

/-- The root of the committee that signs in the update's signature period, if the store has it. -/
def signer (s : State) (u : Update) : Option Word :=
  if period u.sigSlot = period s.slot then some s.current
  else if period u.sigSlot = period s.slot + 1 then s.next else none

/-- The committees after `apply_light_client_update`. -/
def committees (s : State) (u : Update) : Word × Option Word :=
  match s.next with
  | none => (s.current, u.next.map Prod.fst)
  | some q =>
    if period u.finSlot = period s.slot + 1 then (q, u.next.map Prod.fst) else (s.current, s.next)

/-- `apply_light_client_update`. -/
def apply (s : State) (u : Update) : State :=
  if s.slot < u.finSlot then
    ⟨u.finalized.beacon.root sha, u.finSlot, u.finalized.execution.stateRoot,
      (committees s u).1, (committees s u).2⟩
  else ⟨s.finalized, s.slot, s.stateRoot, (committees s u).1, (committees s u).2⟩

/-- One update, validated and applied through the supermajority branch. -/
structure Step (agg : Aggregate) (n : Network) (s : State) (u : Update) (t : State) : Prop where
  attested : u.attested.checked sha
  finalized : u.finalized.checked sha
  order : u.finSlot ≤ u.attSlot ∧ u.attSlot < u.sigSlot
  relevant : s.slot < u.attSlot ∨ (s.next = none ∧ u.next.isSome ∧ period u.attSlot = period s.slot)
  finalBranch : branch sha (u.finalized.beacon.root sha) u.finalityPath finality
    u.attested.beacon.state = true
  nextBranch : ∀ r path, u.next = some (r, path) →
    branch sha r path nextCommittee u.attested.beacon.state = true
  nextKnown : ∀ r path q, u.next = some (r, path) → period u.attSlot = period s.slot →
    s.next = some q → r = q
  supermajority : Quorum.quorum u.bits = true
  signed : ∃ c : Committee, signer s u = some (c.root sha) ∧
    agg (u.signingRoot n).toList (participants c u.bits) u.signature
  advances : s.slot < u.finSlot ∨
    (s.next = none ∧ u.next.isSome ∧ period u.finSlot = period u.attSlot)
  known : s.next = none → period u.finSlot = period s.slot
  result : t = apply s u

/-- Updates in order; the last is outermost. -/
inductive Chain (agg : Aggregate) (n : Network) : State → List Update → State → Prop
  | nil (s : State) : Chain agg n s [] s
  | snoc {s m t : State} {us : List Update} {u : Update} :
      Chain agg n s us m → Step agg n m u t → Chain agg n s (us ++ [u]) t

theorem Chain.cons {agg : Aggregate} {n : Network} {s m t : State} {u : Update} {us : List Update}
    (st : Step agg n s u m) (h : Chain agg n m us t) : Chain agg n s (u :: us) t := by
  induction h with
  | nil => exact Chain.snoc (Chain.nil s) st
  | snoc _ st' ih => exact Chain.snoc ih st'

/-- A `LightClientBootstrap`, the current committee by its root and branch. -/
structure Bootstrap where
  header : LightHeader
  current : Word
  currentPath : List Word

/-- `initialize_light_client_store` from a trusted block root. -/
structure Boot (root : Word) (b : Bootstrap) (s : State) : Prop where
  checked : b.header.checked sha
  trusted : b.header.beacon.root sha = root
  committee : branch sha b.current b.currentPath Ssz.current b.header.beacon.state = true
  result : s = ⟨root, b.header.beacon.slot.toNat, b.header.execution.stateRoot, b.current, none⟩

/-- The relation a light-client receipt certifies: a chain of updates from the store a bootstrap
opens against the trusted root to the store `t`. -/
def Receipt (agg : Aggregate) (n : Network) (root : Word) (us : List Update) (t : State) : Prop :=
  ∃ b s, Boot root b s ∧ Chain agg n s us t

/-! ## Without assumptions: the state root belongs to the finalized root -/

/-- The store's finalized root opens to a valid light-client header with the store's slot and
execution state root. -/
def Opened (s : State) : Prop :=
  ∃ h : LightHeader, h.checked sha ∧ h.beacon.root sha = s.finalized ∧
    h.beacon.slot.toNat = s.slot ∧ h.execution.stateRoot = s.stateRoot

theorem boot_opened {root : Word} {b : Bootstrap} {s : State} (h : Boot root b s) : Opened s := by
  rw [h.result]
  exact ⟨b.header, h.checked, h.trusted, rfl, rfl⟩

theorem step_opened {agg : Aggregate} {n : Network} {s t : State} {u : Update}
    (o : Opened s) (h : Step agg n s u t) : Opened t := by
  rw [h.result]
  unfold apply
  split
  · exact ⟨u.finalized, h.finalized, rfl, rfl, rfl⟩
  · exact o

theorem chain_opened {agg : Aggregate} {n : Network} {s t : State} {us : List Update}
    (o : Opened s) (h : Chain agg n s us t) : Opened t := by
  induction h with
  | nil => exact o
  | snoc _ st ih => exact step_opened ih st

theorem receipt_opens {agg : Aggregate} {n : Network} {root : Word} {us : List Update} {t : State}
    (r : Receipt agg n root us t) : Opened t := by
  obtain ⟨_, _, b, c⟩ := r
  exact chain_opened (boot_opened b) c

/-- **A finalized root binds its slot and execution state root.** Two stores whose finalized
roots open (every store a receipt reaches does, `receipt_opens`) and are equal have the same slot
and execution state root, or a SHA-256 collision is exhibited. -/
theorem execution_binds {s s' : State} (o : Opened s) (o' : Opened s')
    (eq : s.finalized = s'.finalized) :
    (s.slot = s'.slot ∧ s.stateRoot = s'.stateRoot) ∨ Collision := by
  obtain ⟨h, hc, hr, hs, he⟩ := o
  obtain ⟨g, gc, gr, gs, ge⟩ := o'
  rcases header_binds (hr.trans (eq.trans gr.symm)) with same | col
  · rcases stateRoot_binds hc gc (by rw [same]) with sr | col
    · exact .inl ⟨by rw [← hs, ← gs, same], by rw [← he, ← ge, sr]⟩
    · exact .inr col.collision
  · exact .inr col.collision

/-! ## The light client's assumptions -/

/-- The canonical beacon chain from the Altair fork on, as the light client reads it.

* `canonical`: headers of the canonical chain; `final`: its finalized headers; `committee p`: the
  sync committee of period `p`.
* the state of a canonical header holds the committee of its period at index 86, that of the next
  period at index 87, and the root of a finalized header at index 169 (from Altair on, every
  canonical state has a finalized checkpoint past genesis);
* `final_canonical`, `one_per_slot`: finalized headers lie on the canonical chain, which has at
  most one block per slot. This is Casper FFG's safety (`Fork.Consensus`: fewer than a third of
  the stake equivocates).

Nothing in the repository instantiates it: it is the chain the light client is a client of. -/
structure Beacon where
  canonical : Header → Prop
  final : Header → Prop
  committee : Nat → Committee
  final_canonical : ∀ {h}, final h → canonical h
  one_per_slot : ∀ {f g}, final f → final g → f.slot = g.slot → f = g
  currentOpens : ∀ {h}, canonical h →
    ∃ p, branch sha ((committee (period h.slot.toNat)).root sha) p Ssz.current h.state = true
  nextOpens : ∀ {h}, canonical h →
    ∃ p, branch sha ((committee (period h.slot.toNat + 1)).root sha) p nextCommittee h.state = true
  finalityOpens : ∀ {h}, canonical h →
    ∃ f p, final f ∧ branch sha (f.root sha) p finality h.state = true

/-- The sync committee's honesty, for the aggregate fact `agg` and network `n`.

* `unforgeable`: an aggregate that `agg` accepts on a message under the keys of a committee at a
  supermajority of positions was signed on that message by each of them (`signed`). For `bls`
  this is the unforgeability of BLS12-381 aggregate signatures with proof of possession (the
  deposit contract's proof of possession rules out rogue keys); faulty keys may be taken to sign
  everything.
* `budget`: every sync committee has fewer than 342 faulty positions, so every supermajority
  holds an honest one (`Quorum.honest_support`).
* `discipline`: an honest validator signs a sync-committee message only on the root of a
  canonical header, under a sync-committee domain of this network; whatever else it signs is
  under a domain that is not one (every consensus signing root is
  `sha (object root) (domain)`: attestations, proposals and the rest carry other domain types). -/
structure Honest (agg : Aggregate) (n : Network) (b : Beacon) where
  signed : Key → Word → Prop
  faulty : Key → Bool
  unforgeable : ∀ {p : Nat} {bits : Quorum.Bitmap} {m : Word} {σ : Bytes},
    Quorum.quorum bits = true → agg m.toList (participants (b.committee p) bits) σ →
    Quorum.Signed (b.committee p).keys signed bits m
  budget : ∀ p, Quorum.count (Quorum.faults (b.committee p).keys faulty) < 342
  discipline : ∀ {k : Key} {m : Word}, faulty k = false → signed k m →
    (∃ h e, b.canonical h ∧ m = sha (h.root sha) (n.domainAt e)) ∨
    (∃ x d, (∀ e, d ≠ n.domainAt e) ∧ m = sha x d)

/-- The store agrees with the beacon chain: its finalized root is a finalized header's at its
slot, its committees are the true ones of its period and the next. -/
structure Good (b : Beacon) (s : State) : Prop where
  final : ∃ f, b.final f ∧ f.root sha = s.finalized ∧ f.slot.toNat = s.slot
  current : s.current = (b.committee (period s.slot)).root sha
  next : ∀ q, s.next = some q → q = (b.committee (period s.slot + 1)).root sha

/-- The bootstrap from the root of a finalized header opens a store that agrees with the chain. -/
theorem good_boot {b : Beacon} {f : Header} {root : Word} {bs : Bootstrap} {s : State}
    (trusted : b.final f) (anchor : f.root sha = root) (h : Boot root bs s) :
    Good b s ∨ Collision := by
  by_cases col : Collision
  · exact .inr col
  have same := (header_binds (h.trusted.trans anchor.symm)).resolve_right (fun c => col c.collision)
  obtain ⟨p, hp⟩ := b.currentOpens (b.final_canonical trusted)
  have cur := h.committee
  rw [same] at cur
  have e := (sha_branch_binds cur hp).resolve_right (fun c => col c.collision)
  rw [h.result]
  refine .inl ⟨⟨f, trusted, anchor, by rw [same]⟩, ?_, fun q hq => by cases hq⟩
  simp only
  rw [e, same]

theorem signer_root {b : Beacon} {s : State} {u : Update} {r : Word} (g : Good b s)
    (h : signer s u = some r) :
    r = (b.committee (period u.sigSlot)).root sha ∧
      (period u.sigSlot = period s.slot ∨ (period u.sigSlot = period s.slot + 1 ∧ s.next.isSome)) := by
  unfold signer at h
  split at h
  · next e =>
    cases h
    exact ⟨by rw [g.current, e], .inl e⟩
  · split at h
    · next _ e =>
      refine ⟨by rw [g.next r h, e], .inr ⟨e, by rw [h]; rfl⟩⟩
    · cases h

/-- The attested header of an update a store that agrees with the chain accepts is canonical, or
a collision is exhibited. One honest signer suffices. -/
theorem attested_canonical {agg : Aggregate} {n : Network} {b : Beacon} (hon : Honest agg n b)
    {s t : State} {u : Update} (g : Good b s) (h : Step agg n s u t) :
    b.canonical u.attested.beacon ∨ Collision := by
  by_cases col : Collision
  · exact .inr col
  obtain ⟨c, hs, ha⟩ := h.signed
  have root := (signer_root g hs).1
  have hc := (committee_binds root).resolve_right (fun c => col c.collision)
  rw [hc] at ha
  obtain ⟨i, _, good, signed⟩ :=
    Quorum.honest_support (hon.budget _) h.supermajority (hon.unforgeable h.supermajority ha)
  rcases hon.discipline good signed with ⟨x, e, canon, m⟩ | ⟨x, d, other, m⟩
  · unfold Update.signingRoot at m
    obtain ⟨r, _⟩ := (sha_binds m).resolve_right (fun c => col c.collision)
    exact .inl ((header_binds r).resolve_right (fun c => col c.collision) ▸ canon)
  · unfold Update.signingRoot Network.domainFor at m
    obtain ⟨_, d⟩ := (sha_binds m).resolve_right (fun c => col c.collision)
    exact absurd d.symm (other _)

/-- **A step keeps the store in agreement with the chain**, or a collision is exhibited. -/
theorem good_step {agg : Aggregate} {n : Network} {b : Beacon} (hon : Honest agg n b)
    {s t : State} {u : Update} (g : Good b s) (h : Step agg n s u t) :
    Good b t ∨ Collision := by
  by_cases col : Collision
  · exact .inr col
  have canon := (attested_canonical hon g h).resolve_right col
  -- the finalized header is final
  obtain ⟨f, fp, ff, fb⟩ := b.finalityOpens canon
  have fin : u.finalized.beacon = f :=
    (header_binds ((sha_branch_binds h.finalBranch fb).resolve_right (fun c => col c.collision))).resolve_right (fun c => col c.collision)
  -- the next committee is the true one after the attested period
  have nxt : ∀ r path, u.next = some (r, path) →
      r = (b.committee (period u.attSlot + 1)).root sha := by
    intro r path e
    obtain ⟨q, hq⟩ := b.nextOpens canon
    exact (sha_branch_binds (h.nextBranch r path e) hq).resolve_right (fun c => col c.collision)
  have nxt' : ∀ q, u.next.map Prod.fst = some q →
      q = (b.committee (period u.attSlot + 1)).root sha := by
    intro q e
    obtain ⟨⟨r, path⟩, hr, rfl⟩ := Option.map_eq_some_iff.1 e
    exact nxt r path hr
  -- the periods
  obtain ⟨c, hs, _⟩ := h.signed
  have window := (signer_root g hs).2
  have fa := period_mono h.order.1
  have as := period_mono (Nat.le_of_lt h.order.2)
  -- the new store
  have gf : ∃ f, b.final f ∧ f.root sha = t.finalized ∧ f.slot.toNat = t.slot := by
    rw [h.result]
    unfold apply
    split
    · exact ⟨f, ff, by rw [fin], by rw [← fin]; rfl⟩
    · exact g.final
  have tslot : t.slot = if s.slot < u.finSlot then u.finSlot else s.slot := by
    rw [h.result]; unfold apply; split <;> rfl
  have tcur : t.current = (committees s u).1 := by
    rw [h.result]; unfold apply; split <;> rfl
  have tnext : t.next = (committees s u).2 := by
    rw [h.result]; unfold apply; split <;> rfl
  cases hn : s.next with
  | none =>
    have ps : period u.sigSlot = period s.slot := by
      rcases window with w | ⟨_, w⟩
      · exact w
      · rw [hn] at w; cases w
    have p0 := h.known hn
    have pa : period u.attSlot = period s.slot := by omega
    have pt : period t.slot = period s.slot := by
      rw [tslot]; split
      · exact p0
      · rfl
    have cm : committees s u = (s.current, u.next.map Prod.fst) := by simp [committees, hn]
    refine .inl ⟨gf, ?_, ?_⟩
    · rw [tcur, cm, pt]; exact g.current
    · intro q hq
      rw [tnext, cm] at hq
      rw [nxt' q hq, pa, pt]
  | some q0 =>
    have q0e := g.next q0 hn
    have psig : period u.sigSlot ≤ period s.slot + 1 := by
      rcases window with w | ⟨w, _⟩ <;> omega
    by_cases rot : period u.finSlot = period s.slot + 1
    · have cm : committees s u = (q0, u.next.map Prod.fst) := by simp [committees, hn, rot]
      have lt : s.slot < u.finSlot := by
        apply Nat.lt_of_not_le
        intro ge
        have := period_mono ge
        omega
      have pt : period t.slot = period s.slot + 1 := by simp only [tslot, lt, ite_true, rot]
      have pa : period u.attSlot = period s.slot + 1 := by omega
      refine .inl ⟨gf, ?_, ?_⟩
      · rw [tcur, cm, pt]; exact q0e
      · intro q hq
        rw [tnext, cm] at hq
        rw [nxt' q hq, pa, pt]
    · have cm : committees s u = (s.current, some q0) := by simp [committees, hn, rot]
      have pt : period t.slot = period s.slot := by
        rw [tslot]; split
        · next lt =>
          have := period_mono (Nat.le_of_lt lt)
          omega
        · rfl
      refine .inl ⟨gf, ?_, ?_⟩
      · rw [tcur, cm, pt]; exact g.current
      · intro q hq
        rw [tnext, cm] at hq
        cases hq
        rw [pt]; exact q0e

theorem good_chain {agg : Aggregate} {n : Network} {b : Beacon} (hon : Honest agg n b)
    {s t : State} {us : List Update} (g : Good b s) (h : Chain agg n s us t) :
    Good b t ∨ Collision := by
  induction h with
  | nil => exact .inl g
  | snoc _ st ih =>
    rcases ih with gm | col
    · exact good_step hon gm st
    · exact .inr col

/-! ## What a receipt says about Ethereum -/

/-- **The execution state root of a receipt is finalized on Ethereum.** Under the light client's
assumptions, the final store of a receipt from the root of a finalized header holds the root of a
finalized header of the canonical chain at its slot, whose light-client header is valid and
carries the store's execution state root; or a SHA-256 collision is exhibited. -/
theorem receipt_final {agg : Aggregate} {n : Network} {b : Beacon} (hon : Honest agg n b)
    {f : Header} {root : Word} (trusted : b.final f) (anchor : f.root sha = root)
    {us : List Update} {t : State} (r : Receipt agg n root us t) :
    (∃ h : LightHeader, b.final h.beacon ∧ h.checked sha ∧ h.beacon.root sha = t.finalized ∧
      h.beacon.slot.toNat = t.slot ∧ h.execution.stateRoot = t.stateRoot) ∨ Collision := by
  by_cases col : Collision
  · exact .inr col
  obtain ⟨bs, s, boot, chain⟩ := r
  have g := (good_chain hon ((good_boot trusted anchor boot).resolve_right col) chain).resolve_right col
  obtain ⟨h, hc, hr, hs, he⟩ := chain_opened (boot_opened boot) chain
  obtain ⟨f', ff, fr, _⟩ := g.final
  have same := (header_binds (hr.trans fr.symm)).resolve_right (fun c => col c.collision)
  exact .inl ⟨h, same ▸ ff, hc, hr, hs, he⟩

/-- **Finality binds.** Two receipts from the same finalized checkpoint whose final stores have
the same slot have the same finalized root and execution state root, unless a SHA-256 collision
is exhibited. The chains may have any lengths and updates. -/
theorem finalized_binds {agg : Aggregate} {n : Network} {b : Beacon} (hon : Honest agg n b)
    {f : Header} {root : Word} (trusted : b.final f) (anchor : f.root sha = root)
    {us us' : List Update} {t t' : State}
    (r : Receipt agg n root us t) (r' : Receipt agg n root us' t') (slot : t.slot = t'.slot) :
    (t.finalized = t'.finalized ∧ t.stateRoot = t'.stateRoot) ∨ Collision := by
  by_cases col : Collision
  · exact .inr col
  obtain ⟨h, hf, hc, hr, hs, he⟩ := (receipt_final hon trusted anchor r).resolve_right col
  obtain ⟨h', hf', hc', hr', hs', he'⟩ := (receipt_final hon trusted anchor r').resolve_right col
  have one := b.one_per_slot hf hf' (UInt64.toNat_inj.1 (hs.trans (slot.trans hs'.symm)))
  have sr := (stateRoot_binds hc hc' (by rw [one])).resolve_right (fun c => col c.collision)
  exact .inl ⟨by rw [← hr, ← hr', one], by rw [← he, ← he', sr]⟩

end Dreggference.Finality.EthereumChain
