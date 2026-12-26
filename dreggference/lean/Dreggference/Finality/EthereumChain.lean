-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.Ssz
import Dreggference.Finality.Quorum
import Dsig.Bls12381.Statement
import Dsig.Tactics.StdAxioms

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
Its final state's execution state root is the `state_root` of the execution payload header of the
light-client header `finalHeader bs ps` (the bootstrap's header, replaced by each update's
finalized header when the update advances the store), whose beacon root is the state's finalized
root; two stores with the same finalized root have the same slot and execution state root, or two
of the blocks their two light-client headers hash have one digest.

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

Then the final state's light-client header `finalHeader bs ps` is that of a finalized header of
the canonical chain, at the state's slot, and its execution state root that header's payload's
(`receipt_final`); two receipts from the same checkpoint at the same slot have the same finalized
root and execution state root (`finalized_binds`). No property of the hash is assumed. Each
conclusion is "or two different blocks among those the statement's objects hashed have one
SHA-256 digest" (`Ssz.Clash Q`), with `Q` a list the statement names: `bootSeen` for the
bootstrap's opening, `signedSeen` and `stepSeen` for an update and the committee that signed it,
`chainSeen` and `receiptSeen` for their union over a chain and a receipt. A receipt names every
committee that signed and the bootstrap; `Beacon` gives its branches and `Honest` the pairs and
headers honest signers hashed as functions, so every block in these lists is one the light client
or the chain it reads computed a digest of. The proof uses one honest signer per update
(`Quorum.honest_support`).

**Not established.** The verifier's clock: the specification also asserts
`current_slot ≥ signature_slot`; a verifier compares the receipt's slot with its own clock and
trust window. The optimistic header and the force-update path after `UPDATE_TIMEOUT` (liveness,
not safety) are left out, and so is a genesis-slot finalized header. This is the Fulu layout:
under Gloas the light-client header carries only the execution block hash.
`ReturnedBlock` uses the shared signing and individual-finality lemmas for both layouts.
It treats the hash returned by a committee-learning step separately from the stored slot.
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

/-- One update, validated with the store's committee `c` for its signature period and applied
through the supermajority branch. The specification's store holds that committee; this store holds
its root, so the step names the committee whose root the store holds and whose keys it checks. -/
structure Step (agg : Aggregate) (n : Network) (s : State) (u : Update) (c : Committee) (t : State) :
    Prop where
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
  signed : signer s u = some (c.root sha) ∧
    agg (u.signingRoot n).toList (participants c u.bits) u.signature
  advances : s.slot < u.finSlot ∨
    (s.next = none ∧ u.next.isSome ∧ period u.finSlot = period u.attSlot)
  known : s.next = none → period u.finSlot = period s.slot
  result : t = apply s u

/-- Updates in order, each with the committee that signed it; the last is outermost. -/
inductive Chain (agg : Aggregate) (n : Network) : State → List (Update × Committee) → State → Prop
  | nil (s : State) : Chain agg n s [] s
  | snoc {s m t : State} {ps : List (Update × Committee)} {u : Update} {c : Committee} :
      Chain agg n s ps m → Step agg n m u c t → Chain agg n s (ps ++ [(u, c)]) t

theorem Chain.cons {agg : Aggregate} {n : Network} {s m t : State} {u : Update} {c : Committee}
    {ps : List (Update × Committee)}
    (st : Step agg n s u c m) (h : Chain agg n m ps t) : Chain agg n s ((u, c) :: ps) t := by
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

/-- The relation a light-client receipt certifies: from the trusted root and the bootstrap `bs`,
a chain of updates `ps` (each with its signing committee) from the store the bootstrap opens to
the store `t`. -/
def Receipt (agg : Aggregate) (n : Network) (root : Word) (bs : Bootstrap)
    (ps : List (Update × Committee)) (t : State) : Prop :=
  ∃ s, Boot root bs s ∧ Chain agg n s ps t

/-! ## Without assumptions: the state root belongs to the finalized root -/

/-- The store's finalized root opens to the valid light-client header `h`, with the store's slot
and execution state root. -/
def Opened (s : State) (h : LightHeader) : Prop :=
  h.checked sha ∧ h.beacon.root sha = s.finalized ∧ h.beacon.slot.toNat = s.slot ∧
    h.execution.stateRoot = s.stateRoot

/-- The light-client header a store's finalized root opens to after an update: the update's
finalized header when the update advances the store's slot, the store's own otherwise. -/
def advance (h : LightHeader) (p : Update × Committee) : LightHeader :=
  if h.beacon.slot.toNat < p.1.finSlot then p.1.finalized else h

/-- The light-client header the final store of a receipt opens to: the bootstrap's header,
advanced by each update. -/
def finalHeader (bs : Bootstrap) (ps : List (Update × Committee)) : LightHeader :=
  ps.foldl advance bs.header

theorem boot_opened {root : Word} {b : Bootstrap} {s : State} (h : Boot root b s) :
    Opened s b.header := by
  rw [h.result]
  exact ⟨h.checked, h.trusted, rfl, rfl⟩

theorem step_opened {agg : Aggregate} {n : Network} {s t : State} {h : LightHeader} {u : Update}
    {c : Committee} (o : Opened s h) (st : Step agg n s u c t) : Opened t (advance h (u, c)) := by
  rw [st.result]
  by_cases lt : s.slot < u.finSlot
  · have e : advance h (u, c) = u.finalized := by
      simp only [advance, o.2.2.1, lt, ↓reduceIte]
    rw [e]
    unfold apply
    simp only [lt, ↓reduceIte]
    exact ⟨st.finalized, rfl, rfl, rfl⟩
  · have e : advance h (u, c) = h := by
      simp only [advance, o.2.2.1, lt, ↓reduceIte]
    rw [e]
    unfold apply
    simp only [lt, ↓reduceIte]
    exact o

theorem chain_opened {agg : Aggregate} {n : Network} {s t : State} {h : LightHeader}
    {ps : List (Update × Committee)} (o : Opened s h) (ch : Chain agg n s ps t) :
    Opened t (ps.foldl advance h) := by
  induction ch with
  | nil => exact o
  | snoc _ st ih =>
    rw [List.foldl_append]
    exact step_opened ih st

theorem receipt_opens {agg : Aggregate} {n : Network} {root : Word} {bs : Bootstrap}
    {ps : List (Update × Committee)} {t : State} (r : Receipt agg n root bs ps t) :
    Opened t (finalHeader bs ps) := by
  obtain ⟨_, b, c⟩ := r
  exact chain_opened (boot_opened b) c

/-- **A finalized root binds its slot and execution state root.** Two stores whose finalized
roots open to the light-client headers `h` and `g` (the final store of a receipt opens to
`finalHeader`, `receipt_opens`) and are equal have the same slot and execution state root, or two
of the blocks the two headers hash collide. -/
theorem execution_binds {s s' : State} {h g : LightHeader} (o : Opened s h) (o' : Opened s' g)
    (eq : s.finalized = s'.finalized) :
    (s.slot = s'.slot ∧ s.stateRoot = s'.stateRoot) ∨
      Clash (h.beacon.blocks ++ g.beacon.blocks ++ h.blocks ++ g.blocks) := by
  obtain ⟨hc, hr, hs, he⟩ := o
  obtain ⟨gc, gr, gs, ge⟩ := o'
  rcases header_binds (hr.trans (eq.trans gr.symm)) with same | col
  · rcases stateRoot_binds hc gc (by rw [same]) with sr | col
    · exact .inl ⟨by rw [← hs, ← gs, same], by rw [← he, ← ge, sr]⟩
    · exact .inr (col.mono fun x hx => by rcases List.mem_append.1 hx with hx | hx <;> simp [hx])
  · exact .inr (col.mono fun x hx => by rcases List.mem_append.1 hx with hx | hx <;> simp [hx])

/-! ## The light client's assumptions -/

/-- The part of the chain shared by the full-header and hash-only receivers.
The proofs of the state openings depend on the fork layout. -/
structure BeaconCore where
  canonical : Header → Prop
  final : Header → Prop
  committee : Nat → Committee
  nextPath : Header → List Word
  finalOf : Header → Header
  finalityPath : Header → List Word
  final_canonical : ∀ {h}, final h → canonical h
  one_per_slot : ∀ {f g}, final f → final g → f.slot = g.slot → f = g

/-- The canonical beacon chain from the Altair fork on, as the light client reads it.

* `canonical`: headers of the canonical chain; `final`: its finalized headers; `committee p`: the
  sync committee of period `p`.
* the state of a canonical header `h` holds the committee of its period at index 86 (branch
  `currentPath h`), that of the next period at index 87 (branch `nextPath h`), and the root of a
  finalized header `finalOf h` at index 169 (branch `finalityPath h`; from Altair on, every
  canonical state has a finalized checkpoint past genesis). The branches are given as functions
  of the header, so every block a statement about the chain hashes is named;
* `final_canonical`, `one_per_slot`: finalized headers lie on the canonical chain, which has at
  most one block per slot. This is Casper FFG's safety (`Fork.Consensus`: fewer than a third of
  the stake equivocates).

Nothing in the repository instantiates it: it is the chain the light client is a client of. -/
structure Beacon extends BeaconCore where
  currentPath : Header → List Word
  currentOpens : ∀ {h}, canonical h →
    branch sha ((committee (period h.slot.toNat)).root sha) (currentPath h) Ssz.current
      h.state = true
  nextOpens : ∀ {h}, canonical h →
    branch sha ((committee (period h.slot.toNat + 1)).root sha) (nextPath h) nextCommittee
      h.state = true
  finalityOpens : ∀ {h}, canonical h →
    final (finalOf h) ∧ branch sha ((finalOf h).root sha) (finalityPath h) finality h.state = true

/-- The sync committee's honesty, for the aggregate fact `agg` and network `n`.

* `unforgeable`: an aggregate that `agg` accepts on a message under the keys of a committee at a
  supermajority of positions was signed on that message by each of them (`signed`). For `bls`
  this is the unforgeability of BLS12-381 aggregate signatures with proof of possession (the
  deposit contract's proof of possession rules out rogue keys); faulty keys may be taken to sign
  everything.
* `budget`: every sync committee has fewer than 342 faulty positions, so every supermajority
  holds an honest one (`Quorum.honest_support`).
* `discipline`: an honest validator signs only signing roots, `sha (object root) (domain)` (every
  consensus message is one: attestations, proposals and the rest carry other domain types), and
  under a sync-committee domain of this network only the root of a canonical header. The pair it
  hashed into a message `m` is `(signedObject m, signedDomain m)`, and the header whose root it
  signed `signedHeader m`, so the blocks it hashed are named. -/
structure SignatureTrust (agg : Aggregate) (n : Network) (b : BeaconCore) where
  signed : Key → Word → Prop
  faulty : Key → Bool
  signedObject : Word → Word
  signedDomain : Word → Word
  signedHeader : Word → Header
  unforgeable : ∀ {p : Nat} {bits : Quorum.Bitmap} {m : Word} {σ : Bytes},
    Quorum.quorum bits = true → agg m.toList (participants (b.committee p) bits) σ →
    Quorum.Signed (b.committee p).keys signed bits m
  budget : ∀ p, Quorum.count (Quorum.faults (b.committee p).keys faulty) < 342
  discipline : ∀ {k : Key} {m : Word}, faulty k = false → signed k m →
    m = sha (signedObject m) (signedDomain m) ∧
    ((∃ e, signedDomain m = n.domainAt e) →
      b.canonical (signedHeader m) ∧ signedObject m = (signedHeader m).root sha)

/-- Signing assumptions specialized to the full-header light client. -/
abbrev Honest (agg : Aggregate) (n : Network) (b : Beacon) :=
  SignatureTrust agg n b.toBeaconCore

/-- The store agrees with the beacon chain: its finalized root opens to the light-client header
`h` of a finalized header, its committees are the true ones of its period and the next. -/
structure Good (b : Beacon) (s : State) (h : LightHeader) : Prop where
  opened : Opened s h
  final : b.final h.beacon
  current : s.current = (b.committee (period s.slot)).root sha
  next : ∀ q, s.next = some q → q = (b.committee (period s.slot + 1)).root sha

/-! ## The blocks each statement hashes -/

/-- What opening a bootstrap from the root of the finalized header `f` hashes: the bootstrap's
header and `f`, and the two branches of the current committee's root in `f`'s state (the
bootstrap's and the chain's). -/
def bootSeen (b : Beacon) (f : Header) (bs : Bootstrap) : List (List UInt8) :=
  bs.header.beacon.blocks ++ f.blocks ++ branchBlocks bs.current Ssz.current bs.currentPath ++
    branchBlocks ((b.committee (period f.slot.toNat)).root sha) Ssz.current (b.currentPath f)

/-- What checking the signature of an update signed by `c` hashes: `c` and the chain's committee
of the signature period, the update's signing root and the one an honest signer hashed into the
same message, the attested header and the header that signer signed. -/
def signatureBlocks {agg : Aggregate} {n : Network} {b : BeaconCore} (hon : SignatureTrust agg n b)
    (att : Header) (slot : Nat) (c : Committee) : List Bytes :=
  let m := sha (att.root sha) (n.domainFor slot)
  c.blocks ++ (b.committee (period slot)).blocks ++
    [pairBlock (att.root sha, n.domainFor slot),
      pairBlock (hon.signedObject m, hon.signedDomain m)] ++
    att.blocks ++ (hon.signedHeader m).blocks

def signedSeen {agg : Aggregate} {n : Network} {b : Beacon} (hon : Honest agg n b) (u : Update)
    (c : Committee) : List Bytes :=
  signatureBlocks hon u.attested.beacon u.sigSlot c

/-- Blocks hashed to bind an individual finalized header, regardless of the store's slot. -/
def finalityBlocks (b : BeaconCore) (att fin : Header) (path : List Word) (index : Nat) :
    List Bytes :=
  branchBlocks (fin.root sha) index path ++
    branchBlocks ((b.finalOf att).root sha) index (b.finalityPath att) ++
    fin.blocks ++ (b.finalOf att).blocks

/-- The two branches of an update's next committee in the attested state (the update's and the
chain's), if it carries one. -/
def nextSeen (b : Beacon) (u : Update) : List (List UInt8) :=
  match u.next with
  | some (r, path) => branchBlocks r nextCommittee path ++
      branchBlocks ((b.committee (period u.attested.beacon.slot.toNat + 1)).root sha)
        nextCommittee (b.nextPath u.attested.beacon)
  | none => []

/-- What a step signed by `c` hashes: its signature's blocks, the two branches of the finalized
header's root in the attested state (the update's and the chain's), the finalized header and the
chain's finalized header there, and the next committee's branches. -/
def stepSeen {agg : Aggregate} {n : Network} {b : Beacon} (hon : Honest agg n b) (u : Update)
    (c : Committee) : List (List UInt8) :=
  signedSeen hon u c ++
    branchBlocks (u.finalized.beacon.root sha) finality u.finalityPath ++
    branchBlocks ((b.finalOf u.attested.beacon).root sha) finality
      (b.finalityPath u.attested.beacon) ++
    u.finalized.beacon.blocks ++ (b.finalOf u.attested.beacon).blocks ++ nextSeen b u

/-- What a chain of updates hashes: each step's blocks. -/
def chainSeen {agg : Aggregate} {n : Network} {b : Beacon} (hon : Honest agg n b)
    (ps : List (Update × Committee)) : List (List UInt8) :=
  ps.flatMap fun p => stepSeen hon p.1 p.2

theorem chainSeen_snoc {agg : Aggregate} {n : Network} {b : Beacon} (hon : Honest agg n b)
    (ps : List (Update × Committee)) (u : Update) (c : Committee) :
    chainSeen hon (ps ++ [(u, c)]) = chainSeen hon ps ++ stepSeen hon u c := by
  simp [chainSeen, List.flatMap_append]

/-- What a receipt from the root of the finalized header `f` hashes: the bootstrap's and the
chain's blocks. -/
def receiptSeen {agg : Aggregate} {n : Network} {b : Beacon} (hon : Honest agg n b) (f : Header)
    (bs : Bootstrap) (ps : List (Update × Committee)) : List (List UInt8) :=
  bootSeen b f bs ++ chainSeen hon ps

/-! ## The store agrees with the chain -/

/-- The bootstrap from the root of a finalized header opens a store that agrees with the chain,
or two of the blocks the opening hashes collide. -/
theorem good_boot {b : Beacon} {f : Header} {root : Word} {bs : Bootstrap} {s : State}
    (trusted : b.final f) (anchor : f.root sha = root) (h : Boot root bs s) :
    Good b s bs.header ∨ Clash (bootSeen b f bs) := by
  by_cases col : Clash (bootSeen b f bs)
  · exact .inr col
  have same : bs.header.beacon = f :=
    (header_binds (h.trusted.trans anchor.symm)).resolve_right fun cl => col (cl.mono fun x hx => by
      rcases List.mem_append.1 hx with hx | hx <;> simp [bootSeen, hx])
  have cur := h.committee
  rw [same] at cur
  have e := (sha_branch_binds cur (b.currentOpens (b.final_canonical trusted))).resolve_right
    fun cl => col (cl.mono fun x hx => by
      rcases List.mem_append.1 hx with hx | hx <;> simp [bootSeen, hx])
  refine .inl ⟨boot_opened h, by rw [same]; exact trusted, ?_, fun q hq => ?_⟩
  · rw [h.result]
    simp only
    rw [e, same]
  · rw [h.result] at hq
    cases hq

theorem signer_root {b : Beacon} {s : State} {h : LightHeader} {u : Update} {r : Word}
    (g : Good b s h) (hs : signer s u = some r) :
    r = (b.committee (period u.sigSlot)).root sha ∧
      (period u.sigSlot = period s.slot ∨ (period u.sigSlot = period s.slot + 1 ∧ s.next.isSome)) := by
  unfold signer at hs
  split at hs
  · next e =>
    cases hs
    exact ⟨by rw [g.current, e], .inl e⟩
  · split at hs
    · next _ e =>
      refine ⟨by rw [g.next r hs, e], .inr ⟨e, by rw [hs]; rfl⟩⟩
    · cases hs

/-- Signature validation uses only the attested beacon header. It requires no execution
payload or particular branch layout. -/
theorem signed_canonical {agg : Aggregate} {n : Network} {b : BeaconCore}
    (hon : SignatureTrust agg n b) {att : Header} {slot : Nat} {c : Committee}
    {bits : Quorum.Bitmap} {sig : Bytes}
    (key : c.root sha = (b.committee (period slot)).root sha)
    (quorum : Quorum.quorum bits = true)
    (accepted : agg (sha (att.root sha) (n.domainFor slot)).toList (participants c bits) sig) :
    b.canonical att ∨ Clash (signatureBlocks hon att slot c) := by
  by_cases col : Clash (signatureBlocks hon att slot c)
  · exact .inr col
  have hc := (committee_binds key).resolve_right fun cl =>
    col (cl.mono fun x hx => by rcases List.mem_append.1 hx with hx | hx <;> simp [signatureBlocks, hx])
  have ha := accepted
  rw [hc] at ha
  obtain ⟨i, _, good, signed⟩ :=
    Quorum.honest_support (hon.budget _) quorum (hon.unforgeable quorum ha)
  obtain ⟨m, dom⟩ := hon.discipline good signed
  have m' : sha (att.root sha) (n.domainFor slot) =
      sha (hon.signedObject (sha (att.root sha) (n.domainFor slot))) (hon.signedDomain (sha (att.root sha) (n.domainFor slot))) := m
  obtain ⟨ro, rd⟩ := (sha_binds m').resolve_right fun cl => col (cl.mono fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [signatureBlocks])
  obtain ⟨canon, obj⟩ := dom ⟨epoch (max slot 1 - 1), rd.symm⟩
  have same := (header_binds (ro.trans obj)).resolve_right fun cl =>
    col (cl.mono fun x hx => by rcases List.mem_append.1 hx with hx | hx <;> simp [signatureBlocks, hx])
  rw [same]
  exact .inl canon

/-- The attested header of an update that a store agreeing with the chain accepts, signed by any
committee `c` the step names, is canonical, or two of the blocks checking the signature hashes
collide. One honest signer suffices. -/
theorem attested_canonical {agg : Aggregate} {n : Network} {b : Beacon} (hon : Honest agg n b)
    {s t : State} {h : LightHeader} {u : Update} {c : Committee} (g : Good b s h)
    (st : Step agg n s u c t) :
    b.canonical u.attested.beacon ∨ Clash (signedSeen hon u c) := by
  exact signed_canonical hon (signer_root g st.signed.1).1 st.supermajority st.signed.2

/-- Match the supplied finality branch against the chain's opening at *the same* fork index,
then bind the header itself, including its slot and body. -/
theorem individual_finality {b : BeaconCore} {att fin : Header} {path : List Word} {index : Nat}
    (checked : branch sha (fin.root sha) path index att.state = true)
    (chain : b.final (b.finalOf att) ∧
      branch sha ((b.finalOf att).root sha) (b.finalityPath att) index att.state = true) :
    b.final fin ∨ Clash (finalityBlocks b att fin path index) := by
  by_cases col : Clash (finalityBlocks b att fin path index)
  · exact .inr col
  have r := (sha_branch_binds checked chain.2).resolve_right fun cl =>
    col (cl.mono fun x hx => by rcases List.mem_append.1 hx with hx | hx <;> simp [finalityBlocks, hx])
  have eq := (header_binds r).resolve_right fun cl =>
    col (cl.mono fun x hx => by rcases List.mem_append.1 hx with hx | hx <;> simp [finalityBlocks, hx])
  exact .inl (eq.symm ▸ chain.1)

/-- The update's own finalized header is final even when the step learns a committee
without advancing the stored slot. -/
theorem step_header_final {agg : Aggregate} {n : Network} {b : Beacon} (hon : Honest agg n b)
    {s t : State} {h : LightHeader} {u : Update} {c : Committee} (g : Good b s h)
    (st : Step agg n s u c t) :
    (b.canonical u.attested.beacon ∧ b.final u.finalized.beacon) ∨ Clash (stepSeen hon u c) := by
  rcases attested_canonical hon g st with canon | col
  · rcases individual_finality (b := b.toBeaconCore) (att := u.attested.beacon)
      st.finalBranch (b.finalityOpens canon) with fin | col
    · exact .inl ⟨canon, fin⟩
    · exact .inr (col.mono fun x hx => by
        simp only [finalityBlocks, List.mem_append] at hx
        simp only [stepSeen, List.mem_append]
        exact .inl (hx.imp_left (fun u => u.imp_left (fun v => v.imp_left Or.inr))))
  · exact .inr (col.mono fun x hx => by simp [stepSeen, hx])

/-- **A step keeps the store in agreement with the chain**, its finalized root opening to the
advanced light-client header, or two of the blocks the step hashes collide. -/
theorem good_step {agg : Aggregate} {n : Network} {b : Beacon} (hon : Honest agg n b)
    {s t : State} {h : LightHeader} {u : Update} {c : Committee} (g : Good b s h)
    (st : Step agg n s u c t) :
    Good b t (advance h (u, c)) ∨ Clash (stepSeen hon u c) := by
  by_cases col : Clash (stepSeen hon u c)
  · exact .inr col
  obtain ⟨canon, fin⟩ := (step_header_final hon g st).resolve_right col
  -- the next committee is the true one after the attested period
  have nxt : ∀ r path, u.next = some (r, path) →
      r = (b.committee (period u.attSlot + 1)).root sha := by
    intro r path e
    exact (sha_branch_binds (st.nextBranch r path e) (b.nextOpens canon)).resolve_right fun cl =>
      col (cl.mono fun x hx => by
        rcases List.mem_append.1 hx with hx | hx <;> simp [stepSeen, nextSeen, e, hx])
  have nxt' : ∀ q, u.next.map Prod.fst = some q →
      q = (b.committee (period u.attSlot + 1)).root sha := by
    intro q e
    obtain ⟨⟨r, path⟩, hr, rfl⟩ := Option.map_eq_some_iff.1 e
    exact nxt r path hr
  -- the periods
  have window := (signer_root g st.signed.1).2
  have fa := period_mono st.order.1
  have as := period_mono (Nat.le_of_lt st.order.2)
  -- the new store's header
  have op := step_opened g.opened st
  have fh : b.final (advance h (u, c)).beacon := by
    unfold advance
    split
    · exact fin
    · exact g.final
  have tslot : t.slot = if s.slot < u.finSlot then u.finSlot else s.slot := by
    rw [st.result]; unfold apply; split <;> rfl
  have tcur : t.current = (committees s u).1 := by
    rw [st.result]; unfold apply; split <;> rfl
  have tnext : t.next = (committees s u).2 := by
    rw [st.result]; unfold apply; split <;> rfl
  cases hn : s.next with
  | none =>
    have ps : period u.sigSlot = period s.slot := by
      rcases window with w | ⟨_, w⟩
      · exact w
      · rw [hn] at w; cases w
    have p0 := st.known hn
    have pa : period u.attSlot = period s.slot := by omega
    have pt : period t.slot = period s.slot := by
      rw [tslot]; split
      · exact p0
      · rfl
    have cm : committees s u = (s.current, u.next.map Prod.fst) := by simp [committees, hn]
    refine .inl ⟨op, fh, ?_, ?_⟩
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
      refine .inl ⟨op, fh, ?_, ?_⟩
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
      refine .inl ⟨op, fh, ?_, ?_⟩
      · rw [tcur, cm, pt]; exact g.current
      · intro q hq
        rw [tnext, cm] at hq
        cases hq
        rw [pt]; exact q0e

/-- **A chain keeps the store in agreement with the chain**, its finalized root opening to the
header advanced by every update, or two of the blocks one of its steps hashes collide. -/
theorem good_chain {agg : Aggregate} {n : Network} {b : Beacon} (hon : Honest agg n b)
    {s t : State} {h : LightHeader} {ps : List (Update × Committee)} (g : Good b s h)
    (ch : Chain agg n s ps t) :
    Good b t (ps.foldl advance h) ∨ Clash (chainSeen hon ps) := by
  induction ch with
  | nil => exact .inl g
  | snoc _ st ih =>
    rw [List.foldl_append, chainSeen_snoc]
    rcases ih with gm | col
    · rcases good_step hon gm st with gt | col
      · exact .inl gt
      · exact .inr (Dsig.CollisionIn.append_right _ col)
    · exact .inr (Dsig.CollisionIn.append_left col _)

/-! ## What a receipt says about Ethereum -/

/-- **The execution state root of a receipt is finalized on Ethereum.** Under the light client's
assumptions, the final store of a receipt from the root of the finalized header `f` holds the root
of the light-client header `finalHeader bs ps` (the bootstrap's header, advanced by each update):
a valid light-client header of a finalized header of the canonical chain, at the store's slot,
carrying the store's execution state root; or two of the blocks the receipt hashes collide. -/
theorem receipt_final {agg : Aggregate} {n : Network} {b : Beacon} (hon : Honest agg n b)
    {f : Header} {root : Word} (trusted : b.final f) (anchor : f.root sha = root)
    {bs : Bootstrap} {ps : List (Update × Committee)} {t : State}
    (r : Receipt agg n root bs ps t) :
    (b.final (finalHeader bs ps).beacon ∧ (finalHeader bs ps).checked sha ∧
      (finalHeader bs ps).beacon.root sha = t.finalized ∧
      (finalHeader bs ps).beacon.slot.toNat = t.slot ∧
      (finalHeader bs ps).execution.stateRoot = t.stateRoot) ∨
    Clash (receiptSeen hon f bs ps) := by
  obtain ⟨s, boot, chain⟩ := r
  rcases good_boot trusted anchor boot with g | col
  · rcases good_chain hon g chain with g' | col
    · exact .inl ⟨g'.final, g'.opened⟩
    · exact .inr (Dsig.CollisionIn.append_right _ col)
  · exact .inr (Dsig.CollisionIn.append_left col _)

/-- **Finality binds.** Two receipts from the same finalized checkpoint whose final stores have
the same slot have the same finalized root and execution state root, or two of the blocks the two
receipts and their final light-client headers hash collide. The chains may have any lengths and
updates. -/
theorem finalized_binds {agg : Aggregate} {n : Network} {b : Beacon} (hon : Honest agg n b)
    {f : Header} {root : Word} (trusted : b.final f) (anchor : f.root sha = root)
    {bs bs' : Bootstrap} {ps ps' : List (Update × Committee)} {t t' : State}
    (r : Receipt agg n root bs ps t) (r' : Receipt agg n root bs' ps' t')
    (slot : t.slot = t'.slot) :
    (t.finalized = t'.finalized ∧ t.stateRoot = t'.stateRoot) ∨
    Clash (receiptSeen hon f bs ps ++ receiptSeen hon f bs' ps' ++
      (finalHeader bs ps).blocks ++ (finalHeader bs' ps').blocks) := by
  rcases receipt_final hon trusted anchor r with ⟨hf, hc, hr, hs, he⟩ | col
  · rcases receipt_final hon trusted anchor r' with ⟨hf', hc', hr', hs', he'⟩ | col
    · have one := b.one_per_slot hf hf' (UInt64.toNat_inj.1 (hs.trans (slot.trans hs'.symm)))
      rcases stateRoot_binds hc hc' (by rw [one]) with sr | col
      · exact .inl ⟨by rw [← hr, ← hr', one], by rw [← he, ← he', sr]⟩
      · exact .inr (col.mono fun x hx => by
          rcases List.mem_append.1 hx with hx | hx <;> simp [hx])
    · exact .inr (col.mono fun x hx => by simp [hx])
  · exact .inr (col.mono fun x hx => by simp [hx])

#assert_std_axioms signed_canonical attested_canonical individual_finality step_header_final
  good_step good_chain receipt_final finalized_binds

end Dreggference.Finality.EthereumChain
