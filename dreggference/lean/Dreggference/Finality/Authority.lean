-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.Core
import Dreggference.Finality.Ssz
import Dreggference.Finality.Quorum
import Dreggference.Finality.HeadBytes
import Dreggference.Finality.Fork

/-! The Fulu light-client authority. Numeric Core fields encode fixed-width
bytes in the same order as HeadBytes. One packet supplies the signed
attested header, finalized execution opening and optional handoff.

Cryptographic checks remain parameters. In particular, Fulu's BLS message
contains the attested root and the sync domain. Neither the duty slot nor
the settlement lane is separately signed. Attribution to a duty needs
external evidence or assumptions. Sync signatures are not Casper votes. -/
namespace Dreggference.Finality.Fulu
open Ssz
set_option autoImplicit false

def number {n : Nat} (x : Vector UInt8 n) := HeadBytes.readBE x.toList

theorem number_injective {n : Nat} {x y : Vector UInt8 n}
    (h : number x = number y) : x = y := by
  have bytes := congrArg (HeadBytes.be n) h
  unfold number at bytes
  rw [HeadBytes.be_read (by simp : x.toList.length = n),
      HeadBytes.be_read (by simp : y.toList.length = n)] at bytes
  exact Dreggference.Tactics.vector_eq_of_toList_eq bytes

abbrev Signature := Vector UInt8 96

structure Update where
  attested : LightHeader
  finalized : LightHeader
  finalityPath : List Word
  nextPath : List Word
  bitmap : ByteArray
  signature : Signature

def Update.path (w : Update) (H : Hash) : ExecutionPath :=
  fromHeaders H w.attested.beacon w.finalized.beacon w.finalized.execution
    w.finalityPath w.finalized.path

/-- A profile fixes the receiver lane and a witness family. Different
profiles can realize different witness choices for the same Core fields. -/
structure Profile where
  hash : Hash
  scope : History.Scope
  fits : HeadBytes.ScopeFits scope
  genesis : Word
  version : UInt64
  clock : Clock
  roster : Nat → Committee
  bootstrap : Head → LightHeader
  currentPath : Head → List Word
  packet : Vote → Update
  keyValid : Key → Bool
  verify : List Key → Word → Signature → Bool

def Profile.lane (p : Profile) := HeadBytes.packLane p.scope (number p.genesis)

def EnrolledKeys (p : Profile) (id : Nat) : Prop :=
  number ((p.roster id).root p.hash) = id ∧ ∀ i, p.keyValid ((p.roster id).keys i) = true

structure Current (p : Profile) (a : Head) (id : Nat) : Prop where
  lane : a.lane = p.lane
  anchor : number ((p.bootstrap a).beacon.root p.hash) = a.beacon
  slot : (p.bootstrap a).beacon.slot.toNat = a.slot
  header : (p.bootstrap a).checked p.hash
  keys : EnrolledKeys p id
  path : branch p.hash ((p.roster id).root p.hash) (p.currentPath a)
    current (p.bootstrap a).beacon.state = true

structure Signed (p : Profile) (lane id : Nat) (v : Vote) : Prop where
  scope : lane = p.lane
  bound : v.signature < 2^64
  root : number ((p.packet v).attested.beacon.root p.hash) = v.root
  keys : EnrolledKeys p id
  width : (p.packet v).bitmap.size = 64
  count : Quorum.count (Quorum.unpack (p.packet v).bitmap width) = v.count
  threshold : Quorum.quorum (Quorum.unpack (p.packet v).bitmap width) = true
  signature : p.verify (Quorum.participants (p.roster id).keys
    (Quorum.unpack (p.packet v).bitmap width))
    (message p.hash p.version p.genesis ((p.packet v).attested.beacon.root p.hash))
    (p.packet v).signature = true

structure Opens (p : Profile) (v : Vote) : Prop where
  attested : (p.packet v).attested.beacon.slot.toNat = v.attested
  root : number ((p.packet v).attested.beacon.root p.hash) = v.root
  finalized : (p.packet v).finalized.beacon.slot.toNat = v.finalized
  beacon : number ((p.packet v).finalized.beacon.root p.hash) = v.beacon
  block : number (p.packet v).finalized.execution.blockHash = v.block
  first : (p.packet v).attested.checked p.hash
  second : (p.packet v).finalized.checked p.hash
  finality : branch p.hash ((p.packet v).finalized.beacon.root p.hash)
    (p.packet v).finalityPath Ssz.finality (p.packet v).attested.beacon.state = true

structure Next (p : Profile) (v : Vote) (id : Nat) : Prop where
  keys : EnrolledKeys p id
  path : branch p.hash ((p.roster id).root p.hash) (p.packet v).nextPath
    nextCommittee (p.packet v).attested.beacon.state = true

def authority (p : Profile) : Authority :=
  ⟨Current p, Signed p, Opens p, Next p, p.clock⟩

variable {p q : Profile} {a b : Head} {id lane : Nat} {v : Vote}

/-! Checks on the decoded witnesses. A profile supplies bytes and primitive
operations. Its numeric indices are untrusted, including the roster index
used to select signing keys. -/

def checkKeys (p : Profile) (id : Nat) : Bool :=
  number ((p.roster id).root p.hash) == id &&
    (List.finRange 512).all fun i => p.keyValid ((p.roster id).keys i)

theorem enrolled_of_check (ok : checkKeys p id = true) : EnrolledKeys p id := by
  simp only [checkKeys, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨ok.1, fun i => ok.2 i (List.mem_finRange i)⟩

def checkCurrent (p : Profile) (a : Head) (id : Nat) : Bool :=
  let h := p.bootstrap a
  a.lane == p.lane && number (h.beacon.root p.hash) == a.beacon &&
    h.beacon.slot.toNat == a.slot && h.check p.hash &&
    checkKeys p id &&
    branch p.hash ((p.roster id).root p.hash) (p.currentPath a) current h.beacon.state

theorem current_of_check (ok : checkCurrent p a id = true) : Current p a id := by
  simp only [checkCurrent, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨scope, root⟩, slot⟩, header⟩, keys⟩, path⟩ := ok
  exact ⟨scope, root, slot, header, enrolled_of_check keys, path⟩

def checkNext (p : Profile) (v : Vote) (id : Nat) : Bool :=
  checkKeys p id && branch p.hash ((p.roster id).root p.hash) (p.packet v).nextPath
    nextCommittee (p.packet v).attested.beacon.state

theorem next_of_check (ok : checkNext p v id = true) : Next p v id := by
  unfold checkNext at ok
  obtain ⟨keys, path⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨enrolled_of_check keys, path⟩

/-- Use the selector's output for both the count and the aggregate.
The backend verifies the signing root computed from this packet. -/
def checkSignature (p : Profile) (lane id : Nat) (v : Vote) : Bool :=
  let u := p.packet v
  let root := u.attested.beacon.root p.hash
  (Quorum.select? (Array.ofFn (p.roster id).keys) u.bitmap).any fun ks =>
    lane == p.lane && decide (v.signature < 2^64) && number root == v.root &&
      checkKeys p id && ks.length == v.count &&
      p.verify ks (message p.hash p.version p.genesis root) u.signature

/-- Keep the selector abstract while transporting its array indices
back to the roster. No expansion of the 512 positions is needed. -/
private theorem selected_keys {α : Type} {keys : Quorum.Committee α}
    {wire : ByteArray} {ks : List α}
    (ok : Quorum.select? (Array.ofFn keys) wire = some ks) :
    ∃ hw : wire.size = 64, Quorum.quorum (Quorum.unpack wire hw) = true ∧
      ks = Quorum.participants keys (Quorum.unpack wire hw) := by
  obtain ⟨hk, hw, threshold, same⟩ := Quorum.select_exact.mp ok
  have roster : Quorum.roster (Array.ofFn keys) hk = keys := by
    funext i
    simp [Quorum.roster]
  rw [roster] at same
  exact ⟨hw, (Quorum.quorum_iff _).mpr threshold, same⟩

theorem signed_of_check (ok : checkSignature p lane id v = true) : Signed p lane id v := by
  simp only [checkSignature, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at ok
  obtain ⟨ks, selected, checks⟩ := ok
  obtain ⟨⟨⟨⟨⟨scope, bound⟩, root⟩, keys⟩, count⟩, signature⟩ := checks
  obtain ⟨hw, threshold, same⟩ := selected_keys selected
  rw [same, Quorum.participants_length] at count
  rw [same] at signature
  exact ⟨scope, bound, root, enrolled_of_check keys, hw, count, threshold, signature⟩

/-- Read the public fields back from the same two headers whose paths
are checked. In particular the block is the finalized execution hash. -/
def checkFinality (p : Profile) (v : Vote) : Bool :=
  let u := p.packet v
  u.attested.beacon.slot.toNat == v.attested &&
    number (u.attested.beacon.root p.hash) == v.root &&
    u.finalized.beacon.slot.toNat == v.finalized &&
    number (u.finalized.beacon.root p.hash) == v.beacon &&
    number u.finalized.execution.blockHash == v.block &&
    checkFinalized p.hash u.attested.beacon u.finalized u.finalityPath

theorem opens_of_check (att : (p.packet v).attested.check p.hash = true)
    (ok : checkFinality p v = true) : Opens p v := by
  simp only [checkFinality, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨slot, root⟩, fin⟩, beacon⟩, block⟩, proof⟩ := ok
  obtain ⟨header, path⟩ := checked_of_finalized proof
  exact ⟨slot, root, fin, beacon, block, att, header, path⟩

theorem Current.genesis (h : Current p a id) :
    HeadBytes.scope a = p.scope ∧ HeadBytes.genesisRoot a = number p.genesis :=
  HeadBytes.scope_roundtrip h.lane p.fits (HeadBytes.read_bound (by simp))

def mask (h : Signed p lane id v) := Quorum.unpack (p.packet v).bitmap h.width

theorem Signed.exact (h : Signed p lane id v) :
    Quorum.select? (Array.ofFn (p.roster id).keys) (p.packet v).bitmap =
      some (Quorum.participants (p.roster id).keys (mask h)) ∧
    (Quorum.participants (p.roster id).keys (mask h)).length = v.count ∧
    342 ≤ v.count ∧ v.count ≤ 512 := by
  have bound := (Quorum.quorum_iff _).mp h.threshold
  have same : Quorum.roster (Array.ofFn (p.roster id).keys) Array.size_ofFn =
      (p.roster id).keys := by
    funext i
    simp [Quorum.roster]
  refine ⟨Quorum.select_exact.mpr ⟨Array.size_ofFn,h.width,bound,?_⟩, ?_, ?_⟩
  · rw [same]; rfl
  · rw [Quorum.participants_length]; exact h.count
  · rw [← h.count]
    exact ⟨bound, Quorum.count_bound _⟩

theorem Opens.execution (h : Opens p v) :
    checkExecution p.hash ((p.packet v).attested.beacon.root p.hash)
      (p.packet v).finalized.execution.blockHash ((p.packet v).path p.hash) = true :=
  (fromHeaders_exact ..).mpr ⟨h.finality,h.second⟩

theorem Opens.block_path (h : Opens p v) :
    branch p.hash (p.packet v).finalized.execution.blockHash
      ((p.packet v).path p.hash).flatten attestedBlock
      ((p.packet v).attested.beacon.root p.hash) = true :=
  (execution_composed h.execution).2.2.2

/-- A position in the bootstrap or the rotating committee is certified
directly under its header. Paths are leaf-first. -/
structure RosterPath (p : Profile) (id root g : Nat) (path : List Word) : Prop where
  width : g < 2^54
  witnessed : ∃ anchor, number anchor = root ∧
    branch p.hash ((p.roster id).root p.hash) path g anchor = true

def Profile.bootPath (p : Profile) (a : Head) :=
  p.currentPath a ++ (p.bootstrap a).beacon.statePath p.hash

def Profile.handoffPath (p : Profile) (v : Vote) :=
  (p.packet v).nextPath ++ (p.packet v).attested.beacon.statePath p.hash

theorem Current.composed (h : Current p a id) :
    RosterPath p id a.beacon beaconCurrent (p.bootPath a) :=
  ⟨by decide, _, h.anchor, fulu_current h.path⟩

theorem Next.composed (h : Next p v id) (opened : Opens p v) :
    RosterPath p id v.root beaconNext (p.handoffPath v) :=
  ⟨by decide, _, opened.root, fulu_next h.path⟩

variable {g root : Nat} {path : List Word}

theorem RosterPath.selected (r : RosterPath p id root g path)
    (sig : Signed p lane id v) (key : Key)
    (included : key ∈ Quorum.participants (p.roster id).keys (mask sig)) :
    ∃ (i : Fin 512) (anchor : Word), number anchor = root ∧
      i ∈ Quorum.positions (mask sig) ∧ (p.roster id).keys i = key ∧
      branch p.hash (keyRoot p.hash key) ((p.roster id).keyPath p.hash i ++ path)
        (memberIndex g i) anchor = true := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp included
  obtain ⟨anchor, num, proof⟩ := r.witnessed
  exact ⟨i, anchor, num, hi, rfl, member_branch i r.width proof⟩

/-- Two paths at the same position may come from different witness families.
A failure of agreement gives an explicit pair input collision. -/
theorem RosterPath.binding {j : Nat} {other : List Word}
    (left : RosterPath p id root g path) (right : RosterPath q j root g other)
    (same : p.hash = q.hash) (i : Fin 512) :
    ((p.roster id).keys i = (q.roster j).keys i ∧ path = other ∧
      (p.roster id).keyPath p.hash i = (q.roster j).keyPath q.hash i) ∨
    (∃ c, findCollision p.hash g ((p.roster id).root p.hash)
      ((q.roster j).root p.hash) path other = some c) ∨
    (∃ c, findCollision p.hash (1024 + i.val)
      (keyRoot p.hash ((p.roster id).keys i)) (keyRoot p.hash ((q.roster j).keys i))
      ((p.roster id).keyPath p.hash i) ((q.roster j).keyPath p.hash i) = some c) ∨
    collide p.hash (keyChunks ((p.roster id).keys i), keyChunks ((q.roster j).keys i)) = true := by
  obtain ⟨a, ha, l⟩ := left.witnessed
  obtain ⟨b, hb, r⟩ := right.witnessed
  have e := number_injective (ha.trans hb.symm)
  subst b
  rw [← same] at r ⊢
  rcases Ssz.binding l r with ⟨eq, hp⟩ | ⟨c,hc⟩
  · have rightKey := key_branch p.hash (q.roster j) i
    rw [← eq] at rightKey
    rcases Ssz.binding (key_branch p.hash (p.roster id) i) rightKey with
      ⟨sameKey, samePath⟩ | ⟨c,hc⟩
    · by_cases h : keyChunks ((p.roster id).keys i) = keyChunks ((q.roster j).keys i)
      · exact .inl ⟨keyChunks_injective h, hp, samePath⟩
      · right; right; right
        simp only [collide, bne_iff_ne, Bool.and_eq_true, beq_iff_eq]
        exact ⟨h, sameKey⟩
    · exact .inr (.inr (.inl ⟨c,hc⟩))
  · exact .inr (.inl ⟨c,hc⟩)

/-- The external path, every ordered member and the aggregate key are
bound together. Each alternative names actual hash inputs in these two
witnesses. The aggregate field is committed even when it is not used as
a substitute for the selected participants. -/
theorem RosterPath.whole {j : Nat} {other : List Word}
    (left : RosterPath p id root g path) (right : RosterPath q j root g other)
    (same : p.hash = q.hash) :
    (p.roster id = q.roster j ∧ path = other) ∨
    (∃ c, findCollision p.hash g ((p.roster id).root p.hash)
      ((q.roster j).root p.hash) path other = some c) ∨
    (∃ i : Fin 512,
      (∃ c, findCollision p.hash (1024 + i.val)
        (keyRoot p.hash ((p.roster id).keys i)) (keyRoot p.hash ((q.roster j).keys i))
        ((p.roster id).keyPath p.hash i) ((q.roster j).keyPath p.hash i) = some c) ∨
      collide p.hash (keyChunks ((p.roster id).keys i), keyChunks ((q.roster j).keys i)) = true) ∨
    collide p.hash (keyChunks (p.roster id).aggregate, keyChunks (q.roster j).aggregate) = true := by
  by_cases members : ∀ i : Fin 512,
      (p.roster id).keys i = (q.roster j).keys i ∧ path = other ∧
      (p.roster id).keyPath p.hash i = (q.roster j).keyPath q.hash i
  · obtain ⟨_, outer, inner⟩ := members 0
    have first := funext fun i => (members i).1
    rw [← same] at inner
    have last : keyRoot p.hash (p.roster id).aggregate =
        keyRoot p.hash (q.roster j).aggregate := by
      simpa [Committee.keyPath] using congrArg List.getLast? inner
    by_cases ha : keyChunks (p.roster id).aggregate = keyChunks (q.roster j).aggregate
    · have agg := keyChunks_injective ha
      have eq : ∀ x y : Committee, x.keys = y.keys → x.aggregate = y.aggregate → x = y := by
        rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl
        rfl
      exact .inl ⟨eq _ _ first agg,outer⟩
    · right; right; right
      simp only [collide, bne_iff_ne, Bool.and_eq_true, beq_iff_eq]
      exact ⟨ha,last⟩
  · obtain ⟨i, ne⟩ := Classical.not_forall.mp members
    rcases (left.binding right same i).resolve_left ne with collision | localHit
    · exact .inr (.inl collision)
    · exact .inr (.inr (.inl ⟨i, localHit⟩))

/-- Bind an execution block to the signed root, even across two readers. -/
theorem Opens.binding {w : Vote}
    (x : Opens p v) (y : Opens q w) (same : p.hash = q.hash) (att : v.root = w.root) :
    (v.block = w.block ∧ ((p.packet v).path p.hash).flatten =
      ((q.packet w).path q.hash).flatten) ∨
    ∃ c, findCollision p.hash attestedBlock (p.packet v).finalized.execution.blockHash
      (q.packet w).finalized.execution.blockHash ((p.packet v).path p.hash).flatten
      ((q.packet w).path q.hash).flatten = some c := by
  have branchY := y.block_path
  have rootEq := number_injective (x.root.trans (att.trans y.root.symm))
  rw [← rootEq, ← same] at branchY
  rcases Ssz.binding x.block_path branchY with ⟨eq,hp⟩ | ⟨c,hc⟩
  · rw [← same, ← x.block, ← y.block, eq]
    exact .inl ⟨rfl,hp⟩
  · rw [← same]
    exact .inr ⟨c,hc⟩

/-- Exactly which signed committee supplied each vote. The second path in
a rotation must start at the first attested header, never at a root chosen
by the second committee. -/
def Authenticated (p : Profile) (lane root idx : Nat) (path : List Word) (v : Vote) : Prop :=
  ∃ id, RosterPath p id root idx path ∧ Signed p lane id v ∧ Opens p v

theorem step_paths (h : Step (authority p) a b) :
    ∃ v, b = a.install v ∧
      ((Ordered p.clock a a.slot (a.slot / 8192) v ∧
        Authenticated p a.lane a.beacon beaconCurrent (p.bootPath a) v) ∨
       ∃ u, Ordered p.clock a a.slot (a.slot / 8192) u ∧
         Authenticated p a.lane a.beacon beaconCurrent (p.bootPath a) u ∧
         Ordered p.clock a u.finalized (a.slot / 8192 + 1) v ∧
         Authenticated p a.lane u.root beaconNext (p.handoffPath u) v) := by
  cases h with
  | direct current order signed opened =>
    exact ⟨_, rfl, .inl ⟨order, _, Current.composed current, signed, opened⟩⟩
  | rotate current order signed opened next later successor leaf =>
    exact ⟨_, rfl, .inr ⟨_, order, ⟨_, Current.composed current, signed, opened⟩,
      later, _, Next.composed next opened, successor, leaf⟩⟩

/-- What the profile's checks stand for in the registry's terms.

`aggregate` is BLS aggregate-signature unforgeability for the enrolled
keys: a passing `verify` on the selected participants' keys means each of
them signed the computed message. It is discharged by the security of
BLS12-381 aggregate signatures and of the native blst primitive that
Mainnet.authenticate calls, never in Lean. `duty` attributes a signed root
to the participant's signing duty, which the BLS message does not contain;
it needs external evidence about the duty schedule. `roster` identifies the
registry's committee with the profile's keys. No instance exists in this
repository, so theorems taking an `Attribution` hold relative to it. -/
structure Attribution {c : Fork.Consensus} (r : Fork.Registry c) (p : Profile) where
  roster : ∀ {id}, EnrolledKeys p id → ∀ i, r.roster id i = number ((p.roster id).keys i)
  signedMessage : Key → Word → Prop
  aggregate : ∀ {id : Nat} {m : Quorum.Bitmap} {msg : Word} {sig : Signature},
    EnrolledKeys p id → Quorum.quorum m = true →
    p.verify (Quorum.participants (p.roster id).keys m) msg sig = true →
    ∀ key ∈ Quorum.participants (p.roster id).keys m, signedMessage key msg
  /-- Link the signed bytes to a registered participant's duty. This
  evidence is external because the BLS payload omits the duty slot. -/
  duty : ∀ {id v}, Signed p r.lane id v → ∀ key,
    signedMessage key (message p.hash p.version p.genesis ((p.packet v).attested.beacon.root p.hash)) →
    r.signedRoot v.signature (number key) (number ((p.packet v).attested.beacon.root p.hash))

variable {c : Fork.Consensus} {r : Fork.Registry c}

theorem aggregate (trust : Attribution r p) (h : Signed p r.lane id v) :
    ∃ m, Quorum.count m = v.count ∧
      Quorum.Signed (r.roster id) (r.signedRoot v.signature) m v.root := by
  refine ⟨mask h, h.count, ?_⟩
  intro k mem
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
  rw [trust.roster h.keys, ← h.root]
  exact trust.duty h _ (trust.aggregate h.keys h.threshold h.signature _
    (List.mem_map_of_mem hi))

/-- The three canonical projections below are independent semantic
facts about the receiver's chain. Require collision exclusion only for
the actual pair of opened paths. No assumption applies to arbitrary
digests, and an archive cannot manufacture a canonical projection. -/
def Reference (H : Hash) (root : Word) (idx : Nat)
    (leaf : Word) (path : List Word) (canonical : Word) : Prop :=
  ∃ other, branch H canonical other idx root = true ∧
    findCollision H idx leaf canonical path other = none

theorem Reference.identifies {H : Hash} {anchor x y : Word}
    {idx : Nat} {siblings : List Word}
    (ref : Reference H anchor idx x siblings y)
    (accepted : branch H x siblings idx anchor = true) : x = y := by
  obtain ⟨other, checked, no⟩ := ref
  rcases Ssz.binding accepted checked with ⟨eq,_⟩ | ⟨_, hit⟩
  · exact eq
  · rw [no] at hit
    contradiction

def slotPath (H : Hash) (h : Header) := siblings H h.fields 3 0

theorem slot_branch (H : Hash) (h : Header) :
    branch H (chunk h.slot) (slotPath H h) 8 (h.root H) = true :=
  tree_branch H h.fields 3 0 (by decide) (by decide)

def point (H : Hash) (fin : Header) (blockHash : Word) : Fork.Point :=
  ⟨fin.slot.toNat, number (fin.root H), number blockHash⟩

/-- Identify the finalized beacon, its slot and the execution hash.
A beacon slot and an execution height play different roles. -/
structure Readback (p : Profile) (v : Vote) (fin : Header) (blockHash : Word) : Prop where
  beacon : Reference p.hash ((p.packet v).attested.beacon.root p.hash) attestedFinal
    ((p.packet v).finalized.beacon.root p.hash)
    ((p.packet v).finalityPath ++ (p.packet v).attested.beacon.statePath p.hash) (fin.root p.hash)
  slot : findCollision p.hash 8 (chunk (p.packet v).finalized.beacon.slot) (chunk fin.slot)
    (slotPath p.hash (p.packet v).finalized.beacon) (slotPath p.hash fin) = none
  block : Reference p.hash ((p.packet v).attested.beacon.root p.hash) attestedBlock
    (p.packet v).finalized.execution.blockHash ((p.packet v).path p.hash).flatten blockHash

theorem Readback.exact {fin : Header} {blockHash : Word} (ref : Readback p v fin blockHash)
    (checked : Opens p v) : Fork.opened v = point p.hash fin blockHash := by
  have beacon := ref.beacon.identifies (execution_composed checked.execution).1
  have slot : Reference p.hash ((p.packet v).finalized.beacon.root p.hash) 8
      (chunk (p.packet v).finalized.beacon.slot)
      (slotPath p.hash (p.packet v).finalized.beacon) (chunk fin.slot) :=
    ⟨slotPath p.hash fin, by rw [beacon]; exact slot_branch p.hash fin, ref.slot⟩
  have eq := chunk_injective (slot.identifies (slot_branch p.hash _))
  unfold Fork.opened point
  rw [← checked.finalized, ← checked.beacon, ← checked.block,
    beacon, eq, ref.block.identifies checked.block_path]

/-- A valid header's finality field needs an independent Casper
interpretation. The sync signatures alone cannot supply those links.
The reference paths are restricted to this receiver and packet family.
`finalized` is that interpretation: a header the committee validly signed
opens a point the consensus settled. It rests on `Fork.Consensus` and
the sync committee assumption, and no instance exists here. -/
structure Projection (r : Fork.Registry c) (p : Profile) : Prop where
  active : ∀ {h id}, h.lane = r.lane → Current p h id →
    ∃ expected, r.active (Fork.point h) = number expected ∧
      Reference p.hash ((p.bootstrap h).beacon.root p.hash) beaconCurrent
        ((p.roster id).root p.hash) (p.bootPath h) expected
  finalized : ∀ {id v}, r.validHeader id v.signature v.root → Opens p v →
    v.finalized / 8192 = v.signature / 8192 →
    ∃ fin blockHash, Readback p v fin blockHash ∧
      Fork.Settled c (point p.hash fin blockHash) ∧ r.active (point p.hash fin blockHash) = id
  registered : ∀ {id v successor}, r.validHeader id v.signature v.root → Opens p v →
    Next p v successor → ∃ expected,
      r.registered (v.signature / 8192 + 1) (number expected) ∧
      Reference p.hash ((p.packet v).attested.beacon.root p.hash) beaconNext
        ((p.roster successor).root p.hash) (p.handoffPath v) expected

theorem checks (trust : Attribution r p) (projection : Projection r p) :
    Fork.Checks r (authority p) where
  current := by
    intro h id lane current
    change Current p h id at current
    obtain ⟨_, active, ref⟩ := projection.active lane current
    rw [active, ← ref.identifies (fulu_current current.path), current.keys.1]
  aggregate := fun h => aggregate trust h
  branch := by
    intro id v valid opened period
    obtain ⟨_, _, ref, settled, same⟩ := projection.finalized valid opened period
    rw [ref.exact opened]
    exact ⟨settled,same⟩
  next := by
    intro id v successor valid opened rotates
    change Next p v successor at rotates
    obtain ⟨_, registered, ref⟩ := projection.registered valid opened rotates
    rw [← ref.identifies (fulu_next rotates.path), rotates.keys.1] at registered
    exact registered

theorem chain_enrolled (trust : Attribution r p) (projection : Projection r p)
    (start : Fork.Enrolled r a) (steps : Chain (authority p) a b) :
    Fork.Enrolled r b :=
  Fork.chain_enrolled (checks trust projection) start steps

/-- Two independently supplied packet families can have different
observations, anchors and witnesses. Only a common registry, consensus
assumptions and final slot are needed for the resulting point to agree. -/
theorem chains_agree_given_attribution {a' b' : Head} (left : Fork.Enrolled r a) (right : Fork.Enrolled r a')
    (first : Chain (authority p) a b) (second : Chain (authority q) a' b')
    (tp : Attribution r p) (tq : Attribution r q)
    (sp : Projection r p) (sq : Projection r q) (same : b.slot = b'.slot) :
    b.lane = b'.lane ∧ b.beacon = b'.beacon ∧ b.block = b'.block :=
  Fork.chains_agree_given_checks left right (checks tp sp) (checks tq sq) first second same

end Dreggference.Finality.Fulu
