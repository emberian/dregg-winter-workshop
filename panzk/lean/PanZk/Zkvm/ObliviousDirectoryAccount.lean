-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Digest50
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import Dsig.Compiler.SlabKeccak
import Dsig.Compiler.FutamuraSlabEmit
import Dsig.Spine.StatelessGapAndClockWheel
import Dsig.Prelude.CountingGame
import Dsig.Prelude.ProbabilisticRelationalHoare
import PanZk.Zkvm.SolanaSquaredL2

/-!
# An account that is a directory of names

The state of the account, what its commitment is of, and the only steps from one state to the next. Rust:
`panzk_zkvm::solana_squared::oblivious_directory_account`.

* `directoryStep_preserves_inv`: the gaps between the registered keys divide the domain, a key has one record,
  and the leases that run out are those of the global handles.
* `lastProof_universal_kt_auditor_no_split_view`: two readers who hold the account of one ledger state have the
  same roots, queue, evaluation key and counters, or the two preimages they hashed collide under `TurboSHAKE256`.
* `forced_registration_uncensorable_within_window`: neither the clock nor a batch comes to the slot in which a queued
  registration is due. So once the account is at that slot, however it got there, the registration was taken from the
  queue before it, and was registered or has a receipt that says why not.

An item of the queue is committed to with its owner, its record and the digest of the payload that has its proof
(`forcedQueueHead_binds`). With the key alone, one queue could be opened with two proofs, a good and a bad one.
A fixed verifier checks registration certificates and signatures over the full replacement record.
-/

namespace PanZk.Zkvm.ObliviousDirectoryAccount

open Dsig
open Dsig.Compiler.SlabKeccak (le8)
open Dsig.Compiler.FutamuraSlabEmit (turboShake12)
open Dsig.Spine.StatelessGapAndClockWheel (GapLeaf PartitionsDomain InSomeGap)
open Dsig.Prelude.CountingGame (qsum natAbsDiff natAbsDiff_self)
open Dsig.Prelude.ProbabilisticRelationalHoare (Dist)
open PanZk.Zkvm.SolanaSquared (VkAccount L2State get)

set_option autoImplicit false
set_option exponentiation.threshold 512

/-! ## 1. 4-Mode `NameLocator`, `PrincipalPin`, and Sorted-Gap Partition + Merge Algebra -/

/-- Open-domain upper sentinel `2^400 - 1` for 400-bit `Digest50` directory keys. -/
def maxKey400 : Nat := 2 ^ 400 - 1

theorem maxKey400_pos : 0 < maxKey400 := by
  unfold maxKey400
  have h : 1 < 2 ^ 400 := Nat.one_lt_two_pow (by decide)
  omega

/-- The four orthogonal SDSI / PKI modes in one oblivious directory. -/
inductive NameMode where
  | scopedSecret
  | scopedPublic
  | globalHandle
  | webAttested
  deriving DecidableEq, Repr

/-- Typed 4-mode `NameLocator` separating 0-committee high-entropy / SDSI capabilities from
TOPRF-metered public handles and `pqtlsn`-attested web identities. -/
inductive NameLocator where
  | scopedSecret (salt256 : BitVec 256) (path : List UInt8)
  | scopedPublic (ownerRoot : BitVec 256) (path : List UInt8)
  | globalHandle (handle : List UInt8)
  | webAttested (origin : List UInt8) (handle : List UInt8)
  deriving DecidableEq, Repr

namespace NameMode

/-- Only pseudonymous `GlobalHandle` leases expire on the hierarchical clock wheel;
`ScopedSecret`, `ScopedPublic`, and `WebAttested` records persist across wheel sweeps. -/
def expiresOnWheel : NameMode → Bool
  | .globalHandle => true
  | .scopedSecret => false
  | .scopedPublic => false
  | .webAttested  => false

/-- Low-entropy public handles and web handles derive keys through the `(t, N)` lattice TOPRF;
secret-salted and owner-rooted SDSI paths require `0` committee seats. -/
def requiresToprf : NameMode → Bool
  | .scopedSecret => false
  | .scopedPublic => false
  | .globalHandle => true
  | .webAttested  => true

def toByte : NameMode → UInt8
  | .scopedSecret => 0
  | .scopedPublic => 1
  | .globalHandle => 2
  | .webAttested  => 3

theorem toByte_inj {a b : NameMode} (h : a.toByte = b.toByte) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

end NameMode

namespace NameLocator

def mode : NameLocator → NameMode
  | .scopedSecret _ _ => .scopedSecret
  | .scopedPublic _ _ => .scopedPublic
  | .globalHandle _   => .globalHandle
  | .webAttested _ _  => .webAttested

def requiresToprf (loc : NameLocator) : Bool := loc.mode.requiresToprf

end NameLocator

/-- The full Authmesh principal commitment prefix. -/
abbrev PrincipalPin := BitVec 256

/-! ### Constructive Sorted-Key Chain & Gap Split / Merge Partition Proofs -/

/-- Build adjacent gap intervals `[⟨lo, k₁⟩, ⟨k₁, k₂⟩, ..., ⟨kₘ, MAX⟩]` from strictly sorted keys. -/
def gapsFrom (lo MAX : Nat) : List Nat → List GapLeaf
  | [] => [⟨lo, MAX⟩]
  | k :: ks => ⟨lo, k⟩ :: gapsFrom k MAX ks

/-- Canonical sorted-gap leaf list over `(0, MAX)` induced by sorted registered keys `keys`. -/
def gapsOfKeys (MAX : Nat) (keys : List Nat) : List GapLeaf :=
  gapsFrom 0 MAX keys

/-- Strictly increasing open-domain key list `0 < k₁ < k₂ < ... < kₘ < MAX`. -/
def ChainInBounds (lo MAX : Nat) : List Nat → Prop
  | [] => lo < MAX
  | k :: ks => lo < k ∧ ChainInBounds k MAX ks

/-- Open-domain sorted key invariant over `(0, MAX)`. -/
def SortedKeySet (MAX : Nat) (keys : List Nat) : Prop :=
  ChainInBounds 0 MAX keys

theorem chainInBounds_bounds {lo MAX : Nat} {keys : List Nat}
    (h : ChainInBounds lo MAX keys) :
    lo < MAX ∧ ∀ x ∈ keys, lo < x ∧ x < MAX := by
  induction keys generalizing lo with
  | nil =>
    exact ⟨h, fun _ hx => nomatch hx⟩
  | cons k ks ih =>
    obtain ⟨hlk, hrest⟩ := h
    obtain ⟨hkM, hmem⟩ := ih hrest
    refine ⟨Nat.lt_trans hlk hkM, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact ⟨hlk, hkM⟩
    · obtain ⟨hkx, hxM⟩ := hmem x hxs
      exact ⟨Nat.lt_trans hlk hkx, hxM⟩

theorem chainInBounds_nodup {lo MAX : Nat} {keys : List Nat}
    (h : ChainInBounds lo MAX keys) : keys.Nodup := by
  induction keys generalizing lo with
  | nil => exact List.Pairwise.nil
  | cons k ks ih =>
    obtain ⟨_, hrest⟩ := h
    obtain ⟨_, hmem⟩ := chainInBounds_bounds hrest
    exact List.nodup_cons.mpr ⟨fun hk => Nat.lt_irrefl k (hmem k hk).1, ih hrest⟩

private theorem gapsFrom_validBounds {lo MAX : Nat} {keys : List Nat}
    (h : ChainInBounds lo MAX keys) :
    ∀ g ∈ gapsFrom lo MAX keys, lo ≤ g.lo ∧ g.lo < g.hi ∧ g.hi ≤ MAX := by
  induction keys generalizing lo with
  | nil =>
    intro g hg
    simp only [gapsFrom, List.mem_singleton] at hg
    subst hg
    exact ⟨Nat.le_refl lo, h, Nat.le_refl MAX⟩
  | cons k ks ih =>
    obtain ⟨hlk, hrest⟩ := h
    obtain ⟨hkM, _⟩ := chainInBounds_bounds hrest
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hgs
    · exact ⟨Nat.le_refl lo, hlk, Nat.le_of_lt hkM⟩
    · obtain ⟨h1, h2, h3⟩ := ih hrest g hgs
      exact ⟨Nat.le_trans (Nat.le_of_lt hlk) h1, h2, h3⟩

private theorem gapsFrom_pairwiseDisjoint {lo MAX : Nat} {keys : List Nat}
    (h : ChainInBounds lo MAX keys) :
    ∀ (i j : Nat) (hi : i < (gapsFrom lo MAX keys).length)
      (hj : j < (gapsFrom lo MAX keys).length),
      i < j → (gapsFrom lo MAX keys)[i].hi ≤ (gapsFrom lo MAX keys)[j].lo := by
  induction keys generalizing lo with
  | nil =>
    intro i j hi hj hij
    simp only [gapsFrom, List.length_singleton] at hi hj
    omega
  | cons k ks ih =>
    obtain ⟨_, hrest⟩ := h
    intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < (gapsFrom k MAX ks).length := by
          simp only [gapsFrom, List.length_cons] at hj; omega
        have hmem := List.getElem_mem hj'
        have hb := gapsFrom_validBounds hrest _ hmem
        simpa [gapsFrom] using hb.1
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hi' : i' < (gapsFrom k MAX ks).length := by
          simp only [gapsFrom, List.length_cons] at hi; omega
        have hj' : j' < (gapsFrom k MAX ks).length := by
          simp only [gapsFrom, List.length_cons] at hj; omega
        exact ih hrest i' j' hi' hj' (by omega)

private theorem gapsFrom_lo_iff {lo MAX : Nat} {keys : List Nat}
    (h : ChainInBounds lo MAX keys) (x : Nat) :
    (∃ g ∈ gapsFrom lo MAX keys, g.lo = x) ↔ (x = lo ∨ x ∈ keys) := by
  induction keys generalizing lo with
  | nil =>
    simp [gapsFrom, eq_comm]
  | cons k ks ih =>
    obtain ⟨_, hrest⟩ := h
    simp only [gapsFrom, List.mem_cons, exists_eq_or_imp, ih hrest]
    constructor
    · rintro (hxl | rfl | hxk)
      · exact .inl hxl.symm
      · exact .inr (.inl rfl)
      · exact .inr (.inr hxk)
    · rintro (rfl | rfl | hxk)
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr hxk)

private theorem gapsFrom_covers {lo MAX : Nat} {keys : List Nat}
    (h : ChainInBounds lo MAX keys) (x : Nat) (hlo : lo < x) (hhi : x < MAX) :
    x ∈ keys ∨ ∃ g ∈ gapsFrom lo MAX keys, g.lo < x ∧ x < g.hi := by
  induction keys generalizing lo with
  | nil =>
    exact .inr ⟨⟨lo, MAX⟩, List.mem_cons_self, hlo, hhi⟩
  | cons k ks ih =>
    obtain ⟨_, hrest⟩ := h
    by_cases hxk : x < k
    · exact .inr ⟨⟨lo, k⟩, List.mem_cons_self, hlo, hxk⟩
    · by_cases heq : x = k
      · subst heq; exact .inl List.mem_cons_self
      · rcases ih hrest (by omega) with hmem | ⟨g, hg, h1, h2⟩
        · exact .inl (List.mem_cons_of_mem _ hmem)
        · exact .inr ⟨g, List.mem_cons_of_mem _ hg, h1, h2⟩

/-- Every `SortedKeySet` induces an exact `PartitionsDomain` over `(0, MAX)`. -/
theorem gapsOfKeys_partitions {MAX : Nat} {keys : List Nat}
    (hS : SortedKeySet MAX keys) :
    PartitionsDomain MAX (gapsOfKeys MAX keys) keys where
  validBounds := fun g hg =>
    let ⟨_, h1, h2⟩ := gapsFrom_validBounds hS g hg
    ⟨h1, h2⟩
  pairwiseDisjoint := by
    intro i j hi hj hne
    by_cases hij : i < j
    · exact .inl (gapsFrom_pairwiseDisjoint hS i j hi hj hij)
    · exact .inr (gapsFrom_pairwiseDisjoint hS j i hj hi (by omega))
  spentIffLo := by
    intro x
    obtain ⟨_, hmem⟩ := chainInBounds_bounds hS
    rw [gapsOfKeys, gapsFrom_lo_iff hS]
    constructor
    · intro hx
      obtain ⟨hx0, hxM⟩ := hmem x hx
      exact ⟨hx0, hxM, .inr hx⟩
    · rintro ⟨hx0, _, rfl | hx⟩
      · omega
      · exact hx
  coversDomain := fun x hx0 hxM => gapsFrom_covers hS x hx0 hxM

/-- Insert `k` into a strictly sorted key list (`Register` gap split). -/
def insertSortedKey (k : Nat) : List Nat → List Nat
  | [] => [k]
  | x :: xs => if k < x then k :: x :: xs else if k = x then x :: xs else x :: insertSortedKey k xs

theorem mem_insertSortedKey (k y : Nat) :
    ∀ keys : List Nat, y ∈ insertSortedKey k keys ↔ y = k ∨ y ∈ keys
  | [] => by simp [insertSortedKey]
  | x :: xs => by
    unfold insertSortedKey
    by_cases hlt : k < x
    · simp [hlt]
    · by_cases heq : k = x
      · subst heq
        simp only [hlt, ↓reduceIte, List.mem_cons]
        constructor
        · rintro (rfl | h); exact .inl rfl; exact .inr (.inr h)
        · rintro (rfl | rfl | h); exact .inl rfl; exact .inl rfl; exact .inr h
      · simp only [hlt, heq, ↓reduceIte, List.mem_cons, mem_insertSortedKey k y xs]
        constructor
        · rintro (rfl | rfl | h)
          · exact .inr (.inl rfl)
          · exact .inl rfl
          · exact .inr (.inr h)
        · rintro (rfl | rfl | h)
          · exact .inr (.inl rfl)
          · exact .inl rfl
          · exact .inr (.inr h)

theorem insertSortedKey_chain {lo MAX k : Nat} {keys : List Nat}
    (h : ChainInBounds lo MAX keys) (hlo : lo < k) (hhi : k < MAX) (hnot : k ∉ keys) :
    ChainInBounds lo MAX (insertSortedKey k keys) := by
  induction keys generalizing lo with
  | nil =>
    exact ⟨hlo, hhi⟩
  | cons x xs ih =>
    obtain ⟨hlx, hrest⟩ := h
    unfold insertSortedKey
    by_cases hkx : k < x
    · simp only [hkx, ↓reduceIte]
      exact ⟨hlo, hkx, hrest⟩
    · have hne : k ≠ x := fun e => hnot (e ▸ List.mem_cons_self)
      have hxk : x < k := by omega
      have hnot' : k ∉ xs := fun m => hnot (List.mem_cons_of_mem _ m)
      simp only [hkx, hne, ↓reduceIte]
      exact ⟨hlx, ih hrest hxk hnot'⟩

/-- Remove `k` from a strictly sorted key list (`AdvanceClockWheel` gap merge). -/
def removeSortedKeys (pred : Nat → Bool) : List Nat → List Nat
  | [] => []
  | x :: xs => if pred x then removeSortedKeys pred xs else x :: removeSortedKeys pred xs

theorem mem_removeSortedKeys (pred : Nat → Bool) (y : Nat) :
    ∀ keys : List Nat, y ∈ removeSortedKeys pred keys ↔ y ∈ keys ∧ pred y = false
  | [] => by simp [removeSortedKeys]
  | x :: xs => by
    unfold removeSortedKeys
    cases hp : pred x with
    | true =>
      simp only [↓reduceIte, mem_removeSortedKeys pred y xs, List.mem_cons]
      constructor
      · rintro ⟨hm, hpy⟩; exact ⟨.inr hm, hpy⟩
      · rintro ⟨rfl | hm, hpy⟩
        · rw [hp] at hpy; cases hpy
        · exact ⟨hm, hpy⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_removeSortedKeys pred y xs]
      constructor
      · rintro (rfl | ⟨hm, hpy⟩)
        · exact ⟨.inl rfl, hp⟩
        · exact ⟨.inr hm, hpy⟩
      · rintro ⟨rfl | hm, hpy⟩
        · exact .inl rfl
        · exact .inr ⟨hm, hpy⟩

theorem removeSortedKeys_chain (pred : Nat → Bool) {lo MAX : Nat} {keys : List Nat}
    (h : ChainInBounds lo MAX keys) :
    ChainInBounds lo MAX (removeSortedKeys pred keys) := by
  induction keys generalizing lo with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨hlx, hrest⟩ := h
    unfold removeSortedKeys
    cases hp : pred x with
    | true =>
      simp only [↓reduceIte]
      have ih' := ih hrest
      clear ih
      have liftLo : ∀ {a b : Nat} {ys : List Nat}, a < b → ChainInBounds b MAX ys → ChainInBounds a MAX ys := by
        intro a b ys hab hc
        cases ys with
        | nil => exact Nat.lt_trans hab hc
        | cons y ys' => exact ⟨Nat.lt_trans hab hc.1, hc.2⟩
      exact liftLo hlx ih'
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hlx, ih hrest⟩

/-! ## The state and its steps -/

/-- Domain tag `"DRGDIR/STATE/v3"` (15 ASCII bytes). -/
def dirStateTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x44, 0x49, 0x52, 0x2F, 0x53, 0x54, 0x41, 0x54, 0x45, 0x2F, 0x76, 0x33]

/-- Domain tag `"DRGDIR/QUEUE/v3"` (15 ASCII bytes). -/
def dirQueueTag : List UInt8 :=
  "DRGDIR/QUEUE/v3".toUTF8.data.toList

/-- Domain tag `"DRGDIR/REC/v3"` (13 ASCII bytes). -/
def dirRecTag : List UInt8 :=
  "DRGDIR/REC/v3".toUTF8.data.toList

/-- Domain tag `"DRGDIR/FORCE/v3"` (15 ASCII bytes). -/
def dirForceTag : List UInt8 :=
  "DRGDIR/FORCE/v3".toUTF8.data.toList

/-- Sealed directory record leaf stored in `ObliviousDirectoryAccount`. -/
structure DirEntry where
  nameKey : Digest50
  mode : NameMode
  recordSeq : Nat
  ownerPin : PrincipalPin
  aeadCtDigest : BitVec 256
  blobDigest : BitVec 256
  leaseExpiry : Nat
  deriving DecidableEq, Repr

/-- Scheduled lease expiry item in the directory's clock wheel (for `GlobalHandle` entries). -/
structure LeaseWheelEntry where
  expirySlot : Nat
  nameKey : Digest50
  deriving DecidableEq, Repr

/-- L1 `ENQUEUE` / `FOCIL` forced-inclusion registration request. -/
structure ForcedRegItem where
  enqueuedSlot : Nat
  nameKey : Digest50
  mode : NameMode
  ownerPin : PrincipalPin
  aeadCtDigest : BitVec 256
  blobDigest : BitVec 256
  leaseExpiry : Nat
  feeNullifier : BitVec 256
  /-- What L1's entry commits to: the digest of the payload that has the proof. -/
  payloadDigest : BitVec 256
  deriving DecidableEq, Repr

/-- Circuit-checked deterministic refusal causes when draining an invalid or colliding forced item. -/
inductive ForcedRefusalReason where
  | invalidZeroRevealProof
  | keyOutOfOpenDomain
  | keyAlreadyRegistered
  | duplicateFeeNullifier
  | expiredLeaseAtArrival
  deriving DecidableEq, Repr

/-- Auditable refusal receipt emitted when a forced-queue item cannot register. -/
structure ForcedRefusalReceipt where
  enqueuedSlot : Nat
  settledSlot : Nat
  nameKey : Digest50
  feeNullifier : BitVec 256
  reason : ForcedRefusalReason
  deriving DecidableEq, Repr

def bitVec256ToLeBytes (v : BitVec 256) : List UInt8 :=
  (List.range 32).map fun k => UInt8.ofNat ((v.toNat / 2 ^ (8 * k)) % 256)

/-- 1-block `TurboShake12` internal node hash (`DOMAIN_NODE = 0x1B`) matching `DirectoryIndex` and `SparseTree400`. -/
def hashNode400 (l r : Digest50) : Digest50 :=
  turboShake12 0x1B (l.toLeBytes ++ r.toLeBytes)

/-- 1-block `TurboShake12` gap leaf hash (`DOMAIN_LEAF = 0x1A`) matching `SortedGapTree` and `DirectoryIndex`. -/
def gapLeafHash (g : GapLeaf) : Digest50 :=
  turboShake12 0x1A (Digest50.toLeBytes (BitVec.ofNat 400 g.lo) ++ Digest50.toLeBytes (BitVec.ofNat 400 g.hi))

/-- Empty gap leaf hash (`GapLeaf::EMPTY.hash()`). -/
def emptyGapLeafHash : Digest50 := gapLeafHash ⟨0, 0⟩

def zeroHash400 (emptyLeaf : Digest50) : Nat → Digest50
  | 0 => emptyLeaf
  | d + 1 => let z := zeroHash400 emptyLeaf d; hashNode400 z z

def sparseNode400 (emptyLeaf : Digest50) : Nat → List (Nat × Digest50) → Digest50
  | 0, [] => emptyLeaf
  | 0, (_, h) :: _ => h
  | d + 1, [] => zeroHash400 emptyLeaf (d + 1)
  | d + 1, xs =>
    let half := 2 ^ d
    let left := xs.filter (fun p => p.1 < half)
    let right := (xs.filter (fun p => half ≤ p.1)).map (fun p => (p.1 - half, p.2))
    hashNode400 (sparseNode400 emptyLeaf d left) (sparseNode400 emptyLeaf d right)

def merkleRoot32 (emptyLeaf : Digest50) (leaves : List Digest50) : Digest50 :=
  sparseNode400 emptyLeaf 32 (leaves.zipIdx.map fun (h, i) => (i, h))

/-- Replay sorted-gap insertions in registration order `k₁, k₂, ...`, yielding the slot-indexed
`GapLeaf` array `[slot 0, slot 1, ..., slot N]` matching `SortedGapTree::apply_batch`. -/
def gapLeavesOfOrder (keys : List Nat) : List GapLeaf :=
  keys.foldl (fun leaves k =>
    match leaves.findIdx? (fun g => decide (g.lo < k ∧ k < g.hi)) with
    | none => leaves
    | some idx =>
      let g := leaves.getD idx ⟨0, 0⟩
      (leaves.set idx ⟨g.lo, k⟩) ++ [⟨k, g.hi⟩]) [⟨0, maxKey400⟩]

/-- Depth-32 `SortedGapTree` Merkle root over slot-indexed gap leaves. -/
def computeGapRoot (leaves : List GapLeaf) : Digest50 :=
  merkleRoot32 emptyGapLeafHash (leaves.map gapLeafHash)

/-- Canonical 50-byte record leaf for `DRGDIR/STATE/v3::record_root` (`176 B`, 2 blocks). -/
def dirEntryLeaf (e : DirEntry) : Digest50 :=
  turboShake12 0x1F
    (dirRecTag ++ e.nameKey.toLeBytes ++ [e.mode.toByte] ++
      le8 (BitVec.ofNat 64 e.recordSeq) ++ bitVec256ToLeBytes e.ownerPin ++
      bitVec256ToLeBytes e.aeadCtDigest ++ bitVec256ToLeBytes e.blobDigest ++
      le8 (BitVec.ofNat 64 e.leaseExpiry))

/-- Depth-32 record Merkle root over active `DirEntry` records (slot `0` empty, slot `i+1` = `entries.reverse[i]`). -/
def computeRecordRoot (entries : List DirEntry) : Digest50 :=
  merkleRoot32 Digest50.zero (Digest50.zero :: entries.reverse.map dirEntryLeaf)

/-- Constant zero: global-handle expiry is checked at read and update time against `currentSlot`. -/
def leaseWheelCommit (_ : List LeaseWheelEntry) : Digest50 :=
  Digest50.zero

/-- What a queue leaf hashes (`242 B`, 2 blocks): all that decides what the item does. -/
def forcedItemPreimage (item : ForcedRegItem) : List UInt8 :=
  dirForceTag ++ le8 (BitVec.ofNat 64 item.enqueuedSlot) ++
    item.nameKey.toLeBytes ++ [item.mode.toByte] ++ bitVec256ToLeBytes item.feeNullifier ++
    bitVec256ToLeBytes item.ownerPin ++ bitVec256ToLeBytes item.aeadCtDigest ++
    bitVec256ToLeBytes item.blobDigest ++ le8 (BitVec.ofNat 64 item.leaseExpiry) ++
    bitVec256ToLeBytes item.payloadDigest

/-- Depth-32 indexed forced-queue commitment (`0` when empty, else `"DRGDIR/QUEUE/v3"` over root, head, tail, oldest slot). -/
def forcedQueueHead (headIdx : Nat) : List ForcedRegItem → Digest50
  | [] => Digest50.zero
  | item0 :: rest =>
    let q := item0 :: rest
    let treeRoot := sparseNode400 Digest50.zero 32
      (q.zipIdx.map fun (it, i) => (headIdx + i, turboShake12 0x1F (forcedItemPreimage it)))
    turboShake12 0x1F
      (dirQueueTag ++ treeRoot.toLeBytes ++ le8 (BitVec.ofNat 64 headIdx) ++
        le8 (BitVec.ofNat 64 (headIdx + q.length)) ++ le8 (BitVec.ofNat 64 item0.enqueuedSlot))

theorem bitVec256ToLeBytes_length (v : BitVec 256) : (bitVec256ToLeBytes v).length = 32 := by
  simp [bitVec256ToLeBytes]

/-- Two queue items with the same leaf hash have the same payload, owner and name key, or their preimages collide. -/
theorem forcedQueueHead_binds {a b : ForcedRegItem}
    (h : turboShake12 0x1F (forcedItemPreimage a) = turboShake12 0x1F (forcedItemPreimage b)) :
    (bitVec256ToLeBytes a.payloadDigest = bitVec256ToLeBytes b.payloadDigest ∧
      bitVec256ToLeBytes a.ownerPin = bitVec256ToLeBytes b.ownerPin ∧
      a.nameKey = b.nameKey) ∨
    (∃ c : Digest50.Collision (turboShake12 0x1F),
      c.x = forcedItemPreimage a ∧ c.y = forcedItemPreimage b) := by
  by_cases hPre : forcedItemPreimage a = forcedItemPreimage b
  · refine .inl ?_
    unfold forcedItemPreimage at hPre
    obtain ⟨r, hPay⟩ := List.append_inj' hPre (by simp [bitVec256ToLeBytes_length])
    obtain ⟨r, _⟩ := List.append_inj' r (by simp [le8])
    obtain ⟨r, _⟩ := List.append_inj' r (by simp [bitVec256ToLeBytes_length])
    obtain ⟨r, _⟩ := List.append_inj' r (by simp [bitVec256ToLeBytes_length])
    obtain ⟨r, hOwn⟩ := List.append_inj' r (by simp [bitVec256ToLeBytes_length])
    obtain ⟨r, _⟩ := List.append_inj' r (by simp [bitVec256ToLeBytes_length])
    obtain ⟨r, _⟩ := List.append_inj' r (by simp)
    obtain ⟨_, hKey⟩ := List.append_inj' r (by simp)
    exact ⟨hPay, hOwn, Digest50.toLeBytes_inj hKey⟩
  · exact .inr ⟨⟨_, _, hPre, h⟩, rfl, rfl⟩

/-- First-class `ObliviousDirectoryAccount` state (`VkAccount` backing witness). -/
structure DirState where
  gapRoot : Digest50
  recordRoot : Digest50
  leaseWheel : List LeaseWheelEntry
  forcedQueue : List ForcedRegItem
  toprfKeyCommit : Digest50
  epoch : BitVec 64
  batchSeq : BitVec 64
  forceWindow : BitVec 64
  currentSlot : BitVec 64
  sortedKeys : List Nat
  entries : List DirEntry
  spentNullifiers : List (BitVec 256)
  refusalReceipts : List ForcedRefusalReceipt
  queueHeadIdx : Nat := 0
  deriving DecidableEq, Repr

/-- 256-level `TurboShake12` sparse Merkle node hash (`HashSpongeKind::TurboShake12.hash64`). -/
def hashNf256 (l r : BitVec 256) : BitVec 256 :=
  (turboShake12 0x1F (bitVec256ToLeBytes l ++ bitVec256ToLeBytes r)).setWidth 256

def emptyNf256 : Nat → BitVec 256
  | 0 => 0#256
  | d + 1 => let z := emptyNf256 d; hashNf256 z z

def sparseNf256 : Nat → List (BitVec 256) → BitVec 256
  | 0, [] => 0#256
  | 0, _ :: _ => 1#256
  | d + 1, [] => emptyNf256 (d + 1)
  | d + 1, xs =>
    let left := xs.filter (fun k => !k.getLsbD d)
    let right := xs.filter (fun k => k.getLsbD d)
    hashNf256 (sparseNf256 d left) (sparseNf256 d right)

/-- 256-level `TurboShake12` sparse Merkle root of spent fee nullifiers, zero-padded to 50 bytes. -/
def nullifierRoot (spent : List (BitVec 256)) : Digest50 :=
  (sparseNf256 256 spent).setWidth 400

def ForcedRefusalReason.code : ForcedRefusalReason → UInt8
  | .invalidZeroRevealProof => 0
  | .keyOutOfOpenDomain => 1
  | .keyAlreadyRegistered => 2
  | .duplicateFeeNullifier => 3
  | .expiredLeaseAtArrival => 4

/-- Oldest-first `O(1)` rolling `"DRGDIR/RECEIPT/v3"` chain (since `refusalReceipts` prepends newest). -/
def receiptsRoot (receipts : List ForcedRefusalReceipt) : Digest50 :=
  receipts.foldr (fun r acc => turboShake12 0x1F
    ("DRGDIR/RECEIPT/v3".toUTF8.data.toList ++ acc.toLeBytes ++
      le8 (BitVec.ofNat 64 r.enqueuedSlot) ++ le8 (BitVec.ofNat 64 r.settledSlot) ++
      r.nameKey.toLeBytes ++ bitVec256ToLeBytes r.feeNullifier ++ [r.reason.code])) Digest50.zero

/-- Exact 397-byte `"DRGDIR/STATE/v3"` preimage committed on-ledger in `VkAccount.commitment`. -/
def dirStatePreimage (st : DirState) : List UInt8 :=
  dirStateTag ++
  st.gapRoot.toLeBytes ++
  st.recordRoot.toLeBytes ++
  (leaseWheelCommit st.leaseWheel).toLeBytes ++
  (forcedQueueHead st.queueHeadIdx st.forcedQueue).toLeBytes ++
  st.toprfKeyCommit.toLeBytes ++
  le8 st.epoch ++
  le8 st.batchSeq ++
  (nullifierRoot st.spentNullifiers).toLeBytes ++
  (receiptsRoot st.refusalReceipts).toLeBytes ++
  le8 st.currentSlot ++
  le8 st.forceWindow

@[simp] theorem dirStatePreimage_length (st : DirState) :
    (dirStatePreimage st).length = 397 := by
  simp [dirStatePreimage, dirStateTag, le8]

/-- The settled commitment covers both histories and the clock policy. -/
def dirStateCommit (st : DirState) : Digest50 :=
  turboShake12 0x1F (dirStatePreimage st)

/-- Equal fixed-width preimages pin all seven digests and four counters. -/
theorem dirStatePreimage_inj {s₁ s₂ : DirState}
    (h : dirStatePreimage s₁ = dirStatePreimage s₂) :
    s₁.gapRoot = s₂.gapRoot ∧
    s₁.recordRoot = s₂.recordRoot ∧
    leaseWheelCommit s₁.leaseWheel = leaseWheelCommit s₂.leaseWheel ∧
    forcedQueueHead s₁.queueHeadIdx s₁.forcedQueue = forcedQueueHead s₂.queueHeadIdx s₂.forcedQueue ∧
    s₁.toprfKeyCommit = s₂.toprfKeyCommit ∧
    s₁.epoch = s₂.epoch ∧
    s₁.batchSeq = s₂.batchSeq ∧
    nullifierRoot s₁.spentNullifiers = nullifierRoot s₂.spentNullifiers ∧
    receiptsRoot s₁.refusalReceipts = receiptsRoot s₂.refusalReceipts ∧
    s₁.currentSlot = s₂.currentSlot ∧
    s₁.forceWindow = s₂.forceWindow := by
  unfold dirStatePreimage at h
  simp only [List.append_assoc] at h
  have h1 := List.append_cancel_left h
  obtain ⟨hGap, r1⟩ := List.append_inj h1 (by simp)
  obtain ⟨hRec, r2⟩ := List.append_inj r1 (by simp)
  obtain ⟨hWhl, r3⟩ := List.append_inj r2 (by simp)
  obtain ⟨hFrc, r4⟩ := List.append_inj r3 (by simp)
  obtain ⟨hTop, r5⟩ := List.append_inj r4 (by simp)
  obtain ⟨hEp, r6⟩ := List.append_inj r5 (by simp [le8])
  obtain ⟨hBs, r7⟩ := List.append_inj r6 (by simp [le8])
  obtain ⟨hNf, r8⟩ := List.append_inj r7 (by simp)
  obtain ⟨hRc, r9⟩ := List.append_inj r8 (by simp)
  obtain ⟨hSlot, hWindow⟩ := List.append_inj r9 (by simp [le8])
  exact ⟨Digest50.toLeBytes_inj hGap,
         Digest50.toLeBytes_inj hRec,
         Digest50.toLeBytes_inj hWhl,
         Digest50.toLeBytes_inj hFrc,
         Digest50.toLeBytes_inj hTop,
         PanZk.Zkvm.SolanaSquared.le8_inj hEp,
         PanZk.Zkvm.SolanaSquared.le8_inj hBs,
         Digest50.toLeBytes_inj hNf,
         Digest50.toLeBytes_inj hRc,
         PanZk.Zkvm.SolanaSquared.le8_inj hSlot,
         PanZk.Zkvm.SolanaSquared.le8_inj hWindow⟩

/-- Genesis `DirState` with empty `[⟨0, 2^400 - 1⟩]` gap interval and `forceWindow = max win 1`. -/
def DirState.genesis (toprfKey : Digest50) (win : BitVec 64 := 16) : DirState :=
  let keys : List Nat := []
  let entries : List DirEntry := []
  { gapRoot := computeGapRoot (gapLeavesOfOrder [])
    recordRoot := computeRecordRoot entries
    leaseWheel := []
    forcedQueue := []
    toprfKeyCommit := toprfKey
    epoch := 0#64
    batchSeq := 0#64
    forceWindow := if win = 0 then 1 else win
    currentSlot := 0
    sortedKeys := keys
    entries := entries
    spentNullifiers := []
    refusalReceipts := []
    queueHeadIdx := 0 }

/-- Structural and cryptographic invariant of `ObliviousDirectoryAccount`. -/
structure DirInv (st : DirState) : Prop where
  windowPos : 0 < st.forceWindow.toNat
  sortedValid : SortedKeySet maxKey400 st.sortedKeys
  gapRootConsistent : st.gapRoot = computeGapRoot (gapLeavesOfOrder (st.entries.reverse.map fun e => e.nameKey.toNat))
  recordRootConsistent : st.recordRoot = computeRecordRoot st.entries
  entriesUnique : (st.entries.map DirEntry.nameKey).Nodup
  entriesSeqPos : ∀ e ∈ st.entries, 1 ≤ e.recordSeq
  keyEntryBijection : ∀ k : Nat, k ∈ st.sortedKeys ↔ ∃ e ∈ st.entries, e.nameKey.toNat = k
  wheelConsistent : st.leaseWheel = []
  queueIdxEmpty : st.forcedQueue = [] → st.queueHeadIdx = 0

theorem directoryGenesis_inv (toprfKey : Digest50) (win : BitVec 64 := 16) :
    DirInv (DirState.genesis toprfKey win) where
  windowPos := by
    simp only [DirState.genesis]
    split
    · decide
    · rename_i h
      exact Nat.pos_of_ne_zero (fun e => h (BitVec.eq_of_toNat_eq e))
  sortedValid := maxKey400_pos
  gapRootConsistent := rfl
  recordRootConsistent := rfl
  entriesUnique := List.Pairwise.nil
  entriesSeqPos := fun _ h => nomatch h
  keyEntryBijection := fun _ => by simp [DirState.genesis]
  wheelConsistent := rfl
  queueIdxEmpty := fun _ => rfl

theorem DirInv.partitionsDomain {st : DirState} (hInv : DirInv st) :
    PartitionsDomain maxKey400 (gapsOfKeys maxKey400 st.sortedKeys) st.sortedKeys :=
  gapsOfKeys_partitions hInv.sortedValid

/-- Lookup an existing record by `nameKey`. -/
def findDirEntry? (nameKey : Digest50) : List DirEntry → Option DirEntry
  | [] => none
  | e :: es => if e.nameKey == nameKey then some e else findDirEntry? nameKey es

theorem findDirEntry?_some {nameKey : Digest50} {entries : List DirEntry} {e : DirEntry}
    (h : findDirEntry? nameKey entries = some e) :
    e ∈ entries ∧ e.nameKey = nameKey := by
  induction entries with
  | nil => cases h
  | cons x xs ih =>
    unfold findDirEntry? at h
    cases hx : x.nameKey == nameKey with
    | true =>
      rw [hx] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self, eq_of_beq hx⟩
    | false =>
      rw [hx] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hm, hk⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hk⟩

theorem findDirEntry?_none {nameKey : Digest50} {entries : List DirEntry}
    (h : findDirEntry? nameKey entries = none) :
    ∀ e ∈ entries, e.nameKey ≠ nameKey := by
  induction entries with
  | nil => intro _ hm; nomatch hm
  | cons x xs ih =>
    unfold findDirEntry? at h
    cases hx : x.nameKey == nameKey with
    | true => rw [hx] at h; simp at h
    | false =>
      rw [hx] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      intro e hm
      rcases List.mem_cons.mp hm with rfl | hms
      · intro heq; rw [beq_iff_eq.mpr heq] at hx; cases hx
      · exact ih h e hms

/-- Replace the entry at `nameKey` in-place. -/
def replaceDirEntry (nameKey : Digest50) (newEntry : DirEntry) : List DirEntry → List DirEntry
  | [] => []
  | e :: es => if e.nameKey == nameKey then newEntry :: es else e :: replaceDirEntry nameKey newEntry es

theorem map_nameKey_replaceDirEntry {nameKey : Digest50} {newEntry : DirEntry}
    (hk : newEntry.nameKey = nameKey) :
    ∀ entries : List DirEntry,
      (replaceDirEntry nameKey newEntry entries).map DirEntry.nameKey =
        entries.map DirEntry.nameKey
  | [] => rfl
  | e :: es => by
    unfold replaceDirEntry
    cases he : e.nameKey == nameKey with
    | true => simp [hk, eq_of_beq he]
    | false => simp [map_nameKey_replaceDirEntry hk es]

theorem mem_replaceDirEntry {nameKey : Digest50} {newEntry : DirEntry}
    {entries : List DirEntry} (hNodup : (entries.map DirEntry.nameKey).Nodup)
    {old : DirEntry} (hOld : old ∈ entries) (hOldKey : old.nameKey = nameKey) :
    ∀ x : DirEntry,
      x ∈ replaceDirEntry nameKey newEntry entries ↔
        (x = newEntry ∨ (x ∈ entries ∧ x.nameKey ≠ nameKey)) := by
  induction entries with
  | nil => nomatch hOld
  | cons e es ih =>
    have hNdCons := List.nodup_cons.mp hNodup
    rcases List.mem_cons.mp hOld with rfl | hOldTail
    · intro x
      unfold replaceDirEntry
      have he : (old.nameKey == nameKey) = true := beq_iff_eq.mpr hOldKey
      simp only [he, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (rfl | hxs)
        · exact .inl rfl
        · refine .inr ⟨.inr hxs, ?_⟩
          intro hxk
          apply hNdCons.1
          rw [hOldKey, ← hxk]
          exact List.mem_map_of_mem (f := DirEntry.nameKey) hxs
      · rintro (rfl | ⟨rfl | hxs, hne⟩)
        · exact .inl rfl
        · exact False.elim (hne hOldKey)
        · exact .inr hxs
    · have hneHead : e.nameKey ≠ nameKey := by
        intro heq
        apply hNdCons.1
        rw [heq, ← hOldKey]
        exact List.mem_map_of_mem (f := DirEntry.nameKey) hOldTail
      intro x
      unfold replaceDirEntry
      have he : (e.nameKey == nameKey) = false := beq_false_of_ne hneHead
      simp only [he, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih hNdCons.2 hOldTail x]
      constructor
      · rintro (rfl | rfl | ⟨hxs, hne⟩)
        · exact .inr ⟨.inl rfl, hneHead⟩
        · exact .inl rfl
        · exact .inr ⟨.inr hxs, hne⟩
      · rintro (rfl | ⟨rfl | hxs, hne⟩)
        · exact .inr (.inl rfl)
        · exact .inl rfl
        · exact .inr (.inr ⟨hxs, hne⟩)

/-- Update or insert the lease wheel entry for `nameKey`. -/
def updateWheelEntry (nameKey : Digest50) (newExpiry : Nat) :
    List LeaseWheelEntry → List LeaseWheelEntry
  | [] => []
  | w :: ws =>
    if w.nameKey == nameKey then ⟨newExpiry, nameKey⟩ :: updateWheelEntry nameKey newExpiry ws
    else w :: updateWheelEntry nameKey newExpiry ws

theorem mem_updateWheelEntry (nameKey : Digest50) (newExpiry : Nat)
    (wheel : List LeaseWheelEntry) (x : LeaseWheelEntry) :
    x ∈ updateWheelEntry nameKey newExpiry wheel ↔
      ((x = ⟨newExpiry, nameKey⟩ ∧ ∃ w ∈ wheel, w.nameKey = nameKey) ∨
       (x ∈ wheel ∧ x.nameKey ≠ nameKey)) := by
  induction wheel with
  | nil => simp [updateWheelEntry]
  | cons w ws ih =>
    unfold updateWheelEntry
    cases hw : w.nameKey == nameKey with
    | true =>
      have hweq : w.nameKey = nameKey := eq_of_beq hw
      simp only [↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨rfl, w', hw', hw'k⟩ | ⟨hxs, hne⟩)
        · exact .inl ⟨rfl, w, .inl rfl, hweq⟩
        · exact .inl ⟨rfl, w', .inr hw', hw'k⟩
        · exact .inr ⟨.inr hxs, hne⟩
      · rintro (⟨rfl, _⟩ | ⟨rfl | hxs, hne⟩)
        · exact .inl rfl
        · exact False.elim (hne hweq)
        · exact .inr (.inr ⟨hxs, hne⟩)
    | false =>
      have hwne : w.nameKey ≠ nameKey := fun e => by rw [beq_iff_eq.mpr e] at hw; cases hw
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨rfl, w', hw', hw'k⟩ | ⟨hxs, hne⟩)
        · exact .inr ⟨.inl rfl, hwne⟩
        · exact .inl ⟨rfl, w', .inr hw', hw'k⟩
        · exact .inr ⟨.inr hxs, hne⟩
      · rintro (⟨rfl, w', rfl | hw', hw'k⟩ | ⟨rfl | hxs, hne⟩)
        · exact False.elim (hwne hw'k)
        · exact .inr (.inl ⟨rfl, w', hw', hw'k⟩)
        · exact .inl rfl
        · exact .inr (.inr ⟨hxs, hne⟩)

/-- Predicate identifying an expired `GlobalHandle` entry at `nextSlot`. -/
def isExpiredGlobalHandle (nextSlot : Nat) (e : DirEntry) : Bool :=
  (e.mode == .globalHandle) && decide (e.leaseExpiry ≤ nextSlot)

/-- Predicate identifying a lapsed `GlobalHandle` entry past its post-expiry grace period
(`leaseExpiry + graceSlots < nextSlot`), eligible for in-place paid mode-2 replacement. -/
def isLapsedGlobalHandle (graceSlots nextSlot : Nat) (e : DirEntry) : Bool :=
  (e.mode == .globalHandle) && decide (e.leaseExpiry + graceSlots < nextSlot)

/-- Whether an existing entry at `nameKey` blocks a registration of `mode` at `st.currentSlot`
under `graceSlots` (lapsed `GlobalHandle` entries are replaceable in place by `GlobalHandle`). -/
def isTakenForRegistration (graceSlots : Nat) (st : DirState) (nameKey : Digest50) (mode : NameMode) : Bool :=
  match findDirEntry? nameKey st.entries with
  | none => false
  | some old => !(old.mode == .globalHandle && mode == .globalHandle &&
      isLapsedGlobalHandle graceSlots st.currentSlot.toNat old)

/-- Classify whether a registration candidate can land in `st`, returning `none` if valid or
`some reason` with the exact deterministic refusal cause. -/
def classifyRegistrationRefusal (graceSlots : Nat) (st : DirState) (verified : Bool) (nameKey : Digest50)
    (mode : NameMode) (leaseExpiry : Nat) (feeNullifier : BitVec 256) :
    Option ForcedRefusalReason :=
  if !verified then some .invalidZeroRevealProof
  else if !(decide (0 < nameKey.toNat ∧ nameKey.toNat < maxKey400)) then some .keyOutOfOpenDomain
  else if isTakenForRegistration graceSlots st nameKey mode then some .keyAlreadyRegistered
  else if st.spentNullifiers.contains feeNullifier then some .duplicateFeeNullifier
  else if (mode == .globalHandle) && decide (leaseExpiry ≤ st.currentSlot.toNat) then some .expiredLeaseAtArrival
  else none

/-- Public inputs to the proof of a locator derivation and registration.
Direct and L1-ordered registrations present the same certificate bytes.
In the latter case these must also open the payload digest in the queue. -/
structure Registration where
  toprfKey : Digest50
  nameKey : Digest50
  mode : NameMode
  ownerPin : PrincipalPin
  ctDigest : BitVec 256
  blobDigest : BitVec 256
  leaseExpiry : Nat
  feeNullifier : BitVec 256

def registrationDigest (home : Digest50) (r : Registration) : Digest50 :=
  turboShake12 0x1F ("DRGDIR/REGISTER/v3".toUTF8.data.toList ++ home.toLeBytes ++
    r.toprfKey.toLeBytes ++ r.nameKey.toLeBytes ++ [r.mode.toByte] ++
    bitVec256ToLeBytes r.ownerPin ++ bitVec256ToLeBytes r.ctDigest ++ bitVec256ToLeBytes r.blobDigest ++
    le8 (BitVec.ofNat 64 r.leaseExpiry) ++ bitVec256ToLeBytes r.feeNullifier)

/-- The first 32 bytes of the tagged 50-byte hash in little-endian order,
as in the host's Forced::digest. -/
def forcedPayloadDigest (payload : List UInt8) : BitVec 256 :=
  (turboShake12 0x1F ("DRGDIR/PAYLOAD/v3".toUTF8.data.toList ++ payload)).setWidth 256

def updateDigest (home key : Digest50) (seq : Nat) (owner ct blob : BitVec 256) (lease : Nat) : Digest50 :=
  turboShake12 0x1F ("DRGDIR/UPDATE/v3".toUTF8.data.toList ++ home.toLeBytes ++ key.toLeBytes ++
    le8 (BitVec.ofNat 64 seq) ++ bitVec256ToLeBytes owner ++ bitVec256ToLeBytes ct ++
    bitVec256ToLeBytes blob ++ le8 (BitVec.ofNat 64 lease))

/-- Fixed by the directory program, outside the actions. The certificate
checker returns the mode and key derived inside the verified statement.
The last field states exactly the locator soundness required of the checker.
The secret locator need never appear on the public action. -/
structure Verifier where
  home : Digest50
  deriveKey : Digest50 → NameLocator → Option Digest50
  certifiedKey : Digest50 → Digest50 → List UInt8 → Option (NameMode × Digest50)
  pinOf : List UInt8 → PrincipalPin
  verifyUpdate : List UInt8 → Digest50 → List UInt8 → Bool
  sound : ∀ top stmt proof mode key,
    certifiedKey top stmt proof = some (mode, key) →
    ∃ loc, loc.mode = mode ∧ deriveKey top loc = some key
  maxLeaseTerm : Nat := 0
  graceSlots : Nat := 0

def certified (v : Verifier) (r : Registration) (proof : List UInt8) : Bool :=
  decide (r.leaseExpiry < 2^64) &&
    decide (v.certifiedKey r.toprfKey (registrationDigest v.home r) proof = some (r.mode, r.nameKey))

def ForcedRegItem.statement (item : ForcedRegItem) (st : DirState) : Registration :=
  ⟨st.toprfKeyCommit, item.nameKey, item.mode, item.ownerPin, item.aeadCtDigest, item.blobDigest,
    item.leaseExpiry, item.feeNullifier⟩

theorem certified_locator {v : Verifier} {r : Registration} {proof : List UInt8}
    (ok : certified v r proof = true) :
    v.certifiedKey r.toprfKey (registrationDigest v.home r) proof = some (r.mode, r.nameKey) ∧
    ∃ loc, loc.mode = r.mode ∧ v.deriveKey r.toprfKey loc = some r.nameKey := by
  simp only [certified, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.2, v.sound _ _ _ _ _ ok.2⟩

/-- Read-time lookup hiding expired `GlobalHandle` entries (`leaseExpiry ≤ currentSlot`). -/
def resolveEntry? (st : DirState) (nameKey : Digest50) : Option DirEntry :=
  match findDirEntry? nameKey st.entries with
  | none => none
  | some e => if isExpiredGlobalHandle st.currentSlot.toNat e then none else some e

/-- Internal validated insertion or post-grace in-place replacement helper shared by
`Register` and `DrainForced`. Replacing a lapsed `GlobalHandle` preserves `sortedKeys` and
`gapRoot`, writes the new record at the same slot, and advances `recordSeq := old.recordSeq + 1`. -/
def insertValidatedRegistration (st : DirState) (nameKey : Digest50) (mode : NameMode)
    (ownerPin : PrincipalPin) (aeadCtDigest blobDigest : BitVec 256)
    (leaseExpiry : Nat) (feeNullifier : BitVec 256) : DirState :=
  match findDirEntry? nameKey st.entries with
  | some old =>
    let updated : DirEntry := {
      nameKey := nameKey
      mode := mode
      recordSeq := old.recordSeq + 1
      ownerPin := ownerPin
      aeadCtDigest := aeadCtDigest
      blobDigest := blobDigest
      leaseExpiry := leaseExpiry
    }
    let entries' := replaceDirEntry nameKey updated st.entries
    { st with
      entries := entries'
      recordRoot := computeRecordRoot entries'
      leaseWheel := []
      spentNullifiers := feeNullifier :: st.spentNullifiers }
  | none =>
    let newEntry : DirEntry := {
      nameKey := nameKey
      mode := mode
      recordSeq := 1
      ownerPin := ownerPin
      aeadCtDigest := aeadCtDigest
      blobDigest := blobDigest
      leaseExpiry := leaseExpiry
    }
    let keys' := insertSortedKey nameKey.toNat st.sortedKeys
    let entries' := newEntry :: st.entries
    { st with
      sortedKeys := keys'
      entries := entries'
      gapRoot := computeGapRoot (gapLeavesOfOrder (entries'.reverse.map fun e => e.nameKey.toNat))
      recordRoot := computeRecordRoot entries'
      leaseWheel := []
      spentNullifiers := feeNullifier :: st.spentNullifiers }

@[simp] theorem insertValidatedRegistration_refusalReceipts (st : DirState) (nameKey : Digest50)
    (mode : NameMode) (ownerPin : PrincipalPin) (ctDig blobDig : BitVec 256)
    (leaseExpiry : Nat) (feeNullifier : BitVec 256) :
    (insertValidatedRegistration st nameKey mode ownerPin ctDig blobDig leaseExpiry feeNullifier).refusalReceipts =
      st.refusalReceipts := by
  unfold insertValidatedRegistration; cases findDirEntry? nameKey st.entries <;> rfl

@[simp] theorem insertValidatedRegistration_forceWindow (st : DirState) (nameKey : Digest50)
    (mode : NameMode) (ownerPin : PrincipalPin) (ctDig blobDig : BitVec 256)
    (leaseExpiry : Nat) (feeNullifier : BitVec 256) :
    (insertValidatedRegistration st nameKey mode ownerPin ctDig blobDig leaseExpiry feeNullifier).forceWindow =
      st.forceWindow := by
  unfold insertValidatedRegistration; cases findDirEntry? nameKey st.entries <;> rfl

@[simp] theorem insertValidatedRegistration_currentSlot (st : DirState) (nameKey : Digest50)
    (mode : NameMode) (ownerPin : PrincipalPin) (ctDig blobDig : BitVec 256)
    (leaseExpiry : Nat) (feeNullifier : BitVec 256) :
    (insertValidatedRegistration st nameKey mode ownerPin ctDig blobDig leaseExpiry feeNullifier).currentSlot =
      st.currentSlot := by
  unfold insertValidatedRegistration; cases findDirEntry? nameKey st.entries <;> rfl

@[simp] theorem insertValidatedRegistration_forcedQueue (st : DirState) (nameKey : Digest50)
    (mode : NameMode) (ownerPin : PrincipalPin) (ctDig blobDig : BitVec 256)
    (leaseExpiry : Nat) (feeNullifier : BitVec 256) :
    (insertValidatedRegistration st nameKey mode ownerPin ctDig blobDig leaseExpiry feeNullifier).forcedQueue =
      st.forcedQueue := by
  unfold insertValidatedRegistration; cases findDirEntry? nameKey st.entries <;> rfl

/-- Proof-checked transitions of `ObliviousDirectoryAccount`. -/
inductive DirectoryAction where
  | register
      (nameKey : Digest50)
      (mode : NameMode)
      (ownerPin : PrincipalPin)
      (aeadCtDigest : BitVec 256)
      (blobDigest : BitVec 256)
      (leaseExpiry : Nat)
      (feeNullifier : BitVec 256)
      (payload : List UInt8)
      (paid : Bool := false)
  | updateOrRotate
      (nameKey : Digest50)
      (newSeq : Nat)
      (newOwnerPin : PrincipalPin)
      (newCtDigest : BitVec 256)
      (newBlobDigest : BitVec 256)
      (newLeaseExpiry : Nat)
      (publicKey signature : List UInt8)
      (paid : Bool := false)
  | enqueueForced (item : ForcedRegItem) (payload : List UInt8) (paid : Bool := false)
  | drainForced (payload : List UInt8)
  | advanceClockWheel (nextSlot : Nat)
  | sealBatch (batchSlot : Nat)

/-- Whether an existing entry at `nameKey` still has 64-bit sequence-number room for an in-place replacement. -/
def dirSeqRoom (nameKey : Digest50) (entries : List DirEntry) : Bool :=
  match findDirEntry? nameKey entries with
  | none => true
  | some old => decide (old.recordSeq + 1 < 2^64)

/-- Lease / grace-renewal validity check for `updateOrRotate`. -/
def dirUpdateLeaseOk (v : Verifier) (st : DirState) (oldEntry : DirEntry)
    (newLeaseExp : Nat) (paid : Bool) : Bool :=
  if oldEntry.mode == .globalHandle then
    if paid then
      decide (0 < v.maxLeaseTerm ∧
        st.currentSlot.toNat ≤ oldEntry.leaseExpiry + v.graceSlots ∧
        st.currentSlot.toNat < newLeaseExp ∧
        newLeaseExp ≤ st.currentSlot.toNat + v.maxLeaseTerm)
    else
      !isExpiredGlobalHandle st.currentSlot.toNat oldEntry && decide (newLeaseExp = oldEntry.leaseExpiry)
  else true

/-- Total step function of `ObliviousDirectoryAccount`. -/
def directoryStep (v : Verifier) (st : DirState) : DirectoryAction → Option DirState
  | .register nameKey mode ownerPin ctDig blobDig leaseExp feeNf payload paid =>
    let payAndTermOk := !(mode == .globalHandle) ||
      (paid && decide (0 < v.maxLeaseTerm ∧ leaseExp ≤ st.currentSlot.toNat + v.maxLeaseTerm))
    if payAndTermOk && dirSeqRoom nameKey st.entries then
      match classifyRegistrationRefusal v.graceSlots st
          (certified v ⟨st.toprfKeyCommit, nameKey, mode, ownerPin, ctDig, blobDig, leaseExp, feeNf⟩ payload)
          nameKey mode leaseExp feeNf with
      | some _ => none
      | none => some (insertValidatedRegistration st nameKey mode ownerPin ctDig blobDig leaseExp feeNf)
    else none
  | .updateOrRotate nameKey newSeq newOwnerPin newCtDig newBlobDig newLeaseExp pk sig paid =>
    match findDirEntry? nameKey st.entries with
    | none => none
    | some oldEntry =>
      let callerMatches := v.pinOf pk == oldEntry.ownerPin
      let authorized := v.verifyUpdate pk
        (updateDigest v.home nameKey newSeq newOwnerPin newCtDig newBlobDig newLeaseExp) sig &&
        decide (newSeq < 2^64 ∧ newLeaseExp < 2^64)
      let seqOk := decide (newSeq = oldEntry.recordSeq + 1)
      let leaseOk := dirUpdateLeaseOk v st oldEntry newLeaseExp paid
      if callerMatches && authorized && seqOk && leaseOk then
        let updated : DirEntry := {
          nameKey := nameKey
          mode := oldEntry.mode
          recordSeq := newSeq
          ownerPin := newOwnerPin
          aeadCtDigest := newCtDig
          blobDigest := newBlobDig
          leaseExpiry := newLeaseExp
        }
        let entries' := replaceDirEntry nameKey updated st.entries
        some { st with
          entries := entries'
          recordRoot := computeRecordRoot entries'
          leaseWheel := [] }
      else none
  | .enqueueForced item payload paid =>
    let payAndTermOk := !(item.mode == .globalHandle) ||
      (paid && decide (0 < v.maxLeaseTerm ∧
        st.currentSlot.toNat < item.leaseExpiry ∧
        item.leaseExpiry ≤ st.currentSlot.toNat + v.maxLeaseTerm))
    if item.enqueuedSlot == st.currentSlot.toNat &&
       decide (item.leaseExpiry < 2^64) &&
       decide (forcedPayloadDigest payload = item.payloadDigest) &&
       certified v (item.statement st) payload &&
       decide (0 < item.nameKey.toNat ∧ item.nameKey.toNat < maxKey400) &&
       payAndTermOk then
      some { st with
        forcedQueue := st.forcedQueue ++ [item]
        queueHeadIdx := if st.forcedQueue.isEmpty then 0 else st.queueHeadIdx }
    else none
  | .drainForced payload =>
    match st.forcedQueue with
    | [] => none
    | item :: rest =>
      if forcedPayloadDigest payload = item.payloadDigest then
        let headIdx' := if rest.isEmpty then 0 else st.queueHeadIdx + 1
        match classifyRegistrationRefusal v.graceSlots st (certified v (item.statement st) payload) item.nameKey item.mode
                item.leaseExpiry item.feeNullifier with
        | none =>
          if dirSeqRoom item.nameKey st.entries then
            let stInserted := insertValidatedRegistration st item.nameKey item.mode item.ownerPin
              item.aeadCtDigest item.blobDigest item.leaseExpiry item.feeNullifier
            some { stInserted with forcedQueue := rest, queueHeadIdx := headIdx' }
          else none
        | some reason =>
          let receipt : ForcedRefusalReceipt := {
            enqueuedSlot := item.enqueuedSlot
            settledSlot := st.currentSlot.toNat
            nameKey := item.nameKey
            feeNullifier := item.feeNullifier
            reason := reason
          }
          some { st with
            forcedQueue := rest
            queueHeadIdx := headIdx'
            refusalReceipts := receipt :: st.refusalReceipts }
      else none
  | .advanceClockWheel nextSlot =>
    let noSlotRegression := decide (st.currentSlot.toNat ≤ nextSlot ∧ nextSlot < 2^64)
    let noOverdueForced := st.forcedQueue.all (fun item => decide (nextSlot < item.enqueuedSlot + st.forceWindow.toNat))
    if noSlotRegression && noOverdueForced then
      some { st with currentSlot := BitVec.ofNat 64 nextSlot }
    else none
  | .sealBatch batchSlot =>
    let noSlotRegression := decide (st.currentSlot.toNat ≤ batchSlot ∧ batchSlot < 2^64)
    let noOverdueForced := st.forcedQueue.all (fun item => decide (batchSlot < item.enqueuedSlot + st.forceWindow.toNat))
    if noSlotRegression && noOverdueForced then
      some { st with
        currentSlot := BitVec.ofNat 64 batchSlot
        batchSeq := st.batchSeq + 1#64 }
    else none

/-- Multi-step execution of `ObliviousDirectoryAccount`. -/
def directorySteps (v : Verifier) : DirState → List DirectoryAction → Option DirState
  | st, [] => some st
  | st, a :: as =>
    match directoryStep v st a with
    | none => none
    | some st' => directorySteps v st' as

variable {v : Verifier}

private theorem classifyRegistrationRefusal_none {grace : Nat} {st : DirState} {proofOk : Bool}
    {nameKey : Digest50} {mode : NameMode} {leaseExp : Nat} {feeNf : BitVec 256}
    (h : classifyRegistrationRefusal grace st proofOk nameKey mode leaseExp feeNf = none) :
    proofOk = true ∧
    0 < nameKey.toNat ∧ nameKey.toNat < maxKey400 ∧
    (findDirEntry? nameKey st.entries = none ∨
      ∃ old, findDirEntry? nameKey st.entries = some old ∧
        old.mode = .globalHandle ∧ mode = .globalHandle ∧
        old.leaseExpiry + grace < st.currentSlot.toNat) ∧
    feeNf ∉ st.spentNullifiers ∧
    (mode = .globalHandle → st.currentSlot.toNat < leaseExp) := by
  unfold classifyRegistrationRefusal at h
  cases proofOk with
  | false => simp at h
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hDom : 0 < nameKey.toNat ∧ nameKey.toNat < maxKey400
    · simp only [decide_eq_true hDom, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hNotTaken : isTakenForRegistration grace st nameKey mode = false := by
        cases ht : isTakenForRegistration grace st nameKey mode
        · rfl
        · rw [ht] at h; simp at h
      rw [hNotTaken] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hKeyState : findDirEntry? nameKey st.entries = none ∨
          ∃ old, findDirEntry? nameKey st.entries = some old ∧
            old.mode = .globalHandle ∧ mode = .globalHandle ∧
            old.leaseExpiry + grace < st.currentSlot.toNat := by
        unfold isTakenForRegistration isLapsedGlobalHandle at hNotTaken
        cases hFind : findDirEntry? nameKey st.entries with
        | none => exact .inl rfl
        | some old =>
          rw [hFind] at hNotTaken
          simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hNotTaken
          exact .inr ⟨old, rfl, hNotTaken.1.1, hNotTaken.1.2, hNotTaken.2.2⟩
      cases hCont : st.spentNullifiers.contains feeNf with
      | true => rw [hCont] at h; simp at h
      | false =>
        rw [hCont] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hNotNf : feeNf ∉ st.spentNullifiers := fun hm => by
          rw [List.contains_iff_mem.mpr hm] at hCont; cases hCont
        refine ⟨rfl, hDom.1, hDom.2, hKeyState, hNotNf, ?_⟩
        intro hMode
        subst hMode
        by_cases hExp : leaseExp ≤ st.currentSlot.toNat
        · simp [hExp] at h
        · omega
    · simp [hDom] at h

private theorem insertValidatedRegistration_preserves_inv {grace : Nat} {st : DirState} (hInv : DirInv st)
    {proofOk : Bool} {nameKey : Digest50} {mode : NameMode} {ownerPin : PrincipalPin}
    {ctDig blobDig : BitVec 256} {leaseExp : Nat} {feeNf : BitVec 256}
    (hOk : classifyRegistrationRefusal grace st proofOk nameKey mode leaseExp feeNf = none) :
    DirInv (insertValidatedRegistration st nameKey mode ownerPin ctDig blobDig leaseExp feeNf) := by
  obtain ⟨_, hk0, hkM, hKeyState, _, _⟩ := classifyRegistrationRefusal_none hOk
  rcases hKeyState with hFindNone | ⟨old, hFindSome, _, _, _⟩
  · unfold insertValidatedRegistration
    rw [hFindNone]
    have hNotEntries := findDirEntry?_none hFindNone
    have hNotKeys : nameKey.toNat ∉ st.sortedKeys := by
      intro hkMem
      obtain ⟨e, heMem, heKey⟩ := (hInv.keyEntryBijection nameKey.toNat).mp hkMem
      exact hNotEntries e heMem (BitVec.eq_of_toNat_eq heKey)
    refine {
      windowPos := hInv.windowPos
      sortedValid := insertSortedKey_chain hInv.sortedValid hk0 hkM hNotKeys
      gapRootConsistent := rfl
      recordRootConsistent := rfl
      entriesUnique := by
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hInv.entriesUnique⟩
        intro hMemMap
        obtain ⟨e, heMem, heEq⟩ := List.mem_map.mp hMemMap
        exact hNotEntries e heMem heEq
      entriesSeqPos := by
        intro e he
        rcases List.mem_cons.mp he with rfl | hOld
        · exact Nat.le_refl 1
        · exact hInv.entriesSeqPos e hOld
      keyEntryBijection := by
        intro k
        simp only [mem_insertSortedKey, List.mem_cons, exists_eq_or_imp, hInv.keyEntryBijection k]
        constructor
        · rintro (rfl | hEx); exact .inl rfl; exact .inr hEx
        · rintro (hEq | hEx); exact .inl hEq.symm; exact .inr hEx
      wheelConsistent := rfl
      queueIdxEmpty := hInv.queueIdxEmpty
    }
  · unfold insertValidatedRegistration
    rw [hFindSome]
    obtain ⟨hOldMem, hOldKey⟩ := findDirEntry?_some hFindSome
    have hOldSeq := hInv.entriesSeqPos old hOldMem
    let updated : DirEntry := {
      nameKey := nameKey
      mode := mode
      recordSeq := old.recordSeq + 1
      ownerPin := ownerPin
      aeadCtDigest := ctDig
      blobDigest := blobDig
      leaseExpiry := leaseExp
    }
    have hMemRep := mem_replaceDirEntry (newEntry := updated) hInv.entriesUnique hOldMem hOldKey
    have hKeysMap := map_nameKey_replaceDirEntry (nameKey := nameKey) (newEntry := updated) rfl st.entries
    refine {
      windowPos := hInv.windowPos
      sortedValid := hInv.sortedValid
      gapRootConsistent := by
        have hRevMap : (replaceDirEntry nameKey updated st.entries).reverse.map (fun e => e.nameKey.toNat) =
            st.entries.reverse.map (fun e => e.nameKey.toNat) := by
          rw [List.map_reverse, List.map_reverse]
          have h1 : (replaceDirEntry nameKey updated st.entries).map (fun e => e.nameKey.toNat) =
              ((replaceDirEntry nameKey updated st.entries).map DirEntry.nameKey).map BitVec.toNat := by
            rw [List.map_map]; rfl
          have h2 : st.entries.map (fun e => e.nameKey.toNat) =
              (st.entries.map DirEntry.nameKey).map BitVec.toNat := by
            rw [List.map_map]; rfl
          rw [h1, h2, hKeysMap]
        rw [hRevMap]
        exact hInv.gapRootConsistent
      recordRootConsistent := rfl
      entriesUnique := hKeysMap.symm ▸ hInv.entriesUnique
      entriesSeqPos := by
        intro e he
        rcases (hMemRep e).mp he with rfl | ⟨heOld, _⟩
        · dsimp [updated]; omega
        · exact hInv.entriesSeqPos e heOld
      keyEntryBijection := by
        intro k
        rw [hInv.keyEntryBijection k]
        constructor
        · rintro ⟨e, heMem, rfl⟩
          by_cases hek : e.nameKey = nameKey
          · refine ⟨updated, (hMemRep updated).mpr (.inl rfl), ?_⟩
            dsimp [updated]; rw [hek]
          · exact ⟨e, (hMemRep e).mpr (.inr ⟨heMem, hek⟩), rfl⟩
        · rintro ⟨e, heRep, rfl⟩
          rcases (hMemRep e).mp heRep with rfl | ⟨heOld, _⟩
          · exact ⟨old, hOldMem, hOldKey.symm ▸ rfl⟩
          · exact ⟨e, heOld, rfl⟩
      wheelConsistent := rfl
      queueIdxEmpty := hInv.queueIdxEmpty
    }

private theorem eq_of_nameKey {es : List DirEntry} (hNd : (es.map DirEntry.nameKey).Nodup)
    {a b : DirEntry} (ha : a ∈ es) (hb : b ∈ es) (h : a.nameKey = b.nameKey) : a = b := by
  induction es with
  | nil => cases ha
  | cons x xs ih =>
    have hc := List.nodup_cons.mp hNd
    rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
    · rw [ha, hb]
    · exact absurd (List.mem_map_of_mem (f := DirEntry.nameKey) hb) (by rw [← h, ha]; exact hc.1)
    · exact absurd (List.mem_map_of_mem (f := DirEntry.nameKey) ha) (by rw [h, hb]; exact hc.1)
    · exact ih hc.2 ha hb

/-- Every step keeps `DirInv`, and with it the division of the domain into gaps. -/
theorem directoryStep_preserves_inv {st st' : DirState} {act : DirectoryAction}
    (hInv : DirInv st) (hStep : directoryStep v st act = some st') :
    DirInv st' ∧ PartitionsDomain maxKey400 (gapsOfKeys maxKey400 st'.sortedKeys) st'.sortedKeys := by
  suffices h : DirInv st' from ⟨h, h.partitionsDomain⟩
  cases act with
  | register nameKey mode ownerPin ctDig blobDig leaseExp feeNf payload paid =>
    dsimp only [directoryStep] at hStep
    split at hStep
    · cases hCl : classifyRegistrationRefusal v.graceSlots st
          (certified v ⟨st.toprfKeyCommit, nameKey, mode, ownerPin, ctDig, blobDig, leaseExp, feeNf⟩ payload)
          nameKey mode leaseExp feeNf with
      | some _ => rw [hCl] at hStep; cases hStep
      | none =>
        rw [hCl] at hStep
        cases hStep
        exact insertValidatedRegistration_preserves_inv hInv hCl
    · cases hStep
  | updateOrRotate nameKey newSeq newOwnerPin newCtDig newBlobDig newLeaseExp pk sig paid =>
    dsimp only [directoryStep] at hStep
    cases hFind : findDirEntry? nameKey st.entries with
    | none => rw [hFind] at hStep; cases hStep
    | some oldEntry =>
      rw [hFind] at hStep
      dsimp only at hStep
      split at hStep
      · rename_i hGuards
        cases hStep
        obtain ⟨hOldMem, hOldKey⟩ := findDirEntry?_some hFind
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hGuards
        obtain ⟨⟨⟨_, _⟩, hSeqEq⟩, _⟩ := hGuards
        have hOldSeq := hInv.entriesSeqPos oldEntry hOldMem
        let updated : DirEntry := {
          nameKey := nameKey
          mode := oldEntry.mode
          recordSeq := newSeq
          ownerPin := newOwnerPin
          aeadCtDigest := newCtDig
          blobDigest := newBlobDig
          leaseExpiry := newLeaseExp
        }
        have hMemRep := mem_replaceDirEntry (newEntry := updated) hInv.entriesUnique hOldMem hOldKey
        have hKeysMap := map_nameKey_replaceDirEntry (nameKey := nameKey) (newEntry := updated) rfl st.entries
        refine {
          windowPos := hInv.windowPos
          sortedValid := hInv.sortedValid
          gapRootConsistent := by
            have hRevMap : (replaceDirEntry nameKey updated st.entries).reverse.map (fun e => e.nameKey.toNat) =
                st.entries.reverse.map (fun e => e.nameKey.toNat) := by
              rw [List.map_reverse, List.map_reverse]
              have h1 : (replaceDirEntry nameKey updated st.entries).map (fun e => e.nameKey.toNat) =
                  ((replaceDirEntry nameKey updated st.entries).map DirEntry.nameKey).map BitVec.toNat := by
                rw [List.map_map]; rfl
              have h2 : st.entries.map (fun e => e.nameKey.toNat) =
                  (st.entries.map DirEntry.nameKey).map BitVec.toNat := by
                rw [List.map_map]; rfl
              rw [h1, h2, hKeysMap]
            rw [hRevMap]
            exact hInv.gapRootConsistent
          recordRootConsistent := rfl
          entriesUnique := hKeysMap.symm ▸ hInv.entriesUnique
          entriesSeqPos := by
            intro e he
            rcases (hMemRep e).mp he with rfl | ⟨heOld, _⟩
            · dsimp [updated]; omega
            · exact hInv.entriesSeqPos e heOld
          keyEntryBijection := by
            intro k
            rw [hInv.keyEntryBijection k]
            constructor
            · rintro ⟨e, heMem, rfl⟩
              by_cases hek : e.nameKey = nameKey
              · refine ⟨updated, (hMemRep updated).mpr (.inl rfl), ?_⟩
                dsimp [updated]; rw [hek]
              · exact ⟨e, (hMemRep e).mpr (.inr ⟨heMem, hek⟩), rfl⟩
            · rintro ⟨e, heRep, rfl⟩
              rcases (hMemRep e).mp heRep with rfl | ⟨heOld, _⟩
              · exact ⟨oldEntry, hOldMem, hOldKey.symm ▸ rfl⟩
              · exact ⟨e, heOld, rfl⟩
          wheelConsistent := rfl
          queueIdxEmpty := hInv.queueIdxEmpty
        }
      · cases hStep
  | enqueueForced item payload paid =>
    dsimp only [directoryStep] at hStep
    split at hStep
    · cases hStep
      refine ⟨hInv.windowPos, hInv.sortedValid, hInv.gapRootConsistent, hInv.recordRootConsistent,
        hInv.entriesUnique, hInv.entriesSeqPos, hInv.keyEntryBijection, hInv.wheelConsistent, ?_⟩
      intro hEmpty
      have := congrArg List.length hEmpty
      simp at this
    · cases hStep
  | drainForced payload =>
    dsimp only [directoryStep] at hStep
    cases hQ : st.forcedQueue with
    | nil => rw [hQ] at hStep; cases hStep
    | cons item rest =>
      rw [hQ] at hStep
      dsimp only at hStep
      by_cases opened : forcedPayloadDigest payload = item.payloadDigest
      case neg => rw [ite_eq_right opened] at hStep; cases hStep
      rw [ite_eq_left opened] at hStep
      cases hCl : classifyRegistrationRefusal v.graceSlots st (certified v (item.statement st) payload) item.nameKey item.mode
                    item.leaseExpiry item.feeNullifier with
      | none =>
        rw [hCl] at hStep
        dsimp only at hStep
        split at hStep
        · cases hStep
          have hIns := insertValidatedRegistration_preserves_inv (ownerPin := item.ownerPin)
            (ctDig := item.aeadCtDigest) (blobDig := item.blobDigest) hInv hCl
          exact ⟨hIns.windowPos, hIns.sortedValid, hIns.gapRootConsistent, hIns.recordRootConsistent,
            hIns.entriesUnique, hIns.entriesSeqPos, hIns.keyEntryBijection, hIns.wheelConsistent,
            fun hE => by dsimp only at hE; subst hE; rfl⟩
        · cases hStep
      | some reason =>
        rw [hCl] at hStep
        dsimp only at hStep
        cases hStep
        exact ⟨hInv.windowPos, hInv.sortedValid, hInv.gapRootConsistent, hInv.recordRootConsistent,
          hInv.entriesUnique, hInv.entriesSeqPos, hInv.keyEntryBijection, hInv.wheelConsistent,
          fun hE => by dsimp only at hE; subst hE; rfl⟩
  | advanceClockWheel nextSlot =>
    dsimp only [directoryStep] at hStep
    split at hStep
    · cases hStep
      exact ⟨hInv.windowPos, hInv.sortedValid, hInv.gapRootConsistent, hInv.recordRootConsistent,
        hInv.entriesUnique, hInv.entriesSeqPos, hInv.keyEntryBijection, hInv.wheelConsistent,
        hInv.queueIdxEmpty⟩
    · cases hStep
  | sealBatch batchSlot =>
    dsimp only [directoryStep] at hStep
    split at hStep
    · cases hStep
      exact ⟨hInv.windowPos, hInv.sortedValid, hInv.gapRootConsistent, hInv.recordRootConsistent,
        hInv.entriesUnique, hInv.entriesSeqPos, hInv.keyEntryBijection, hInv.wheelConsistent,
        hInv.queueIdxEmpty⟩
    · cases hStep

/-- `AdvanceClockWheel` keeps all non-global entries intact and resolving at any `nextSlot`. -/
theorem advanceClockWheel_preserves_non_globalHandle {st st' : DirState} {nextSlot : Nat}
    (hStep : directoryStep v st (.advanceClockWheel nextSlot) = some st')
    {e : DirEntry} (he : e ∈ st.entries) (_hMode : e.mode ≠ .globalHandle) :
    e ∈ st'.entries := by
  dsimp only [directoryStep] at hStep
  split at hStep
  · cases hStep; exact he
  · cases hStep

/-- Changing the queued payload cannot produce a refusal receipt or consume
the registration. The operator must open the exact digest first. -/
theorem wrong_forced_payload_refused {st : DirState} {item : ForcedRegItem}
    {rest : List ForcedRegItem} {payload : List UInt8}
    (head : st.forcedQueue = item :: rest)
    (wrong : forcedPayloadDigest payload ≠ item.payloadDigest) :
    directoryStep v st (.drainForced payload) = none := by
  simp only [directoryStep, head, ite_eq_right wrong]

/-- Successful registration requires the certificate for this exact
statement and a derivation from a locator of the registered mode. -/
theorem register_requires_certificate {st st' : DirState} {key : Digest50} {mode : NameMode}
    {pin ct blob nf : BitVec 256} {proof : List UInt8} {lease : Nat} {paid : Bool}
    (step : directoryStep v st (.register key mode pin ct blob lease nf proof paid) = some st') :
    let r : Registration := ⟨st.toprfKeyCommit, key, mode, pin, ct, blob, lease, nf⟩
    v.certifiedKey st.toprfKeyCommit (registrationDigest v.home r) proof = some (mode, key) ∧
      ∃ loc, loc.mode = mode ∧ v.deriveKey st.toprfKeyCommit loc = some key := by
  dsimp only [directoryStep] at step
  split at step
  · split at step
    · cases step
    · rename_i h
      exact certified_locator (classifyRegistrationRefusal_none h).1
  · cases step

/-- The signing key is checked against all 256 bits of the previous owner.
The signature binds the directory, key, sequence and every replacement field. -/
theorem update_requires_owner {st st' : DirState} {key : Digest50} {seq lease : Nat}
    {pin ct blob : BitVec 256} {pk sig : List UInt8} {paid : Bool} {old : DirEntry}
    (found : findDirEntry? key st.entries = some old)
    (step : directoryStep v st (.updateOrRotate key seq pin ct blob lease pk sig paid) = some st') :
    v.pinOf pk = old.ownerPin ∧
    v.verifyUpdate pk (updateDigest v.home key seq pin ct blob lease) sig = true ∧
    seq = old.recordSeq + 1 ∧ seq < 2^64 ∧ lease < 2^64 := by
  dsimp only [directoryStep] at step
  rw [found] at step
  dsimp only at step
  split at step
  · rename_i guards
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at guards
    exact ⟨guards.1.1.1, guards.1.1.2.1, guards.1.2, guards.1.1.2.2⟩
  · cases step

theorem unauthorized_updateOrRotate_refused (st : DirState) (key : Digest50)
    (seq : Nat) (pin ct blob : BitVec 256) (lease : Nat) (pk sig : List UInt8) (paid : Bool)
    (old : DirEntry) (found : findDirEntry? key st.entries = some old)
    (bad : v.pinOf pk ≠ old.ownerPin ∨
      v.verifyUpdate pk (updateDigest v.home key seq pin ct blob lease) sig ≠ true ∨
      seq ≠ old.recordSeq + 1) :
    directoryStep v st (.updateOrRotate key seq pin ct blob lease pk sig paid) = none := by
  cases step : directoryStep v st (.updateOrRotate key seq pin ct blob lease pk sig paid) with
  | none => rfl
  | some st' =>
    obtain ⟨p, s, n, _⟩ := update_requires_owner found step
    exact (bad.elim (· p) (fun h => h.elim (· s) (· n))).elim

/-! ### What two readers of one ledger state see -/

/-- Light-client verification of a directory snapshot `view` against the `LastProof`-settled
`ObliviousDirectoryAccount` `VkAccount` commitment in `l2 : L2State` at address `dirHome`. -/
def LightClientVerifiesLastProofDir (l2 : L2State) (dirHome : Digest50)
    (expectedBatchSeq : BitVec 64) (view : DirState) : Prop :=
  ∃ v : VkAccount,
    get dirHome l2.accounts = some (.vk v) ∧
    v.commitment = dirStateCommit view ∧
    view.batchSeq = expectedBatchSeq

/-- Two readers who hold a directory for the account of one ledger state have the same roots, leases, queue, key and
counters, or the preimages of their two directories collide. The collision is located at those two preimages. -/
theorem lastProof_universal_kt_auditor_no_split_view
    (l2 : L2State) (dirHome : Digest50) (batchSeq : BitVec 64)
    (clientView₁ clientView₂ : DirState)
    (hClient₁ : LightClientVerifiesLastProofDir l2 dirHome batchSeq clientView₁)
    (hClient₂ : LightClientVerifiesLastProofDir l2 dirHome batchSeq clientView₂) :
    (clientView₁.gapRoot = clientView₂.gapRoot ∧
     clientView₁.recordRoot = clientView₂.recordRoot ∧
     leaseWheelCommit clientView₁.leaseWheel = leaseWheelCommit clientView₂.leaseWheel ∧
     forcedQueueHead clientView₁.queueHeadIdx clientView₁.forcedQueue = forcedQueueHead clientView₂.queueHeadIdx clientView₂.forcedQueue ∧
     clientView₁.toprfKeyCommit = clientView₂.toprfKeyCommit ∧
     clientView₁.epoch = clientView₂.epoch ∧
     clientView₁.batchSeq = clientView₂.batchSeq ∧
     nullifierRoot clientView₁.spentNullifiers = nullifierRoot clientView₂.spentNullifiers ∧
     receiptsRoot clientView₁.refusalReceipts = receiptsRoot clientView₂.refusalReceipts ∧
     clientView₁.currentSlot = clientView₂.currentSlot ∧
     clientView₁.forceWindow = clientView₂.forceWindow) ∨
    (∃ c : Digest50.Collision (turboShake12 0x1F),
      c.x = dirStatePreimage clientView₁ ∧ c.y = dirStatePreimage clientView₂) := by
  obtain ⟨v₁, hGet₁, hCom₁, _⟩ := hClient₁
  obtain ⟨v₂, hGet₂, hCom₂, _⟩ := hClient₂
  have hvEq : v₁ = v₂ := by
    rw [hGet₁] at hGet₂
    injection hGet₂ with hAcc
    injection hAcc
  subst hvEq
  have hCommitEq : dirStateCommit clientView₁ = dirStateCommit clientView₂ :=
    hCom₁.symm.trans hCom₂
  by_cases hPre : dirStatePreimage clientView₁ = dirStatePreimage clientView₂
  · exact .inl (dirStatePreimage_inj hPre)
  · exact .inr ⟨⟨dirStatePreimage clientView₁, dirStatePreimage clientView₂, hPre, hCommitEq⟩, rfl, rfl⟩

/-- A disagreement below the outer hash is localized to a pair of openings
of one particular chain or tree. This does not assume global hash injectivity. -/
inductive OpeningConflict (s t : DirState) : Prop where
  | records (different : s.entries ≠ t.entries)
      (same : computeRecordRoot s.entries = computeRecordRoot t.entries)
  | queue (different : s.forcedQueue ≠ t.forcedQueue ∨ s.queueHeadIdx ≠ t.queueHeadIdx)
      (same : forcedQueueHead s.queueHeadIdx s.forcedQueue = forcedQueueHead t.queueHeadIdx t.forcedQueue)
  | fees (different : s.spentNullifiers ≠ t.spentNullifiers)
      (same : nullifierRoot s.spentNullifiers = nullifierRoot t.spentNullifiers)
  | refusals (different : s.refusalReceipts ≠ t.refusalReceipts)
      (same : receiptsRoot s.refusalReceipts = receiptsRoot t.refusalReceipts)

private theorem sortedKeySet_eq_of_mem_iff {lo MAX : Nat} :
    ∀ {xs ys : List Nat}, ChainInBounds lo MAX xs → ChainInBounds lo MAX ys →
      (∀ k, k ∈ xs ↔ k ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => nomatch (h y).mpr List.mem_cons_self
  | x :: _, [], _, _, h => nomatch (h x).mp List.mem_cons_self
  | x :: xs, y :: ys, ⟨_, hxs⟩, ⟨_, hys⟩, h => by
    have hxy : x = y := by
      have hxIn : x ∈ y :: ys := (h x).mp List.mem_cons_self
      have hyIn : y ∈ x :: xs := (h y).mpr List.mem_cons_self
      rcases List.mem_cons.mp hxIn with rfl | hxTail
      · rfl
      · rcases List.mem_cons.mp hyIn with rfl | hyTail
        · rfl
        · have h1 := (chainInBounds_bounds hys).2 x hxTail
          have h2 := (chainInBounds_bounds hxs).2 y hyTail
          omega
    subst hxy
    congr 1
    apply sortedKeySet_eq_of_mem_iff hxs hys
    intro k
    have hxNotXs : x ∉ xs := fun hm => Nat.lt_irrefl x ((chainInBounds_bounds hxs).2 x hm).1
    have hxNotYs : x ∉ ys := fun hm => Nat.lt_irrefl x ((chainInBounds_bounds hys).2 x hm).1
    constructor
    · intro hk
      rcases List.mem_cons.mp ((h k).mp (List.mem_cons_of_mem _ hk)) with rfl | hyk
      · exact False.elim (hxNotXs hk)
      · exact hyk
    · intro hk
      rcases List.mem_cons.mp ((h k).mpr (List.mem_cons_of_mem _ hk)) with rfl | hxk
      · exact False.elim (hxNotYs hk)
      · exact hxk

/-- Two invariant openings of the settled state agree on the entire next
step, including refusal, unless a specific inner tree or chain has two openings
or the two state preimages collide. The verifier is fixed for both steps. -/
theorem settled_step_unique (v : Verifier) (s t : DirState) (a : DirectoryAction)
    (hs : DirInv s) (ht : DirInv t) (same : dirStateCommit s = dirStateCommit t) :
    directoryStep v s a = directoryStep v t a ∨ OpeningConflict s t ∨
      ∃ c : Digest50.Collision (turboShake12 0x1F),
        c.x = dirStatePreimage s ∧ c.y = dirStatePreimage t := by
  by_cases hp : dirStatePreimage s = dirStatePreimage t
  · obtain ⟨gap, recs, _, queue, top, ep, batch, nf, receipts, slot, window⟩ :=
      dirStatePreimage_inj hp
    by_cases entries : s.entries = t.entries
    case neg => exact .inr (.inl (.records entries
      (hs.recordRootConsistent.symm.trans (recs.trans ht.recordRootConsistent))))
    have keys : s.sortedKeys = t.sortedKeys :=
      sortedKeySet_eq_of_mem_iff hs.sortedValid ht.sortedValid fun k => by
        rw [hs.keyEntryBijection k, ht.keyEntryBijection k, entries]
    have wheel : s.leaseWheel = t.leaseWheel := hs.wheelConsistent.trans ht.wheelConsistent.symm
    by_cases pending : s.forcedQueue = t.forcedQueue ∧ s.queueHeadIdx = t.queueHeadIdx
    case neg =>
      have hne : s.forcedQueue ≠ t.forcedQueue ∨ s.queueHeadIdx ≠ t.queueHeadIdx := by
        by_cases hq : s.forcedQueue = t.forcedQueue
        · exact .inr fun hi => pending ⟨hq, hi⟩
        · exact .inl hq
      exact .inr (.inl (.queue hne queue))
    by_cases fees : s.spentNullifiers = t.spentNullifiers
    case neg => exact .inr (.inl (.fees fees nf))
    by_cases refusals : s.refusalReceipts = t.refusalReceipts
    case neg => exact .inr (.inl (.refusals refusals receipts))
    have eq : s = t := by
      cases s
      cases t
      rw [DirState.mk.injEq]
      exact
        ⟨gap, recs, wheel, pending.1, top, ep, batch, window, slot, keys, entries, fees, refusals, pending.2⟩
    exact .inl (congrArg (fun st => directoryStep v st a) eq)
  · exact .inr (.inr ⟨⟨_, _, hp, same⟩, rfl, rfl⟩)

/-! ### What L1 ordered is done or answered for -/

private theorem directoryStep_preserves_refusalReceipts {st st' : DirState} {act : DirectoryAction}
    (hStep : directoryStep v st act = some st') :
    ∀ r ∈ st.refusalReceipts, r ∈ st'.refusalReceipts := by
  intro r hr
  cases act with
  | register _ _ _ _ _ _ _ _ _ =>
    dsimp only [directoryStep] at hStep
    split at hStep
    · split at hStep <;> cases hStep; simpa using hr
    · cases hStep
  | updateOrRotate _ _ _ _ _ _ _ _ _ =>
    dsimp only [directoryStep] at hStep
    split at hStep
    · cases hStep
    · split at hStep <;> cases hStep
      exact hr
  | enqueueForced _ _ _ =>
    dsimp only [directoryStep] at hStep
    split at hStep <;> cases hStep
    exact hr
  | drainForced payload =>
    dsimp only [directoryStep] at hStep
    cases hQ : st.forcedQueue with
    | nil => rw [hQ] at hStep; cases hStep
    | cons item rest =>
      rw [hQ] at hStep
      dsimp only at hStep
      by_cases opened : forcedPayloadDigest payload = item.payloadDigest
      case neg => rw [ite_eq_right opened] at hStep; cases hStep
      rw [ite_eq_left opened] at hStep
      cases hCl : classifyRegistrationRefusal v.graceSlots st (certified v (item.statement st) payload) item.nameKey item.mode
                    item.leaseExpiry item.feeNullifier with
      | none =>
        rw [hCl] at hStep
        dsimp only at hStep
        split at hStep <;> cases hStep
        simpa using hr
      | some _ =>
        rw [hCl] at hStep; dsimp only at hStep; cases hStep
        exact List.mem_cons_of_mem _ hr
  | advanceClockWheel _ =>
    dsimp only [directoryStep] at hStep
    split at hStep <;> cases hStep
    exact hr
  | sealBatch _ =>
    dsimp only [directoryStep] at hStep
    split at hStep <;> cases hStep
    exact hr

private theorem directoryStep_preserves_forceWindow {st st' : DirState} {act : DirectoryAction}
    (hStep : directoryStep v st act = some st') :
    st'.forceWindow = st.forceWindow := by
  cases act with
  | register _ _ _ _ _ _ _ _ _ =>
    dsimp only [directoryStep] at hStep
    split at hStep
    · split at hStep <;> cases hStep; simp
    · cases hStep
  | updateOrRotate _ _ _ _ _ _ _ _ _ =>
    dsimp only [directoryStep] at hStep
    split at hStep
    · cases hStep
    · split at hStep <;> cases hStep; rfl
  | enqueueForced _ _ _ =>
    dsimp only [directoryStep] at hStep; split at hStep <;> cases hStep; rfl
  | drainForced payload =>
    dsimp only [directoryStep] at hStep
    cases hQ : st.forcedQueue with
    | nil => rw [hQ] at hStep; cases hStep
    | cons item rest =>
      rw [hQ] at hStep
      dsimp only at hStep
      by_cases opened : forcedPayloadDigest payload = item.payloadDigest
      case neg => rw [ite_eq_right opened] at hStep; cases hStep
      rw [ite_eq_left opened] at hStep
      cases hCl : classifyRegistrationRefusal v.graceSlots st (certified v (item.statement st) payload) item.nameKey item.mode
                    item.leaseExpiry item.feeNullifier with
      | none => rw [hCl] at hStep; dsimp only at hStep; split at hStep <;> cases hStep; simp
      | some _ => rw [hCl] at hStep; dsimp only at hStep; cases hStep; rfl
  | advanceClockWheel _ =>
    dsimp only [directoryStep] at hStep; split at hStep <;> cases hStep; rfl
  | sealBatch _ =>
    dsimp only [directoryStep] at hStep; split at hStep <;> cases hStep; rfl

private theorem directoryStep_clock_mono {st st' : DirState} {act : DirectoryAction}
    (h : directoryStep v st act = some st') : st.currentSlot.toNat ≤ st'.currentSlot.toNat := by
  cases act with
  | advanceClockWheel n | sealBatch n =>
    dsimp only [directoryStep] at h
    split at h
    · rename_i ok
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega)]
      omega
    · cases h
  | _ =>
    dsimp only [directoryStep] at h
    repeat' first | split at h | (cases h <;> simp)

/-- No step brings the clock to the slot in which an item of the queue is due. -/
private theorem directoryStep_clock_before_due {st st' : DirState} {act : DirectoryAction} {item : ForcedRegItem}
    (h : directoryStep v st act = some st') (queued : item ∈ st.forcedQueue)
    (open_ : st.currentSlot.toNat < item.enqueuedSlot + st.forceWindow.toNat) :
    st'.currentSlot.toNat < item.enqueuedSlot + st.forceWindow.toNat := by
  cases act with
  | advanceClockWheel n | sealBatch n =>
    dsimp only [directoryStep] at h
    split at h
    · rename_i ok
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      have before := of_decide_eq_true (List.all_eq_true.mp ok.2 item queued)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega)]
      exact before
    · cases h
  | _ =>
    dsimp only [directoryStep] at h
    repeat' first | split at h | (cases h <;> simpa using open_)

/-- The exact change made by a drain, even when identical requests or receipts already exist. -/
def ForcedDisposition (v : Verifier) (item : ForcedRegItem) (payload : List UInt8) (s t : DirState) : Prop :=
  forcedPayloadDigest payload = item.payloadDigest ∧
  (∃ tail, s.forcedQueue = item :: tail ∧ t.forcedQueue = tail) ∧
  (classifyRegistrationRefusal v.graceSlots s (certified v (item.statement s) payload)
      item.nameKey item.mode item.leaseExpiry item.feeNullifier = none ∧
    t.entries = (insertValidatedRegistration s item.nameKey item.mode item.ownerPin
      item.aeadCtDigest item.blobDigest item.leaseExpiry item.feeNullifier).entries ∧
    t.spentNullifiers = item.feeNullifier :: s.spentNullifiers ∨
   ∃ reason, classifyRegistrationRefusal v.graceSlots s (certified v (item.statement s) payload)
      item.nameKey item.mode item.leaseExpiry item.feeNullifier = some reason ∧
    t.refusalReceipts = ⟨item.enqueuedSlot, s.currentSlot.toNat, item.nameKey,
      item.feeNullifier, reason⟩ :: s.refusalReceipts)

private theorem directoryStep_settled_or_still_queued {st st' : DirState} {act : DirectoryAction}
    {item : ForcedRegItem}
    (hStep : directoryStep v st act = some st')
    (hIn : item ∈ st.forcedQueue) :
    item ∈ st'.forcedQueue ∨ (∃ payload, act = .drainForced payload ∧ ForcedDisposition v item payload st st') := by
  cases act with
  | register _ _ _ _ _ _ _ _ _ =>
    dsimp only [directoryStep] at hStep
    split at hStep
    · split at hStep <;> cases hStep
      · exact .inl (by simpa using hIn)
    · cases hStep
  | updateOrRotate _ _ _ _ _ _ _ _ _ =>
    dsimp only [directoryStep] at hStep
    split at hStep
    · cases hStep
    · split at hStep <;> cases hStep
      exact .inl hIn
  | enqueueForced _ _ _ =>
    dsimp only [directoryStep] at hStep
    split at hStep <;> cases hStep
    exact .inl (List.mem_append_left _ hIn)
  | drainForced payload =>
    dsimp only [directoryStep] at hStep
    cases hQ : st.forcedQueue with
    | nil => rw [hQ] at hIn; nomatch hIn
    | cons head rest =>
      rw [hQ] at hStep hIn
      dsimp only at hStep
      by_cases opened : forcedPayloadDigest payload = head.payloadDigest
      case neg => rw [ite_eq_right opened] at hStep; cases hStep
      rw [ite_eq_left opened] at hStep
      cases hCl : classifyRegistrationRefusal v.graceSlots st (certified v (head.statement st) payload) head.nameKey head.mode
                    head.leaseExpiry head.feeNullifier with
      | none =>
        rw [hCl] at hStep
        dsimp only at hStep
        split at hStep
        · cases hStep
          rcases List.mem_cons.mp hIn with rfl | hTail
          · exact .inr ⟨payload, rfl, opened, ⟨rest, hQ, rfl⟩, .inl ⟨hCl, rfl, by
              unfold insertValidatedRegistration; split <;> rfl⟩⟩
          · exact .inl hTail
        · cases hStep
      | some reason =>
        rw [hCl] at hStep
        dsimp only at hStep
        cases hStep
        rcases List.mem_cons.mp hIn with rfl | hTail
        · exact .inr ⟨payload, rfl, opened, ⟨rest, hQ, rfl⟩, .inr ⟨reason, hCl, rfl⟩⟩
        · exact .inl hTail
  | advanceClockWheel _ =>
    dsimp only [directoryStep] at hStep
    split at hStep <;> cases hStep
    exact .inl hIn
  | sealBatch _ =>
    dsimp only [directoryStep] at hStep
    split at hStep <;> cases hStep
    exact .inl hIn

private theorem directorySteps_preserve_refusalReceipts :
    ∀ (acts : List DirectoryAction) {u t : DirState}, directorySteps v u acts = some t →
      ∀ r ∈ u.refusalReceipts, r ∈ t.refusalReceipts
  | [], _, _, hs, _, hr => by
    simp only [directorySteps, Option.some.injEq] at hs
    exact hs ▸ hr
  | a :: rest, u, _, hs, r, hr => by
    simp only [directorySteps] at hs
    cases hx : directoryStep v u a with
    | none => rw [hx] at hs; cases hs
    | some u' =>
      rw [hx] at hs
      exact directorySteps_preserve_refusalReceipts rest hs r
        (directoryStep_preserves_refusalReceipts hx r hr)

/-- No batch is sealed while an item of the queue is due. -/
theorem sealBatch_refused_while_due (st : DirState) (item : ForcedRegItem) (batchSlot : Nat)
    (hMem : item ∈ st.forcedQueue) (hDue : item.enqueuedSlot + st.forceWindow.toNat ≤ batchSlot) :
    directoryStep v st (.sealBatch batchSlot) = none := by
  dsimp only [directoryStep]
  split
  · rename_i hOk
    simp only [Bool.and_eq_true] at hOk
    have hLt := of_decide_eq_true (List.all_eq_true.mp hOk.2 item hMem)
    omega
  · rfl

/-- The clock does not pass a queued item that is due either. -/
theorem advanceClockWheel_refused_while_due (st : DirState) (item : ForcedRegItem) (nextSlot : Nat)
    (hMem : item ∈ st.forcedQueue) (hDue : item.enqueuedSlot + st.forceWindow.toNat ≤ nextSlot) :
    directoryStep v st (.advanceClockWheel nextSlot) = none := by
  dsimp only [directoryStep]
  split
  · rename_i hOk
    simp only [Bool.and_eq_true] at hOk
    have hLt := of_decide_eq_true (List.all_eq_true.mp hOk.2 item hMem)
    omega
  · rfl

/-- **Whoever makes the steps, an item of the queue is taken before it is due.** From a state in which `item` waits and
its window is open, every run that ends with the clock at or past the end of that window has the step that took the item:
at a slot inside the window, by the payload that L1's entry commits to, and with the item's record made in that step or
a receipt written in it that says why not, which stays. -/
theorem forced_registration_uncensorable_within_window
    (acts : List DirectoryAction) (st₀ stₙ : DirState) (item : ForcedRegItem)
    (queued : item ∈ st₀.forcedQueue) (submitted : item.enqueuedSlot ≤ st₀.currentSlot.toNat)
    (open_ : st₀.currentSlot.toNat < item.enqueuedSlot + st₀.forceWindow.toNat)
    (run : directorySteps v st₀ acts = some stₙ)
    (due : item.enqueuedSlot + st₀.forceWindow.toNat ≤ stₙ.currentSlot.toNat) :
    ∃ (before after : List DirectoryAction) (payload : List UInt8) (s t : DirState),
      acts = before ++ .drainForced payload :: after ∧
      directorySteps v st₀ before = some s ∧ directoryStep v s (.drainForced payload) = some t ∧
      directorySteps v t after = some stₙ ∧
      item.enqueuedSlot ≤ s.currentSlot.toNat ∧
      s.currentSlot.toNat < item.enqueuedSlot + st₀.forceWindow.toNat ∧
      ForcedDisposition v item payload s t ∧
      ∀ r ∈ t.refusalReceipts, r ∈ stₙ.refusalReceipts := by
  induction acts generalizing st₀ with
  | nil =>
    simp only [directorySteps, Option.some.injEq] at run
    subst run
    omega
  | cons a rest ih =>
    simp only [directorySteps] at run
    cases step : directoryStep v st₀ a with
    | none => rw [step] at run; cases run
    | some st₁ =>
      rw [step] at run
      rcases directoryStep_settled_or_still_queued step queued with still | ⟨payload, rfl, disposed⟩
      · have window := directoryStep_preserves_forceWindow step
        obtain ⟨before, after, payload, s, t, eq, pre, drain, post, lo, hi, disp, keep⟩ :=
          ih st₁ still (Nat.le_trans submitted (directoryStep_clock_mono step))
            (by rw [window]; exact directoryStep_clock_before_due step queued open_) run (by rw [window]; exact due)
        rw [window] at hi
        refine ⟨a :: before, after, payload, s, t, by rw [eq]; rfl, ?_, drain, post, lo, hi, disp, keep⟩
        simp only [directorySteps, step]
        exact pre
      · exact ⟨[], rest, payload, st₀, st₁, rfl, rfl, step, run, submitted, open_, disposed,
          directorySteps_preserve_refusalReceipts _ run⟩

/-- The same from the entry itself: an item that L1's order puts into the queue of an account that keeps its invariant is
taken before its window is over in every run that lasts so long. -/
theorem enqueued_registration_is_answered (acts : List DirectoryAction) {st₀ stₙ : DirState}
    {item : ForcedRegItem} {enqPayload : List UInt8} {enqPaid : Bool}
    (inv : DirInv st₀) (run : directorySteps v st₀ (.enqueueForced item enqPayload enqPaid :: acts) = some stₙ)
    (due : item.enqueuedSlot + st₀.forceWindow.toNat ≤ stₙ.currentSlot.toNat) :
    ∃ (before after : List DirectoryAction) (payload : List UInt8) (s t : DirState),
      acts = before ++ .drainForced payload :: after ∧ directoryStep v s (.drainForced payload) = some t ∧
      directorySteps v t after = some stₙ ∧ item.enqueuedSlot ≤ s.currentSlot.toNat ∧
      s.currentSlot.toNat < item.enqueuedSlot + st₀.forceWindow.toNat ∧ ForcedDisposition v item payload s t ∧
      ∀ r ∈ t.refusalReceipts, r ∈ stₙ.refusalReceipts := by
  simp only [directorySteps] at run
  cases step : directoryStep v st₀ (.enqueueForced item enqPayload enqPaid) with
  | none => rw [step] at run; cases run
  | some st₁ =>
    rw [step] at run
    dsimp only [directoryStep] at step
    split at step
    · rename_i ok
      cases step
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      have pos := inv.windowPos
      obtain ⟨before, after, payload, s, t, eq, _, drain, post, lo, hi, disp, keep⟩ :=
        forced_registration_uncensorable_within_window acts
          { st₀ with forcedQueue := st₀.forcedQueue ++ [item], queueHeadIdx := if st₀.forcedQueue.isEmpty then 0 else st₀.queueHeadIdx }
          stₙ item (List.mem_append_right _ List.mem_cons_self)
          (Nat.le_of_eq ok.1.1.1.1.1) (by show st₀.currentSlot.toNat < item.enqueuedSlot + st₀.forceWindow.toNat; omega) run due
      exact ⟨before, after, payload, s, t, eq, drain, post, lo, hi, disp, keep⟩
    · cases step

private theorem trace_with_opening (v : Verifier) (payload : List UInt8) (digest : BitVec 256)
    (committed : forcedPayloadDigest payload = digest) :
    let item : ForcedRegItem :=
      { enqueuedSlot := 0, nameKey := 7#400, mode := .scopedPublic, ownerPin := 1#256,
        aeadCtDigest := 2#256, blobDigest := 3#256, leaseExpiry := 0, feeNullifier := 4#256,
        payloadDigest := digest }
    let st₀ : DirState := { DirState.genesis Digest50.zero with forcedQueue := [item] }
    item ∈ st₀.forcedQueue ∧
    item.enqueuedSlot ≤ st₀.currentSlot.toNat ∧
    st₀.currentSlot.toNat < item.enqueuedSlot + st₀.forceWindow.toNat ∧
    directoryStep v st₀ (.sealBatch 16) = none ∧
    directoryStep v st₀ (.advanceClockWheel 1000) = none ∧
    (directorySteps v st₀ ([DirectoryAction.drainForced payload] ++ [.sealBatch 16])).isSome = true := by
  intro item st₀
  have mem : item ∈ st₀.forcedQueue := List.mem_cons_self
  have due : item.enqueuedSlot + st₀.forceWindow.toNat ≤ 16 := Nat.le_refl 16
  refine ⟨mem, Nat.le_refl 0, (by show 0 < 16; decide), sealBatch_refused_while_due _ _ _ mem due,
    advanceClockWheel_refused_while_due _ _ _ mem (Nat.le_trans due (by decide)), ?_⟩
  have q : st₀.forcedQueue = [item] := rfl
  simp only [List.cons_append, List.nil_append, directorySteps, directoryStep, q]
  have opened : forcedPayloadDigest payload = item.payloadDigest := committed
  rw [ite_eq_left opened]
  cases classifyRegistrationRefusal v.graceSlots st₀ (certified v (item.statement st₀) payload)
    item.nameKey item.mode item.leaseExpiry item.feeNullifier <;> rfl

/-- The premises of `forced_registration_uncensorable_within_window` are met together. With one item queued at
genesis, where the window is 16 slots, the batch at slot 16 is refused, and so is a clock that skips the window; taking
the item first and then sealing is a run. -/
theorem forced_registration_trace_witness (v : Verifier) :
    let item : ForcedRegItem :=
      { enqueuedSlot := 0, nameKey := 7#400, mode := .scopedPublic, ownerPin := 1#256,
        aeadCtDigest := 2#256, blobDigest := 3#256, leaseExpiry := 0, feeNullifier := 4#256,
        payloadDigest := forcedPayloadDigest [] }
    let st₀ : DirState := { DirState.genesis Digest50.zero with forcedQueue := [item] }
    item ∈ st₀.forcedQueue ∧
    item.enqueuedSlot ≤ st₀.currentSlot.toNat ∧
    st₀.currentSlot.toNat < item.enqueuedSlot + st₀.forceWindow.toNat ∧
    directoryStep v st₀ (.sealBatch 16) = none ∧
    directoryStep v st₀ (.advanceClockWheel 1000) = none ∧
    (directorySteps v st₀ ([DirectoryAction.drainForced []] ++ [.sealBatch 16])).isSome = true := by
  exact trace_with_opening v [] (forcedPayloadDigest []) rfl

#assert_std_axioms trace_with_opening
#assert_std_axioms settled_step_unique wrong_forced_payload_refused
#assert_std_axioms dirStatePreimage_length certified_locator register_requires_certificate update_requires_owner
#assert_std_axioms maxKey400_pos
#assert_std_axioms NameMode.toByte_inj
#assert_std_axioms chainInBounds_bounds
#assert_std_axioms chainInBounds_nodup
#assert_std_axioms gapsFrom_validBounds
#assert_std_axioms gapsFrom_pairwiseDisjoint
#assert_std_axioms gapsFrom_lo_iff
#assert_std_axioms gapsFrom_covers
#assert_std_axioms gapsOfKeys_partitions
#assert_std_axioms mem_insertSortedKey
#assert_std_axioms insertSortedKey_chain
#assert_std_axioms mem_removeSortedKeys
#assert_std_axioms removeSortedKeys_chain
#assert_std_axioms bitVec256ToLeBytes_length
#assert_std_axioms dirStatePreimage_inj
#assert_std_axioms directoryGenesis_inv
#assert_std_axioms DirInv.partitionsDomain
#assert_std_axioms findDirEntry?_some
#assert_std_axioms findDirEntry?_none
#assert_std_axioms map_nameKey_replaceDirEntry
#assert_std_axioms mem_replaceDirEntry
#assert_std_axioms mem_updateWheelEntry
#assert_std_axioms classifyRegistrationRefusal_none
#assert_std_axioms insertValidatedRegistration_preserves_inv
#assert_std_axioms eq_of_nameKey
#assert_std_axioms advanceClockWheel_preserves_non_globalHandle
#assert_std_axioms unauthorized_updateOrRotate_refused
#assert_std_axioms directoryStep_preserves_refusalReceipts
#assert_std_axioms directoryStep_preserves_forceWindow
#assert_std_axioms directoryStep_clock_mono directoryStep_clock_before_due
#assert_std_axioms directoryStep_settled_or_still_queued
#assert_std_axioms directorySteps_preserve_refusalReceipts
#assert_std_axioms directoryStep_preserves_inv
#assert_std_axioms forcedQueueHead_binds
#assert_std_axioms lastProof_universal_kt_auditor_no_split_view
#assert_std_axioms sealBatch_refused_while_due advanceClockWheel_refused_while_due enqueued_registration_is_answered
#assert_std_axioms forced_registration_uncensorable_within_window
#assert_std_axioms forced_registration_trace_witness

end PanZk.Zkvm.ObliviousDirectoryAccount
