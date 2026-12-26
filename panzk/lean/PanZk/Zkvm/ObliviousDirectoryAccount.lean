-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Digest50
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import Dsig.Compiler.SlabKeccak
import Dsig.Compiler.FutamuraSlabEmit
import Dsig.Spine.StatelessGapAndClockWheel
import Dsig.Prelude.CountingGame
import Dsig.Prelude.ProbabilisticRelationalHoare
import PanZk.Bushel.Authmesh
import PanZk.Zkvm.SolanaSquaredL2

/-!
# An account that is a directory of names

The state of the account, what its commitment is of, and the only steps from one state to the next. Rust:
`panzk_zkvm::solana_squared::oblivious_directory_account`.

* `directoryStep_preserves_inv`: the gaps between the registered keys divide the domain, a key has one record,
  and the leases that run out are those of the global handles.
* `lastProof_universal_kt_auditor_no_split_view`: two readers who hold the account of one ledger state have the
  same roots, queue, evaluation key and counters, or the two preimages they hashed collide under `TurboSHAKE256`.
* `forced_registration_uncensorable_within_window`: no batch is sealed while a registration that L1 ordered is due,
  and one that was taken from the queue is registered or has a receipt that says why not.

An item of the queue is committed to with its owner, its record and the digest of the payload that has its proof
(`forcedQueueHead_binds`). With the key alone, one queue could be opened with two proofs, a good and a bad one.
Whether a proof is good (`proofValid`) and whom a caller acts for (`AuthCtx`) are inputs of the step.
-/

namespace PanZk.Zkvm.ObliviousDirectoryAccount

open Dsig
open Dsig.Compiler.SlabKeccak (le8)
open Dsig.Compiler.FutamuraSlabEmit (turboShake12)
open Dsig.Spine.StatelessGapAndClockWheel (GapLeaf PartitionsDomain InSomeGap)
open Dsig.Prelude.CountingGame (qsum natAbsDiff natAbsDiff_self)
open Dsig.Prelude.ProbabilisticRelationalHoare (Dist)
open PanZk.Bushel (PrincipalId ObjectName Target GrantScope AuthGrant AuthCtx)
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

/-- 256-bit `Authmesh` principal pin (`PrincipalGenesis::of_key` prefix), whose low 64 bits
name the `PanZk.Bushel.PrincipalId`. -/
abbrev PrincipalPin := BitVec 256

/-- Extract the 64-bit `PrincipalId` pinned by a 256-bit `PrincipalPin`. -/
def pinnedPrincipal (pin : PrincipalPin) : PrincipalId :=
  pin.setWidth 64

/-- Canonical `"DRGNAME1"` little-endian `BushelId` for directory object authority checks. -/
def namingBushelId : BushelId := 0x31454D414E475244#64

/-- `Authmesh` operation bit 0: update record payload while keeping `ownerPin`. -/
def opNameUpdate : Nat := 0

/-- `Authmesh` operation bit 1: rotate `ownerPin` to a new controller principal. -/
def opNameRotate : Nat := 1

/-- Canonical `Authmesh` `Target` for a 50-byte `nameKey`. -/
def nameTarget (nameKey : Digest50) : Target :=
  ⟨namingBushelId, nameKey⟩

theorem nameTarget_inj {k₁ k₂ : Digest50} (h : nameTarget k₁ = nameTarget k₂) : k₁ = k₂ := by
  injection h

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

/-- Domain tag `"DRGDIR/STATE/v2"` (15 ASCII bytes). -/
def dirStateTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x44, 0x49, 0x52, 0x2F, 0x53, 0x54, 0x41, 0x54, 0x45, 0x2F, 0x76, 0x32]

/-- Domain tag `"DRGDIR/GAP/v2"` (13 ASCII bytes). -/
def dirGapTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x44, 0x49, 0x52, 0x2F, 0x47, 0x41, 0x50, 0x2F, 0x76, 0x32]

/-- Domain tag `"DRGDIR/REC/v2"` (13 ASCII bytes). -/
def dirRecTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x44, 0x49, 0x52, 0x2F, 0x52, 0x45, 0x43, 0x2F, 0x76, 0x32]

/-- Domain tag `"DRGDIR/WHEEL/v2"` (15 ASCII bytes). -/
def dirWheelTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x44, 0x49, 0x52, 0x2F, 0x57, 0x48, 0x45, 0x45, 0x4C, 0x2F, 0x76, 0x32]

/-- Domain tag `"DRGDIR/FORCE/v2"` (15 ASCII bytes). -/
def dirForceTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x44, 0x49, 0x52, 0x2F, 0x46, 0x4F, 0x52, 0x43, 0x45, 0x2F, 0x76, 0x32]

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
  proofValid : Bool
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

/-- Rolling `TurboSHAKE256` commitment over live sorted-gap leaves. -/
def computeGapRoot (leaves : List GapLeaf) : Digest50 :=
  leaves.foldl
    (fun acc g =>
      turboShake12 0x1F
        (dirGapTag ++ acc.toLeBytes ++
          Digest50.toLeBytes (BitVec.ofNat 400 g.lo) ++ Digest50.toLeBytes (BitVec.ofNat 400 g.hi)))
    Digest50.zero

/-- Rolling `TurboSHAKE256` commitment over active `DirEntry` records. -/
def computeRecordRoot (entries : List DirEntry) : Digest50 :=
  entries.foldl
    (fun acc e =>
      turboShake12 0x1F
        (dirRecTag ++ acc.toLeBytes ++ e.nameKey.toLeBytes ++ [e.mode.toByte] ++
          le8 (BitVec.ofNat 64 e.recordSeq) ++ bitVec256ToLeBytes e.ownerPin ++
          bitVec256ToLeBytes e.aeadCtDigest ++ bitVec256ToLeBytes e.blobDigest ++
          le8 (BitVec.ofNat 64 e.leaseExpiry)))
    Digest50.zero

/-- Rolling `TurboSHAKE256` commitment over the `4×64` lease expiry wheel. -/
def leaseWheelCommit (wheel : List LeaseWheelEntry) : Digest50 :=
  wheel.foldl
    (fun acc w =>
      turboShake12 0x1F
        (dirWheelTag ++ acc.toLeBytes ++ le8 (BitVec.ofNat 64 w.expirySlot) ++ w.nameKey.toLeBytes))
    Digest50.zero

/-- What the queue's chain takes in for an item: all that decides what the item does. -/
def forcedItemPreimage (acc : Digest50) (item : ForcedRegItem) : List UInt8 :=
  dirForceTag ++ acc.toLeBytes ++ le8 (BitVec.ofNat 64 item.enqueuedSlot) ++
    item.nameKey.toLeBytes ++ [item.mode.toByte] ++ bitVec256ToLeBytes item.feeNullifier ++
    bitVec256ToLeBytes item.ownerPin ++ bitVec256ToLeBytes item.aeadCtDigest ++
    bitVec256ToLeBytes item.blobDigest ++ le8 (BitVec.ofNat 64 item.leaseExpiry) ++
    bitVec256ToLeBytes item.payloadDigest

/-- Rolling `TurboSHAKE256` commitment over pending L1 forced-inclusion items. -/
def forcedQueueHead (q : List ForcedRegItem) : Digest50 :=
  q.foldl (fun acc item => turboShake12 0x1F (forcedItemPreimage acc item)) Digest50.zero

theorem bitVec256ToLeBytes_length (v : BitVec 256) : (bitVec256ToLeBytes v).length = 32 := by
  simp [bitVec256ToLeBytes]

/-- Two items after one chain have the same payload and the same owner, or their two preimages collide. The
collision is the one of these two preimages: that some collision exists is true of every hash to 50 bytes. -/
theorem forcedQueueHead_binds {acc : Digest50} {a b : ForcedRegItem}
    (h : turboShake12 0x1F (forcedItemPreimage acc a) = turboShake12 0x1F (forcedItemPreimage acc b)) :
    (bitVec256ToLeBytes a.payloadDigest = bitVec256ToLeBytes b.payloadDigest ∧
      bitVec256ToLeBytes a.ownerPin = bitVec256ToLeBytes b.ownerPin ∧
      a.nameKey = b.nameKey) ∨
    (∃ c : Digest50.Collision (turboShake12 0x1F),
      c.x = forcedItemPreimage acc a ∧ c.y = forcedItemPreimage acc b) := by
  by_cases hPre : forcedItemPreimage acc a = forcedItemPreimage acc b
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
  forceWindow : Nat
  currentSlot : Nat
  sortedKeys : List Nat
  entries : List DirEntry
  spentNullifiers : List (BitVec 256)
  refusalReceipts : List ForcedRefusalReceipt
  deriving DecidableEq, Repr

/-- Exact 281-byte `"DRGDIR/STATE/v2"` preimage committed on-ledger in `VkAccount.commitment`. -/
def dirStatePreimage (st : DirState) : List UInt8 :=
  dirStateTag ++
  st.gapRoot.toLeBytes ++
  st.recordRoot.toLeBytes ++
  (leaseWheelCommit st.leaseWheel).toLeBytes ++
  (forcedQueueHead st.forcedQueue).toLeBytes ++
  st.toprfKeyCommit.toLeBytes ++
  le8 st.epoch ++
  le8 st.batchSeq

@[simp] theorem dirStatePreimage_length (st : DirState) :
    (dirStatePreimage st).length = 281 := by
  simp [dirStatePreimage, dirStateTag, le8]

/-- 50-byte (`Digest50`) commitment of `DirState`:
`TurboSHAKE256("DRGDIR/STATE/v2" || gapRoot || recordRoot || leaseWheelCommit || forcedQueueHead || toprfKeyCommit || le8(epoch) || le8(batchSeq), 0x1F)[0..50]`. -/
def dirStateCommit (st : DirState) : Digest50 :=
  turboShake12 0x1F (dirStatePreimage st)

/-- Fixed-width preimage injectivity: equal 281-byte `"DRGDIR/STATE/v2"` preimages uniquely
pin `(gapRoot, recordRoot, leaseWheelCommit, forcedQueueHead, toprfKeyCommit, epoch, batchSeq)`. -/
theorem dirStatePreimage_inj {s₁ s₂ : DirState}
    (h : dirStatePreimage s₁ = dirStatePreimage s₂) :
    s₁.gapRoot = s₂.gapRoot ∧
    s₁.recordRoot = s₂.recordRoot ∧
    leaseWheelCommit s₁.leaseWheel = leaseWheelCommit s₂.leaseWheel ∧
    forcedQueueHead s₁.forcedQueue = forcedQueueHead s₂.forcedQueue ∧
    s₁.toprfKeyCommit = s₂.toprfKeyCommit ∧
    s₁.epoch = s₂.epoch ∧
    s₁.batchSeq = s₂.batchSeq := by
  unfold dirStatePreimage at h
  simp only [List.append_assoc] at h
  have h1 := List.append_cancel_left h
  obtain ⟨hGap, r1⟩ := List.append_inj h1 (by simp)
  obtain ⟨hRec, r2⟩ := List.append_inj r1 (by simp)
  obtain ⟨hWhl, r3⟩ := List.append_inj r2 (by simp)
  obtain ⟨hFrc, r4⟩ := List.append_inj r3 (by simp)
  obtain ⟨hTop, r5⟩ := List.append_inj r4 (by simp)
  obtain ⟨hEp, hBs⟩ := List.append_inj r5 (by simp [le8])
  exact ⟨Digest50.toLeBytes_inj hGap,
         Digest50.toLeBytes_inj hRec,
         Digest50.toLeBytes_inj hWhl,
         Digest50.toLeBytes_inj hFrc,
         Digest50.toLeBytes_inj hTop,
         PanZk.Zkvm.SolanaSquared.le8_inj hEp,
         PanZk.Zkvm.SolanaSquared.le8_inj hBs⟩

/-- Genesis `DirState` with empty `[⟨0, 2^400 - 1⟩]` gap interval and `forceWindow = max win 1`. -/
def DirState.genesis (toprfKey : Digest50) (win : Nat := 16) : DirState :=
  let keys : List Nat := []
  let entries : List DirEntry := []
  { gapRoot := computeGapRoot (gapsOfKeys maxKey400 keys)
    recordRoot := computeRecordRoot entries
    leaseWheel := []
    forcedQueue := []
    toprfKeyCommit := toprfKey
    epoch := 0#64
    batchSeq := 0#64
    forceWindow := max win 1
    currentSlot := 0
    sortedKeys := keys
    entries := entries
    spentNullifiers := []
    refusalReceipts := [] }

/-- Structural and cryptographic invariant of `ObliviousDirectoryAccount`. -/
structure DirInv (st : DirState) : Prop where
  windowPos : 0 < st.forceWindow
  sortedValid : SortedKeySet maxKey400 st.sortedKeys
  gapRootConsistent : st.gapRoot = computeGapRoot (gapsOfKeys maxKey400 st.sortedKeys)
  recordRootConsistent : st.recordRoot = computeRecordRoot st.entries
  entriesUnique : (st.entries.map DirEntry.nameKey).Nodup
  entriesSeqPos : ∀ e ∈ st.entries, 1 ≤ e.recordSeq
  keyEntryBijection : ∀ k : Nat, k ∈ st.sortedKeys ↔ ∃ e ∈ st.entries, e.nameKey.toNat = k
  wheelConsistent :
    ∀ w : LeaseWheelEntry, w ∈ st.leaseWheel ↔
      ∃ e ∈ st.entries, e.mode = .globalHandle ∧ w.nameKey = e.nameKey ∧ w.expirySlot = e.leaseExpiry

theorem directoryGenesis_inv (toprfKey : Digest50) (win : Nat := 16) :
    DirInv (DirState.genesis toprfKey win) where
  windowPos := by simp [DirState.genesis]; omega
  sortedValid := maxKey400_pos
  gapRootConsistent := rfl
  recordRootConsistent := rfl
  entriesUnique := List.Pairwise.nil
  entriesSeqPos := fun _ h => nomatch h
  keyEntryBijection := fun _ => by simp [DirState.genesis]
  wheelConsistent := fun _ => by simp [DirState.genesis]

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

/-- Classify whether a registration candidate can land in `st`, returning `none` if valid or
`some reason` with the exact deterministic refusal cause. -/
def classifyRegistrationRefusal (st : DirState) (proofValid : Bool) (nameKey : Digest50)
    (mode : NameMode) (leaseExpiry : Nat) (feeNullifier : BitVec 256) :
    Option ForcedRefusalReason :=
  if !proofValid then some .invalidZeroRevealProof
  else if !(decide (0 < nameKey.toNat ∧ nameKey.toNat < maxKey400)) then some .keyOutOfOpenDomain
  else if (findDirEntry? nameKey st.entries).isSome then some .keyAlreadyRegistered
  else if st.spentNullifiers.contains feeNullifier then some .duplicateFeeNullifier
  else if (mode == .globalHandle) && decide (leaseExpiry ≤ st.currentSlot) then some .expiredLeaseAtArrival
  else none

/-- The right that an update asks of its caller: another owner is a rotation. -/
def rightAsked (newOwnerPin oldOwnerPin : PrincipalPin) : Nat :=
  if newOwnerPin == oldOwnerPin then opNameUpdate else opNameRotate

/-- Internal validated insertion helper shared by `Register` and `DrainForced`. -/
def insertValidatedRegistration (st : DirState) (nameKey : Digest50) (mode : NameMode)
    (ownerPin : PrincipalPin) (aeadCtDigest blobDigest : BitVec 256)
    (leaseExpiry : Nat) (feeNullifier : BitVec 256) : DirState :=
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
  let wheel' :=
    if mode == .globalHandle then ⟨leaseExpiry, nameKey⟩ :: st.leaseWheel
    else st.leaseWheel
  { st with
    sortedKeys := keys'
    entries := entries'
    gapRoot := computeGapRoot (gapsOfKeys maxKey400 keys')
    recordRoot := computeRecordRoot entries'
    leaseWheel := wheel'
    spentNullifiers := feeNullifier :: st.spentNullifiers }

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
      (proofValid : Bool)
  | updateOrRotate
      (nameKey : Digest50)
      (newSeq : Nat)
      (newOwnerPin : PrincipalPin)
      (newCtDigest : BitVec 256)
      (newBlobDigest : BitVec 256)
      (newLeaseExpiry : Nat)
      (callerPin : PrincipalPin)
      (authCtx : AuthCtx)
  | enqueueForced (item : ForcedRegItem)
  | drainForced
  | advanceClockWheel (nextSlot : Nat)
  | sealBatch (batchSlot : Nat)

/-- Total step function of `ObliviousDirectoryAccount`. -/
def directoryStep (st : DirState) : DirectoryAction → Option DirState
  | .register nameKey mode ownerPin ctDig blobDig leaseExp feeNf proofOk =>
    match classifyRegistrationRefusal st proofOk nameKey mode leaseExp feeNf with
    | some _ => none
    | none => some (insertValidatedRegistration st nameKey mode ownerPin ctDig blobDig leaseExp feeNf)
  | .updateOrRotate nameKey newSeq newOwnerPin newCtDig newBlobDig newLeaseExp callerPin authCtx =>
    match findDirEntry? nameKey st.entries with
    | none => none
    | some oldEntry =>
      let reqOp := rightAsked newOwnerPin oldEntry.ownerPin
      let callerMatches := pinnedPrincipal callerPin == authCtx.caller
      let authorized := authCtx.actsForSelf (nameTarget nameKey) reqOp == pinnedPrincipal oldEntry.ownerPin
      let seqOk := decide (newSeq = oldEntry.recordSeq + 1)
      let leaseOk := !(oldEntry.mode == .globalHandle) || decide (st.currentSlot < newLeaseExp)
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
        let wheel' :=
          if oldEntry.mode == .globalHandle then updateWheelEntry nameKey newLeaseExp st.leaseWheel
          else st.leaseWheel
        some { st with
          entries := entries'
          recordRoot := computeRecordRoot entries'
          leaseWheel := wheel' }
      else none
  | .enqueueForced item =>
    if item.enqueuedSlot == st.currentSlot then
      some { st with forcedQueue := st.forcedQueue ++ [item] }
    else none
  | .drainForced =>
    match st.forcedQueue with
    | [] => none
    | item :: rest =>
      match classifyRegistrationRefusal st item.proofValid item.nameKey item.mode
              item.leaseExpiry item.feeNullifier with
      | none =>
        let stInserted := insertValidatedRegistration st item.nameKey item.mode item.ownerPin
          item.aeadCtDigest item.blobDigest item.leaseExpiry item.feeNullifier
        some { stInserted with forcedQueue := rest }
      | some reason =>
        let receipt : ForcedRefusalReceipt := {
          enqueuedSlot := item.enqueuedSlot
          settledSlot := st.currentSlot
          nameKey := item.nameKey
          feeNullifier := item.feeNullifier
          reason := reason
        }
        some { st with
          forcedQueue := rest
          refusalReceipts := receipt :: st.refusalReceipts }
  | .advanceClockWheel nextSlot =>
    if decide (st.currentSlot ≤ nextSlot) then
      let entries' := st.entries.filter (fun e => !isExpiredGlobalHandle nextSlot e)
      let evictedKeyPred : Nat → Bool := fun k =>
        st.entries.any (fun e => decide (e.nameKey.toNat = k) && isExpiredGlobalHandle nextSlot e)
      let keys' := removeSortedKeys evictedKeyPred st.sortedKeys
      let wheel' := st.leaseWheel.filter (fun w => decide (nextSlot < w.expirySlot))
      some { st with
        currentSlot := nextSlot
        sortedKeys := keys'
        entries := entries'
        gapRoot := computeGapRoot (gapsOfKeys maxKey400 keys')
        recordRoot := computeRecordRoot entries'
        leaseWheel := wheel' }
    else none
  | .sealBatch batchSlot =>
    let noSlotRegression := decide (st.currentSlot ≤ batchSlot)
    let noOverdueForced := st.forcedQueue.all (fun item => decide (batchSlot < item.enqueuedSlot + st.forceWindow))
    if noSlotRegression && noOverdueForced then
      some { st with
        currentSlot := batchSlot
        batchSeq := st.batchSeq + 1#64 }
    else none

/-- Multi-step execution of `ObliviousDirectoryAccount`. -/
def directorySteps : DirState → List DirectoryAction → Option DirState
  | st, [] => some st
  | st, a :: as =>
    match directoryStep st a with
    | none => none
    | some st' => directorySteps st' as

private theorem classifyRegistrationRefusal_none {st : DirState} {proofOk : Bool}
    {nameKey : Digest50} {mode : NameMode} {leaseExp : Nat} {feeNf : BitVec 256}
    (h : classifyRegistrationRefusal st proofOk nameKey mode leaseExp feeNf = none) :
    proofOk = true ∧
    0 < nameKey.toNat ∧ nameKey.toNat < maxKey400 ∧
    findDirEntry? nameKey st.entries = none ∧
    feeNf ∉ st.spentNullifiers ∧
    (mode = .globalHandle → st.currentSlot < leaseExp) := by
  unfold classifyRegistrationRefusal at h
  cases proofOk with
  | false => simp at h
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hDom : 0 < nameKey.toNat ∧ nameKey.toNat < maxKey400
    · simp only [decide_eq_true hDom, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hFind : findDirEntry? nameKey st.entries with
      | some _ => simp [hFind] at h
      | none =>
        simp only [hFind, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
        cases hCont : st.spentNullifiers.contains feeNf with
        | true => rw [hCont] at h; simp at h
        | false =>
          rw [hCont] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hNotNf : feeNf ∉ st.spentNullifiers := fun hm => by
            rw [List.contains_iff_mem.mpr hm] at hCont; cases hCont
          refine ⟨rfl, hDom.1, hDom.2, rfl, hNotNf, ?_⟩
          intro hMode
          subst hMode
          by_cases hExp : leaseExp ≤ st.currentSlot
          · simp [hExp] at h
          · omega
    · simp [hDom] at h

private theorem insertValidatedRegistration_preserves_inv {st : DirState} (hInv : DirInv st)
    {proofOk : Bool} {nameKey : Digest50} {mode : NameMode} {ownerPin : PrincipalPin}
    {ctDig blobDig : BitVec 256} {leaseExp : Nat} {feeNf : BitVec 256}
    (hOk : classifyRegistrationRefusal st proofOk nameKey mode leaseExp feeNf = none) :
    DirInv (insertValidatedRegistration st nameKey mode ownerPin ctDig blobDig leaseExp feeNf) := by
  obtain ⟨_, hk0, hkM, hFindNone, _, _⟩ := classifyRegistrationRefusal_none hOk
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
      simp only [insertValidatedRegistration, List.map_cons, List.nodup_cons]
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
      simp only [insertValidatedRegistration, mem_insertSortedKey, List.mem_cons, exists_eq_or_imp,
        hInv.keyEntryBijection k]
      constructor
      · rintro (rfl | hEx)
        · exact .inl rfl
        · exact .inr hEx
      · rintro (hEq | hEx)
        · exact .inl hEq.symm
        · exact .inr hEx
    wheelConsistent := by
      intro w
      cases hm : mode == .globalHandle with
      | true =>
        have hModeEq : mode = .globalHandle := eq_of_beq hm
        simp only [insertValidatedRegistration, hm, ↓reduceIte, List.mem_cons,
          hInv.wheelConsistent w, exists_eq_or_imp]
        constructor
        · rintro (rfl | ⟨e, heMem, heMode, hwK, hwE⟩)
          · exact .inl ⟨hModeEq, rfl, rfl⟩
          · exact .inr ⟨e, heMem, heMode, hwK, hwE⟩
        · rintro (⟨_, hwK, hwE⟩ | ⟨e, heMem, heMode, hwK, hwE⟩)
          · cases w; simp only at hwK hwE; subst hwK hwE; exact .inl rfl
          · exact .inr ⟨e, heMem, heMode, hwK, hwE⟩
      | false =>
        have hModeNe : mode ≠ .globalHandle := fun e => by rw [beq_iff_eq.mpr e] at hm; cases hm
        simp only [insertValidatedRegistration, hm, Bool.false_eq_true, ↓reduceIte,
          hInv.wheelConsistent w, List.mem_cons, exists_eq_or_imp]
        constructor
        · intro hEx; exact .inr hEx
        · rintro (⟨hM, _, _⟩ | hEx)
          · exact False.elim (hModeNe hM)
          · exact hEx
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
    (hInv : DirInv st) (hStep : directoryStep st act = some st') :
    DirInv st' ∧ PartitionsDomain maxKey400 (gapsOfKeys maxKey400 st'.sortedKeys) st'.sortedKeys := by
  suffices h : DirInv st' from ⟨h, h.partitionsDomain⟩
  cases act with
  | register nameKey mode ownerPin ctDig blobDig leaseExp feeNf proofOk =>
    dsimp only [directoryStep] at hStep
    cases hCl : classifyRegistrationRefusal st proofOk nameKey mode leaseExp feeNf with
    | some _ => rw [hCl] at hStep; cases hStep
    | none =>
      rw [hCl] at hStep
      cases hStep
      exact insertValidatedRegistration_preserves_inv hInv hCl
  | updateOrRotate nameKey newSeq newOwnerPin newCtDig newBlobDig newLeaseExp callerPin authCtx =>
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
        refine {
          windowPos := hInv.windowPos
          sortedValid := hInv.sortedValid
          gapRootConsistent := hInv.gapRootConsistent
          recordRootConsistent := rfl
          entriesUnique := by
            have hKeys := map_nameKey_replaceDirEntry (nameKey := nameKey) (newEntry := updated) rfl st.entries
            exact hKeys.symm ▸ hInv.entriesUnique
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
          wheelConsistent := by
            intro w
            dsimp only
            cases hm : oldEntry.mode == .globalHandle with
            | true =>
              have hModeG : oldEntry.mode = .globalHandle := eq_of_beq hm
              simp only [↓reduceIte, mem_updateWheelEntry]
              constructor
              · rintro (⟨rfl, _, _, _⟩ | ⟨hwMem, hwNe⟩)
                · exact ⟨updated, (hMemRep updated).mpr (.inl rfl), hModeG, rfl, rfl⟩
                · obtain ⟨e, heMem, heMode, hwK, hwE⟩ := (hInv.wheelConsistent w).mp hwMem
                  have heNe : e.nameKey ≠ nameKey := hwK ▸ hwNe
                  exact ⟨e, (hMemRep e).mpr (.inr ⟨heMem, heNe⟩), heMode, hwK, hwE⟩
              · rintro ⟨e, heRep, heMode, hwK, hwE⟩
                rcases (hMemRep e).mp heRep with rfl | ⟨heOld, heNe⟩
                · left
                  refine ⟨?_, ⟨oldEntry.leaseExpiry, nameKey⟩, ?_, rfl⟩
                  · cases w; simp only [updated] at hwK hwE; subst hwK hwE; rfl
                  · exact (hInv.wheelConsistent _).mpr ⟨oldEntry, hOldMem, hModeG, hOldKey.symm, rfl⟩
                · right
                  exact ⟨(hInv.wheelConsistent w).mpr ⟨e, heOld, heMode, hwK, hwE⟩, hwK.symm ▸ heNe⟩
            | false =>
              have hModeNe : oldEntry.mode ≠ .globalHandle := fun e => by
                rw [beq_iff_eq.mpr e] at hm; cases hm
              simp only [Bool.false_eq_true, ↓reduceIte, hInv.wheelConsistent w]
              constructor
              · rintro ⟨e, heMem, heMode, hwK, hwE⟩
                have heNe : e.nameKey ≠ nameKey := by
                  intro heq
                  have hSame : e = oldEntry :=
                    eq_of_nameKey hInv.entriesUnique heMem hOldMem (heq.trans hOldKey.symm)
                  subst hSame
                  exact hModeNe heMode
                exact ⟨e, (hMemRep e).mpr (.inr ⟨heMem, heNe⟩), heMode, hwK, hwE⟩
              · rintro ⟨e, heRep, heMode, hwK, hwE⟩
                rcases (hMemRep e).mp heRep with rfl | ⟨heOld, _⟩
                · exact False.elim (hModeNe heMode)
                · exact ⟨e, heOld, heMode, hwK, hwE⟩
        }
      · cases hStep
  | enqueueForced item =>
    dsimp only [directoryStep] at hStep
    split at hStep
    · cases hStep
      exact ⟨hInv.windowPos, hInv.sortedValid, hInv.gapRootConsistent, hInv.recordRootConsistent,
        hInv.entriesUnique, hInv.entriesSeqPos, hInv.keyEntryBijection, hInv.wheelConsistent⟩
    · cases hStep
  | drainForced =>
    dsimp only [directoryStep] at hStep
    cases hQ : st.forcedQueue with
    | nil => rw [hQ] at hStep; cases hStep
    | cons item rest =>
      rw [hQ] at hStep
      dsimp only at hStep
      cases hCl : classifyRegistrationRefusal st item.proofValid item.nameKey item.mode
                    item.leaseExpiry item.feeNullifier with
      | none =>
        rw [hCl] at hStep
        cases hStep
        have hIns := insertValidatedRegistration_preserves_inv (ownerPin := item.ownerPin)
          (ctDig := item.aeadCtDigest) (blobDig := item.blobDigest) hInv hCl
        exact ⟨hIns.windowPos, hIns.sortedValid, hIns.gapRootConsistent, hIns.recordRootConsistent,
          hIns.entriesUnique, hIns.entriesSeqPos, hIns.keyEntryBijection, hIns.wheelConsistent⟩
      | some reason =>
        rw [hCl] at hStep
        cases hStep
        exact ⟨hInv.windowPos, hInv.sortedValid, hInv.gapRootConsistent, hInv.recordRootConsistent,
          hInv.entriesUnique, hInv.entriesSeqPos, hInv.keyEntryBijection, hInv.wheelConsistent⟩
  | advanceClockWheel nextSlot =>
    dsimp only [directoryStep] at hStep
    split at hStep
    · cases hStep
      let evictedKeyPred : Nat → Bool := fun k =>
        st.entries.any (fun e => decide (e.nameKey.toNat = k) && isExpiredGlobalHandle nextSlot e)
      have hEntryKeyEq : ∀ {e₁ e₂ : DirEntry},
          e₁ ∈ st.entries → e₂ ∈ st.entries → e₁.nameKey.toNat = e₂.nameKey.toNat → e₁ = e₂ := by
        intro e₁ e₂ hm₁ hm₂ hkNat
        exact eq_of_nameKey hInv.entriesUnique hm₁ hm₂ (BitVec.eq_of_toNat_eq hkNat)
      have hMapFilterSub : ∀ (p : DirEntry → Bool) (es : List DirEntry),
          (es.map DirEntry.nameKey).Nodup → ((es.filter p).map DirEntry.nameKey).Nodup := by
        intro p es hnd
        induction es with
        | nil => exact List.Pairwise.nil
        | cons x xs ih =>
          have hc := List.nodup_cons.mp hnd
          unfold List.filter
          cases p x with
          | false => exact ih hc.2
          | true =>
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨?_, ih hc.2⟩
            intro hm
            obtain ⟨y, hyF, hyEq⟩ := List.mem_map.mp hm
            exact hc.1 (hyEq ▸ List.mem_map_of_mem (f := DirEntry.nameKey) (List.mem_filter.mp hyF).1)
      refine {
        windowPos := hInv.windowPos
        sortedValid := removeSortedKeys_chain evictedKeyPred hInv.sortedValid
        gapRootConsistent := rfl
        recordRootConsistent := rfl
        entriesUnique := hMapFilterSub _ st.entries hInv.entriesUnique
        entriesSeqPos := fun e he => hInv.entriesSeqPos e (List.mem_filter.mp he).1
        keyEntryBijection := by
          intro k
          rw [mem_removeSortedKeys, hInv.keyEntryBijection k]
          constructor
          · rintro ⟨⟨e, heMem, rfl⟩, hNotEv⟩
            refine ⟨e, List.mem_filter.mpr ⟨heMem, ?_⟩, rfl⟩
            cases hExp : isExpiredGlobalHandle nextSlot e with
            | false => rfl
            | true =>
              have hAny : evictedKeyPred e.nameKey.toNat = true :=
                List.any_eq_true.mpr ⟨e, heMem, by simp [hExp]⟩
              exact absurd (hAny.symm.trans hNotEv) (by decide)
          · rintro ⟨e, heFilt, rfl⟩
            obtain ⟨heMem, hKeep⟩ := List.mem_filter.mp heFilt
            refine ⟨⟨e, heMem, rfl⟩, ?_⟩
            cases hAny : evictedKeyPred e.nameKey.toNat with
            | false => exact hAny
            | true =>
              obtain ⟨e', he'Mem, he'Cond⟩ := List.any_eq_true.mp hAny
              simp only [Bool.and_eq_true, decide_eq_true_eq] at he'Cond
              have hSame := hEntryKeyEq he'Mem heMem he'Cond.1
              subst hSame
              rw [he'Cond.2] at hKeep; cases hKeep
        wheelConsistent := by
          intro w
          simp only [List.mem_filter, hInv.wheelConsistent w, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨e, heMem, heMode, hwK, hwE⟩, hLt⟩
            refine ⟨e, ⟨heMem, ?_⟩, heMode, hwK, hwE⟩
            have hNotLe : ¬ (e.leaseExpiry ≤ nextSlot) := by omega
            simp [isExpiredGlobalHandle, heMode, hNotLe]
          · rintro ⟨e, ⟨heMem, hKeep⟩, heMode, hwK, hwE⟩
            refine ⟨⟨e, heMem, heMode, hwK, hwE⟩, ?_⟩
            have hExpFalse : isExpiredGlobalHandle nextSlot e = false := by
              cases h : isExpiredGlobalHandle nextSlot e with
              | false => rfl
              | true => rw [h] at hKeep; cases hKeep
            simp only [isExpiredGlobalHandle, beq_iff_eq.mpr heMode, Bool.true_and,
              decide_eq_false_iff_not] at hExpFalse
            omega
      }
    · cases hStep
  | sealBatch batchSlot =>
    dsimp only [directoryStep] at hStep
    split at hStep
    · cases hStep
      exact ⟨hInv.windowPos, hInv.sortedValid, hInv.gapRootConsistent, hInv.recordRootConsistent,
        hInv.entriesUnique, hInv.entriesSeqPos, hInv.keyEntryBijection, hInv.wheelConsistent⟩
    · cases hStep

/-- `AdvanceClockWheel` evicts expired `GlobalHandle` leases while strictly preserving every
`ScopedSecret`, `ScopedPublic`, and `WebAttested` record regardless of `nextSlot`. -/
theorem advanceClockWheel_preserves_non_globalHandle {st st' : DirState} {nextSlot : Nat}
    (hStep : directoryStep st (.advanceClockWheel nextSlot) = some st')
    {e : DirEntry} (he : e ∈ st.entries) (hMode : e.mode ≠ .globalHandle) :
    e ∈ st'.entries := by
  dsimp only [directoryStep] at hStep
  split at hStep
  · cases hStep
    refine List.mem_filter.mpr ⟨he, ?_⟩
    have hBeqFalse : (e.mode == .globalHandle) = false :=
      beq_false_of_ne hMode
    simp [isExpiredGlobalHandle, hBeqFalse]
  · cases hStep

/-- Any `UpdateOrRotate` whose `AuthCtx` fails to confer `oldEntry.ownerPin`'s authority on
`nameTarget nameKey` (or whose sequence number is not `oldEntry.recordSeq + 1`) is refused. -/
theorem unauthorized_updateOrRotate_refused (st : DirState) (nameKey : Digest50)
    (newSeq : Nat) (newOwnerPin : PrincipalPin) (newCtDig newBlobDig : BitVec 256)
    (newLeaseExp : Nat) (callerPin : PrincipalPin) (authCtx : AuthCtx)
    (oldEntry : DirEntry) (hFind : findDirEntry? nameKey st.entries = some oldEntry)
    (hBad :
      authCtx.actsForSelf (nameTarget nameKey)
        (rightAsked newOwnerPin oldEntry.ownerPin) ≠
          pinnedPrincipal oldEntry.ownerPin ∨
      newSeq ≠ oldEntry.recordSeq + 1) :
    directoryStep st
      (.updateOrRotate nameKey newSeq newOwnerPin newCtDig newBlobDig newLeaseExp callerPin authCtx) =
      none := by
  dsimp only [directoryStep]
  rw [hFind]
  dsimp only
  split
  · rename_i hOk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOk
    rcases hBad with hNoAuth | hBadSeq
    · exact False.elim (hNoAuth hOk.1.1.2)
    · exact False.elim (hBadSeq hOk.1.2)
  · rfl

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
     forcedQueueHead clientView₁.forcedQueue = forcedQueueHead clientView₂.forcedQueue ∧
     clientView₁.toprfKeyCommit = clientView₂.toprfKeyCommit ∧
     clientView₁.epoch = clientView₂.epoch ∧
     clientView₁.batchSeq = clientView₂.batchSeq) ∨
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

/-! ### What L1 ordered is done or answered for -/

private theorem directoryStep_preserves_refusalReceipts {st st' : DirState} {act : DirectoryAction}
    (hStep : directoryStep st act = some st') :
    ∀ r ∈ st.refusalReceipts, r ∈ st'.refusalReceipts := by
  intro r hr
  cases act with
  | register _ _ _ _ _ _ _ _ =>
    dsimp only [directoryStep] at hStep
    split at hStep <;> cases hStep
    exact hr
  | updateOrRotate _ _ _ _ _ _ _ _ =>
    dsimp only [directoryStep] at hStep
    split at hStep
    · cases hStep
    · split at hStep <;> cases hStep
      exact hr
  | enqueueForced _ =>
    dsimp only [directoryStep] at hStep
    split at hStep <;> cases hStep
    exact hr
  | drainForced =>
    dsimp only [directoryStep] at hStep
    cases hQ : st.forcedQueue with
    | nil => rw [hQ] at hStep; cases hStep
    | cons item rest =>
      rw [hQ] at hStep
      dsimp only at hStep
      cases hCl : classifyRegistrationRefusal st item.proofValid item.nameKey item.mode
                    item.leaseExpiry item.feeNullifier with
      | none =>
        rw [hCl] at hStep; cases hStep; exact hr
      | some _ =>
        rw [hCl] at hStep; cases hStep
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
    (hStep : directoryStep st act = some st') :
    st'.forceWindow = st.forceWindow := by
  cases act with
  | register _ _ _ _ _ _ _ _ =>
    dsimp only [directoryStep] at hStep; split at hStep <;> cases hStep; rfl
  | updateOrRotate _ _ _ _ _ _ _ _ =>
    dsimp only [directoryStep] at hStep
    split at hStep
    · cases hStep
    · split at hStep <;> cases hStep; rfl
  | enqueueForced _ =>
    dsimp only [directoryStep] at hStep; split at hStep <;> cases hStep; rfl
  | drainForced =>
    dsimp only [directoryStep] at hStep
    cases hQ : st.forcedQueue with
    | nil => rw [hQ] at hStep; cases hStep
    | cons item rest =>
      rw [hQ] at hStep
      dsimp only at hStep
      cases hCl : classifyRegistrationRefusal st item.proofValid item.nameKey item.mode
                    item.leaseExpiry item.feeNullifier <;>
        rw [hCl] at hStep <;> cases hStep <;> rfl
  | advanceClockWheel _ =>
    dsimp only [directoryStep] at hStep; split at hStep <;> cases hStep; rfl
  | sealBatch _ =>
    dsimp only [directoryStep] at hStep; split at hStep <;> cases hStep; rfl

private theorem directoryStep_settled_or_still_queued {st st' : DirState} {act : DirectoryAction}
    {item : ForcedRegItem}
    (hStep : directoryStep st act = some st')
    (hIn : item ∈ st.forcedQueue) :
    item ∈ st'.forcedQueue ∨
    (act = .drainForced ∧
      ∃ e ∈ st'.entries, e.nameKey = item.nameKey ∧ e.recordSeq = 1 ∧ e.ownerPin = item.ownerPin) ∨
    (∃ r ∈ st'.refusalReceipts,
      r.enqueuedSlot = item.enqueuedSlot ∧
      r.nameKey = item.nameKey ∧
      r.feeNullifier = item.feeNullifier) := by
  cases act with
  | register _ _ _ _ _ _ _ _ =>
    dsimp only [directoryStep] at hStep
    split at hStep <;> cases hStep
    exact .inl hIn
  | updateOrRotate _ _ _ _ _ _ _ _ =>
    dsimp only [directoryStep] at hStep
    split at hStep
    · cases hStep
    · split at hStep <;> cases hStep
      exact .inl hIn
  | enqueueForced _ =>
    dsimp only [directoryStep] at hStep
    split at hStep <;> cases hStep
    exact .inl (List.mem_append_left _ hIn)
  | drainForced =>
    dsimp only [directoryStep] at hStep
    cases hQ : st.forcedQueue with
    | nil => rw [hQ] at hIn; nomatch hIn
    | cons head rest =>
      rw [hQ] at hStep hIn
      dsimp only at hStep
      cases hCl : classifyRegistrationRefusal st head.proofValid head.nameKey head.mode
                    head.leaseExpiry head.feeNullifier with
      | none =>
        rw [hCl] at hStep
        cases hStep
        rcases List.mem_cons.mp hIn with rfl | hTail
        · exact .inr (.inl ⟨rfl, _, List.mem_cons_self, rfl, rfl, rfl⟩)
        · exact .inl hTail
      | some reason =>
        rw [hCl] at hStep
        cases hStep
        rcases List.mem_cons.mp hIn with rfl | hTail
        · exact .inr (.inr ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩)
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
    ∀ (acts : List DirectoryAction) {u v : DirState}, directorySteps u acts = some v →
      ∀ r ∈ u.refusalReceipts, r ∈ v.refusalReceipts
  | [], _, _, hs, _, hr => by
    simp only [directorySteps, Option.some.injEq] at hs
    exact hs ▸ hr
  | a :: rest, u, _, hs, r, hr => by
    simp only [directorySteps] at hs
    cases hx : directoryStep u a with
    | none => rw [hx] at hs; cases hs
    | some u' =>
      rw [hx] at hs
      exact directorySteps_preserve_refusalReceipts rest hs r
        (directoryStep_preserves_refusalReceipts hx r hr)

/-- No batch is sealed while an item of the queue is due. -/
theorem sealBatch_refused_while_due (st : DirState) (item : ForcedRegItem) (batchSlot : Nat)
    (hMem : item ∈ st.forcedQueue) (hDue : item.enqueuedSlot + st.forceWindow ≤ batchSlot) :
    directoryStep st (.sealBatch batchSlot) = none := by
  dsimp only [directoryStep]
  split
  · rename_i hOk
    simp only [Bool.and_eq_true] at hOk
    have hLt := of_decide_eq_true (List.all_eq_true.mp hOk.2 item hMem)
    omega
  · rfl

/-- Where a batch is sealed at a slot by which `item` of the first state's queue is due, one of the steps before took
`item` from the queue. Either that step left a first record at the item's key with the item's owner, or the last state
has a receipt for the item. -/
theorem forced_registration_uncensorable_within_window :
    ∀ (acts : List DirectoryAction) (st₀ stₙ : DirState) (item : ForcedRegItem) (batchSlot : Nat),
      item ∈ st₀.forcedQueue →
      item.enqueuedSlot + st₀.forceWindow ≤ batchSlot →
      directorySteps st₀ (acts ++ [.sealBatch batchSlot]) = some stₙ →
      (∃ (before after : List DirectoryAction) (st : DirState),
        acts = before ++ .drainForced :: after ∧
        directorySteps st₀ (before ++ [.drainForced]) = some st ∧
        ∃ e ∈ st.entries, e.nameKey = item.nameKey ∧ e.recordSeq = 1 ∧ e.ownerPin = item.ownerPin) ∨
      (∃ r ∈ stₙ.refusalReceipts,
        r.enqueuedSlot = item.enqueuedSlot ∧
        r.nameKey = item.nameKey ∧
        r.feeNullifier = item.feeNullifier) := by
  intro acts
  induction acts with
  | nil =>
    intro st₀ stₙ item batchSlot hMem hDue hSteps
    simp only [List.nil_append, directorySteps] at hSteps
    rw [sealBatch_refused_while_due st₀ item batchSlot hMem hDue] at hSteps
    cases hSteps
  | cons a rest ih =>
    intro st₀ stₙ item batchSlot hMem hDue hSteps
    simp only [List.cons_append, directorySteps] at hSteps
    cases hOne : directoryStep st₀ a with
    | none => rw [hOne] at hSteps; cases hSteps
    | some st₁ =>
      rw [hOne] at hSteps
      have hDue₁ : item.enqueuedSlot + st₁.forceWindow ≤ batchSlot := by
        rw [directoryStep_preserves_forceWindow hOne]; exact hDue
      rcases directoryStep_settled_or_still_queued hOne hMem with
        hStill | ⟨ha, hLanded⟩ | ⟨r, hr, h1, h2, h3⟩
      · rcases ih st₁ stₙ item batchSlot hStill hDue₁ hSteps with
          ⟨before, after, st, hActs, hRun, hEntry⟩ | hReceipt
        · refine .inl ⟨a :: before, after, st, by rw [hActs]; rfl, ?_, hEntry⟩
          simp only [List.cons_append, directorySteps, hOne]
          exact hRun
        · exact .inr hReceipt
      · subst ha
        refine .inl ⟨[], rest, st₁, rfl, ?_, hLanded⟩
        simp only [List.nil_append, directorySteps, hOne]
      · exact .inr ⟨r, directorySteps_preserve_refusalReceipts _ hSteps r hr, h1, h2, h3⟩

/-- The premises of `forced_registration_uncensorable_within_window` are met together. With one item queued at
genesis, where the window is 16 slots, the batch at slot 16 is refused, and taking the item first and then sealing
is a run. -/
theorem forced_registration_trace_witness :
    let item : ForcedRegItem :=
      { enqueuedSlot := 0, nameKey := 7#400, mode := .scopedPublic, ownerPin := 1#256,
        aeadCtDigest := 2#256, blobDigest := 3#256, leaseExpiry := 0, feeNullifier := 4#256,
        payloadDigest := 5#256, proofValid := true }
    let st₀ : DirState := { DirState.genesis Digest50.zero with forcedQueue := [item] }
    item ∈ st₀.forcedQueue ∧
    item.enqueuedSlot + st₀.forceWindow ≤ 16 ∧
    directoryStep st₀ (.sealBatch 16) = none ∧
    (directorySteps st₀ ([DirectoryAction.drainForced] ++ [.sealBatch 16])).isSome = true := by
  decide +kernel

#assert_std_axioms maxKey400_pos
#assert_std_axioms NameMode.toByte_inj
#assert_std_axioms nameTarget_inj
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
#assert_std_axioms directoryStep_settled_or_still_queued
#assert_std_axioms directorySteps_preserve_refusalReceipts
#assert_std_axioms directoryStep_preserves_inv
#assert_std_axioms forcedQueueHead_binds
#assert_std_axioms lastProof_universal_kt_auditor_no_split_view
#assert_std_axioms sealBatch_refused_while_due
#assert_std_axioms forced_registration_uncensorable_within_window
#assert_std_axioms forced_registration_trace_witness

end PanZk.Zkvm.ObliviousDirectoryAccount
