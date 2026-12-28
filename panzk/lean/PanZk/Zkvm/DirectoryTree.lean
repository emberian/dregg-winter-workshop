-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import PanZk.Authmesh.Decision
import PanZk.Zkvm.ObliviousDirectoryAccount

/-!
# Names under names

A name's record can mount another principal's record under a segment, with a mask. `@org/team/alice/pay` is the
record of `@org`, the child that it mounts at `team`, the child which that one mounts at `alice`, and there the slot
`pay`. Every record on the way is an entry of the one directory account (`ObliviousDirectoryAccount`), so a walk is a
function of the account's state and of how a reader finds and opens an entry (`Reading`).

* `path_within_every_mount`: the authority at the end of a path is within the mask of every mount on it, and within the
  authority that the walk began with. Each of those mounts was gone through with the right to do so, and led to the
  record of the principal that it names.
* `ends_everything_under`: where the record at some point of a path has no mount for the next segment, every path
  through there ends, whatever comes after.
* `update_ends_everything_under`: so it is in the state after the owner's update of a record that leaves the mount out,
  and `ObliviousDirectoryAccount.update_requires_owner` says that nobody else makes such an update.
* `another_owner_ends`: a mount leads to no record but one of the principal that it names.

`hop` and `use` call `mount64` and `route64` of `PanZk.Authmesh.Decision`, which `dregg-authmesh` compiles and links.
`oblivious_naming::tree::walk` is the loop of `walk`: it finds a record by its opening under the account's roots.
-/

namespace PanZk.Zkvm.DirectoryTree

open Dsig
open PanZk.Authmesh.Decision
open PanZk.Zkvm.ObliviousDirectoryAccount

set_option autoImplicit false
set_option exponentiation.threshold 512

/-- A child of a record: the segment it is found by, the principal it is, the path of that principal's record, and what
the parent lets through. -/
structure Mount where
  segment : List UInt8
  child : PrincipalPin
  childPath : List UInt8
  mask : UInt64
  deriving DecidableEq

/-- A slot that ends a path: its name, its kind, and the operations of an agent's port. -/
structure Slot where
  name : List UInt8
  kind : UInt64
  ops : UInt64
  deriving DecidableEq

/-- What a record says, opened. -/
structure Opened where
  mounts : List Mount
  slots : List Slot
  deriving DecidableEq

/-- How a reader finds a principal's record at a path, and opens an entry. -/
structure Reading where
  key : PrincipalPin → List UInt8 → Digest50
  opens : DirEntry → Option Opened

/-- Word `i` of a principal, little-endian. -/
def pinWord (p : PrincipalPin) (i : Nat) : UInt64 := UInt64.ofBitVec (p.extractLsb' (64 * i) 64)

/-- `mount64` on two principals. -/
def under (auth mask : UInt64) (child owner : PrincipalPin) : UInt64 :=
  mount64 auth mask (pinWord child 0) (pinWord child 1) (pinWord child 2) (pinWord child 3)
    (pinWord owner 0) (pinWord owner 1) (pinWord owner 2) (pinWord owner 3)

/-- The record at `key` as the state has it, where the entry is good and opens. -/
def recordAt (R : Reading) (st : DirState) (key : Digest50) : Option Opened :=
  (resolveEntry? st key).bind R.opens

/-- The mount of a record at a segment. -/
def Opened.mount? (r : Opened) (seg : List UInt8) : Option Mount := r.mounts.find? (·.segment == seg)

/-- One step down: the child's record, and the authority there. -/
def hop (R : Reading) (st : DirState) (r : Opened) (auth : UInt64) (seg : List UInt8) :
    Option (Opened × UInt64) :=
  match r.mount? seg with
  | none => none
  | some m =>
    match resolveEntry? st (R.key m.child m.childPath) with
    | none => none
    | some e =>
      match R.opens e with
      | none => none
      | some c =>
        if under auth m.mask m.child e.ownerPin = 0 then none
        else some (c, under auth m.mask m.child e.ownerPin)

/-- A path of segments, from a record and an authority. -/
def walk (R : Reading) (st : DirState) : Opened → UInt64 → List (List UInt8) → Option (Opened × UInt64)
  | r, auth, [] => some (r, auth)
  | r, auth, seg :: rest =>
    match hop R st r auth seg with
    | none => none
    | some (c, a) => walk R st c a rest

/-- The slot at the end of a path, and what the path allows there. -/
def use (r : Opened) (auth : UInt64) (name : List UInt8) : Option (Slot × UInt64) :=
  match r.slots.find? (·.name == name) with
  | none => none
  | some s => if route64 auth s.kind s.ops = 0 then none else some (s, route64 auth s.kind s.ops)

/-! ## The words -/

/-- `a` allows nothing that `b` does not. -/
def Within (a b : UInt64) : Prop := a &&& b = a

theorem Within.refl (a : UInt64) : Within a a := UInt64.and_self

theorem Within.trans {a b c : UInt64} (h : Within a b) (k : Within b c) : Within a c := by
  unfold Within at *
  rw [← h, UInt64.and_assoc, k]

theorem within_left (a b : UInt64) : Within (a &&& b) a := by
  unfold Within
  rw [UInt64.and_comm a b, UInt64.and_assoc, UInt64.and_self]

theorem within_right (a b : UInt64) : Within (a &&& b) b := by
  unfold Within
  rw [UInt64.and_assoc, UInt64.and_self]

/-- An operation that the narrower authority has, the wider has. -/
theorem Within.permits {a b : UInt64} (h : Within a b) {bit : UInt64} (p : permits64 a bit = true) :
    permits64 b bit = true := by
  unfold permits64 at *
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at *
  refine ⟨p.1, fun z => p.2 ?_⟩
  have split : (a &&& b) >>> bit = a >>> bit &&& b >>> bit := by
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_shiftRight, UInt64.toBitVec_and, BitVec.ushiftRight_eq', BitVec.ushiftRight_and_distrib]
  rw [← h, split, ← UInt64.and_assoc, UInt64.and_comm 1, UInt64.and_assoc, z, UInt64.and_zero]

theorem pin_ext {p q : PrincipalPin} (h0 : pinWord p 0 = pinWord q 0) (h1 : pinWord p 1 = pinWord q 1)
    (h2 : pinWord p 2 = pinWord q 2) (h3 : pinWord p 3 = pinWord q 3) : p = q := by
  have b : ∀ i, pinWord p i = pinWord q i → p.extractLsb' (64 * i) 64 = q.extractLsb' (64 * i) 64 :=
    fun i h => congrArg UInt64.toBitVec h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bit : ∀ k, pinWord p k = pinWord q k → 64 * k ≤ i → i < 64 * k + 64 → p.getLsbD i = q.getLsbD i := by
    intro k h lo up
    have := congrArg (·.getLsbD (i - 64 * k)) (b k h)
    simp only [BitVec.getLsbD_extractLsb'] at this
    rw [show 64 * k + (i - 64 * k) = i by omega, show decide (i - 64 * k < 64) = true by simp; omega] at this
    simpa using this
  rcases Nat.lt_or_ge i 64 with a | a
  · exact bit 0 h0 (by omega) (by omega)
  rcases Nat.lt_or_ge i 128 with c | c
  · exact bit 1 h1 (by omega) (by omega)
  rcases Nat.lt_or_ge i 192 with d | d
  · exact bit 2 h2 (by omega) (by omega)
  · exact bit 3 h3 (by omega) (by omega)

/-- What a step down needed, and what it leaves. -/
theorem under_ne_zero {auth mask : UInt64} {child owner : PrincipalPin} (h : under auth mask child owner ≠ 0) :
    permits64 auth (routeRight 5) = true ∧ owner = child ∧ under auth mask child owner = auth &&& mask := by
  unfold under mount64 at *
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨r, a⟩, b⟩, c⟩, d⟩ := ok
    refine ⟨r, (pin_ext a b c d).symm, ?_⟩
    rw [ite_eq_left (by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨⟨⟨r, a⟩, b⟩, c⟩, d⟩)]
  · exact absurd rfl h

/-! ## Paths -/

variable {R : Reading} {st : DirState}

/-- What one step down is. -/
theorem hop_some {r c : Opened} {auth a : UInt64} {seg : List UInt8} (h : hop R st r auth seg = some (c, a)) :
    ∃ m e, r.mount? seg = some m ∧ resolveEntry? st (R.key m.child m.childPath) = some e ∧ R.opens e = some c ∧
      e.ownerPin = m.child ∧ permits64 auth (routeRight 5) = true ∧ a = auth &&& m.mask ∧ a ≠ 0 := by
  unfold hop at h
  split at h
  · cases h
  rename_i m hm
  split at h
  · cases h
  rename_i e he
  split at h
  · cases h
  rename_i c' hc
  split at h
  · cases h
  rename_i ne
  injection h with h
  injection h with h1 h2
  obtain ⟨r5, own, eq⟩ := under_ne_zero ne
  exact ⟨m, e, hm, he, h1 ▸ hc, own, r5, h2 ▸ eq, h2 ▸ ne⟩

theorem walk_append (p q : List (List UInt8)) (r : Opened) (auth : UInt64) :
    walk R st r auth (p ++ q) = (walk R st r auth p).bind fun x => walk R st x.1 x.2 q := by
  induction p generalizing r auth with
  | nil => rfl
  | cons s p ih =>
    simp only [List.cons_append, walk]
    cases hop R st r auth s with
    | none => rfl
    | some x => exact ih x.1 x.2

/-- The end of a path has no more than its beginning. -/
theorem walk_within {p : List (List UInt8)} {r leaf : Opened} {auth a : UInt64}
    (h : walk R st r auth p = some (leaf, a)) : Within a auth := by
  induction p generalizing r auth with
  | nil => cases h; exact Within.refl _
  | cons s p ih =>
    unfold walk at h
    split at h
    · cases h
    rename_i c b hb
    obtain ⟨m, _, _, _, _, _, _, eq, _⟩ := hop_some hb
    exact (ih h).trans (eq ▸ within_left auth m.mask)

/-- **A path's authority is within every mount on it.** Split a path that resolves at any segment `seg`: the record
before it has a mount there, which was gone through with the right to do so and leads to the record of the principal
that it names, and the authority at the end of the whole path is within that mount's mask. -/
theorem path_within_every_mount {p q : List (List UInt8)} {seg : List UInt8} {r leaf : Opened} {auth a : UInt64}
    (h : walk R st r auth (p ++ seg :: q) = some (leaf, a)) :
    ∃ parent b m e, walk R st r auth p = some (parent, b) ∧ parent.mount? seg = some m ∧
      permits64 b (routeRight 5) = true ∧
      resolveEntry? st (R.key m.child m.childPath) = some e ∧ e.ownerPin = m.child ∧
      Within a m.mask ∧ Within a auth := by
  have whole := walk_within h
  rw [walk_append] at h
  cases hp : walk R st r auth p with
  | none => rw [hp] at h; cases h
  | some x =>
    obtain ⟨parent, b⟩ := x
    rw [hp] at h
    simp only [Option.bind_some, walk] at h
    split at h
    · cases h
    rename_i c d hd
    obtain ⟨m, e, hm, he, _, own, r5, eq, _⟩ := hop_some hd
    exact ⟨parent, b, m, e, rfl, hm, r5, he, own, (walk_within h).trans (eq ▸ within_right b m.mask), whole⟩

/-- What a path allows at its slot is within the path's authority at an agent's port, and is that slot's right alone
at any other. Either way the path has the right to such a slot. -/
theorem use_within {r : Opened} {auth a : UInt64} {name : List UInt8} {s : Slot} (h : use r auth name = some (s, a)) :
    s ∈ r.slots ∧ permits64 auth (routeRight s.kind) = true ∧
      (s.kind = 3 → Within a auth ∧ Within a s.ops) ∧ (s.kind ≠ 3 → a = 1 <<< routeRight s.kind) := by
  unfold use at h
  split at h
  · cases h
  rename_i t ht
  split at h
  · cases h
  rename_i ne
  injection h with h
  injection h with h1 h2
  subst h1
  refine ⟨List.mem_of_find?_eq_some ht, ?_⟩
  unfold route64 at ne h2
  split at ne
  · rename_i ok
    rw [ite_eq_left ok] at h2
    simp only [Bool.and_eq_true] at ok
    refine ⟨ok.2, fun k => ?_, fun k => ?_⟩
    · rw [ite_eq_left (beq_iff_eq.mpr k)] at h2
      rw [← h2]
      exact ⟨(within_left _ _).trans (within_left _ _), (within_left _ _).trans (within_right _ _)⟩
    · rw [ite_eq_right (by simpa using k)] at h2
      exact h2.symm
  · exact absurd rfl ne

/-- **Taking a mount out ends everything under it.** -/
theorem ends_everything_under {p : List (List UInt8)} {seg : List UInt8} {r parent : Opened} {auth b : UInt64}
    (at_ : walk R st r auth p = some (parent, b)) (gone : parent.mount? seg = none) (q : List (List UInt8)) :
    walk R st r auth (p ++ seg :: q) = none := by
  rw [walk_append, at_]
  simp only [Option.bind_some, walk, hop, gone]

/-- A mount leads to no record of another principal than it names: not after the child's name came to somebody else. -/
theorem another_owner_ends {seg : List UInt8} {r : Opened} {auth : UInt64} {m : Mount} {e : DirEntry}
    (hm : r.mount? seg = some m) (he : resolveEntry? st (R.key m.child m.childPath) = some e)
    (other : e.ownerPin ≠ m.child) (q : List (List UInt8)) : walk R st r auth (seg :: q) = none := by
  cases h : walk R st r auth (seg :: q) with
  | none => rfl
  | some x =>
    obtain ⟨parent, b, m', e', hp, hm', _, he', own, _⟩ := path_within_every_mount (p := []) (leaf := x.1) (a := x.2) h
    cases hp
    rw [hm] at hm'; cases hm'
    rw [he] at he'; cases he'
    exact absurd own other

/-! ## An owner's update -/

theorem find_replaceDirEntry {key : Digest50} {new old : DirEntry} (hk : new.nameKey = key) :
    ∀ {es : List DirEntry}, findDirEntry? key es = some old →
      findDirEntry? key (replaceDirEntry key new es) = some new
  | [], h => by cases h
  | e :: es, h => by
    unfold findDirEntry? at h
    unfold replaceDirEntry
    cases he : e.nameKey == key with
    | true => simp only [↓reduceIte, findDirEntry?, beq_iff_eq.mpr hk]
    | false =>
      simp only [he, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.false_eq_true, ↓reduceIte, findDirEntry?, he]
      exact find_replaceDirEntry hk h

/-- After an update of the entry at `key`, that is the entry there. -/
theorem update_is_there {v : Verifier} {st' : DirState} {key : Digest50} {seq lease : Nat}
    {pin ct blob : BitVec 256} {pk sig : List UInt8} {paid : Bool}
    (step : directoryStep v st (.updateOrRotate key seq pin ct blob lease pk sig paid) = some st') :
    ∃ e, findDirEntry? key st'.entries = some e ∧ e.nameKey = key ∧ e.recordSeq = seq ∧ e.ownerPin = pin ∧
      e.aeadCtDigest = ct ∧ e.blobDigest = blob ∧ e.leaseExpiry = lease := by
  dsimp only [directoryStep] at step
  cases found : findDirEntry? key st.entries with
  | none => rw [found] at step; cases step
  | some old =>
    rw [found] at step
    dsimp only at step
    split at step
    · cases step
      refine ⟨_, find_replaceDirEntry ?_ found, ?_⟩
      · rfl
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases step

/-- **The update that leaves a mount out ends everything under it.** `key` is the entry that the owner updated in this
step, and every entry with the digests which that update signed opens to a record without a mount at `seg`. Then in the
state after the step nothing is reached from `key` through `seg`. -/
theorem update_ends_everything_under {v : Verifier} {st' : DirState} {key : Digest50} {seq lease : Nat}
    {pin ct blob : BitVec 256} {pk sig : List UInt8} {paid : Bool} {seg : List UInt8}
    (step : directoryStep v st (.updateOrRotate key seq pin ct blob lease pk sig paid) = some st')
    (left_out : ∀ e r, e.nameKey = key → e.aeadCtDigest = ct → e.blobDigest = blob → R.opens e = some r →
      r.mount? seg = none)
    (auth : UInt64) (q : List (List UInt8)) :
    (recordAt R st' key).bind (fun r => walk R st' r auth (seg :: q)) = none := by
  obtain ⟨e, he, k, _, _, hct, hbl, _⟩ := update_is_there step
  cases hr : recordAt R st' key with
  | none => rfl
  | some r =>
    unfold recordAt resolveEntry? at hr
    rw [he] at hr
    dsimp only at hr
    split at hr
    · cases hr
    · exact ends_everything_under (p := []) rfl (left_out e r k hct hbl hr) q

/-! ## An instance

`@org` (principal 1) mounts `t` (principal 2) with payments, agents and mounts; `t` mounts `a` (principal 3) with every
right. The path ends with what the first mount let through, though the second let through everything; without the
first mount it is not there; and where the record at `a` has another owner it is not there either. -/

def exampleKey : PrincipalPin → List UInt8 → Digest50 := fun p s => BitVec.ofNat 400 (p.toNat * 256 + s.length)

def exampleEntry (p : PrincipalPin) (owner : PrincipalPin) : DirEntry :=
  { nameKey := exampleKey p [0], mode := .scopedPublic, recordSeq := 1, ownerPin := owner,
    aeadCtDigest := 0, blobDigest := 0, leaseExpiry := 0 }

def paysAndMounts : UInt64 := ((1 : UInt64) <<< 63) ||| ((1 : UInt64) <<< 60) ||| ((1 : UInt64) <<< 58) ||| 6

def exampleOrg : Opened := ⟨[⟨[116], 2, [0], paysAndMounts⟩], []⟩

def exampleReading : Reading :=
  { key := exampleKey
    opens := fun e =>
      if e.nameKey = exampleKey 2 [0] then some ⟨[⟨[97], 3, [0], 0xffffffffffffffff⟩], []⟩
      else some ⟨[], [⟨[112], 0, 0⟩, ⟨[103], 3, 12⟩, ⟨[99], 1, 0⟩]⟩ }

def exampleState (ownerOfA : PrincipalPin) : DirState :=
  { DirState.genesis 0 with entries := [exampleEntry 2 2, exampleEntry 3 ownerOfA] }

def endOf (org : Opened) (st : DirState) (name : List UInt8) : Option UInt64 :=
  (walk exampleReading st org 0xffffffffffffffff [[116], [97]]).bind fun x => (use x.1 x.2 name).map (·.2)

#tooth tooth_path_through_two_mounts :
    endOf exampleOrg (exampleState 3) [112] = some ((1 : UInt64) <<< 63) ∧
    endOf exampleOrg (exampleState 3) [103] = some 4 ∧
    endOf exampleOrg (exampleState 3) [99] = none ∧
    endOf ⟨[], []⟩ (exampleState 3) [112] = none ∧
    endOf exampleOrg (exampleState 4) [112] = none := by
  decide

end PanZk.Zkvm.DirectoryTree

#assert_std_axioms
  PanZk.Zkvm.DirectoryTree.path_within_every_mount
  PanZk.Zkvm.DirectoryTree.walk_within
  PanZk.Zkvm.DirectoryTree.use_within
  PanZk.Zkvm.DirectoryTree.Within.permits
  PanZk.Zkvm.DirectoryTree.ends_everything_under
  PanZk.Zkvm.DirectoryTree.another_owner_ends
  PanZk.Zkvm.DirectoryTree.update_is_there
  PanZk.Zkvm.DirectoryTree.update_ends_everything_under
