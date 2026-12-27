-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.ObliviousNamingLookup
import PanZk.Zkvm.ObliviousDirectoryAccount

/-!
The v3 account folds its two lists. The node binds the resulting commitment
and the compact Merkle fields together in names::v2::binding. We fix its
other inputs (scope, mail, action chain and descriptor pin) in 'bind'.
A client must authenticate that joint value. The 397 bytes alone do not
supply a Merkle commitment.
-/

namespace Dreggference.ObliviousNaming.Account

open Dsig (Digest50 CollisionIn eq_or_collisionIn_pair)
open Dsig.Compiler.FutamuraSlabEmit (turboShake12)
open PanZk.Zkvm.ObliviousDirectoryAccount
  (DirEntry DirState DirInv dirStatePreimage dirStatePreimage_length
   dirStateCommit directoryGenesis_inv)

set_option autoImplicit false
set_option exponentiation.threshold 512

/-- The common fields of a living record. The ciphertext digest is over the
complete signed wire entry, including the digest of its external bytes. -/
def project (r : DirEntry) : SealedEntry where
  nameKey := r.nameKey.toNat
  controller := 0
  ownerAuthRoot := r.ownerPin.toNat
  ctDigest := r.aeadCtDigest.toNat
  leaseEra := r.leaseExpiry
  recordSeq := r.recordSeq

/-- The publisher indexes the very records it folded, in registration order.
The account prepends registrations while the Merkle tree appends them. -/
structure Indexed (a : DirState) (t : DirectoryState) : Prop where
  account : DirInv a
  tree : DirectoryInv t
  records : t.entries = a.entries.reverse.map project
  epoch : t.epoch = a.epoch.toNat
  slot : t.currentSlot = a.currentSlot.toNat

theorem Indexed.keys {a : DirState} {t : DirectoryState} (i : Indexed a t) (k : Nat) :
    k ∈ t.registered ↔ k ∈ a.sortedKeys := by
  rw [i.tree.mem_registered, i.account.keyEntryBijection, i.records]
  constructor
  · rintro ⟨e, mem, key⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
    exact ⟨r, List.mem_reverse.mp hr, key⟩
  · rintro ⟨r, hr, key⟩
    exact ⟨project r, List.mem_map.mpr ⟨r, List.mem_reverse.mpr hr, rfl⟩, key⟩

variable {D : Type} (H : DirBlock D → D)
  (bind : Digest50 × RootFields D → Digest50)

/-- Both checks use only the certified joint value, the raw opening and the
answer. The equality case gives the complete original account preimage and
the particular account entry, including on a non-genesis snapshot. -/
theorem certified_lookup {a : DirState} {t : DirectoryState} (i : Indexed a t)
    {depth scope : Nat} {forced : D} (cap : t.gapLeaves.length ≤ 2 ^ depth)
    {raw : List UInt8} {f : RootFields D}
    (pin : bind (turboShake12 0x1F raw, f) =
      bind (dirStateCommit a, stateFields H depth scope t forced)) (k : Nat) :
    let actual := stateFields H depth scope t forced
    CollisionIn bind [(turboShake12 0x1F raw, f), (dirStateCommit a, actual)] ∨
    CollisionIn (turboShake12 0x1F) [raw, dirStatePreimage a] ∨
    (raw.length = 397 ∧ raw = dirStatePreimage a ∧ f = actual ∧
     (∀ g e path, FoundOk H f k g e path →
       (k ∈ a.sortedKeys ∧ ∃ r ∈ a.entries, r.nameKey.toNat = k ∧ project r = e) ∨
         CollisionIn H (recordAsked H depth t g.slot e path)) ∧
     (∀ g, AbsentOk H f k g → k ∉ a.sortedKeys ∨ CollisionIn H (gapAsked H depth t g))) := by
  intro actual
  rcases eq_or_collisionIn_pair pin with same | c
  · obtain ⟨hash, fields⟩ := Prod.mk.inj same
    change turboShake12 0x1F raw = turboShake12 0x1F (dirStatePreimage a) at hash
    rcases eq_or_collisionIn_pair hash with bytes | c
    · subst f
      obtain ⟨hit, miss, _⟩ := pir_lookup_gap_verifies_existence_and_nonexistence H
        (scope := scope) (forced := forced) i.tree cap k
      refine .inr (.inr ⟨by rw [bytes, dirStatePreimage_length], bytes, rfl, ?_, ?_⟩)
      · intro g e path ok
        rcases hit g e path ok with ⟨hk, found⟩ | c
        · have mem : e ∈ t.entries := List.mem_of_find?_eq_some found
          rw [i.records] at mem
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
          exact .inl ⟨(i.keys k).mp hk, r, List.mem_reverse.mp hr, ok.names, rfl⟩
        · exact .inr c
      · intro g ok
        exact (miss g ok).imp (fun h hk => h.1 ((i.keys k).mpr hk)) id
    · exact .inr (.inl c)
  · exact .inl c

/-- A real empty-account miss at depth 32. Neither outer collision
alternative can hold for these pins, even for a constant binding function. -/
theorem certified_genesis (committee : Digest50) (forced : D) :
    let a := DirState.genesis committee 16
    let t := DirectoryState.genesis 16
    let f := stateFields H 32 0 t forced
    let p := (dirStateCommit a, f)
    Indexed a t ∧ t.gapLeaves.length ≤ 2 ^ 32 ∧
    (∃ g, AbsentOk H f 1 g) ∧
    ¬ CollisionIn bind [p, p] ∧
    ¬ CollisionIn (turboShake12 0x1F) [dirStatePreimage a, dirStatePreimage a] := by
  intro a t f p
  have cap : t.gapLeaves.length ≤ 2 ^ 32 := by decide
  refine ⟨⟨directoryGenesis_inv committee 16, directory_genesis_inv 16, rfl, rfl, rfl⟩, cap,
    ?_, ?_, ?_⟩
  · exact (name_lookup_complete H (scope := 0) (forced := forced)
      (directory_genesis_inv 16) cap (k := 1) (by decide) (by decide)).2 (by simp [DirectoryState.genesis])
  · simp [CollisionIn]
  · simp [CollisionIn]

#assert_std_axioms certified_lookup certified_genesis

end Dreggference.ObliviousNaming.Account
