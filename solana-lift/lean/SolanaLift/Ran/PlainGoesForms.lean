-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.PlainGoes

/-!
# The program is answered when it asks well

`runtime_serves` and `runtime_rents`: `runtimeOf` has the premises that the proofs of what the program accepts make of a runtime (`Serves`, `Rents`). And in the forms of `Serves`, with the slices at `slices` and the results at `pdaAt`, `bumpAt`,
`clockAt` and `rentAt`, a call is `Within` what the specification takes (`finds_within` and the others).

`Serves` says nothing of how long a seed is, and the specification takes none of more than 32 bytes: that is a premise of `finds_within`.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm PanZk.Zkvm.SolanaSquared.Book
open SolanaLift.Vault hiding bytesAt

set_option autoImplicit false

section
variable {clock : Svm.ClockSysvar} {rent : Svm.RentSysvar} {inv : List UInt64 → Sbpf.GuestMem → Option (UInt64 × Sbpf.GuestMem)} {f : Svm.FeatureSet} {g : Sbpf.GuestMem}

/-! ## It answers -/

theorem runtime_serves : Serves (runtimeOf clock rent inv) where
  finds {g p P x l} F hy rp hp sl d := by
    obtain ⟨y, hy⟩ := hy
    obtain ⟨b, h⟩ := runtime_finds d
    obtain ⟨m, h1⟩ := write_goes (l := dgB x) F (a := .ofNat pdaAt) (by rw [dgB_length]; exact heap_word F hy (by decide) (by decide)) (.inr (by decide))
    have K := (write_ok F h1).1
    obtain ⟨g', h2⟩ := write_goes (l := [b]) K.flat (a := .ofNat bumpAt) (fun k hk => by rw [K.rd]; exact heap_word F hy (n := 1) (by decide) (by decide) k hk) (.inr (by decide))
    have h3 : (write (dgB x) (.ofNat pdaAt) g).bind (write [b] (.ofNat bumpAt)) = some g' := by rw [h1]; exact h2
    refine ⟨g', ?_, (found_put F pda_apart h3).2.1⟩
    rw [runtime_goes (by decide) F, plain_find, doFind, Tell.read F sl.words, Option.bind_some, ite_eq_left rp, hp, h]
    dsimp only
    rw [h3]; rfl
  hash {g out l} F _ sl r hi := by
    obtain ⟨g', h⟩ := write_goes (l := digestB (keccak (l.flatMap fun y => Vault.bytesAt g y.1 y.2.toNat))) F (a := out) (by rw [digestB_length]; exact r) (.inr hi)
    exact ⟨g', by rw [runtime_goes (by decide) F, plain_keccak, doKeccak, Tell.read F sl.words, Option.bind_some, h]; rfl⟩
  clock {g} F hy := by
    obtain ⟨y, hy⟩ := hy
    obtain ⟨g', h⟩ := write_goes (l := leB 8 (.ofNat clock.slot) ++ stampOf clock) F (a := .ofNat clockAt) (by rw [List.length_append, leB_length, stampOf_length]; exact heap_word F hy (by decide) (by decide)) (.inr (by decide))
    exact ⟨g', by rw [runtime_goes (by decide) F, plain_clock, doClock, h]; rfl⟩
  copy {g a b n} F hi ra rb o := by
    obtain ⟨g', h⟩ := write_goes (l := Vault.bytesAt g b n.toNat) F (a := a) (by rw [bytesAt_length]; exact ra) (hi.imp (fun e => by subst e; rfl) id)
    exact ⟨g', by rw [runtime_goes (by decide) F, plain_copy, doCopy, ite_eq_left ⟨rb, o⟩, h]; rfl⟩
  fill {g a x n} F r hi := by
    obtain ⟨g', h⟩ := write_goes (l := List.replicate n.toNat x.toUInt8) F (a := a) (by rw [List.length_replicate]; exact r) (.inr hi)
    exact ⟨g', by rw [runtime_goes (by decide) F, plain_set, doSet, h]; rfl⟩

/-- **What an account costs** is the rent's, whose years are 1.0 or 2.0. -/
theorem runtime_rents (known : UInt64.ofNat rent.exemptionThresholdBits = 0x3FF0000000000000 ∨ UInt64.ofNat rent.exemptionThresholdBits = 0x4000000000000000) :
    Rents (runtimeOf clock rent inv) (.ofNat rent.lamportsPerByteYear) (.ofNat rent.exemptionThresholdBits) := by
  refine ⟨known, fun {g} F ⟨y, hy⟩ => ?_⟩
  obtain ⟨g', h⟩ := write_goes (l := leB 8 (.ofNat rent.lamportsPerByteYear) ++ (leB 8 (.ofNat rent.exemptionThresholdBits) ++ leB 8 rent.burnPercent.toUInt64)) F (a := .ofNat rentAt)
    (by rw [List.length_append, List.length_append, leB_length, leB_length, leB_length]; exact heap_word F hy (by decide) (by decide)) (.inr (by decide))
  obtain ⟨w, s⟩ := write_fill h
  exact ⟨g', by rw [runtime_goes (by decide) F, plain_rent, doRent, h]; rfl, fill_word (a := []) F s w, fill_word (a := leB 8 (.ofNat rent.lamportsPerByteYear)) F s w⟩

/-! ## Its forms are within what the specification takes -/

theorem told_is (F : Flat g) {l : List (UInt64 × UInt64)} (sl : Sliced g l) : told g (.ofNat slices) (.ofNat l.length) = l := by unfold told; rw [Tell.read F sl.words]; rfl

theorem listed (F : Flat g) {l : List (UInt64 × UInt64)} (sl : Sliced g l) : Listed g (.ofNat slices) (.ofNat l.length) := ⟨fun _ => by decide, by rw [told_is F sl]; exact sl.bytes⟩

/-- **The hash**, of at most 20,000 slices. -/
theorem hash_within (F : Flat g) {out : UInt64} {l : List (UInt64 × UInt64)} (few : l.length ≤ 20000) (sl : Sliced g l) : Within f sysKeccak [.ofNat slices, .ofNat l.length, out] g :=
  ⟨by rw [Tell.few F sl.words]; exact few, listed F sl⟩

theorem seeded (F : Flat g) {l : List (UInt64 × UInt64)} (few : l.length ≤ 16) (short : ∀ y ∈ l, y.2.toNat ≤ 32) (sl : Sliced g l) : Seeded g (.ofNat slices) (.ofNat l.length) :=
  ⟨listed F sl, by rw [Tell.few F sl.words]; exact few, by rw [told_is F sl]; exact short⟩

/-- Seeds that have an address with a bump are at most 15. -/
theorem search_few {I x : Dg} {seeds : List (List UInt8)} {b : UInt8} (h : search I seeds = some (x, b)) : seeds.length ≤ 15 := by
  obtain ⟨i, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨y, h, -⟩ := Option.map_eq_some_iff.1 h
  refine Classical.byContradiction fun no => ?_
  unfold derive Svm.derivePda at h
  rw [ite_eq_left (by simp [Svm.pdaSeedsMax]; omega)] at h
  cases h

/-- **The search for an address**, of seeds that have one, none longer than 32 bytes. -/
theorem finds_within (F : Flat g) {p : UInt64} {I x : Dg} {l : List (UInt64 × UInt64)} (sl : Sliced g l) (short : ∀ y ∈ l, y.2.toNat ≤ 32)
    (d : Derived (runtimeOf clock rent inv) I (l.map fun y => Vault.bytesAt g y.1 y.2.toNat) x) : Within f sysFindPda [.ofNat slices, .ofNat l.length, p, .ofNat pdaAt, .ofNat bumpAt] g := by
  obtain ⟨b, h⟩ := runtime_finds d
  have := search_few h
  rw [List.length_map] at this
  exact ⟨seeded F (by omega) short sl, fun _ => pda_apart⟩

/-- **An address made of all its seeds**: at most 16, of at most 32 bytes. -/
theorem create_within (F : Flat g) {p out : UInt64} {l : List (UInt64 × UInt64)} (few : l.length ≤ 16) (short : ∀ y ∈ l, y.2.toNat ≤ 32) (sl : Sliced g l) : Within f sysCreatePda [.ofNat slices, .ofNat l.length, p, out] g := seeded F few short sl

theorem clock_within : Within f sysClock [.ofNat clockAt] g := ⟨by decide, fun _ => by decide⟩
theorem rent_within : Within f sysRent [.ofNat rentAt] g := ⟨by decide, fun _ => by decide⟩
theorem copy_within {vs : List UInt64} : Within f Vault.sysMemcpy vs g := trivial
theorem fill_within {vs : List UInt64} : Within f Vault.sysMemset vs g := trivial
theorem move_within {vs : List UInt64} : Within f sysMemmove vs g := trivial
theorem return_within {vs : List UInt64} : Within f Vault.Calls.sysReturn vs g := trivial
/-- The result of a comparison in the program's accounts of calls. -/
theorem compare_within {a b n : UInt64} : Within f sysMemcmp [a, b, n, .ofNat Vault.Calls.mCmp] g := show (UInt64.ofNat Vault.Calls.mCmp).toNat % 4 = 0 by decide
/-- A point of Edwards' curve. -/
theorem point_within {p a : UInt64} : Within f sysPoint [0, p, a] g := fun _ h => by cases h
end

#assert_std_axioms runtime_serves runtime_rents hash_within finds_within create_within clock_within rent_within compare_within point_within
end SolanaLift.Ran
