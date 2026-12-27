-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.ObliviousNaming
import Dsig.Verifier.SlbcLength

/-! # The compiled witness check on the naming circuit

`check_encode_iff_sat_of_size`'s hypotheses discharged by the kernel for `obliviousNameCircuit`, whose
emitted bytes (`oblivious_name_v1.slbc`, `obliviousNameSlbc`) `dsig_slab::witness_proof` checks as
a public statement's witness: every count and index fits a `u32`, the circuit has no lookup table,
and its bytes are fewer than `2^64 - 1`. `check` on those bytes with their length and the public word count
accepts exactly when `obliviousNameCircuit.Sat` holds.

The kernel builds no byte: it walks the terms of the 1,993 AND rows once, 250 rows to a theorem
(`Dsig.Verifier.SlbcLength.rowsSmall`).
-/

namespace Dreggference.ObliviousNamingCheck

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCircuit.Slbc Dsig.Verifier.SlbcCheckC
  Dsig.Verifier.SlbcCheckCSound Dsig.Verifier.SlbcLength Dreggference.ObliviousNaming

set_option autoImplicit false

/-- The rows from `250 * i` on, 250 of them. -/
abbrev stretch (i : Nat) : List SlabAndRow := (obliviousNameCircuit.andRows.drop (i * 250)).take 250

theorem rows0 : rowsSmall (stretch 0) = true := by decide +kernel
theorem rows1 : rowsSmall (stretch 1) = true := by decide +kernel
theorem rows2 : rowsSmall (stretch 2) = true := by decide +kernel
theorem rows3 : rowsSmall (stretch 3) = true := by decide +kernel
theorem rows4 : rowsSmall (stretch 4) = true := by decide +kernel
theorem rows5 : rowsSmall (stretch 5) = true := by decide +kernel
theorem rows6 : rowsSmall (stretch 6) = true := by decide +kernel
theorem rows7 : rowsSmall (stretch 7) = true := by decide +kernel

theorem obliviousName_counts : obliviousNameCircuit.numWords < 2 ^ 32 ∧ obliviousNameCircuit.pubIoWords.length < 2 ^ 32 ∧
    (∀ i ∈ obliviousNameCircuit.pubIoWords, i < 2 ^ 32) ∧ obliviousNameCircuit.andRows.length ≤ 8 * 250 ∧
    obliviousNameCircuit.mulRows.length = 0 ∧ obliviousNameCircuit.shoutTables.length = 0 ∧
    obliviousNameCircuit.shoutReads.length = 0 ∧ obliviousNameCircuit.blocks.length = 0 := by decide +kernel

theorem obliviousName_format : obliviousNameCircuit.FitsU32 ∧ slbcSize obliviousNameCircuit < 2 ^ 64 - 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := obliviousName_counts
  refine format_of_rowsSmall ⟨h1, h2, h3, Nat.lt_of_le_of_lt h4 (by decide), h5⟩ (rowsSmall_of_stretches 8 250 h4 ?_)
  intro i hi
  match i, hi with
  | 0, _ => exact rows0
  | 1, _ => exact rows1
  | 2, _ => exact rows2
  | 3, _ => exact rows3
  | 4, _ => exact rows4
  | 5, _ => exact rows5
  | 6, _ => exact rows6
  | 7, _ => exact rows7

/-- **The naming circuit's emitted bytes**: the compiled check decides `obliviousNameCircuit.Sat`. -/
theorem obliviousName_check_iff (pub : List (BitVec 64)) (w : Nat → BitVec 64) (hpub : pub.length < 2 ^ 32) :
    check (M ⟨toL obliviousNameSlbc, w, pub⟩) (UInt64.ofNat (toL obliviousNameSlbc).length)
        (UInt64.ofNat pub.length) = true
      ↔ obliviousNameCircuit.Sat pub w :=
  check_encode_iff_sat_of_size _ pub w obliviousName_format.1
    (by rw [obliviousNameCircuit_shape.2.1]; exact fun _ h => nomatch h) obliviousName_format.2 hpub

open Dsig.Compiler.SlabDsl

/-- Recover the actual padded witness from the emitted circuit check,
without assuming any syntax or padding facts about its input. -/
theorem padded_of_check {pub : List (BitVec 64)} {w : Nat → BitVec 64}
    (hpub : pub.length < 2 ^ 32)
    (ok : check (M ⟨toL obliviousNameSlbc, w, pub⟩) (UInt64.ofNat (toL obliviousNameSlbc).length)
        (UInt64.ofNat pub.length) = true) :
    let h := (obliviousNameBody.run SlabSt.empty).1
    IsCanonicalPadded64 (h.privNameWords.vals w) (h.privNameLen.val w).toNat := by
  have sat := (obliviousName_check_iff pub w hpub).mp ok
  exact (SlabM.run_sound (obliviousNameBody_pubSound w) sat).2.1

theorem canonical_of_check {pub : List (BitVec 64)} {w : Nat → BitVec 64}
    (hpub : pub.length < 2 ^ 32)
    (ok : check (M ⟨toL obliviousNameSlbc, w, pub⟩) (UInt64.ofNat (toL obliviousNameSlbc).length)
        (UInt64.ofNat pub.length) = true) :
    let h := (obliviousNameBody.run SlabSt.empty).1
    IsCanonicalName (extractNameBytes (h.privNameWords.vals w) (h.privNameLen.val w).toNat) :=
  extractNameBytes_canonical (padded_of_check hpub ok)

#assert_std_axioms padded_of_check canonical_of_check

#assert_std_axioms obliviousName_check_iff

end Dreggference.ObliviousNamingCheck
