import Dreggference.ObliviousNaming
import Dsig.Verifier.SlbcCheckCUses

/-! # The compiled witness check on the naming circuit

`check_encode_iff_sat`'s hypotheses discharged by the kernel for `obliviousNameCircuit`, whose
emitted bytes (`oblivious_name_v1.slbc`, `obliviousNameSlbc`) `dsig_slab::witness_proof` checks as
a public statement's witness: every count and index fits a `u32`, the circuit has no lookup table,
and its bytes are fewer than `2^64 - 1`. `check` on those bytes with their length and the public
word count accepts exactly when `obliviousNameCircuit.Sat` holds.
-/

namespace Dreggference.ObliviousNamingCheck

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCircuit.Slbc Dsig.Verifier.SlbcCheckC
  Dsig.Verifier.SlbcCheckCSound Dreggference.ObliviousNaming

set_option autoImplicit false

theorem obliviousName_fits : obliviousNameCircuit.FitsU32 := by decide +kernel
theorem obliviousName_len : (specBytes obliviousNameCircuit).length < 2 ^ 64 - 1 := by decide +kernel

/-- **The naming circuit's emitted bytes**: the compiled check decides `obliviousNameCircuit.Sat`. -/
theorem obliviousName_check_iff (pub : List (BitVec 64)) (w : Nat → BitVec 64) (hpub : pub.length < 2 ^ 32) :
    check (M ⟨toL obliviousNameSlbc, w, pub⟩) (UInt64.ofNat (toL obliviousNameSlbc).length)
        (UInt64.ofNat pub.length) = true
      ↔ obliviousNameCircuit.Sat pub w :=
  check_encode_iff_sat _ pub w obliviousName_fits
    (Dsig.Verifier.SlbcCheckCUses.no_tables _ (by decide +kernel)) (by rw [toL_encode]; exact obliviousName_len) hpub

#assert_std_axioms obliviousName_check_iff

end Dreggference.ObliviousNamingCheck
