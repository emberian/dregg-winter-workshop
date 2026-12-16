-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Lift
import Dsig.Compiler.FutamuraSlabEmit
import Dsig.Compiler.SlabCircuitCodec
import Dsig.Tactics.StdAxioms

/-!
Compile the fused read directly to a slab. The verifier computes both
public bounds from its clock and age policy. A private 64-bit timestamp
and salt open the public commitment. Authenticating the full storage
word and linking the commitment to that opening are separate obligations.
-/
namespace Dreggference.Evm.Lift.Slab

open Dsig.Compiler.WRegion Dsig.Compiler.FutamuraWordMembrane
open Dsig.Compiler.FutamuraSlabEmit Dsig.Compiler.SlabCircuit

set_option autoImplicit false

def lower (now : Word64) (age : Nat) : Word64 :=
  BitVec.ofNat 64 (max 1 (now.toNat - age))

theorem lower_exact (now : Word64) (age : Nat) :
    (lower now age).toNat = max 1 (now.toNat - age) := by
  rw [lower, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := now.isLt
  omega

def checkBounds : MembraneExpr :=
  let early := MembraneExpr.binOp .ltu64 (.hiddenState 0) (.hole 0)
  let late := MembraneExpr.binOp .ltu64 (.hole 1) (.hiddenState 0)
  .binOp .eq64 (.binOp .or64 early late) (.const64 0)

def residual : ResidualMembrane :=
  ⟨[], buildResidualVk [] ⟨0, 1, 2, [checkBounds]⟩ []⟩

def circuit : SlabCircuit := compileResidualMembraneToSlab residual

def slbc : ByteArray := encodeResidualMembraneSlbc residual

theorem well_formed : circuit.WF :=
  compileResidualMembraneToSlab_wf residual (by decide)

theorem decoded (fits : circuit.FitsU32) : decodeSlabCircuitSlbc slbc = some circuit :=
  decodeSlabCircuitSlbc_encode circuit fits

/-- Base is public advice to the opening checker. The interval circuit
    is reusable across all mappings with this pair of projections. -/
def compileRead (code : ByteArray) (flag time : UInt32) : Option (Word × ByteArray) :=
  match specialize code flag time with
  | none => none
  | some base => if circuit.FitsU32 then some (base, slbc) else none

theorem emitted {code : ByteArray} {flag time : UInt32} {base : Word} {bytes : ByteArray}
    (ok : compileRead code flag time = some (base, bytes)) :
    specialize code flag time = some base ∧ decodeSlabCircuitSlbc bytes = some circuit := by
  unfold compileRead at ok
  split at ok
  · cases ok
  rename_i b accepted
  split at ok
  · rename_i fits
    cases ok
    exact ⟨accepted, decoded fits⟩
  · cases ok

def holes (now : Word64) (age : Nat) := [lower now age, now]

theorem eval_iff (now stamp : Word64) (age : Nat) :
    evalMembraneOutputs [] [] [stamp] (holes now age) residual.vkResidual.residualOutputs =
      [1#64] ↔ interval now.toNat age stamp.toNat := by
  change [evalMembraneExpr [] [] [stamp] (holes now age) checkBounds] = [1#64] ↔ _
  simp only [List.cons.injEq, and_true, checkBounds, holes, evalMembraneExpr,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    WordLcnfBinOp.eval, BitVec.ult_iff_toNat_lt, lower_exact, interval]
  split <;> split <;> simp <;> omega

abbrev Salt := Vector Word64 4

def commit (stamp : Word64) (salt : Salt) :=
  commitMembraneState turboShake12Membrane [stamp] salt

/-- The output is fixed to one. A valid proof of output zero cannot
    authorize a read. -/
def accepts (now : Word64) (age : Nat) (digest : Digest50) : Prop :=
  ∃ w, circuit.Sat (encodeMembranePubIo (holes now age) digest [1#64]) w

theorem accepts_iff (now : Word64) (age : Nat) (digest : Digest50) :
    accepts now age digest ↔
      ∃ stamp salt, commit stamp salt = digest ∧ interval now.toNat age stamp.toNat := by
  unfold accepts circuit
  rw [futamuraSlabCircuit_sat_iff residual (by decide) _ _ _ (by rfl) (by rfl)]
  constructor
  · rintro ⟨hid, salt, len, pinned, out, _⟩
    change hid.length = 1 at len
    obtain ⟨stamp, rfl⟩ := List.length_eq_one_iff.mp len
    exact ⟨stamp, salt, pinned, (eval_iff now stamp age).mp out⟩
  · rintro ⟨stamp, salt, pinned, valid⟩
    exact ⟨[stamp], salt, rfl, pinned, (eval_iff now stamp age).mpr valid, rfl⟩

/-- Failure is tied to this specific opening, this digest and a different
    timestamp passing these exact bounds. No global injectivity assumption. -/
def secondOpening (now : Word64) (age : Nat) (stamp : Word64) (salt : Salt) : Prop :=
  ∃ other otherSalt, other ≠ stamp ∧ interval now.toNat age other.toNat ∧
    encodeMembranePreimage [other] otherSalt ≠ encodeMembranePreimage [stamp] salt ∧
    commit other otherSalt = commit stamp salt

theorem pinned_iff (now : Word64) (age : Nat) (stamp : Word64) (salt : Salt) :
    accepts now age (commit stamp salt) ↔
      interval now.toNat age stamp.toNat ∨ secondOpening now age stamp salt := by
  rw [accepts_iff]
  constructor
  · rintro ⟨other, otherSalt, eq, ok⟩
    by_cases same : other = stamp
    · exact .inl (same ▸ ok)
    · refine .inr ⟨other, otherSalt, same, ok, ?_, eq⟩
      intro h
      exact same (List.cons.inj (encodeMembranePreimage_injective h).1).1
  · rintro (ok | ⟨other, otherSalt, _, ok, _, eq⟩)
    · exact ⟨stamp, salt, rfl, ok⟩
    · exact ⟨other, otherSalt, eq, ok⟩

/-- Starting at the actual bytecode specializer, acceptance is exact up
    to a second opening. The receiver checks a storage proof for the
    selected recipient, runtime and block. The equality below compares
    all 256 bits, so high limbs cannot be discarded. -/
theorem read_iff {code : ByteArray} {flag time : UInt32} {base : Word} {bytes : ByteArray}
    (ok : compileRead code flag time = some (base, bytes))
    (store : Word → Word) (key : Word) (now : Word64) (age : Nat)
    (stamp : Word64) (salt : Salt)
    (opening : store (keccakPair key base) = stamp.setWidth 256) :
    decodeSlabCircuitSlbc bytes = some circuit ∧
    ∃ a b, lift code flag = .ok a ∧ lift code time = .ok b ∧
      (accepts now age (commit stamp salt) ↔
        fresh a.value b.value store key now.toNat age ∨ secondOpening now age stamp salt) := by
  obtain ⟨accepted, decodedBytes⟩ := emitted ok
  obtain ⟨a, b, ha, hb, fused⟩ := specialize_iff accepted store key now.toNat age
  refine ⟨decodedBytes, a, b, ha, hb, ?_⟩
  rw [fused, opening, BitVec.toNat_setWidth_of_le (by decide)]
  exact pinned_iff now age stamp salt

/-- Taking just the low limb would certify the wrong storage word. -/
theorem truncation_changes_result :
    interval 7 0 ((BitVec.ofNat 256 (2^64 + 7)).setWidth 64).toNat ∧
    ¬ interval 7 0 (BitVec.ofNat 256 (2^64 + 7)).toNat := by
  unfold interval
  decide

#assert_std_axioms well_formed decoded eval_iff accepts_iff pinned_iff read_iff truncation_changes_result

end Dreggference.Evm.Lift.Slab

open Dreggference.Evm Dreggference.Evm.Lift Dreggference.Evm.Lift.Slab

/-- The address calculation stays with the storage-proof checker. All
    accepted mappings therefore reuse the same residual circuit. -/
def main (args : List String) : IO Unit := do
  let [runtime, output] := args | throw (IO.userError "Slab.lean RUNTIME OUTPUT.slbc")
  let code ← IO.FS.readBinFile runtime
  let some (base, bytes) := compileRead code (abiSelector32 "knownRoots(bytes32)")
      (abiSelector32 "rootTimestamp(bytes32)") | throw (IO.userError "cannot compile read projections")
  IO.FS.writeBinFile output bytes
  IO.println s!"base {base.toNat}, {circuit.numWords} words, {circuit.andRows.length} AND rows, {bytes.size} bytes"
