import PanZk.Bushel.CoreCalculus

/-!
Emit the buyer's reserve command with the existing Bushel debit region.
The region returns the remaining balance, a scalar. The general core book's
arena-hash entry would treat that value as a pointer to two hash cells.
Only the entry convention changes. The buyer must supply an authenticated
balance, ceiling and exact reservation amount for the selected order.
-/

open PanZk.Bushel.CoreCalculus
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmBookDigest

namespace MarketReserve

def book : SemBook := { coreStepBook with rootMode := .retWord }

theorem same_regions : book.regions = coreStepBook.regions := rfl

open PanZk.Bushel.PrefixUmem
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl

/-- The native command layout. The caller refuses values outside u24
before packing so no high bit of either field can be truncated. -/
def command (cap amount : BitVec 64) : BitVec 64 :=
  1#64 ||| (cap <<< 8) ||| (amount <<< 32)

theorem unpack_command (cap amount : BitVec 64)
    (hc : cap < 16777216#64) (ha : amount < 16777216#64) :
    CoreCmd.unpack (command cap amount) = ⟨1#64, cap, amount⟩ := by
  simp [CoreCmd.unpack, command, extractField64, bitMask64]
  have high (x : BitVec 64) (hx : x < 16777216#64) (i : Nat) (hi : 24 ≤ i) :
      x.getLsbD i = false := by
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le (show x.toNat < 2 ^ 24 from hx) (Nat.pow_le_pow_right (by decide) hi)
  have mask8 (i : Nat) (_hi : i < 64) : (255#64).getLsbD i = decide (i < 8) := by
    exact Nat.testBit_two_pow_sub_one 8 i
  have mask24 (i : Nat) (_hi : i < 64) : (16777215#64).getLsbD i = decide (i < 24) := by
    exact Nat.testBit_two_pow_sub_one 24 i
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, mask8 i hi, mask24 i hi]
  · by_cases h : i < 8
    · simp [h, show i < 32 by omega]
    · simp [h, show i ≠ 0 by omega]
  · by_cases h : i < 24
    · simp [h, show 8 + i < 32 by omega, show 8 + i < 64 by omega,
        show ¬ 8 + i < 8 by omega]
    · simp [h, high cap hc i (by omega)]
  · by_cases h : i < 24
    · simp [h, show 32 + i < 64 by omega, show ¬ 32 + i < 8 by omega,
        show ¬ 32 + i < 32 by omega, high cap hc (32 + i - 8) (by omega)]
    · simp [h, high amount ha i (by omega)]

/-- A successful enabled lane for this exact reserve command leaves the
original budget minus the amount, without modular wrap or hidden effects.
The source of the command and the single use of the reservation remain
the responsibility of the capability and funding hosts. -/
theorem compiled_reserve (H : UmemHash) (w : Nat → BitVec 64)
    (cap amount : BitVec 64)
    (hc : cap < 16777216#64) (ha : amount < 16777216#64)
    (packed : w wArg1 = command cap amount)
    (hsat : (SemReg.compile coreStepSrc).circuit.Sat w)
    (hfield : (SemReg.compile coreStepSrc).FieldSat w)
    (hen : w wEn = BitVec.allOnes 64)
    (hok : w (SemReg.compile coreStepSrc).statusWord = 0#64) :
    amount.toNat ≤ cap.toNat ∧
    (w (SemReg.compile coreStepSrc).ret0Word).toNat + amount.toNat = (w wArg0).toNat ∧
    (SemReg.compile coreStepSrc).effects.filterMap (portQR w) = [] := by
  have hs : CoreStepSpec (w wArg0) (w wArg1) (w (SemReg.compile coreStepSrc).ret0Word)
      ((SemReg.compile coreStepSrc).effects.filterMap (portQR w)) :=
    (concreteCoreSemVmWitness H).circuit_sound w hsat hfield hen hok
  unfold CoreStepSpec at hs
  rw [packed, unpack_command cap amount hc ha] at hs
  rcases hs with ⟨_, log, (⟨mode, _⟩ | ⟨_, limit, balance, rest⟩)⟩
  · exact absurd mode (show (1#64) ≠ 0#64 by decide)
  · refine ⟨limit, ?_, log⟩
    rw [rest, BitVec.toNat_sub_of_le (BitVec.le_def.mpr balance)]
    exact Nat.sub_add_cancel balance

#assert_std_axioms same_regions unpack_command compiled_reserve


end MarketReserve

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: lean --run Reserve.lean OUTPUT.sembook")
  let bytes := encodeSemBook MarketReserve.book
  IO.FS.writeBinFile path bytes
  IO.println s!"{bytes.size} bytes, digest {String.join ((bookDigest MarketReserve.book).map hexByte)}"
