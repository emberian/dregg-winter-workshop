import RvLift.Isa.Instr

/-!
# Bit identities of the W instructions

The W instructions of RV64 compute on the low 32 bits of a register and sign-extend the 32-bit
result. Each is a shift of the 64-bit register to the left followed by an arithmetic (or, for
`srliw` by at least one, logical) shift to the right, which is how `RvLift.Arx.Lift` writes them
without advice words.
-/

namespace RvLift.Arx
open RvLift.Isa

theorem sext_lo (x : Word) : sext32 (lo32 x) = (x <<< 32).sshiftRight 32 := by
  ext i hi
  simp [sext32, lo32, BitVec.getElem_signExtend, BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft,
    BitVec.msb_eq_getLsbD_last]
  by_cases h : i < 32
  · simp [h, show 32 + i < 64 by omega, BitVec.getLsbD_eq_getElem, show i < 64 by omega]
  · simp [h, show ¬ (32 + i < 64) by omega]

theorem srliw_eq (x : Word) (k : Nat) (hk : 1 ≤ k) (hk' : k < 32) :
    sext32 (lo32 x >>> k) = (x <<< 32) >>> (32 + k) := by
  ext i hi
  simp [sext32, lo32, BitVec.getElem_signExtend, BitVec.getElem_ushiftRight, BitVec.msb_eq_getLsbD_last]
  by_cases h : i < 32
  · by_cases h2 : k + i < 32
    · simp [h, h2, show 32 + k + i < 64 by omega, show 32 + k + i - 32 = k + i by omega]; intro; omega
    · simp [h, h2, show ¬ (32 + k + i < 64) by omega]
  · simp [h, show ¬ (k + 31 < 32) by omega, show ¬ (32 + k + i < 64) by omega]

theorem slliw_eq (x : Word) (k : Nat) (hk' : k < 32) :
    sext32 (lo32 x <<< k) = (x <<< (32 + k)).sshiftRight 32 := by
  ext i hi
  simp [sext32, lo32, BitVec.getElem_signExtend, BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft,
    BitVec.msb_eq_getLsbD_last]
  by_cases h : i < 32
  · simp [h, show 32 + i < 64 by omega, show 32 + i - (32 + k) = i - k by omega, BitVec.getLsbD_eq_getElem,
      show i - k < 64 by omega]
  · simp [h, show ¬ (32 + i < 64) by omega, show ¬ (31 < k) by omega, show ¬ (63 < 32 + k) by omega,
      show 63 - (32 + k) = 31 - k by omega, BitVec.getLsbD_eq_getElem, show 31 - k < 64 by omega]

theorem sraiw_eq (x : Word) (k : Nat) (hk' : k < 32) :
    sext32 ((lo32 x).sshiftRight k) = (x <<< 32).sshiftRight (32 + k) := by
  ext i hi
  simp [sext32, lo32, BitVec.getElem_signExtend, BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft,
    BitVec.msb_eq_getLsbD_last]
  by_cases h : i < 32
  · by_cases h2 : k + i < 32
    · simp [h, h2, show 32 + k + i < 64 by omega, show 32 + k + i - 32 = k + i by omega, BitVec.getLsbD_eq_getElem,
        show k + i < 64 by omega]
      intro; omega
    · simp [h, h2, show ¬ (32 + k + i < 64) by omega]
  · by_cases h3 : k = 0
    · subst h3; simp [h, show ¬ (32 + 0 + i < 64) by omega, BitVec.getLsbD_eq_getElem]
    · simp [h, show ¬ (k + 31 < 32) by omega, show ¬ (32 + k + i < 64) by omega]

end RvLift.Arx
