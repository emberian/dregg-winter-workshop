-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonAtPath

/-! # Length and frame fields at the JSON reader

The array cursor is stored above the low ten bits. Its zero test
distinguishes an empty array from a comma followed by a close. Use the
response size available from the record tree to justify that test.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.MlDsaBook (bwp_lowW)
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked)
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested (Reading)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The caller supplies the length bound from the authenticated response.
The JSON value and word clauses are exactly those in `jsonAtPathC`. -/
def jsonAtPathBoundedC (R : Reading) (H : Comp) (Q : Asked) : RegionContract :=
  fun mem pos rlen cs ret => rlen.toNat < 2^32 → jsonAtPathC R H Q mem pos rlen cs ret

/-- The natural number represented by a successfully packed frame. -/
def frameCode (kind prev index : Nat) : Nat := kind + 4 * prev + 1024 * index

private theorem frameJoin (k lo hi : Nat) (h : lo < 2 ^ k) :
    lo ^^^ (hi * 2 ^ k) = lo + 2 ^ k * hi := by
  rw [Nat.add_comm, Nat.mul_comm hi]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add hi h, Nat.testBit_two_pow_mul]
  by_cases hj : j < k
  · simp [hj, Nat.not_le.mpr hj]
  · have le : k ≤ j := by omega
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) le))]
    simp [hj, le]

theorem frame_exact {kind prev idx : Word} (hk : kind.toNat < 4)
    (hp : prev.toNat < 256) (hi : idx.toNat < 2^54) :
    (kind ^^^ (prev <<< 2) ^^^ (idx <<< 10)).toNat = frameCode kind.toNat prev.toNat idx.toNat := by
  simp only [BitVec.toNat_xor, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show prev.toNat * 2^2 < 2^64 by omega),
    Nat.mod_eq_of_lt (show idx.toNat * 2^10 < 2^64 by omega), frameJoin 2 _ _ hk,
    frameJoin 10 _ _ (by omega)]
  rfl

variable {mem : Heap} {sp : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
  {g : W .mask} {gv : Bool} {n : Nat} {es : ESt}

/-- The real packed frame contains all three fields. This also applies
at the largest permissible index and previous match depth. -/
theorem packFrame_bwp {kind prev idx : U} (bk : kind.id < n) (bp : prev.id < n)
    (bi : idx.id < n) (hk : (V kind.id).toNat < 4) (hp : (V prev.id).toNat < 256)
    (hi : (V idx.id).toNat < 2^54) :
    SemBWP mem sp CallOk V g gv n es (packFrame kind prev idx) (fun o n' _ =>
      n < n' ∧ o.id < n' ∧ (V o.id).toNat =
        frameCode (V kind.id).toNat (V prev.id).toNat (V idx.id).toNat) := by
  unfold packFrame
  mstep pm vpm
  mstep ei vei
  mstep a va
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).weaken ?_
  intro o _ _ _ ⟨_, bo, _, vo⟩
  refine ⟨by omega, bo, ?_⟩
  rw [vo, va, vpm, vei]
  exact frame_exact hk hp hi

/-- The bounds on the response and cursor suffice at the array comma.
In particular the updated index remains nonzero after packing. -/
theorem frame_succ {idx len : Word} (small : len.toNat < 2^32) (lt : idx.toNat < len.toNat) :
    (idx + 1#64).toNat = idx.toNat + 1 ∧ (idx + 1#64).toNat < 2^54 ∧ idx + 1#64 ≠ 0#64 := by
  have eq : (idx + 1#64).toNat = idx.toNat + 1 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change idx.toNat + 1 < 2^64; omega)
  refine ⟨eq, by omega, fun h => ?_⟩
  rw [h] at eq
  change 0 = idx.toNat + 1 at eq
  omega

/-- Recover the kind, parent match depth, and full array cursor from
the program's actual shifts and low bits. -/
theorem unpackFrame_bwp {fw : U} {kind prev idx : Nat} (b : fw.id < n)
    (hk : kind < 4) (hp : prev < 256) (h : (V fw.id).toNat = frameCode kind prev idx) :
    SemBWP mem sp CallOk V g gv n es (unpackFrame fw) (fun o n' _ =>
      n < n' ∧ o.1.id < n' ∧ o.2.1.id < n' ∧ o.2.2.id < n' ∧
      (V o.1.id).toNat = kind ∧ (V o.2.1.id).toNat = prev ∧ (V o.2.2.id).toNat = idx ∧
      (V o.2.2.id = 0#64 ↔ idx = 0)) := by
  unfold unpackFrame
  refine (bwp_lowW (by decide) b).step ?_
  intro k _ _ _ ⟨_, bk, vk⟩
  mstep shifted vs
  refine (bwp_lowW (by decide) (by omega)).step ?_
  intro pm _ _ _ ⟨_, bp, vp⟩
  mstep ei vi
  refine SemBWP.pure fun _ _ _ => ?_
  dsimp only
  rw [vs, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at vp
  have e : (V ei.id).toNat = (V fw.id).toNat / 1024 := by
    rw [vi, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  change (V pm.id).toNat = (V fw.id).toNat / 4 % 256 at vp
  unfold frameCode at h
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  rw [← BitVec.toNat_inj]
  change (V ei.id).toNat = 0 ↔ _
  omega

#assert_std_axioms frame_exact packFrame_bwp frame_succ unpackFrame_bwp
#print axioms packFrame_bwp
#print axioms unpackFrame_bwp

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
