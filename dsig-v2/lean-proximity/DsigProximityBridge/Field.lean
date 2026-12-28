-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.BinField.ChallengeField
import Dsig.Tactics.StdAxioms
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Fintype.Card

/-!
# Mathlib operations on the spine's challenge field

Use the existing operations and enumeration, with instances local to the bridge.
The enumeration enters only the proof of the count.
-/

namespace DsigProximityBridge

open Dsig.Piop
open Dsig.BinField (ChallengeField)

section
variable (F : ChallengeField)

@[implicit_reducible]
noncomputable def challengeField : Field F.E :=
  letI : Zero F.E := ⟨CommRingOps.zero⟩
  letI : One F.E := ⟨CommRingOps.one⟩
  letI : Add F.E := ⟨CommRingOps.add⟩
  letI : Neg F.E := ⟨CommRingOps.neg⟩
  letI : Mul F.E := ⟨CommRingOps.mul⟩
  letI : Inv F.E := ⟨F.inv⟩
  Field.ofMinimalAxioms F.E LawfulCommRing.add_assoc LawfulCommRing.zero_add
    LawfulCommRing.add_left_neg LawfulCommRing.mul_assoc LawfulCommRing.mul_comm
    LawfulCommRing.one_mul F.instLawfulField.mul_inv_cancel F.instLawfulField.inv_zero
    LawfulCommRing.left_distrib
    ⟨CommRingOps.zero, CommRingOps.one, LawfulIntegralDomain.zero_ne_one⟩

attribute [local instance] challengeField

theorem challengeChar2 : CharP F.E 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  rw [Nat.cast_ofNat, one_add_one_eq_two.symm]
  exact F.char2

@[implicit_reducible]
noncomputable def challengeFintype : Fintype F.E where
  elems := ⟨F.elems, F.nodup_elems⟩
  complete := F.mem_elems

theorem challengeFintype_card : @Fintype.card F.E (challengeFintype F) = 2 ^ F.bits :=
  F.length_elems

end

#assert_std_axioms challengeField challengeChar2 challengeFintype_card

end DsigProximityBridge
