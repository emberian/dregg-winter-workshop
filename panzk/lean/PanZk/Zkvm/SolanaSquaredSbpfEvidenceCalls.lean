-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCommon

/-! A call witness carries the actual successful derivation, including
the fuel margin needed to restore the opcode table in the sparse book. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

def BoundedCall (mem : Heap) (sponge : SpongeRel) (r : SRec) : Prop :=
  BookSem sbpfEvidenceBook mem sponge r ∧ r.fuelIn.toNat + 256 < 2 ^ 31

def Called (mem : Heap) (sponge : SpongeRel) (rid : Nat) : RegionPost := fun a b cs ret =>
  ∃ fi fo, BoundedCall mem sponge ⟨BitVec.ofNat 64 rid, a, b, fi, ret, fo, 0#64, cs⟩

variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}

theorem Called.use {rid nc : Nat} {P : RegionPost} {a b ret : Word} {cs : List Word}
    (c : Called mem sponge rid a b cs ret) (h : Provides (BoundedCall mem sponge) rid nc P)
    (len : cs.length = nc) : P a b cs ret := by
  obtain ⟨fi, fo, call⟩ := c
  exact h _ call rfl rfl len

theorem called_of_sub (sub : ∀ r, C r → BoundedCall mem sponge r)
    (rid nc : Nat) : Provides C rid nc (Called mem sponge rid) := by
  rintro ⟨reg, a, b, fi, ret, fo, st, cs⟩ run ok eq _
  dsimp only at eq ok
  subst reg st
  exact ⟨fi, fo, sub _ run⟩

#assert_std_axioms Called.use called_of_sub

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
