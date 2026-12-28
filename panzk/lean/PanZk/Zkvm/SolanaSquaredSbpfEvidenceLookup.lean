-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceResolution
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceDeployedSound
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCalls

/-! Resolve an actual successful nonzero program lookup using the same
heap as the manifest and the initial ledger. The chain has precedence,
including when it was created with no programs. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

structure Selected (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (root key : Dg) (later ptr : Word) : Prop where
  address : headDgOf (heapWords mem ptr 9) = key
  genesis : later = 0#64 → NamedImage mem sponge key ptr
  deployed : later ≠ 0#64 →
    (∀ j : Word, j.toNat < (mem 12#64).1.toNat →
      headDgAt mem (imageAtSpec (mem 12#64).2 j) ≠ key) ∧
    (later - 1#64).toNat < (mem 15#64).1.toNat ∧ ptr = laterImage mem (later - 1#64) ∧
    ∃ n port, Opens H Q root (slotOf key) (programRecord key n (laterName mem ptr) port)

theorem Deployment.resolve {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    {inst root key : Dg} {row later ptr : Word} (d : Deployment H Q mem root)
    (m : Manifest mem sponge inst) (call : Called mem sponge 34 row later key.words ptr)
    (present : ptr ≠ 0#64) : Selected H Q mem sponge root key later ptr := by
  have result := call.use (Provides.restrict program_provides
    (fun _ (h : BoundedCall mem sponge _) => h.1)) rfl
  by_cases h : later = 0#64
  · subst later
    have named := m.image result present
    exact ⟨named.address.symm, fun _ => named, fun ne => (ne rfl).elim⟩
  · have facts := result.2
    rw [ite_eq_right h] at facts
    obtain ⟨gap, count, ptrEq, addr⟩ := facts
    obtain ⟨t, eq, low, high, found⟩ := d
    have record := found _ count
    rw [← ptrEq, addr] at record
    exact ⟨addr, fun zero => (h zero).elim, fun _ =>
      ⟨fun _ hi => gap.excludes m result.1 hi, count, ptrEq, record.opens low high eq⟩⟩

#assert_std_axioms Deployment.resolve

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
