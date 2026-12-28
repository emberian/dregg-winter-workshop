-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredClosingSound

/-! The exact child out record of a leg shown by a single proof. -/

namespace PanZk.Zkvm.SolanaSquared.Closing

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-- Eliminate the existential output stream of a leg. The verifier call
and the leg now share a concrete heap address. Only the bound branch
also identifies the transaction, account, instance, nonce and slot. -/
theorem ByProof.receipt {H : Comp} {Q : Asked} {C : SRec → Prop} {mem : Heap} {inst y : Dg}
    (h : ByProof H Q C mem inst y) :
    ∃ (base : Word) (name tx key : Dg) (a nonce slot kind : Word),
      Checked C mem base name ∧
      ShownLeg H Q C mem kind inst y tx key a nonce slot (outOf mem base) ∧
      (kind = 18#64 ∨ (kind = 23#64 ∧ Where (outOf mem base) tx key inst nonce slot)) := by
  rcases h with ⟨tx, key, a, nonce, slot, S, leg⟩ | ⟨tx, key, a, nonce, slot, S, leg, loc⟩
  · have copy := leg
    obtain ⟨_, _, _, _, _, _, base, name, _, _, _, _, _, checked, out, _⟩ := copy
    subst S
    exact ⟨base, name, tx, key, a, nonce, slot, 18#64, checked, leg, .inl rfl⟩
  · have copy := leg
    obtain ⟨_, _, _, _, _, _, base, name, _, _, _, _, _, checked, out, _⟩ := copy
    subst S
    exact ⟨base, name, tx, key, a, nonce, slot, 23#64, checked, leg, .inr ⟨rfl, loc⟩⟩

#assert_std_axioms ByProof.receipt

end PanZk.Zkvm.SolanaSquared.Closing
