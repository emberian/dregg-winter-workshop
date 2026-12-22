-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.CallBook
import PanZk.Zkvm.SemVmLinkChecks

/-!
# `PanZk.Zkvm.SbpfChipletSound.BookLinks`: the structural conditions of the sBPF book

`callBook_plain`: every region pays for its lane and none makes a static read, so a chain of lanes is
bounded by its fuel (`RunsTo`). `callBook_linksWF`: the widths of the book's links agree, the condition
under which `SemVmLinkChecks.trace_sound_real` reads its semantics off an accepted trace.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfCallRegions
open PanZk.Zkvm.SemVmLinks

set_option autoImplicit false

theorem callBook_costs : ∀ src ∈ callBook.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64 := by kernel_decide

theorem callBook_plain : Plain callBook := fun src hs =>
  ⟨(callBook_costs src hs).1, (callBook_costs src hs).2, List.all_eq_true.1 callBook_noLook src hs⟩

theorem callBook_linksWF : LinksWF callBook := by kernel_decide

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.callBook_plain
  PanZk.Zkvm.SbpfChipletSound.callBook_linksWF
