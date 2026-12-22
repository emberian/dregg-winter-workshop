-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Sys

/-!
# `PanZk.Zkvm.SbpfChipletSound.SysBook`: the chiplet book with the syscall regions

The structural checks of the extended book, and `sys_exec` for it.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SbpfSyscalls
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemBookWP

set_option autoImplicit false

/-- The chiplet book and the four syscall regions. -/
def sysBook : SemBook := { sbpfBook with srcs := sbpfBook.srcs ++ sysSrcs }

/-- Costs, region numbers, and the row-0 anchors of the code hash, decoder and opcode-table chains. -/
theorem sysBook_checks :
    checkBookCosts sysBook = true ∧ checkUniqueRegionIds sysBook = true ∧
      activelyRow0Anchored sysBook 0 rCodeHash = true ∧ activelyRow0Anchored sysBook 0 rOpTab = true ∧
      activelyRow0Anchored sysBook 0 rDecode = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A source of a book with distinct region numbers is the region of its number. -/
theorem isRegion_of_mem {b : SemBook} {src : SemSrc} (h : checkUniqueRegionIds b = true) (hm : src ∈ b.srcs) : IsRegion b src :=
  fun s hs he => uniqueRegionIds_eq_of_bv h s hs src hm he

theorem sysBook_regions : IsRegion sysBook sysSrc ∧ IsRegion sysBook sysCopySrc ∧ IsRegion sysBook sysCmpSrc ∧
    IsRegion sysBook sysRetSrc := by
  have hm : ∀ s ∈ sysSrcs, s ∈ sysBook.srcs := fun s hs => List.mem_append_right _ hs
  have hu := sysBook_checks.2.1
  exact ⟨isRegion_of_mem hu (hm _ (.head _)), isRegion_of_mem hu (hm _ (.tail _ (.head _))),
    isRegion_of_mem hu (hm _ (.tail _ (.tail _ (.head _)))), isRegion_of_mem hu (hm _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.sysBook_checks
  PanZk.Zkvm.SbpfChipletSound.sysBook_regions
