-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmLinksPlain
import PanZk.Zkvm.SemVmTwistBooks

/-! # `PanZk.Zkvm.SemVmTwistBookLinks` — the Twist books meet `trace_sound`'s side conditions

`twistVmBook` and `twistVmMuxBook` hold memory: their step regions read and write cells
(`SOp.twistRd`, `SOp.twistWr`) beside adjacent calls and carried registers. `wfOp`'s scan reads
`LinksWF` off their operation lists (`linksWF_of_ops`), so no region is compiled in the kernel.

* `twistVmBook_costs`, `twistVmBook_linksWF`, `twistVmMuxBook_costs`, `twistVmMuxBook_linksWF`.
* `twistVm_trace_sound`, `twistVmMux_trace_sound`: `SemVmLinkChecks.trace_sound` at each book.
-/

namespace PanZk.Zkvm.SemVmTwistBooks

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmLinks
open Dsig.Piop CommRingOps LawfulCommRing

set_option autoImplicit false

theorem twistVmBook_costs : ∀ src ∈ twistVmBook.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64 := by
  kernel_decide

theorem twistVmBook_linksWF : LinksWF twistVmBook :=
  linksWF_of_ops twistVmBook (by kernel_decide)

theorem twistVmMuxBook_costs : ∀ src ∈ twistVmMuxBook.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64 := by
  kernel_decide

theorem twistVmMuxBook_linksWF : LinksWF twistVmMuxBook :=
  linksWF_of_ops twistVmMuxBook (by kernel_decide)

section Traces

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **A committed trace of the register-and-memory book is a run of the book**, or one of its link
checks passes on few coins. -/
theorem twistVm_trace_sound (S : List R) (hS : S.Nodup) (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ twistVmBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧
      (compile l.1).FieldSat l.2) :
    ((∀ l ∈ tableLanes T.tabs, l.2 wEn = BitVec.allOnes 64 →
        BookSem twistVmBook (heapOf T.arena) T.spongeRel (recOfVals ((compile l.1).record.map l.2))) ∧
      (T.entry entryWEn = BitVec.allOnes 64 → T.RootCopy entryRecord →
        BookSem twistVmBook (heapOf T.arena) T.spongeRel (recOfVals (entryRecord.map T.entry)))) ∨
    ∃ c ∈ T.checks (R := R) twistVmBook, c.Small S :=
  trace_sound S hS twistVmBook twistVmBook_costs twistVmBook_linksWF T hSat

/-- **The same for the book with carried registers and mux trees.** -/
theorem twistVmMux_trace_sound (S : List R) (hS : S.Nodup) (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ twistVmMuxBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧
      (compile l.1).FieldSat l.2) :
    ((∀ l ∈ tableLanes T.tabs, l.2 wEn = BitVec.allOnes 64 →
        BookSem twistVmMuxBook (heapOf T.arena) T.spongeRel (recOfVals ((compile l.1).record.map l.2))) ∧
      (T.entry entryWEn = BitVec.allOnes 64 → T.RootCopy entryRecord →
        BookSem twistVmMuxBook (heapOf T.arena) T.spongeRel (recOfVals (entryRecord.map T.entry)))) ∨
    ∃ c ∈ T.checks (R := R) twistVmMuxBook, c.Small S :=
  trace_sound S hS twistVmMuxBook twistVmMuxBook_costs twistVmMuxBook_linksWF T hSat

end Traces

#assert_std_axioms twistVmBook_costs twistVmBook_linksWF twistVmMuxBook_costs twistVmMuxBook_linksWF
  twistVm_trace_sound twistVmMux_trace_sound

end PanZk.Zkvm.SemVmTwistBooks
