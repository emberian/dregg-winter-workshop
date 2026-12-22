-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmLinksPlain
import PanZk.Zkvm.SemVmHiddenLinks
import PanZk.Zkvm.FixedPointSemVmVerifier

/-! # `PanZk.Zkvm.SemVmZkBookSound` — the fixed-point verifier book: its traces, transparent and hiding

`fixedPointSemVmVerifierBook` (`fixed_point_semvm_verifier.sembook`) is the book whose regions
verify a child proof inside the recursion. Its regions use row-0 anchored calls, adjacent calls,
aligned hashes and the extension-field operations, so `LinksWF` is not read off a scan of plain
operations; it is read off `wfOp`'s scan (`linksWF_of_ops`), which no region compiles for.

* `fixedPointSemVmVerifierBook_costs`, `fixedPointSemVmVerifierBook_linksWF`: the book's two side
  conditions.
* `fixedPoint_trace_sound`: `SemVmLinkChecks.trace_sound` at this book: a committed trace whose
  lanes satisfy their circuits is in the book's semantics, or a link check passes on few coins.
* `fixedPoint_hidden_trace_sound`: `hidden_trace_sound` at this book: the same against the hiding
  runs of a proof that check its links.
-/

namespace PanZk.Zkvm.SemVmLinks

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.FixedPointSemVmVerifier
open Dsig.Piop Dsig.Piop.Twist Dsig.Crypto.HiddenRun CommRingOps LawfulCommRing

set_option autoImplicit false
set_option maxRecDepth 8192

theorem fixedPointSemVmVerifierBook_costs :
    ∀ src ∈ fixedPointSemVmVerifierBook.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64 := by
  kernel_decide

theorem fixedPointSemVmVerifierBook_linksWF : LinksWF fixedPointSemVmVerifierBook :=
  linksWF_of_ops fixedPointSemVmVerifierBook (by kernel_decide)

section Traces

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **A committed trace of the fixed-point verifier book is a run of the book**, or one of its link
checks passes on few coins. -/
theorem fixedPoint_trace_sound (S : List R) (hS : S.Nodup) (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ fixedPointSemVmVerifierBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧
      (compile l.1).FieldSat l.2) :
    ((∀ l ∈ tableLanes T.tabs, l.2 wEn = BitVec.allOnes 64 →
        BookSem fixedPointSemVmVerifierBook (heapOf T.arena) T.spongeRel (recOfVals ((compile l.1).record.map l.2))) ∧
      (T.entry entryWEn = BitVec.allOnes 64 → T.RootCopy entryRecord →
        BookSem fixedPointSemVmVerifierBook (heapOf T.arena) T.spongeRel (recOfVals (entryRecord.map T.entry)))) ∨
    ∃ c ∈ T.checks (R := R) fixedPointSemVmVerifierBook, c.Small S :=
  trace_sound S hS fixedPointSemVmVerifierBook fixedPointSemVmVerifierBook_costs
    fixedPointSemVmVerifierBook_linksWF T hSat

/-- **A hiding proof of a trace of the fixed-point verifier book**: the trace is a run of the book,
or the hiding runs that check its links are accepted on at most `(X + 1) / |S|` of their coins. -/
theorem fixedPoint_hidden_trace_sound {P : Type} (S : List R) (hS : S.Nodup) (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ fixedPointSemVmVerifierBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧
      (compile l.1).FieldSat l.2)
    (Q : P → R → Bool) (cs : List (Co R P)) (X : Nat) (hruns : LinkRuns S Q cs X fixedPointSemVmVerifierBook T)
    (bank : Nat → R) (A : List R → Adv R) :
    ((∀ l ∈ tableLanes T.tabs, l.2 wEn = BitVec.allOnes 64 →
        BookSem fixedPointSemVmVerifierBook (heapOf T.arena) T.spongeRel (recOfVals ((compile l.1).record.map l.2))) ∧
      (T.entry entryWEn = BitVec.allOnes 64 → T.RootCopy entryRecord →
        BookSem fixedPointSemVmVerifierBook (heapOf T.arena) T.spongeRel (recOfVals (entryRecord.map T.entry)))) ∨
    ((tuples S (Co.total cs)).filter (chainAccepts Q bank A cs [])).length * S.length
      ≤ (X + 1) * S.length ^ Co.total cs :=
  hidden_trace_sound S hS fixedPointSemVmVerifierBook fixedPointSemVmVerifierBook_costs T hSat Q cs X hruns bank A

end Traces

#assert_std_axioms fixedPointSemVmVerifierBook_costs fixedPointSemVmVerifierBook_linksWF fixedPoint_trace_sound
  fixedPoint_hidden_trace_sound

end PanZk.Zkvm.SemVmLinks
