import PanZk.Zkvm.SemVmLinksPlain
import PanZk.ZkLean.SemVmBook

/-!
# `PanZk.ZkLean.ZkLeanLinksWF`: committed traces of the two `.zolean` books are runs of the books

`SemVmLinks.trace_sound_real` takes a committed `sem_vm` trace whose lanes satisfy their regions'
circuits to a derivation in the book's semantics `BookSem`, or to a link check that passes on few
of its coins. It asks two decidable properties of the book, the regions' costs and `LinksWF`; both
hold of `zkLeanSemBook` and `zkHolSemBook`, so the theorem applies to them as they are. Every
region of either book uses pointer calls and eight-word hashes only (`linksWF_of_plain`).
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmLinks
open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.PointerLink
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false
set_option maxRecDepth 8192

theorem zkLeanSemBook_linksWF : LinksWF zkLeanSemBook :=
  linksWF_of_plain zkLeanSemBook (by kernel_decide)

theorem zkHolSemBook_linksWF : LinksWF zkHolSemBook :=
  linksWF_of_plain zkHolSemBook (by kernel_decide)

section Traces

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **An accepted trace of the CIC book is a run of the CIC book**: `trace_sound_real` at
`zkLeanSemBook`, with the book's two side conditions discharged. -/
theorem zkLeanSemBook_trace_sound (S : List R) (hS : S.Nodup) (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ zkLeanSemBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (rounds : Nat) (dom : UInt8)
    (hTab : ∀ j, j < 2 ^ T.spongeLg →
      ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ spongeRec T j = spongeRecOf rounds v)
    (hComp : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → ∀ i, i < t.2.length →
      ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ compRec T t.1 p i = spongeRecOf rounds v)
    (hPerm : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, isPerm p → ∀ w ∈ t.2,
      PermReal rounds (p.vals.map w)) :
    ((∀ l ∈ tableLanes T.tabs, l.2 wEn = BitVec.allOnes 64 →
        BookSem zkLeanSemBook (heapOf T.arena) (fun io => SpongeReal rounds dom io ∨ PermReal rounds io)
          (recOfVals ((compile l.1).record.map l.2))) ∧
      (T.entry entryWEn = BitVec.allOnes 64 → T.RootCopy entryRecord →
        BookSem zkLeanSemBook (heapOf T.arena) (fun io => SpongeReal rounds dom io ∨ PermReal rounds io)
          (recOfVals (entryRecord.map T.entry)))) ∨
    ∃ c ∈ T.checks (R := R) zkLeanSemBook, c.Small S :=
  trace_sound_real S hS zkLeanSemBook zkLeanSemBook_costs zkLeanSemBook_linksWF T hSat rounds dom hTab hComp hPerm

/-- **An accepted trace of the HOL book is a run of the HOL book.** -/
theorem zkHolSemBook_trace_sound (S : List R) (hS : S.Nodup) (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ zkHolSemBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (rounds : Nat) (dom : UInt8)
    (hTab : ∀ j, j < 2 ^ T.spongeLg →
      ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ spongeRec T j = spongeRecOf rounds v)
    (hComp : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → ∀ i, i < t.2.length →
      ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ compRec T t.1 p i = spongeRecOf rounds v)
    (hPerm : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, isPerm p → ∀ w ∈ t.2,
      PermReal rounds (p.vals.map w)) :
    ((∀ l ∈ tableLanes T.tabs, l.2 wEn = BitVec.allOnes 64 →
        BookSem zkHolSemBook (heapOf T.arena) (fun io => SpongeReal rounds dom io ∨ PermReal rounds io)
          (recOfVals ((compile l.1).record.map l.2))) ∧
      (T.entry entryWEn = BitVec.allOnes 64 → T.RootCopy entryRecord →
        BookSem zkHolSemBook (heapOf T.arena) (fun io => SpongeReal rounds dom io ∨ PermReal rounds io)
          (recOfVals (entryRecord.map T.entry)))) ∨
    ∃ c ∈ T.checks (R := R) zkHolSemBook, c.Small S :=
  trace_sound_real S hS zkHolSemBook zkHolSemBook_costs zkHolSemBook_linksWF T hSat rounds dom hTab hComp hPerm

end Traces

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zkLeanSemBook_linksWF
  PanZk.ZkLean.SemVmBookSound.zkHolSemBook_linksWF
  PanZk.ZkLean.SemVmBookSound.zkLeanSemBook_trace_sound
  PanZk.ZkLean.SemVmBookSound.zkHolSemBook_trace_sound
