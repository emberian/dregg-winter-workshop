-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenBookSound
import PanZk.Zkvm.FixedPointSemVmVerifier
import PanZk.Zkvm.SbpfCallRegions
import PanZk.Zkvm.SolanaSquaredBook.Program

/-! # `PanZk.Zkvm.SemVmHiddenBooks` — hiding proofs of the sBPF call book, the SolanaSquared step book and the fixed-point verifier

`SemVmHiddenBookSound.book_hidden_trace_sound` for three books. What it asks of a book is a scan of
its operation lists (`bookTidy`), which the kernel evaluates without compiling a region.

* `callBook_ok`, `solanaSquaredStep_ok`, `fixedPoint_ok`: the books pass; `callBook_layouts`,
  `solanaSquaredStep_layouts`, `fixedPoint_layouts`: their pointer links' layouts are valid.
* `callBook_hidden_trace_sound`, `solanaSquaredStep_hidden_trace_sound`,
  `fixedPoint_hidden_trace_sound`: `book_hidden_trace_sound` of each.
* `tooth_unbacked_entry`: a trace of the SolanaSquared entry region alone has calls no active region
  answers (`tooth_unbacked_call`).
-/

namespace PanZk.Zkvm.HiddenBooks

set_option autoImplicit false

open Dsig.Crypto.HiddenRun
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRegionsEmit.SemReg PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.HiddenLayoutWf (BookLayoutsValid)
open PanZk.Zkvm.HiddenPlacement PanZk.Zkvm.HiddenBookSound
open PanZk.Zkvm.SbpfCallRegions (callBook)
open PanZk.Zkvm.SolanaSquared.Book (solanaSquaredStepBook)
open PanZk.Zkvm.FixedPointSemVmVerifier (fixedPointSemVmVerifierBook)

theorem callBook_ok : BookOk callBook := bookOk_of_ops _ (by kernel_decide)

theorem solanaSquaredStep_ok : BookOk solanaSquaredStepBook := bookOk_of_ops _ (by kernel_decide)

theorem fixedPoint_ok : BookOk fixedPointSemVmVerifierBook := bookOk_of_ops _ (by kernel_decide)

/-- The pointer links' layouts of every trace of the sBPF call book are valid. -/
theorem callBook_layouts : BookLayoutsValid callBook := layouts_of_ok callBook_ok

/-- Those of the SolanaSquared step book. -/
theorem solanaSquaredStep_layouts : BookLayoutsValid solanaSquaredStepBook := layouts_of_ok solanaSquaredStep_ok

/-- Those of the fixed-point verifier's book. -/
theorem fixedPoint_layouts : BookLayoutsValid fixedPointSemVmVerifierBook := layouts_of_ok fixedPoint_ok

/-- **A hiding proof of the sBPF call book**: the trace its committed table holds is in the book's
semantics, or the verifier accepts on at most `(linkBound + 1) / |S|` of the coins. -/
theorem callBook_hidden_trace_sound {R : Type} [LawfulField R] [DecidableEq R] (S : List R) (hS : S.Nodup) (h2 : Char2 R)
    (G : Geom) (sh : Shape) (W : Nat → Nat) (hW : ∀ x, W x < 2 ^ 64) (hsh : ShapeOk G (readTrace G callBook sh W))
    (Q : List R → R → Bool) (hQ : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e) (node : Nat → R)
    (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 19) (cs : List (Co R (List R)))
    (hruns : BookRuns cs node G callBook (readTrace G callBook sh W))
    (hSat : ∀ l ∈ tableLanes (readTrace G callBook sh W).tabs, (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (bank : Nat → R) (A : List R → Adv R) :
    let T := readTrace G callBook sh W
    ((∀ l ∈ tableLanes T.tabs, l.2 wEn = BitVec.allOnes 64 →
        BookSem callBook (heapOf T.arena) T.spongeRel (recOfVals ((compile l.1).record.map l.2))) ∧
      (T.entry entryWEn = BitVec.allOnes 64 → T.RootCopy entryRecord →
        BookSem callBook (heapOf T.arena) T.spongeRel (recOfVals (entryRecord.map T.entry)))) ∨
    ((tuples S (Co.total cs)).filter (chainAccepts Q bank A cs [])).length * S.length
      ≤ (linkBound R G callBook T + 1) * S.length ^ Co.total cs :=
  book_hidden_trace_sound S hS h2 _ callBook_ok G sh W hW hsh Q hQ node h0 h1 hnd cs hruns hSat bank A

/-- **A hiding proof of the SolanaSquared step book**: the trace its committed table holds is in the book's
semantics, or the verifier accepts on at most `(linkBound + 1) / |S|` of the coins. -/
theorem solanaSquaredStep_hidden_trace_sound {R : Type} [LawfulField R] [DecidableEq R] (S : List R) (hS : S.Nodup) (h2 : Char2 R)
    (G : Geom) (sh : Shape) (W : Nat → Nat) (hW : ∀ x, W x < 2 ^ 64) (hsh : ShapeOk G (readTrace G solanaSquaredStepBook sh W))
    (Q : List R → R → Bool) (hQ : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e) (node : Nat → R)
    (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 19) (cs : List (Co R (List R)))
    (hruns : BookRuns cs node G solanaSquaredStepBook (readTrace G solanaSquaredStepBook sh W))
    (hSat : ∀ l ∈ tableLanes (readTrace G solanaSquaredStepBook sh W).tabs, (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (bank : Nat → R) (A : List R → Adv R) :
    let T := readTrace G solanaSquaredStepBook sh W
    ((∀ l ∈ tableLanes T.tabs, l.2 wEn = BitVec.allOnes 64 →
        BookSem solanaSquaredStepBook (heapOf T.arena) T.spongeRel (recOfVals ((compile l.1).record.map l.2))) ∧
      (T.entry entryWEn = BitVec.allOnes 64 → T.RootCopy entryRecord →
        BookSem solanaSquaredStepBook (heapOf T.arena) T.spongeRel (recOfVals (entryRecord.map T.entry)))) ∨
    ((tuples S (Co.total cs)).filter (chainAccepts Q bank A cs [])).length * S.length
      ≤ (linkBound R G solanaSquaredStepBook T + 1) * S.length ^ Co.total cs :=
  book_hidden_trace_sound S hS h2 _ solanaSquaredStep_ok G sh W hW hsh Q hQ node h0 h1 hnd cs hruns hSat bank A

/-- **A hiding proof of the fixed-point verifier's book**: the trace its committed table holds is in the book's
semantics, or the verifier accepts on at most `(linkBound + 1) / |S|` of the coins. -/
theorem fixedPoint_hidden_trace_sound {R : Type} [LawfulField R] [DecidableEq R] (S : List R) (hS : S.Nodup) (h2 : Char2 R)
    (G : Geom) (sh : Shape) (W : Nat → Nat) (hW : ∀ x, W x < 2 ^ 64) (hsh : ShapeOk G (readTrace G fixedPointSemVmVerifierBook sh W))
    (Q : List R → R → Bool) (hQ : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e) (node : Nat → R)
    (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 19) (cs : List (Co R (List R)))
    (hruns : BookRuns cs node G fixedPointSemVmVerifierBook (readTrace G fixedPointSemVmVerifierBook sh W))
    (hSat : ∀ l ∈ tableLanes (readTrace G fixedPointSemVmVerifierBook sh W).tabs, (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (bank : Nat → R) (A : List R → Adv R) :
    let T := readTrace G fixedPointSemVmVerifierBook sh W
    ((∀ l ∈ tableLanes T.tabs, l.2 wEn = BitVec.allOnes 64 →
        BookSem fixedPointSemVmVerifierBook (heapOf T.arena) T.spongeRel (recOfVals ((compile l.1).record.map l.2))) ∧
      (T.entry entryWEn = BitVec.allOnes 64 → T.RootCopy entryRecord →
        BookSem fixedPointSemVmVerifierBook (heapOf T.arena) T.spongeRel (recOfVals (entryRecord.map T.entry)))) ∨
    ((tuples S (Co.total cs)).filter (chainAccepts Q bank A cs [])).length * S.length
      ≤ (linkBound R G fixedPointSemVmVerifierBook T + 1) * S.length ^ Co.total cs :=
  book_hidden_trace_sound S hS h2 _ fixedPoint_ok G sh W hW hsh Q hQ node h0 h1 hnd cs hruns hSat bank A

/-- A one-lane trace of the SolanaSquared entry region, every word set: its calls have the width of
no active region's records. -/
theorem tooth_unbacked_entry : ∃ p ∈ (compile SolanaSquared.Book.entrySrc).lookupExecPorts,
    execParts [(SolanaSquared.Book.entrySrc, [fun _ => BitVec.allOnes 64])] p.vals.length = [] := by
  kernel_decide

#assert_std_axioms callBook_ok solanaSquaredStep_ok fixedPoint_ok callBook_layouts solanaSquaredStep_layouts
  fixedPoint_layouts callBook_hidden_trace_sound
  solanaSquaredStep_hidden_trace_sound fixedPoint_hidden_trace_sound tooth_unbacked_entry

end PanZk.Zkvm.HiddenBooks
