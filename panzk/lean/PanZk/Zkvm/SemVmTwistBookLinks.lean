-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmLinksPlain
import PanZk.Zkvm.SemVmTwistBooks

/-! # `PanZk.Zkvm.SemVmTwistBookLinks` — the Twist books meet `trace_sound`'s side conditions

`twistVmBook` and `twistVmMuxBook` hold memory: their step regions read and write cells
(`SOp.twistRd`, `SOp.twistWr`) beside adjacent calls and carried registers. `wfOp`'s scan reads
`LinksWF` off their operation lists (`linksWF_of_ops`), so no region is compiled in the kernel.

* `twistVmBook_costs`, `twistVmBook_linksWF`, `twistVmMuxBook_costs`, `twistVmMuxBook_linksWF`.
* `twistWF_of_ops`: a region's memory accesses are bracketed (`SemVmTwist.twistWF`) when its
  operations are, so this too is read off the source.
* `twistVm_trace_sound`, `twistVmMux_trace_sound`: `SemVmLinkChecks.trace_sound` at each book.
-/

namespace PanZk.Zkvm.SemVmTwist

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmLinks

set_option autoImplicit false

/-! Brackets, read off the source operations

`twistWF` is about the effects of the compiled region. Every operation adds its memory access and no
other, so the brackets are those of the source's operation list, which is short to evaluate. -/

/-- What `wfGo` reads of an effect: a read (its port and cell) or a write (its cell). -/
def effKey : Effect → Option (Option TwistPort × Nat)
  | .twistRd p c _ _ => some (some p, c)
  | .twistWr c _ => some (none, c)
  | _ => none

def opKey : SOp → Option (Option TwistPort × Nat)
  | .twistRd p c _ _ => some (some p, c)
  | .twistWr c _ => some (none, c)
  | _ => none

/-- `wfGo` on keys. -/
def keyGo : Option (TwistPort × Nat) → List (Option TwistPort × Nat) → Bool
  | o, [] => o.isNone
  | none, (some p, c) :: ks => keyGo (some (p, c)) ks
  | some _, (some _, _) :: _ => false
  | some (_, c), (none, c') :: ks => c == c' && keyGo none ks
  | none, (none, _) :: _ => false

theorem wfGo_keys : ∀ (es : List Effect) (o : Option (TwistPort × Nat)), wfGo o es = keyGo o (es.filterMap effKey)
  | [], o => by cases o <;> rfl
  | e :: es, o => by
    by_cases ht : isTwist e = false
    · have hk : effKey e = none := by cases e <;> first | rfl | (simp [isTwist] at ht)
      rw [wfGo_skip o e es ht, List.filterMap_cons_none hk]
      exact wfGo_keys es o
    · cases e <;> first | (exact absurd rfl ht) | skip
      · rw [List.filterMap_cons_some (show effKey _ = some _ from rfl)]
        cases o with
        | none => exact wfGo_keys es _
        | some x => rfl
      · rw [List.filterMap_cons_some (show effKey _ = some _ from rfl)]
        cases o with
        | none => rfl
        | some x => simp only [wfGo, keyGo, wfGo_keys es none]

theorem keys_add {st st' : RSt} (es : List Effect) (ks : List (Option TwistPort × Nat))
    (h : st'.effects = es ++ st.effects) (hk : es.filterMap effKey = ks) :
    st'.effects.filterMap effKey = ks ++ st.effects.filterMap effKey := by
  rw [h, List.filterMap_append, hk]

theorem keys_stepOp (st : RSt) (op : SOp) :
    (stepOp st op).effects.filterMap effKey = (opKey op).toList ++ st.effects.filterMap effKey := by
  have M := fun l s => materialize_effects_eq l s
  have E := fun l s => enable_effects_eq l s
  have L := fun l s => matList_effects_eq l s
  cases op
  case call c k a0 a1 cs adj =>
    exact keys_add [_] _ (by simp only [stepOp, opCall, callState, pushVal, M, L, E]; rfl) rfl
  case callRow0 c t a0 a1 cs =>
    exact keys_add [_] _ (by simp only [stepOp, opCall, callState, pushVal, M, L, E]; rfl) rfl
  case look c t pos a0 a1 cs => exact keys_add [_] _ (by simp only [stepOp, opLook, pushVals, M, L, E]; rfl) rfl
  case peek c t pos n => exact keys_add [_] _ (by simp only [stepOp, opPeek, pushVals, M, E]; rfl) rfl
  case tread c key tbl pos n => exact keys_add [_] _ (by simp only [stepOp, opTread, pushVals, M, E]; rfl) rfl
  case hashAl ins nout => exact keys_add [_] _ (by simp only [stepOp, opHashAl, L]; rfl) rfl
  case mul a c => exact keys_add [_] _ (by simp only [stepOp, opMul, pushVal, M]; rfl) rfl
  case consRead c p => exact keys_add [_] _ (by simp only [stepOp, opRead, pushVal, M, E]; rfl) rfl
  case consAlloc c f g => exact keys_add [_] _ (by simp only [stepOp, opAlloc, pushVal, M, E]; rfl) rfl
  case hashRead c p => exact keys_add [_, _] _ (by simp only [stepOp, opHashRead, pushVal, M, E]; rfl) rfl
  case hashAlloc c v0 v1 v2 v3 => exact keys_add [_] _ (by simp only [stepOp, opHashAlloc, pushVal, L, E]; rfl) rfl
  case hash c ins => exact keys_add [_] _ (by simp only [stepOp, opHash, pushVal, List.foldl, L, E]; rfl) rfl
  case block c ins => exact keys_add [_] _ (by simp only [stepOp, opBlock, L]; rfl) rfl
  case twistRd p cell c a => exact keys_add [_] _ (by simp only [stepOp, opTwistRd, pushVal, M, E]; rfl) rfl
  case twistWr cell v => exact keys_add [_] _ (by simp only [stepOp, opTwistWr, M]; rfl) rfl
  case extLin | extMul | extFromWords | extToWords => rfl
  all_goals exact keys_add [] _ (stepOp_silent st rfl) rfl

theorem keys_stepX (sb : Nat) (p : RSt × XSt) (op : SOp) :
    (stepX sb p op).1.effects.filterMap effKey = (opKey op).toList ++ p.1.effects.filterMap effKey := by
  cases op
  case extLin c ts => rfl
  case extMul x y => rfl
  case extFromWords ws => rfl
  case extToWords x => unfold stepX; split <;> rfl
  all_goals exact keys_stepOp p.1 _

theorem keys_foldl (sb : Nat) : ∀ (ops : List COp) (p : RSt × XSt),
    (ops.foldl (stepCOp sb) p).1.effects.filterMap effKey =
      (ops.filterMap (COp.key opKey)).reverse ++ p.1.effects.filterMap effKey
  | [], _ => rfl
  | .op op :: ops, p => by
    rw [List.foldl_cons, keys_foldl sb ops]
    show _ ++ (stepX sb p op).1.effects.filterMap effKey = _
    rw [keys_stepX, ← List.append_assoc]
    congr 1
    cases h : opKey op with
    | none => rw [List.filterMap_cons_none (show COp.key opKey (.op op) = none from h)]; simp
    | some k => rw [List.filterMap_cons_some (show COp.key opKey (.op op) = some k from h)]; simp
  | .trapNz a :: ops, p => by
    rw [List.foldl_cons, keys_foldl sb ops]
    rfl

/-- **A region whose operations are bracketed has bracketed accesses.** -/
theorem twistWF_of_ops (src : SemSrc) (h : keyGo none (src.ops.filterMap opKey) = true) :
    twistWF (compile src).effects = true := by
  have hr : (compile src).effects = (sealStatus (runOps src)).2.effects.reverse := rfl
  have hk := keys_foldl src.slotBase (tight src) (initSt src.regionId src.cost src.ncarry, x0)
  have hk' : (runOps src).effects.filterMap effKey = (src.ops.filterMap opKey).reverse := by
    refine Eq.trans hk ?_
    rw [tight_keys opKey (fun o h => by cases o <;> first | rfl | (exact absurd h Bool.false_ne_true)) src]
    simp [initSt]
  unfold twistWF
  rw [hr, sealStatus_effects_eq, wfGo_keys, List.filterMap_reverse, hk', List.reverse_reverse]
  exact h

#assert_std_axioms twistWF_of_ops

end PanZk.Zkvm.SemVmTwist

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
