-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.HiddenBatchRuns
import PanZk.Zkvm.SolanaSquaredClosingTree
import PanZk.Zkvm.SolanaSquaredBook.RunLeaf
import PanZk.Zkvm.SolanaSquaredBook.MempoolBook
import PanZk.Zkvm.SolanaSquaredRecursiveSpan
import PanZk.Zkvm.StraightlineTreeReduction
import PanZk.Zkvm.SemVmRootBound
import Dsig.Tactics.StdAxioms

/-!
# Extraction producers for SolanaSquared step, fold, closing, leaf and mempool theorems

Connects the existing hiding `sem_vm` verifier (`HiddenBatchRuns`, `SemVmHiddenSolanaSquared`,
`SemVmHiddenBooks`), the transparent child-proof verifier (`TransparentMachineIs`,
`SolanaSquaredFoldSound.kid_proof`, `SolanaSquaredClosingSound.checked_proof`), and straight-line
tree extraction (`StraightlineTreeReduction`) directly to the predicates consumed across
`SolanaSquaredBook`, `SolanaSquaredFoldSound`, `SolanaSquaredClosingTree`, and `MempoolBook`:

1. **Hiding step proofs → `StepRan`, `Fold.IsRun`, `Fold.Folded`, `Closing.Proofs`, `Book.Sound`,
   `Book.BookLeaf`.** From `ConcreteBatchRuns`, `StatementOk`, `ShapeOk`, and `¬ Few`, extracts
   `BookSem solanaSquaredStepBook` and the state-entry pins (`hiding_batch_bookSem`), producing
   `StepRan`, `Fold.IsRun`, `Fold.Folded.leaf`, `Closing.Proofs.batch`, `Book.Sound`, and
   `Book.BookLeaf` without assuming a `BookSem` run in hand.
2. **Recursive fold / closing child proofs → `TransparentMachine.IsProof` & `binPcsVerifyAt`.**
   Composes `foldBook_run`, `kid_proof`, `closingBook_run`, `checked_proof`, and
   `TransparentMachine.accepted_opening` so every verified child either exhibits a concrete
   descriptor collision or yields an accepted binary PCS opening (`binPcsVerifyAt bin192 = true`).
3. **Straight-line tree extraction → `Fold.Folded`, `Fold.IsRun`, `Closing.Proofs`, `Book.Sound`,
   `Book.BookLeaf`.** Instantiates `StraightlineTreeReduction.tree_knowledge_sound` on SolanaSquared
   fold and closing trees: under `CollisionFree log` and per-node `NodeSound`, an accepted root
   extracts to `Fold.Folded` / `Closing.Proofs` (and `Closing.Runs`, `runs_settle`,
   `root_settles_on_l1`), or exhibits the failing node's `RbrBad` event.
4. **Checked state replay & L1 runtime → `Book.Honest`.** Uses `Court.same_of_header`,
   `Sound.header_of_root`, and `Court.taken_same` to prove `same_of_root` and `credit_same`:
   when `¬ Broken H Q`, any backend whose `stuck` check opens a `Kept H Q` state under `root` and
   checks `Stuck` directly satisfies `Book.Honest`. On L1 the instance can also rule out
   every account without a state witness. `Honest.for_entries` recovers strict replay
   for queues whose doors exclude whole accounts.
-/

namespace PanZk.Zkvm.SolanaSquared.RecursionExtraction

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmLinks
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.HiddenPlacement
open PanZk.Zkvm.HiddenBookSound
open PanZk.Zkvm.HiddenBooks
open PanZk.Zkvm.HiddenSponge
open PanZk.Zkvm.HiddenStatement
open PanZk.Zkvm.HiddenRows
open PanZk.Zkvm.SolanaSquared
open PanZk.Zkvm.SolanaSquared.Mempool
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.Closing
open PanZk.Zkvm.TransparentRun (Streams VOp extAt)
open PanZk.Zkvm.TransparentMachine (Child IsProof describes nameOf readBy accepted_opening batchStep)
open PanZk.Zkvm.StraightlineIvcReduction (CollisionFree)
open PanZk.Zkvm.StraightlineTreeReduction
open Dsig.Crypto.HiddenRun
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.BinField (bin192)

set_option autoImplicit false

/-! ## 1. Hiding `sem_vm` step proofs → `StepRan`, `IsRun`, `Folded`, `Proofs`, `Sound`, `BookLeaf` -/

section HidingStep

variable {R : Type} [LawfulField R] [DecidableEq R]

/-- Extract a `BookSem solanaSquaredStepBook` entry record and exact statement equalities directly
from a hiding `sem_vm` proof whose accepting fraction exceeds `(totalBound + 1) / |S|`. -/
theorem hiding_batch_bookSem
    (S : List R) (hS : S.Nodup) (h2 : Char2 R) (sh : Shape) (logK lv : Nat)
    (W : Nat → Nat) (hW : ∀ x, W x < 2 ^ 64)
    (Q : List R → R → Bool) (hQ : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e)
    (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 19)
    (cs : List (Co R (List R))) (a : Params) (p : Batch)
    (bank : Nat → R) (A : List R → Adv R)
    (hsh : ShapeOk (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK)
      (readTrace (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK) solanaSquaredStepBook sh W))
    (ok : StatementOk sh lv)
    (runs : ConcreteBatchRuns cs node sh logK lv W a p)
    (many : ¬ Few S Q cs (totalBound R (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK)
      (readTrace (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK) solanaSquaredStepBook sh W)
      (rowBound (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK) sh lv a p)) bank A) :
    let G := HiddenTiled.tiledGeom solanaSquaredStepBook sh logK
    let T := readTrace G solanaSquaredStepBook sh W
    let entryRec := recOfVals ((stateEntryRecord stepAbi sh.obl).map T.entry)
    IsComp turbo (asked T) T.spongeRel ∧
    BookSem solanaSquaredStepBook (heapOf T.arena) T.spongeRel entryRec ∧
    entryRec.region = 0#64 ∧ entryRec.status = 0#64 ∧
    dgAt entryRec.carry 4 = p.inst ∧ dgAt entryRec.carry 0 = p.pre ∧
    recAt (heapOf T.arena) (heapOf T.arena entryRec.ret).1 = p.post ∧
    (List.range 13).map (spineWord (heapOf T.arena) (heapOf T.arena entryRec.ret).2) = p.out := by
  intro G T entryRec
  have checks := runs.checked S hS h2 h0 h1 hnd Q hQ ok
  have hg := (HiddenTiled.step_apart sh logK W).1
  have lo : rowBound G sh lv a p ≤ totalBound R G T (rowBound G sh lv a p) := Nat.le_max_right _ _
  have li : linkBound R G solanaSquaredStepBook T ≤ totalBound R G T (rowBound G sh lv a p) := Nat.le_max_left _ _
  have hSat := (regions_of_words _ (step_lane_words G sh W) checks.regions).sat hS many lo
  rcases solanaSquaredStep_hidden_trace_sound S hS h2 G sh W hW hsh Q hQ node h0 h1 hnd cs runs.links hSat bank A
    with ⟨lanes, _⟩ | small
  · have links := placed_link_runs S hS h2 solanaSquaredStepBook solanaSquaredStep_ok G T W
      (placed_read _ _ _ _ hW solanaSquaredStep_ok.ids hsh)
      (fun t ht => by obtain ⟨s, hs, lv', rfl⟩ := mem_readTabs ht; exact hs)
      ((readTabs_ids _ _ _ _).nodup solanaSquaredStep_ok.ids) hsh Q hQ node h0 h1 hnd cs runs.links
    have hs := read_isComp G sh W hg fun j hj => ((checks.sponge j hj).circuit rfl).sat hS many lo
    have pins := of_many hS many lo checks.wiring
    have he := (checks.entry.circuit rfl).sat hS many lo
    have ha := of_many hS many li links.arena
    obtain ⟨l, hl, eq⟩ := copy_gives_root _ _ pins.copy
    have en := congrArg List.head? eq
    simp [stateEntryRecord, entryRecord, CompiledSemRegion.record, pins.enabled] at en
    have sem := lanes l hl en.symm
    rw [← eq] at sem
    have reads := arena_gives_entry T ha
    rw [Trace.entryPorts, pins.abi] at reads
    obtain ⟨root, out⟩ := (stateEntry_reads stepAbi sh.obl T.entry he (heapOf T.arena) reads).2.1 pins.ok
    have hrec : entryRec = ⟨T.entry entryWRegion, T.entry entryWArg0, T.entry entryWArg1, T.entry entryWFuelIn,
        T.entry entryWRet0, T.entry entryWFuelOut, T.entry entryWStatus,
        entryPreRoots.map T.entry ++ (stateEntryArgs stepAbi sh.obl).map T.entry⟩ :=
      stateEntry_record stepAbi sh.obl T.entry
    refine ⟨hs, sem, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrec]; exact pins.region
    · rw [hrec]; exact pins.ok
    · rw [hrec]
      show dgAt (entryPreRoots.map T.entry ++ (stateEntryArgs stepAbi sh.obl).map T.entry) 4 = p.inst
      have hlen : (entryPreRoots.map T.entry).length = 4 := by simp [entryPreRoots]
      have eq4 : dgAt (entryPreRoots.map T.entry ++ (stateEntryArgs stepAbi sh.obl).map T.entry) 4 =
          dgAt ((stateEntryArgs stepAbi sh.obl).map T.entry) 0 := by
        simp only [dgAt, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega : (entryPreRoots.map T.entry).length ≤ 4),
          List.getElem?_append_right (by omega : (entryPreRoots.map T.entry).length ≤ 5),
          List.getElem?_append_right (by omega : (entryPreRoots.map T.entry).length ≤ 6),
          List.getElem?_append_right (by omega : (entryPreRoots.map T.entry).length ≤ 7),
          hlen]
      exact eq4.trans pins.instanceId
    · rw [hrec]
      show dgAt (entryPreRoots.map T.entry ++ (stateEntryArgs stepAbi sh.obl).map T.entry) 0 = p.pre
      have hlen : (entryPreRoots.map T.entry).length = 4 := by simp [entryPreRoots]
      have eq0 : dgAt (entryPreRoots.map T.entry ++ (stateEntryArgs stepAbi sh.obl).map T.entry) 0 =
          dgAt (entryPreRoots.map T.entry) 0 := by
        simp only [dgAt, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : 0 < (entryPreRoots.map T.entry).length),
          List.getElem?_append_left (by omega : 1 < (entryPreRoots.map T.entry).length),
          List.getElem?_append_left (by omega : 2 < (entryPreRoots.map T.entry).length),
          List.getElem?_append_left (by omega : 3 < (entryPreRoots.map T.entry).length)]
      exact eq0.trans pins.before
    · rw [hrec]
      show recAt (heapOf T.arena) (heapOf T.arena (T.entry entryWRet0)).1 = p.post
      have e : dgAt (entrySettledRoots.map T.entry) 0 =
          recAt (heapOf T.arena) (heapOf T.arena (T.entry entryWRet0)).1 := by
        rw [root]; rfl
      exact e.symm.trans pins.afterRoot
    · rw [hrec]
      show (List.range 13).map (spineWord (heapOf T.arena) (heapOf T.arena (T.entry entryWRet0)).2) = p.out
      have houts : (List.range 13).map (spineWord (heapOf T.arena) (heapOf T.arena (T.entry entryWRet0)).2) =
          (stateEntryOuts stepAbi sh.obl).map T.entry := by
        simp only [stateEntryOuts, stepAbi, List.map_map]
        exact List.map_congr_left fun j hj => (out j (List.mem_range.mp hj)).symm
      exact houts.trans pins.outputs
  · exact absurd (Few.mono small li) many

/-- A hiding `sem_vm` step proof directly yields `Book.StepRan` (and `IsComp`). -/
theorem stepRan_of_hiding
    (S : List R) (hS : S.Nodup) (h2 : Char2 R) (sh : Shape) (logK lv : Nat)
    (W : Nat → Nat) (hW : ∀ x, W x < 2 ^ 64)
    (Q : List R → R → Bool) (hQ : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e)
    (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 19)
    (cs : List (Co R (List R))) (a : Params) (p : Batch)
    (bank : Nat → R) (A : List R → Adv R)
    (hsh : ShapeOk (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK)
      (readTrace (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK) solanaSquaredStepBook sh W))
    (ok : StatementOk sh lv)
    (runs : ConcreteBatchRuns cs node sh logK lv W a p)
    (many : ¬ Few S Q cs (totalBound R (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK)
      (readTrace (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK) solanaSquaredStepBook sh W)
      (rowBound (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK) sh lv a p)) bank A) :
    let G := HiddenTiled.tiledGeom solanaSquaredStepBook sh logK
    let T := readTrace G solanaSquaredStepBook sh W
    IsComp turbo (asked T) T.spongeRel ∧ StepRan T.spongeRel p.inst p.pre p.post p.out := by
  intro G T
  obtain ⟨hs, sem, hreg, hst, hi, hpre, hpost, hout⟩ :=
    hiding_batch_bookSem S hS h2 sh logK lv W hW Q hQ node h0 h1 hnd cs a p bank A hsh ok runs many
  exact ⟨hs, heapOf T.arena, _, sem, hreg, hst, hi, hpre, hpost, hout⟩

/-- **Producer for `Fold.IsRun` from a hiding `sem_vm` step proof.** -/
theorem isRun_of_hiding
    (S : List R) (hS : S.Nodup) (h2 : Char2 R) (sh : Shape) (logK lv : Nat)
    (W : Nat → Nat) (hW : ∀ x, W x < 2 ^ 64)
    (Q : List R → R → Bool) (hQ : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e)
    (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 19)
    (cs : List (Co R (List R))) (a : Params) (p : Batch)
    (bank : Nat → R) (A : List R → Adv R)
    (hsh : ShapeOk (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK)
      (readTrace (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK) solanaSquaredStepBook sh W))
    (ok : StatementOk sh lv)
    (runs : ConcreteBatchRuns cs node sh logK lv W a p)
    (many : ¬ Few S Q cs (totalBound R (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK)
      (readTrace (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK) solanaSquaredStepBook sh W)
      (rowBound (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK) sh lv a p)) bank A)
    (D : Asked) (covers : ∀ x y, asked (readTrace (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK)
      solanaSquaredStepBook sh W) x y → D x y) :
    Fold.IsRun turbo D p.inst p.pre p.post p.out :=
  hiding_step S hS h2 _ sh W hW hsh (HiddenTiled.step_apart sh logK W).1 Q hQ node h0 h1 hnd
    cs runs.links p.pre p.inst p.post p.n p.ds p.es _ (runs.checked S hS h2 h0 h1 hnd Q hQ ok)
    bank A many D covers

/-- **Producer for `Fold.Folded` from a hiding `sem_vm` step proof.** -/
theorem folded_leaf_of_hiding
    (S : List R) (hS : S.Nodup) (h2 : Char2 R) (sh : Shape) (logK lv : Nat)
    (W : Nat → Nat) (hW : ∀ x, W x < 2 ^ 64)
    (Q : List R → R → Bool) (hQ : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e)
    (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 19)
    (cs : List (Co R (List R))) (a : Params) (p : Batch)
    (bank : Nat → R) (A : List R → Adv R)
    (hsh : ShapeOk (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK)
      (readTrace (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK) solanaSquaredStepBook sh W))
    (ok : StatementOk sh lv)
    (runs : ConcreteBatchRuns cs node sh logK lv W a p)
    (many : ¬ Few S Q cs (totalBound R (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK)
      (readTrace (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK) solanaSquaredStepBook sh W)
      (rowBound (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK) sh lv a p)) bank A)
    (D : Asked) (covers : ∀ x y, asked (readTrace (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK)
      solanaSquaredStepBook sh W) x y → D x y) :
    Fold.Folded turbo D p.inst p.pre p.post p.out :=
  .leaf (isRun_of_hiding S hS h2 sh logK lv W hW Q hQ node h0 h1 hnd cs a p bank A hsh ok runs many D covers)

/-- **Producer for `Closing.Proofs` from a hiding `sem_vm` step proof.** -/
theorem proofs_batch_of_hiding
    (S : List R) (hS : S.Nodup) (h2 : Char2 R) (sh : Shape) (logK lv : Nat)
    (W : Nat → Nat) (hW : ∀ x, W x < 2 ^ 64)
    (Q : List R → R → Bool) (hQ : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e)
    (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 19)
    (cs : List (Co R (List R))) (a : Params) (p : Batch)
    (bank : Nat → R) (A : List R → Adv R)
    (hsh : ShapeOk (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK)
      (readTrace (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK) solanaSquaredStepBook sh W))
    (ok : StatementOk sh lv)
    (runs : ConcreteBatchRuns cs node sh logK lv W a p)
    (many : ¬ Few S Q cs (totalBound R (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK)
      (readTrace (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK) solanaSquaredStepBook sh W)
      (rowBound (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK) sh lv a p)) bank A)
    (D : Asked) (Says : Dg → (Nat → Word) → Prop) (ns : List Dg) :
    Closing.Proofs turbo D Says
      (readTrace (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK) solanaSquaredStepBook sh W).spongeRel
      ns p.inst p.pre p.post p.out := by
  obtain ⟨_, sem, hreg, hst, hi, hpre, hpost, hout⟩ :=
    hiding_batch_bookSem S hS h2 sh logK lv W hW Q hQ node h0 h1 hnd cs a p bank A hsh ok runs many
  rw [← hi, ← hpre, ← hpost, ← hout]
  exact Closing.Proofs.batch _ _ sem hreg hst

/-- **Producer for `Book.Sound` from hiding `sem_vm` step proofs.**
For any verifier acceptance predicate that witnesses an un-cheated hiding step proof
(`ConcreteBatchRuns` + `ShapeOk` + `StatementOk` + `¬ Few` + coverage in `D`), `Book.Sound` holds
directly with no postulated `StepRan` run in hand. -/
theorem sound_of_hiding (S : List R) (hS : S.Nodup) (h2 : Char2 R) (D : Asked) (step : Dg → Prop) :
    Book.Sound turbo D
      (fun _ inst pre post n claims d e =>
        ∃ (sh : Shape) (logK lv : Nat) (W : Nat → Nat) (Q : List R → R → Bool)
          (node : Nat → R) (cs : List (Co R (List R))) (a : Params)
          (ds es : List Crossing) (bank : Nat → R) (A : List R → Adv R),
          (∀ x, W x < 2 ^ 64) ∧
          (∀ x v, Q x v = true → mle (PointerLink.One.bits W) x = v) ∧
          node 0 = zero ∧ node 1 = one ∧ NodesDistinct node 19 ∧
          chain turbo (inBlocks ds) = d ∧ chain turbo (outBlocks es) = e ∧
          ShapeOk (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK)
            (readTrace (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK) solanaSquaredStepBook sh W) ∧
          StatementOk sh lv ∧
          ConcreteBatchRuns cs node sh logK lv W a ⟨pre, inst, post, n, ds, es, claims⟩ ∧
          ¬ Few S Q cs (totalBound R (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK)
            (readTrace (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK) solanaSquaredStepBook sh W)
            (rowBound (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK) sh lv a
              ⟨pre, inst, post, n, ds, es, claims⟩)) bank A ∧
          ∀ x y, asked (readTrace (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK)
            solanaSquaredStepBook sh W) x y → D x y)
      step := by
  intro _ inst pre post n claims d e _ h
  obtain ⟨sh, logK, lv, W, Q, node, cs, a, ds, es, bank, A, hW, hQ, h0, h1, hnd, hd, he, hsh, ok,
    runs, many, covers⟩ := h
  have run := isRun_of_hiding S hS h2 sh logK lv W hW Q hQ node h0 h1 hnd cs a
    ⟨pre, inst, post, n, ds, es, claims⟩ bank A hsh ok runs many D covers
  simpa [Fold.IsRun, Batch.out, hd, he] using run

/-- **Producer for `Book.BookLeaf` from a hiding `sem_vm` step proof.**
Given a hiding proof between two headers, a checked bundle of discharges, and `NextDeposits`,
produces `BookLeaf` directly (unless `Broken turbo D`). -/
theorem bookLeaf_of_hiding {P : Type} {cfg : Config} {be : Backend P}
    (S : List R) (hS : S.Nodup) (h2 : Char2 R) (sh : Shape) (logK lv : Nat)
    (W : Nat → Nat) (hW : ∀ x, W x < 2 ^ 64)
    (Q : List R → R → Bool) (hQ : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e)
    (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 19)
    (cs : List (Co R (List R))) (a : Params)
    (D : Asked) (nb : ¬ Book.Broken turbo D)
    {inst : Dg} {x : Header × Header} {n : Word} {bundle : List (Discharge P)}
    {ds es : List Crossing} (bank : Nat → R) (A : List R → Adv R)
    (hsh : ShapeOk (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK)
      (readTrace (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK) solanaSquaredStepBook sh W))
    (ok : StatementOk sh lv)
    (runs : ConcreteBatchRuns cs node sh logK lv W a
      ⟨headerRoot turbo x.1, inst, headerRoot turbo x.2, n, ds, es,
        chain turbo (bundle.map (Discharge.claim turbo inst))⟩)
    (many : ¬ Few S Q cs (totalBound R (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK)
      (readTrace (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK) solanaSquaredStepBook sh W)
      (rowBound (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK) sh lv a
        ⟨headerRoot turbo x.1, inst, headerRoot turbo x.2, n, ds, es,
          chain turbo (bundle.map (Discharge.claim turbo inst))⟩)) bank A)
    (covers : ∀ u v, asked (readTrace (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK)
      solanaSquaredStepBook sh W) u v → D u v)
    (hh : HeaderIn turbo D x.2) (hok : bundle.all (Discharge.ok (H := turbo) be) = true)
    (hb : ∀ d ∈ bundle, d.Hashed turbo D inst)
    (hc : ChainIn turbo D Dg.zero (bundle.map (Discharge.claim turbo inst)))
    (hd : ChainIn turbo D Dg.zero (inBlocks ds))
    (nd : ∀ s, header (commit turbo) s = x.1 → NextDeposits turbo D cfg s.inbox ds) :
    ∃ y : Left, BookLeaf turbo D cfg be inst x y ∧ w64 y.acts = n ∧
      y.claims = bundle.map (Discharge.claim turbo inst) ∧ y.deposits = ds := by
  obtain ⟨hs, ran⟩ := stepRan_of_hiding S hS h2 sh logK lv W hW Q hQ node h0 h1 hnd cs a
    ⟨headerRoot turbo x.1, inst, headerRoot turbo x.2, n, ds, es,
      chain turbo (bundle.map (Discharge.claim turbo inst))⟩ bank A hsh ok runs many
  have hsD : IsComp turbo D (readTrace (HiddenTiled.tiledGeom solanaSquaredStepBook sh logK)
      solanaSquaredStepBook sh W).spongeRel :=
    fun u v r hr => ⟨(hs u v r hr).1, covers u v (hs u v r hr).2⟩
  exact bookLeaf_of_ran nb hsD ran hh hok hb hc hd nd

end HidingStep

/-! ## 2. Transparent child proofs & binary PCS openings inside `foldBook` and `closingBook` -/

section TransparentChildren

open PanZk.Zkvm.LastProofSteps (opening)
open PanZk.Zkvm.LastProofVerifier (formOf wTrue)
open PanZk.Zkvm.TransparentOpeningVerifier (coinsOf coinOf finalOfS finalEvalM proverOf msgOf)
open PanZk.Zkvm.TransparentOpeningClaim (ringClaim laneAt)
open PanZk.Zkvm.TransparentOpeningNative
open PanZk.Zkvm.TransparentOpeningPoints (TwReg)
open PanZk.Zkvm.TransparentOpeningTreesTrue (rootBytes)
open PanZk.Zkvm.TransparentOpeningPhaseTrue (pathsProofOf qIdxOf)
open PanZk.Zkvm.TransparentOpeningAcceptedQueries (placesOf)
open PanZk.Zkvm.TransparentClosing (Closing)
open PanZk.Zkvm.TransparentClosingSpec (pt ePt vals gam)
open PanZk.Zkvm.TransparentClosingBatch (claims quadProver msgs)
open PanZk.Zkvm.TransparentClosingTiling (layout)
open PanZk.Zkvm.TransparentVmSumcheck (roundCh)
open Dsig.Spine (binPcsVerifyAt BinPcsShape)
open Dsig.Spine.BinPcsQueryGeneric (baseFoldOfG)

/-- **Every checked child of a `foldBook` run** either exhibits a concrete descriptor hash collision
under `nameOf 12` or holds `TransparentMachine.IsProof` streams whose statement matches the fold
heap's `kidStream`. -/
theorem fold_children_proofs {H : Comp} {Q : Asked} {dom : UInt8}
    (hs : IsComp H Q (TransparentDuplex.realSponge 12 dom))
    (fixed : Option Dg) (n : Nat) (mem : Heap) (r : SRec)
    (hder : BookSem (foldBook fixed n) mem (TransparentDuplex.realSponge 12 dom) r)
    (hreg : r.region = BitVec.ofNat 64 Fold.entryId) (hst : r.status = 0#64)
    (D : Nat → List Word) (c : Nat → Child)
    (hD : ∀ i < n, describes (D i) (c i) = true)
    (hname : ∀ i < n, recAt mem (keysFirst mem n + (kidKey mem i + kidKey mem i)) =
      dgS (fun j => (nameOf 12 (D i)).getD j 0#64) 0) :
    ∀ i < n,
      (readBy mem (kidBase mem i).toNat ≠ D i ∧ nameOf 12 (readBy mem (kidBase mem i).toNat) = nameOf 12 (D i)) ∨
        ∃ S : Streams, IsProof (c i) S ∧
          ∀ j w, (c i).stated[j]? = some w → kidStream mem i (nameWords + j) = S 0 w := by
  have run := foldBook_run hs fixed n mem r hder hreg hst
  intro i hi
  exact kid_proof fixed n (run.kids i hi) (D i) (c i) (hD i hi) (hname i hi)

/-- **Child proof inside `foldBook` → accepted binary PCS opening (`binPcsVerifyAt bin192`).**
Composes `foldBook_run`, `kid_proof`, and `TransparentMachine.accepted_opening`: every checked child
whose descriptor lowers to a closing batch and opening either witnesses a descriptor collision or
makes both `ClaimBatch.batchAccepts` and `binPcsVerifyAt bin192` accept on the child's streams. -/
theorem fold_child_opening_accepted {H : Comp} {Q : Asked} {dom : UInt8}
    (hs : IsComp H Q (TransparentDuplex.realSponge 12 dom))
    (fixed : Option Dg) (n : Nat) (mem : Heap) (r : SRec)
    (hder : BookSem (foldBook fixed n) mem (TransparentDuplex.realSponge 12 dom) r)
    (hreg : r.region = BitVec.ofNat 64 Fold.entryId) (hst : r.status = 0#64)
    {i : Nat} (hi : i < n)
    (D : List Word) (c : Child) (hD : describes D c = true)
    (hname : recAt mem (keysFirst mem n + (kidKey mem i + kidKey mem i)) =
      dgS (fun j => (nameOf 12 D).getD j 0#64) 0)
    (per : Nat) (progs : List (List (VOp bin192)))
    (hl : progs.mapM (TransparentMachine.lower per) = some c.segs)
    (sh : TransparentOpeningPlan.Shape) (rootPos rootLen g : Nat) (cur : TransparentVm.Cursor) (epos claimOff m : Nat)
    (B : Closing) (hok : B.ok = true) (start : TransparentVm.Cursor)
    (hcur : (batchStep B start claimOff).cur = cur) (hepos : (batchStep B start claimOff).epos = epos)
    (hvars : B.committedVars = m)
    (hprograms : ∃ pre mid : List (List (VOp bin192)),
      progs = pre ++ (batchStep B start claimOff).prog :: (mid ++
      [(opening sh rootPos rootLen g (batchStep B start claimOff).cur (batchStep B start claimOff).epos claimOff B.committedVars).prog]))
    (hbatchDraws : start.sblocks + 1 + m ≤ (c.calls.filter (·.2)).length)
    (hqueryDraws : (placesOf sh rootPos rootLen g cur).drawn + sh.queries < 17 * (c.calls.filter (·.2)).length)
    (hlanes : c.lanes = cur.apos)
    (hsp : c.sponges = sponges bin192 sh) (hal : c.aliases = aliases bin192 sh)
    (p : BinPcsShape) (hpf : p.folds = sh.folds) (hpv : p.finalVars = sh.final) (hpw : p.wordVars = sh.folds.sum + sh.final)
    (hpr : p.logInvRate = sh.rate) (hm : m = 6 + (sh.folds.sum + sh.final))
    (hfolds : ∀ k ∈ sh.folds, 1 ≤ k) (hne : sh.folds ≠ []) (hd0 : sh.d0 < 64) (hpb : sh.placeBits ≤ 56)
    (hl256 : sh.folds.length < 256) (hregTw : TwReg sh.tws (sh.folds.sum + sh.final)) (hdig : sh.dig = 2)
    (hcan : 1 ≤ sh.canopy) (hcs : ∀ s, s < sh.folds.length → sh.canopy ≤ sh.height s) :
    (readBy mem (kidBase mem i).toNat ≠ D ∧ nameOf 12 (readBy mem (kidBase mem i).toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof c S ∧
        (∀ j w, c.stated[j]? = some w → kidStream mem i (nameWords + j) = S 0 w) ∧
        Dsig.Spine.ClaimBatch.batchAccepts ((claims (F := bin192) S B).map (layout B).linClaim)
          (fun _ => quadProver (Dsig.Spine.rlc (gam S start.sblocks) (vals S B start.apos)) (msgs S B start.apos)
            (roundCh S (start.sblocks + 1)))
          (fun _ _ => ePt S B start.apos) (gam S start.sblocks) (pt S B start.sblocks) = true ∧
        let P := placesOf sh rootPos rootLen g cur
        binPcsVerifyAt bin192 p [(pt S B start.sblocks, ePt S B start.apos)] none (fun _ u => laneAt S cur.apos u)
            (fun _ α' => proverOf sh.folds.sum (msgOf S (formOf sh rootLen) cur.apos) (coinOf S (formOf sh rootLen) cur.sblocks)
              (ringClaim (laneAt S cur.apos) α'))
            (fun _ _ _ => finalOfS S (formOf sh rootLen) cur.apos) (finalEvalM sh.final) (wTrue (pt S B start.sblocks) (ePt S B start.apos))
            (baseFoldOfG (.turboShake 32) p sh.canopy (rootBytes P S 0) (pathsProofOf sh P S))
            (extAt S 1 (17 * cur.sblocks)) (extAt S 1 (17 * cur.sblocks + bin192.words)) (coinsOf S (formOf sh rootLen) cur.sblocks)
            (qIdxOf sh P S) = true := by
  have run := foldBook_run hs fixed n mem r hder hreg hst
  rcases kid_proof fixed n (run.kids i hi) D c hD hname with col | ⟨S, hproof, hst_eq⟩
  · exact .inl col
  · have acc := accepted_opening c S hproof per progs hl sh rootPos rootLen g cur epos claimOff m
      B hok start hcur hepos hvars hprograms hbatchDraws hqueryDraws hlanes hsp hal p hpf hpv hpw
      hpr hm hfolds hne hd0 hpb hl256 hregTw hdig hcan hcs
    exact .inr ⟨S, hproof, hst_eq, acc.2.2.2.1, acc.2.2.2.2.2.2⟩

/-- **Checked sub-proof inside `closingBook` → accepted binary PCS opening (`binPcsVerifyAt bin192`).**
Composes `checked_proof` with `TransparentMachine.accepted_opening` for any program, order, or
nested-ledger proof verified inside a `closingBook` run. -/
theorem closing_checked_opening_accepted {mem : Heap} {dom : UInt8} {base : Word} {name : Dg}
    (h : Closing.Checked (BookSem closingBook mem (TransparentDuplex.realSponge 12 dom)) mem base name)
    (D : List Word) (c : Child) (hD : describes D c = true)
    (hname : name = dgS (fun j => (nameOf 12 D).getD j 0#64) 0)
    (per : Nat) (progs : List (List (VOp bin192)))
    (hl : progs.mapM (TransparentMachine.lower per) = some c.segs)
    (sh : TransparentOpeningPlan.Shape) (rootPos rootLen g : Nat) (cur : TransparentVm.Cursor) (epos claimOff m : Nat)
    (B : Closing) (hok : B.ok = true) (start : TransparentVm.Cursor)
    (hcur : (batchStep B start claimOff).cur = cur) (hepos : (batchStep B start claimOff).epos = epos)
    (hvars : B.committedVars = m)
    (hprograms : ∃ pre mid : List (List (VOp bin192)),
      progs = pre ++ (batchStep B start claimOff).prog :: (mid ++
      [(opening sh rootPos rootLen g (batchStep B start claimOff).cur (batchStep B start claimOff).epos claimOff B.committedVars).prog]))
    (hbatchDraws : start.sblocks + 1 + m ≤ (c.calls.filter (·.2)).length)
    (hqueryDraws : (placesOf sh rootPos rootLen g cur).drawn + sh.queries < 17 * (c.calls.filter (·.2)).length)
    (hlanes : c.lanes = cur.apos)
    (hsp : c.sponges = sponges bin192 sh) (hal : c.aliases = aliases bin192 sh)
    (p : BinPcsShape) (hpf : p.folds = sh.folds) (hpv : p.finalVars = sh.final) (hpw : p.wordVars = sh.folds.sum + sh.final)
    (hpr : p.logInvRate = sh.rate) (hm : m = 6 + (sh.folds.sum + sh.final))
    (hfolds : ∀ k ∈ sh.folds, 1 ≤ k) (hne : sh.folds ≠ []) (hd0 : sh.d0 < 64) (hpb : sh.placeBits ≤ 56)
    (hl256 : sh.folds.length < 256) (hregTw : TwReg sh.tws (sh.folds.sum + sh.final)) (hdig : sh.dig = 2)
    (hcan : 1 ≤ sh.canopy) (hcs : ∀ s, s < sh.folds.length → sh.canopy ≤ sh.height s) :
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof c S ∧
        (∀ j w, c.stated[j]? = some w → Closing.outOf mem base (nameWords + j) = S 0 w) ∧
        Dsig.Spine.ClaimBatch.batchAccepts ((claims (F := bin192) S B).map (layout B).linClaim)
          (fun _ => quadProver (Dsig.Spine.rlc (gam S start.sblocks) (vals S B start.apos)) (msgs S B start.apos)
            (roundCh S (start.sblocks + 1)))
          (fun _ _ => ePt S B start.apos) (gam S start.sblocks) (pt S B start.sblocks) = true ∧
        let P := placesOf sh rootPos rootLen g cur
        binPcsVerifyAt bin192 p [(pt S B start.sblocks, ePt S B start.apos)] none (fun _ u => laneAt S cur.apos u)
            (fun _ α' => proverOf sh.folds.sum (msgOf S (formOf sh rootLen) cur.apos) (coinOf S (formOf sh rootLen) cur.sblocks)
              (ringClaim (laneAt S cur.apos) α'))
            (fun _ _ _ => finalOfS S (formOf sh rootLen) cur.apos) (finalEvalM sh.final) (wTrue (pt S B start.sblocks) (ePt S B start.apos))
            (baseFoldOfG (.turboShake 32) p sh.canopy (rootBytes P S 0) (pathsProofOf sh P S))
            (extAt S 1 (17 * cur.sblocks)) (extAt S 1 (17 * cur.sblocks + bin192.words)) (coinsOf S (formOf sh rootLen) cur.sblocks)
            (qIdxOf sh P S) = true := by
  rcases checked_proof h D c hD hname with col | ⟨S, hproof, hst_eq⟩
  · exact .inl col
  · have acc := accepted_opening c S hproof per progs hl sh rootPos rootLen g cur epos claimOff m
      B hok start hcur hepos hvars hprograms hbatchDraws hqueryDraws hlanes hsp hal p hpf hpv hpw
      hpr hm hfolds hne hd0 hpb hl256 hregTw hdig hcan hcs
    exact .inr ⟨S, hproof, hst_eq, acc.2.2.2.1, acc.2.2.2.2.2.2⟩

end TransparentChildren

/-! ## 3. Straight-line tree extraction → `Fold.Folded`, `Fold.IsRun`, `Closing.Proofs`, `BookLeaf`, `Sound` -/

section StraightlineTrees

/-- Pure data statement of one node in a SolanaSquared fold/closing recursion tree. -/
structure NodeStmt where
  inst : Dg
  pre : Dg
  post : Dg
  outs : List Word

/-- **Extracted straight-line tree → `Fold.Folded`.**
Every `TreeOk nodeOk t` extracted from a query log produces `Fold.Folded` once leaves yield
`Fold.IsRun` (e.g. via `isRun_of_hiding`) and internal nodes carry the fold book's `Kids` checks. -/
theorem folded_of_treeOk {H : Comp} {Q : Asked} {inst : Dg}
    {nodeOk : NodeStmt → List NodeStmt → Bool}
    (hLeaf : ∀ s, nodeOk s [] = true → s.inst = inst → Fold.IsRun H Q inst s.pre s.post s.outs)
    (hFold : ∀ s cs, cs ≠ [] → nodeOk s cs = true → s.inst = inst →
      ∃ ks : List Kid, ks ≠ [] ∧ Kids H Q s.pre zeroAc ks ∧
        s.post = endRoot s.pre ks ∧ s.outs = (endAc H zeroAc ks).words ∧
        ∀ k ∈ ks, ∃ c ∈ cs, c.inst = inst ∧ c.pre = k.pre ∧ c.post = k.post ∧ c.outs = k.outs)
    (t : StraightlineTreeReduction.Tree NodeStmt) (hok : TreeOk nodeOk t) :
    t.stmt.inst = inst → Fold.Folded H Q inst t.stmt.pre t.stmt.post t.stmt.outs := by
  induction hok with
  | node s kids hok_node _ ih =>
    intro hinst
    cases kids with
    | nil => exact .leaf (hLeaf s hok_node hinst)
    | cons c cs =>
      obtain ⟨ks, hne, hks, hpost, houts, hmatch⟩ :=
        hFold s ((c :: cs).map Tree.stmt) (by simp) hok_node hinst
      show Fold.Folded H Q inst s.pre s.post s.outs
      rw [hpost, houts]
      refine .fold ks hne hks fun k hk => ?_
      obtain ⟨st, hst, hi, hp, hq, ho⟩ := hmatch k hk
      obtain ⟨child, hcm, rfl⟩ := List.mem_map.mp hst
      have hchild := ih child hcm hi
      rwa [hp, hq, ho] at hchild

/-- **Straight-line extraction of `Fold.Folded` and `Fold.IsRun` from a collision-free query log.**
Composes `StraightlineTreeReduction.tree_knowledge_sound` and `extractTree_ok` with
`folded_of_treeOk`: under `CollisionFree log` and `NodeSound`, an accepted root proof either yields
`Fold.Folded` (and `Fold.IsRun` when `¬ Broken H Q`) or exhibits the node hitting `RbrBad`. -/
theorem folded_of_straightline {H : Comp} {Q : Asked} {inst : Dg}
    {Query D : Type} [DecidableEq Query] [DecidableEq D]
    (log : List (Query × D)) (hcf : CollisionFree log)
    (decode : Query → NodeWit NodeStmt D) (nodeOk : NodeStmt → List NodeStmt → Bool)
    (Accepts : NodeStmt → Nat → D → Prop) (RbrBad : Nat → NodeStmt → D → Prop) (vk : D)
    (hnode : NodeSound log decode nodeOk Accepts RbrBad vk)
    (hLeaf : ∀ s, nodeOk s [] = true → s.inst = inst → Fold.IsRun H Q inst s.pre s.post s.outs)
    (hFold : ∀ s cs, cs ≠ [] → nodeOk s cs = true → s.inst = inst →
      ∃ ks : List Kid, ks ≠ [] ∧ Kids H Q s.pre zeroAc ks ∧
        s.post = endRoot s.pre ks ∧ s.outs = (endAc H zeroAc ks).words ∧
        ∀ k ∈ ks, ∃ c ∈ cs, c.inst = inst ∧ c.pre = k.pre ∧ c.post = k.post ∧ c.outs = k.outs)
    (depth : Nat) (s : NodeStmt) (root : D) (hacc : Accepts s depth root) (hinst : s.inst = inst) :
    Fold.Folded H Q inst s.pre s.post s.outs ∨ ∃ k c r, k ≤ depth ∧ RbrBad k c r := by
  rcases tree_knowledge_sound log hcf decode nodeOk Accepts RbrBad vk hnode depth s root hacc
    with ⟨t, ht⟩ | bad
  · obtain ⟨hstmt, hok⟩ := extractTree_ok log decode vk nodeOk depth s root t ht
    left
    have hf := folded_of_treeOk hLeaf hFold t hok ((congrArg NodeStmt.inst hstmt).trans hinst)
    rwa [hstmt] at hf
  · exact .inr bad

/-- **`Fold.IsRun` from straight-line extraction** (composing `folded_of_straightline` with
`folded_is_run`). -/
theorem isRun_of_straightline {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q) {inst : Dg}
    {Query D : Type} [DecidableEq Query] [DecidableEq D]
    (log : List (Query × D)) (hcf : CollisionFree log)
    (decode : Query → NodeWit NodeStmt D) (nodeOk : NodeStmt → List NodeStmt → Bool)
    (Accepts : NodeStmt → Nat → D → Prop) (RbrBad : Nat → NodeStmt → D → Prop) (vk : D)
    (hnode : NodeSound log decode nodeOk Accepts RbrBad vk)
    (hLeaf : ∀ s, nodeOk s [] = true → s.inst = inst → Fold.IsRun H Q inst s.pre s.post s.outs)
    (hFold : ∀ s cs, cs ≠ [] → nodeOk s cs = true → s.inst = inst →
      ∃ ks : List Kid, ks ≠ [] ∧ Kids H Q s.pre zeroAc ks ∧
        s.post = endRoot s.pre ks ∧ s.outs = (endAc H zeroAc ks).words ∧
        ∀ k ∈ ks, ∃ c ∈ cs, c.inst = inst ∧ c.pre = k.pre ∧ c.post = k.post ∧ c.outs = k.outs)
    (depth : Nat) (s : NodeStmt) (root : D) (hacc : Accepts s depth root) (hinst : s.inst = inst) :
    Fold.IsRun H Q inst s.pre s.post s.outs ∨ ∃ k c r, k ≤ depth ∧ RbrBad k c r :=
  (folded_of_straightline log hcf decode nodeOk Accepts RbrBad vk hnode hLeaf hFold depth s root hacc hinst).imp
    (folded_is_run nb) id

/-- **Extracted straight-line tree → `Closing.Proofs`.**
Unifies batch (`Proofs.batch`), fold (`Proofs.fold`), and closing (`Proofs.closing`, including
nested child ledgers) nodes extracted from one straight-line query log. -/
theorem proofs_of_treeOk {H : Comp} {Q : Asked} {Says : Dg → (Nat → Word) → Prop}
    {sponge : SpongeRel} {ns : List Dg}
    {nodeOk : NodeStmt → List NodeStmt → Bool}
    (hNode : ∀ s cs, nodeOk s cs = true →
      (∀ c ∈ cs, Closing.Proofs H Q Says sponge ns c.inst c.pre c.post c.outs) →
      Closing.Proofs H Q Says sponge ns s.inst s.pre s.post s.outs)
    (t : StraightlineTreeReduction.Tree NodeStmt) (hok : TreeOk nodeOk t) :
    Closing.Proofs H Q Says sponge ns t.stmt.inst t.stmt.pre t.stmt.post t.stmt.outs := by
  induction hok with
  | node s kids hok_node _ ih =>
    exact hNode s (kids.map Tree.stmt) hok_node fun c hc => by
      obtain ⟨child, hcm, rfl⟩ := List.mem_map.mp hc
      exact ih child hcm

/-- **Straight-line extraction of `Closing.Proofs` from a collision-free query log.**
Composes `StraightlineTreeReduction.tree_knowledge_sound` and `extractTree_ok` with
`proofs_of_treeOk`: under `CollisionFree log` and per-node `NodeSound`, an accepted root proof
either constructs a full `Closing.Proofs` derivation (hence `Closing.Runs` via `tree_runs`) or
exhibits the node hitting `RbrBad`. -/
theorem proofs_of_straightline {H : Comp} {Q : Asked} {Says : Dg → (Nat → Word) → Prop}
    {sponge : SpongeRel} {ns : List Dg}
    {Query D : Type} [DecidableEq Query] [DecidableEq D]
    (log : List (Query × D)) (hcf : CollisionFree log)
    (decode : Query → NodeWit NodeStmt D) (nodeOk : NodeStmt → List NodeStmt → Bool)
    (Accepts : NodeStmt → Nat → D → Prop) (RbrBad : Nat → NodeStmt → D → Prop) (vk : D)
    (hnode : NodeSound log decode nodeOk Accepts RbrBad vk)
    (hNode : ∀ s cs, nodeOk s cs = true →
      (∀ c ∈ cs, Closing.Proofs H Q Says sponge ns c.inst c.pre c.post c.outs) →
      Closing.Proofs H Q Says sponge ns s.inst s.pre s.post s.outs)
    (depth : Nat) (s : NodeStmt) (root : D) (hacc : Accepts s depth root) :
    Closing.Proofs H Q Says sponge ns s.inst s.pre s.post s.outs ∨
      ∃ k c r, k ≤ depth ∧ RbrBad k c r := by
  rcases tree_knowledge_sound log hcf decode nodeOk Accepts RbrBad vk hnode depth s root hacc
    with ⟨t, ht⟩ | bad
  · obtain ⟨hstmt, hok⟩ := extractTree_ok log decode vk nodeOk depth s root t ht
    left
    have hp := proofs_of_treeOk hNode t hok
    rwa [hstmt] at hp
  · exact .inr bad

/-- **`Book.BookLeaf` from any `Fold.Folded` tree** (including one extracted from hiding proofs or
straight-line tree extraction). -/
theorem bookLeaf_of_folded {H : Comp} {Q : Asked} {P : Type} {cfg : Config} {be : Backend P}
    (nb : ¬ Book.Broken H Q) {inst : Dg} {x : Header × Header} {n : Word}
    {bundle : List (Discharge P)} {ds es : List Crossing}
    (hf : Fold.Folded H Q inst (headerRoot H x.1) (headerRoot H x.2)
      (n :: ((chain H (bundle.map (Discharge.claim H inst))).words ++
        ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))))
    (hh : HeaderIn H Q x.2) (ok : bundle.all (Discharge.ok (H := H) be) = true)
    (hb : ∀ d ∈ bundle, d.Hashed H Q inst)
    (hc : ChainIn H Q Dg.zero (bundle.map (Discharge.claim H inst)))
    (hd : ChainIn H Q Dg.zero (inBlocks ds))
    (nd : ∀ s, header (commit H) s = x.1 → NextDeposits H Q cfg s.inbox ds) :
    ∃ y : Left, BookLeaf H Q cfg be inst x y ∧ w64 y.acts = n ∧
      y.claims = bundle.map (Discharge.claim H inst) ∧ y.deposits = ds := by
  obtain ⟨y, step, hin, outs⟩ := folded_is_run nb hf
  obtain ⟨o₀, o₁, o₂, _⟩ := outs_eq outs
  have c0 : y.claims = bundle.map (Discharge.claim H inst) := chain_eq nb hin.claims hc o₁
  have d0 : y.deposits = ds := inBlocks_inj (chain_eq nb hin.deposits hd o₂)
  refine ⟨y, bookLeaf_of_step hh step (fun z m => ?_) (fun s e => by rw [d0]; exact nd s e), o₀, c0, d0⟩
  rw [c0] at m
  obtain ⟨d, hd', rfl⟩ := List.mem_map.1 m
  exact Discharge.held (List.all_eq_true.1 ok d hd') (hb d hd')

/-- **`Book.Sound` for folded trees**: any acceptance predicate backed by `Fold.Folded` satisfies
`Book.Sound` whenever `¬ Broken H Q`. -/
theorem sound_of_folded {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q) (step : Dg → Prop) :
    Book.Sound H Q
      (fun _ inst pre post n claims d e =>
        Fold.Folded H Q inst pre post (n :: (claims.words ++ (d.words ++ e.words))))
      step :=
  fun _ hf => folded_is_run nb hf

/-- **Discharges `ChildSettles.every_ledger_runs` directly for folded trees** (no `Book.Sound`
premise). -/
theorem every_ledger_runs_of_folded {H : Comp} {Q : Asked} {M : Type} {N : Native M}
    {V : List Dg → Dg} {Nm : Dg → Dg} {cfg : Config} {step : Dg → Prop}
    (nb : ¬ Book.Broken H Q) (bc : BookCfg H Q cfg) {t u : Book.Tree M}
    (ok : t.Ok H Q N V Nm
      (fun _ inst pre post n claims d e =>
        Fold.Folded H Q inst pre post (n :: (claims.words ++ (d.words ++ e.words)))))
    (has : t.Has u) (key : step u.said.under)
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s)
    (e : rootOf H s = u.said.pre) (nd : NextDeposits H Q cfg s.inbox u.said.ds) :
    ∃ acts s', TreeDid H Q cfg (u.backend H Q N V) u.said s s' acts :=
  (every_ledger_runs (sound_of_folded nb step) bc ok has key g w ri e nd).resolve_left nb

/-- **Discharges `Sound.book_claim_unrefuted` directly from folded leaf proofs** (no `BookLeaf`
premise). -/
theorem book_claim_unrefuted_of_folded {H : Comp} {Q : Asked} {P : Type} [Nonempty P]
    {cfg : Config} {be : Backend P} {Vk : Type} [DecidableEq Vk]
    (nb : ¬ Book.Broken H Q) (bc : BookCfg H Q cfg) {inst : Dg} (sigs : TakesSigs H Q be inst)
    {selfVk : Vk} {out : Nat} {u : FixedPointSemVmVerifier.UniformPlanConfig}
    {cl : FixedPointSemVmVerifier.FixedPointPublicClaim Vk Header}
    {cs : List (FixedPointSemVmVerifier.FixedPointTree Vk Header)}
    (verified : FixedPointSemVmVerifier.FixedPointTree.TreeVerified (.recFold selfVk out u cl cs))
    (hLeaves : ∀ x ∈ (FixedPointSemVmVerifier.FixedPointTree.recFold selfVk out u cl cs).leafTransitions,
      ∃ (bundle : List (Discharge P)) (ds es : List Crossing),
        Fold.Folded H Q inst (headerRoot H x.1) (headerRoot H x.2)
          (1#64 :: ((chain H (bundle.map (Discharge.claim H inst))).words ++
            ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))) ∧
        HeaderIn H Q x.2 ∧ bundle.all (Discharge.ok (H := H) be) = true ∧
        (∀ d ∈ bundle, d.Hashed H Q inst) ∧
        ChainIn H Q Dg.zero (bundle.map (Discharge.claim H inst)) ∧
        ChainIn H Q Dg.zero (inBlocks ds) ∧
        (∀ s, header (commit H) s = x.1 → NextDeposits H Q cfg s.inbox ds) ∧
        ∀ y : Left, BookStep H Q (headerRoot H x.1) inst (headerRoot H x.2) y → w64 y.acts = 1#64 → y.acts = 1)
    {s : L2State} (hs : Kept H Q s) (e : header (commit H) s = cl.preState) :
    FixedPointSemVmVerifier.FixedPointTree.AllLeavesSound cl.leafVk cl.budget (.recFold selfVk out u cl cs) ∧
      ∃ (c : Claim P) (s' : L2State), c.start = cl.preState ∧ Runs (commit H) cfg be s c.steps ∧
        c.steps.map (·.2) = (FixedPointSemVmVerifier.FixedPointTree.recFold selfVk out u cl cs).leafTransitions.map (·.2) ∧
        applyAll cfg be s (c.steps.map (·.1)) = some s' ∧ header (commit H) s' = cl.postState ∧
        ∀ i t, Kept H Q t → refutes (commit H) cfg be c.start c.steps i t = false := by
  have leaves : ∀ x ∈ (FixedPointSemVmVerifier.FixedPointTree.recFold selfVk out u cl cs).leafTransitions,
      ∃ y, BookLeaf H Q cfg be inst x y ∧ y.acts = 1 := by
    intro x hx
    obtain ⟨bundle, ds, es, hf, hh, hok, hb, hc, hd, nd, hone⟩ := hLeaves x hx
    obtain ⟨y, hleaf, hacts, _, _⟩ := bookLeaf_of_folded nb hf hh hok hb hc hd nd
    exact ⟨y, hleaf, hone y hleaf.2.1 hacts⟩
  exact (book_claim_unrefuted bc sigs verified leaves hs e).resolve_left nb

/-- **End-to-end L1 settlement from straight-line extraction of `Closing.Proofs`.**
Composes `proofs_of_straightline`, `Closing.tree_runs`, and `Closing.root_settles_on_l1`: under
`CollisionFree log` and per-node `NodeSound`, an accepted root proof either settles the ledger on
L1 along its linked span or exhibits a failing node's `RbrBad` event. -/
theorem root_settles_on_l1_of_straightline {H : Comp} {Q : Asked} {M E : Type} {cfg : Config}
    {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop} {sponge : SpongeRel} {ns : List Dg}
    {Query D : Type} [DecidableEq Query] [DecidableEq D]
    (nb : ¬ Book.Broken H Q) (hs : IsComp H Q sponge) (bc : BookCfg H Q cfg) (N : Native M)
    (hns : ChainIn H Q Dg.zero ns)
    (signed : ∀ name, ns[ordersKey]? = some name → ∀ S, Says name S → Closing.OrdersSay H Q S)
    (righted : ∀ name, ns[rightsKey]? = some name → ∀ S, Says name S → Closing.RightsSay H Q S)
    (joined : Closing.Joined H Q ev Says ns)
    (log : List (Query × D)) (hcf : CollisionFree log)
    (decode : Query → NodeWit NodeStmt D) (nodeOk : NodeStmt → List NodeStmt → Bool)
    (Accepts : NodeStmt → Nat → D → Prop) (RbrBad : Nat → NodeStmt → D → Prop) (vk : D)
    (hnode : NodeSound log decode nodeOk Accepts RbrBad vk)
    (hNode : ∀ s cs, nodeOk s cs = true →
      (∀ c ∈ cs, Closing.Proofs H Q Says sponge ns c.inst c.pre c.post c.outs) →
      Closing.Proofs H Q Says sponge ns s.inst s.pre s.post s.outs)
    (depth : Nat) {state inst pre post claims : Dg} {outs : List Word} (root : D)
    (hacc : Accepts ⟨inst, pre, post, outs⟩ depth root)
    {acts : Word} {ds es : List Crossing}
    (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
    {cs : List (Call M)} (hq : Hashing H Q N inst cs) {quorum : Nat} {signers : List Nat}
    (moved : movesL1 H state pre outs acts claims ds es quorum signers (established H N inst Dg.zero cs))
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s)
    (e : rootOf H s = state) (nd : NextDeposits H Q cfg s.inbox ds) :
    ((∃ ps, ClosedAlong H Q (ShownBy H Q ev Says (Closing.Runs H Q ev Says) inst) inst pre post outs ps) ∧
      ∀ ps, ClosedAlong H Q (ShownBy H Q ev Says (Closing.Runs H Q ev Says) inst) inst pre post outs ps →
        (total ps).deposits = ds ∧ (total ps).exits = es ∧
        ∃ (as : List (List (Action (Seen M ⊕ E)))) (s' : L2State),
          Passes H cfg (withLegs (withEv (l1Backend H Q N inst) (ev inst)) (Shows H Q ev Says inst)) s ps as s' ∧
          applyAll cfg (withLegs (withEv (l1Backend H Q N inst) (ev inst)) (Shows H Q ev Says inst)) s as.flatten = some s' ∧
          Good s' ∧ rootOf H s' = post ∧ as.flatten.length < 2 ^ 64 ∧
          as.flatten.length = acts.toNat ∧ w64 as.flatten.length = acts ∧
          as.flatten.flatMap exitsOf = es.map fun e => e.pays H) ∨
      ∃ k c r, k ≤ depth ∧ RbrBad k c r := by
  rcases proofs_of_straightline log hcf decode nodeOk Accepts RbrBad vk hnode hNode depth
      ⟨inst, pre, post, outs⟩ root hacc with hp | bad
  · left
    have hruns := Closing.tree_runs hs nb hns signed righted joined hp
    exact (root_settles_on_l1 bc N hruns hd he hq moved g w ri e nd).resolve_left nb
  · exact .inr bad

/-- Connects `SemVmRootBound.spongeFn_real` to `SolanaSquared.Book.IsComp`: any real 12-round
TurboSHAKE sponge relation whose queried blocks are covered by `Q` satisfies both
`SemVmRootBound.SpongeFn` and `Book.IsComp turbo Q`. -/
theorem spongeFn_and_isComp_of_real {Q : Asked} {sp : SpongeRel}
    (hReal : ∀ io, sp io → SpongeReal 12 0x1f io ∨ PermReal 12 io)
    (hCov : ∀ a b r : Dg, sp (a.words ++ b.words ++ r.words) → Q a b) :
    SemVmRootBound.SpongeFn sp (spongeOutOf 12 0x1f) ∧ IsComp turbo Q sp := by
  refine ⟨SemVmRootBound.spongeFn_real hReal, fun a b r hr => ?_⟩
  have hfn := SemVmRootBound.spongeFn_real hReal (a.words ++ b.words) r.words
    (by simp [Dg.words]) (by simp [Dg.words]) (by simpa [List.append_assoc] using hr)
  exact ⟨dg_of_words (hfn.trans (turbo_words a b).symm), hCov a b r hr⟩

end StraightlineTrees

/-! ## 4. `Book.Honest` from checked state replay and L1 runtime refusals -/

section MempoolHonest

variable {H : Comp} {Q : Asked} {P : Type} {cfg : Config} {be : Backend P} {law : Law}

/-- Two `Kept` states with the same root have the same header, hence are `Same` (up to list order),
unless `Broken H Q`. -/
theorem same_of_root (nb : ¬ Book.Broken H Q) {s t : L2State}
    (hs : Kept H Q s) (ht : Kept H Q t) (e : rootOf H s = rootOf H t) : Same s t := by
  have hht : HeaderIn H Q (header (commit H) t) := by
    refine ⟨narrow_wide _, narrow_wide _, ht.good.vault, ht.good.slot, ht.good.bond, ?_⟩
    simpa only [header, commit, nar_wide] using ht.root.2
  have he : header (commit H) s = header (commit H) t :=
    header_of_root nb hs.good hs.root hht e
  exact same_of_header nb hs ht he

/-- Crediting a deposit on two `Same` states yields `SameS` results: either both refuse or both
succeed with `Same` post-states. -/
theorem credit_same {s t : L2State} (h : Same s t) (d : Deposit) :
    SameS (credit cfg s d) (credit cfg t d) := by
  unfold credit
  rw [taken_same h d]
  cases taken cfg t d with
  | none => trivial
  | some v =>
    exact ⟨h.accounts.put d.to v, h.registry, h.done, by rw [h.vault], h.fees,
      by rw [h.inbox], h.bond, h.slot⟩

/-- Whether an owner can run depends only on the instance and account digest.
The remaining two reasons for refusal agree on states that differ only in list order. -/
theorem stuck_same {runsOwner : Digest → Bool} {s t : L2State} {d : Deposit}
    (lawSame : ∀ u v m, Same u v → law u m = law v m)
    (h : Same s t) (why : Book.Stuck cfg law runsOwner t d) : Book.Stuck cfg law runsOwner s d := by
  have cs := credit_same (cfg := cfg) h d
  cases c : credit cfg s d with
  | none => exact .inl c
  | some v =>
    rw [c] at cs
    rcases why with no | ⟨u, m, paid, call, failed⟩ | off
    · rw [no] at cs
      exact False.elim cs
    · rw [paid] at cs
      exact .inr (.inl ⟨v, m, c, call, (lawSame v u m cs).trans failed⟩)
    · exact .inr (.inr off)

open Classical in
/-- Check a refusal against a state opened under the claimed root. -/
noncomputable def stuckReplayBackend (H : Comp) (Q : Asked) (cfg : Config) (be : Backend P)
    (law : Law) (openSt : Digest → Deposit → P → Option L2State)
    (runsOwner : Digest → Bool := fun _ => true) : Backend P :=
  { be with
    stuck := fun r d p =>
      be.stuck r d p &&
        decide (∃ s₀ : L2State, openSt r d p = some s₀ ∧ Kept H Q s₀ ∧ wide (rootOf H s₀) = r ∧
          Book.Stuck cfg law runsOwner s₀ d) }

/-- A refusal checked by replay holds at every kept state with the claimed root. -/
theorem honest_of_checked_replay (nb : ¬ Book.Broken H Q)
    (lawSame : ∀ u v m, Same u v → law u m = law v m)
    (openSt : Digest → Deposit → P → Option L2State) (runsOwner : Digest → Bool := fun _ => true) :
    Book.Honest H Q cfg (stuckReplayBackend H Q cfg be law openSt runsOwner) law runsOwner := by
  classical
  intro s d p gs ws rs _ hst
  simp only [stuckReplayBackend, Bool.and_eq_true, decide_eq_true_eq] at hst
  obtain ⟨_, s₀, _, hkept₀, hroot₀, hwhy⟩ := hst
  exact stuck_same lawSame (same_of_root nb ⟨gs, ws, rs⟩ hkept₀ (wide_inj hroot₀.symm)) hwhy

/-- The witness-free reason 7 applies to every account of a ledger without
Solana execution. It needs neither a path nor an opening of the owner. -/
theorem no_accounts_stuck {solana remaining : UInt64} {s : L2State} {k what : Dg} {n : Word}
    (ok : ClaimRun.noAccounts solana remaining = true) :
    Book.Stuck cfg law (fun _ => solana == 1) s (entryOf k what n kAccount) := by
  apply account_stuck_iff.mpr
  exact .inr (by simp [(ClaimRun.noAccounts_iff.mp ok).2])

/-- L1 either proves an ordinary refusal under the named root or checks
`NO_ACCOUNTS` for kind ACCOUNT against the same instance's Solana flag.
The latter is independent of the contents of the account tree. -/
theorem honest_of_l1_runtime {M : Type} (N : Native M) (inst : Dg) (solana : UInt64)
    (nb : ¬ Book.Broken H Q) (lawSame : ∀ u v m, Same u v → law u m = law v m)
    (hRuntime : ∀ m root k x n kind, N.stuck m root k x n kind = true →
      (∃ st : L2State, Kept H Q st ∧ rootOf H st = root ∧
        Book.Stuck cfg law (fun _ => true) st (entryOf k x n kind)) ∨
      (kind = kAccount ∧ ClaimRun.noAccounts solana 0 = true)) :
    Book.Honest H Q cfg (l1Backend H Q N inst) law (fun _ => solana == 1) := by
  classical
  intro s d p gs ws rs _ hst
  cases p with
  | tx m =>
    simp only [l1Backend, decide_eq_true_eq] at hst
    obtain ⟨root, k, x, n, kind, hr, rfl, hns⟩ := hst
    rcases hRuntime m root k x n kind hns with ⟨st, hkept, hroot, hwhy⟩ | ⟨rfl, ok⟩
    · have same : Same s st :=
        same_of_root nb ⟨gs, ws, rs⟩ hkept ((wide_inj hr).trans hroot.symm)
      rcases stuck_same lawSame same hwhy with no | call | ⟨_, _, _, off⟩
      · exact .inl no
      · exact .inr (.inl call)
      · cases off
    · exact no_accounts_stuck ok
  | _ => simp [l1Backend] at hst

/-- Refusals for the questions shown are enough for the restricted backend. -/
theorem honest_of_only_shown {runsOwner : Digest → Bool} (nb : ¬ Book.Broken H Q)
    (lawSame : ∀ u v m, Same u v → law u m = law v m)
    (C : List (Question P))
    (hShown : ∀ r d p, Question.stuck r d p ∈ C → be.stuck r d p = true →
      ∃ st : L2State, Kept H Q st ∧ wide (rootOf H st) = r ∧ Book.Stuck cfg law runsOwner st d) :
    Book.Honest H Q cfg (be.only C) law runsOwner := by
  rw [honest_only]
  intro s d p gs ws rs _ hmem hok
  obtain ⟨st, hkept, hroot, hwhy⟩ := hShown _ d p hmem hok
  exact stuck_same lawSame (same_of_root nb ⟨gs, ws, rs⟩ hkept (wide_inj hroot.symm)) hwhy

/-- Discharges `MempoolBook.entries_alone` directly using `honest_of_checked_replay`. -/
theorem entries_alone_of_checked_replay [Nonempty P] (nb : ¬ Book.Broken H Q)
    (bc : BookCfg H Q cfg) (lawSame : ∀ u v m, Same u v → law u m = law v m)
    (openSt : Digest → Deposit → P → Option L2State)
    {pre inst post : Dg} {x : Left}
    (sigs : TakesSigs H Q (stuckReplayBackend H Q cfg be law openSt) inst)
    (h : BookStep H Q pre inst post x)
    (held : ∀ y ∈ x.claims, Held H Q (stuckReplayBackend H Q cfg be law openSt) inst y)
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s)
    (e : rootOf H s = pre) (nd : NextDeposits H Q cfg s.inbox x.deposits)
    (count : x.acts = owes x.exits (w64 s.inbox) x.deposits) :
    Ends H Q cfg (stuckReplayBackend H Q cfg be law openSt) law s x.deposits.length post :=
  (entries_alone bc (honest_of_checked_replay nb lawSame openSt) sigs h held g w ri e nd count).resolve_left nb

/-- Discharges `MempoolBook.solana_settles` directly using `honest_of_checked_replay`. -/
theorem solana_settles_of_checked_replay [Nonempty P] (nb : ¬ Book.Broken H Q)
    (bc : BookCfg H Q cfg) (lawSame : ∀ u v m, Same u v → law u m = law v m)
    (openSt : Digest → Deposit → P → Option L2State)
    (faithful : Faithful cfg (stuckReplayBackend H Q cfg be law openSt) law)
    (keeps : Keeps law)
    {pre inst post : Dg} {x : Left}
    (sigs : TakesSigs H Q (stuckReplayBackend H Q cfg be law openSt) inst)
    (h : BookStep H Q pre inst post x)
    (held : ∀ y ∈ x.claims, Held H Q (stuckReplayBackend H Q cfg be law openSt) inst y)
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s)
    (e : rootOf H s = pre) (nd : NextDeposits H Q cfg s.inbox x.deposits)
    (count : x.acts = owes x.exits (w64 s.inbox) x.deposits) :
    post = rootOf H (replay cfg law s ((cfg.deposits.drop s.inbox).take x.deposits.length)) :=
  (solana_settles bc (honest_of_checked_replay nb lawSame openSt) faithful keeps sigs h held g w ri e nd count).resolve_left nb

end MempoolHonest

#assert_std_axioms
  hiding_batch_bookSem
  stepRan_of_hiding
  isRun_of_hiding
  folded_leaf_of_hiding
  proofs_batch_of_hiding
  sound_of_hiding
  bookLeaf_of_hiding
  fold_children_proofs
  fold_child_opening_accepted
  closing_checked_opening_accepted
  folded_of_treeOk
  folded_of_straightline
  isRun_of_straightline
  proofs_of_treeOk
  proofs_of_straightline
  bookLeaf_of_folded
  sound_of_folded
  every_ledger_runs_of_folded
  book_claim_unrefuted_of_folded
  root_settles_on_l1_of_straightline
  spongeFn_and_isComp_of_real
  same_of_root
  credit_same
  stuck_same no_accounts_stuck honest_of_checked_replay
  honest_of_l1_runtime
  honest_of_only_shown
  entries_alone_of_checked_replay
  solana_settles_of_checked_replay

end PanZk.Zkvm.SolanaSquared.RecursionExtraction
