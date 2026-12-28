-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredFold
import PanZk.Zkvm.SolanaSquaredBook.Sound

/-!
# A stretch of execution claims

A descriptor at slot 6 or 7 must state the signed account join. The public
input is the claim accumulator before the stretch and the ledger instance.
The result is the accumulator after it, one word counting transactions, and the root of the ledger under which it looked for the programs that somebody
deployed there: the first root of the batch that is closed, since a program stays as it is (`DeployedPrograms.a_program_stays`).
Both slots are excluded from the span lookup in Fold.keyM.
-/

namespace PanZk.Zkvm.SolanaSquared.Closing

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemDsl PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared (Backend Evidence evidenceOk)
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold

set_option autoImplicit false

def rSbpfEvidence : Nat := 20

/-- The first root in the statement of the proof that is closed. The heap has one cell at an address, so what is read here at cell `0` and in that proof's out record are the words
that the entry compared (`closingProg`). For a fold it is the root that its first batch begins with. -/
def firstRootM : SemM DW := do
  let zero ← constW 0#64
  let bd ← consReadW (zero : W .u64).toConsPtr
  let h ← addKW bd.1 4#64
  let hd ← consReadW h.toConsPtr
  let o ← bd.1 +w hd.2
  fourM (fun i => wordM o (nameWords + i)) preAt

/-- The two cells are exactly the child reference used by the orders lane.
The verifier and continuation are supplied by the enclosing book. -/
def sbpfEvidenceProg (takeChild : W .u64 → DW → DW → SemM (W .u64))
    (next : W .u64 → DW → DW → DW → DW → DW → SemM (W .u64)) : SemM (W .u64) := do
  let p ← arg0W
  let zero ← constW 0#64
  let which ← consReadW p.toConsPtr
  let lastRoom ← constW 5#64
  let limit ← constW 8#64
  requireLtW lastRoom which.2
  requireLtW which.2 limit
  let o ← takeChild p (dwAt 18) ⟨zero, zero, zero, zero⟩
  let pre ← fourM (fun i => wordM o (nameWords + i)) preAt
  sameD pre (dwAt 2)
  let args ← fourM (fun i => wordM o (nameWords + i)) instAt
  sameD args (dwAt 14)
  let post ← fourM (fun i => wordM o (nameWords + i)) settledAt
  let count ← wordM o (nameWords + outsAt)
  let top ← constW 65#64
  requireLtW zero count
  requireLtW count top
  let state ← fourM (fun i => wordM o (nameWords + i)) (outsAt + 1)
  let first ← firstRootM
  sameD state first
  let q ← addKW p 2#64
  next q post (dwAt 6) (dwAt 10) (dwAt 14) (dwAt 18)

/-- What the registered child must establish in addition to the word comparisons.
The evidence is checked by the given backend, including the ordered/signed tag. -/
structure EvidenceBatch {E : Type} (H : Comp) (Q : Asked) (be : Backend E)
    (inst acc post : Dg) (count : Word) (bundle : List (Discharge E)) : Prop where
  positive : 0 < count.toNat
  bounded : count.toNat < 65
  size : bundle.length = count.toNat
  evidence : ∀ d ∈ bundle, ∃ tx slot fee items e, d = .evidence tx slot fee items e
  valid : bundle.all (Discharge.ok (H := H) be) = true
  asked : ∀ d ∈ bundle, d.Hashed H Q inst
  hashed : ChainIn H Q acc (bundle.map (Discharge.claim H inst))
  endAt : chainFrom H acc (bundle.map (Discharge.claim H inst)) = post

/-- A single claim shown as valid execution evidence under `be`.
Depends only on `be.builtin`, `be.bytecode`, and `be.ordered`. -/
def EvidenceHeld {E : Type} (H : Comp) (Q : Asked) (be : Backend E) (inst y : Dg) : Prop :=
  ∃ (tx : Dg) (slot fee : Word) (items : List EvItem) (e : Evidence E),
    Discharge.ok (H := H) be (.evidence tx slot fee items e) = true ∧
    (Discharge.evidence tx slot fee items e).Hashed H Q inst ∧
    (Discharge.evidence tx slot fee items e).claim H inst = y

variable {E : Type} {H : Comp} {Q : Asked} {be : Backend E}
  {inst acc post : Dg} {count : Word} {bundle : List (Discharge E)}

#tooth no_empty_execution : EvidenceBatch H Q be inst acc post count bundle → bundle ≠ [] := by
  intro batch empty
  have n := batch.size
  rw [empty, List.length_nil] at n
  exact Nat.ne_of_gt batch.positive n.symm

#tooth execution_limit : EvidenceBatch H Q be inst acc post count bundle → bundle.length ≤ 64 := by
  intro batch
  rw [batch.size]
  exact Nat.le_of_lt_succ batch.bounded

theorem EvidenceHeld.held {y : Dg} (h : EvidenceHeld H Q be inst y) : Held H Q be inst y := by
  obtain ⟨tx, slot, fee, items, e, ok, hq, rfl⟩ := h
  exact Discharge.held ok hq

theorem EvidenceHeld.of_same_exec {be' : Backend E} {y : Dg}
    (hbu : be.builtin = be'.builtin) (hby : be.bytecode = be'.bytecode) (hor : be.ordered = be'.ordered)
    (h : EvidenceHeld H Q be inst y) : EvidenceHeld H Q be' inst y := by
  obtain ⟨tx, slot, fee, items, e, ok, hq, eq⟩ := h
  refine ⟨tx, slot, fee, items, e, ?_, hq, eq⟩
  cases e with
  | builtin p => simpa [Discharge.ok, evidenceOk, hbu] using ok
  | bytecode p => simpa [Discharge.ok, evidenceOk, hby] using ok
  | ordered p => simpa [Discharge.ok, evidenceOk, hor] using ok

theorem EvidenceBatch.evidence_shown (batch : EvidenceBatch H Q be inst acc post count bundle) :
    ∀ y ∈ bundle.map (Discharge.claim H inst), EvidenceHeld H Q be inst y := by
  intro y hy
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
  obtain ⟨tx, slot, fee, items, e, rfl⟩ := batch.evidence d hd
  exact ⟨tx, slot, fee, items, e, List.all_eq_true.mp batch.valid _ hd, batch.asked _ hd, rfl⟩

theorem EvidenceBatch.shown (batch : EvidenceBatch H Q be inst acc post count bundle) :
    ∀ y ∈ bundle.map (Discharge.claim H inst), Held H Q be inst y :=
  fun y hy => (batch.evidence_shown y hy).held

#assert_std_axioms firstRootM sbpfEvidenceProg no_empty_execution execution_limit
  EvidenceHeld.held EvidenceHeld.of_same_exec EvidenceBatch.evidence_shown EvidenceBatch.shown

end PanZk.Zkvm.SolanaSquared.Closing
