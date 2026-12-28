-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfClosing

/-! A failed posted call discharges exactly one claim. It cannot be mixed
with successful writes in one execution proof or used for an account return.
The failure is checked by the execution backend on the root at the bounce. -/
namespace PanZk.Zkvm.SolanaSquared.Closing

open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {E : Type}

def StuckHeld (H : Comp) (Q : Asked) (be : Backend E) (y : Dg) : Prop :=
  ∃ (root payer salt : Dg) (amount : Word) (p : E),
    be.stuck (wide root) (entryOf payer salt amount kCall) p = true ∧
    ChainIn H Q Dg.zero (stuckOf root payer salt amount kCall) ∧
    chain H (stuckOf root payer salt amount kCall) = y

def StuckBatch (H : Comp) (Q : Asked) (be : Backend E) (inst acc post : Dg)
    (count : Word) (ds : List (Discharge E)) : Prop :=
  ∃ (root payer salt : Dg) (amount : Word) (p : E),
    count = 1#64 ∧ ds = [.stuck root payer salt amount kCall p] ∧
    Discharge.ok (H := H) be (.stuck root payer salt amount kCall p) = true ∧
    (Discharge.stuck root payer salt amount kCall p).Hashed H Q inst ∧
    ChainIn H Q acc (ds.map (Discharge.claim H inst)) ∧
    chainFrom H acc (ds.map (Discharge.claim H inst)) = post

def ExecutionHeld (H : Comp) (Q : Asked) (be : Backend E) (inst y : Dg) : Prop :=
  EvidenceHeld H Q be inst y ∨ StuckHeld H Q be y

def ExecutionBatch (H : Comp) (Q : Asked) (be : Backend E) (inst acc post : Dg)
    (count : Word) (ds : List (Discharge E)) : Prop :=
  EvidenceBatch H Q be inst acc post count ds ∨ StuckBatch H Q be inst acc post count ds

variable {H : Comp} {Q : Asked} {be : Backend E} {inst acc post y : Dg}
  {count : Word} {ds : List (Discharge E)}

theorem StuckHeld.held (h : StuckHeld H Q be y) : Held H Q be inst y := by
  obtain ⟨r, k, s, n, p, ok, q, rfl⟩ := h
  exact ⟨_, .stuck r k s n kCall p ok, q, rfl⟩

theorem ExecutionHeld.held (h : ExecutionHeld H Q be inst y) : Held H Q be inst y :=
  h.elim EvidenceHeld.held StuckHeld.held

theorem ExecutionHeld.of_same_exec {be' : Backend E}
    (hbu : be.builtin = be'.builtin) (hby : be.bytecode = be'.bytecode)
    (hor : be.ordered = be'.ordered) (hst : be.stuck = be'.stuck)
    (h : ExecutionHeld H Q be inst y) : ExecutionHeld H Q be' inst y := by
  rcases h with h | ⟨r, k, s, n, p, ok, q, eq⟩
  · exact .inl (h.of_same_exec hbu hby hor)
  · exact .inr ⟨r, k, s, n, p, hst ▸ ok, q, eq⟩

/-- Read the backend acceptance and the hash opening for the single
claim in a failed execution. This is also the claim used by the step. -/
theorem StuckBatch.result (h : StuckBatch H Q be inst acc post count ds) :
    ChainIn H Q acc (ds.map (Discharge.claim H inst)) ∧
    chainFrom H acc (ds.map (Discharge.claim H inst)) = post ∧
    ∀ d ∈ ds.map (Discharge.claim H inst), StuckHeld H Q be d := by
  obtain ⟨r, k, s, n, p, _, rfl, ok, q, c, e⟩ := h
  refine ⟨c, e, fun _ m => ⟨r, k, s, n, p, ok, q.claim, ?_⟩⟩
  exact (List.mem_singleton.mp m).symm

theorem ExecutionBatch.result (h : ExecutionBatch H Q be inst acc post count ds) :
    ChainIn H Q acc (ds.map (Discharge.claim H inst)) ∧
    chainFrom H acc (ds.map (Discharge.claim H inst)) = post ∧
    ∀ d ∈ ds.map (Discharge.claim H inst), ExecutionHeld H Q be inst d := by
  rcases h with h | h
  · exact ⟨h.hashed, h.endAt, fun d m => .inl (h.evidence_shown d m)⟩
  · obtain ⟨c, e, shown⟩ := h.result
    exact ⟨c, e, fun d m => .inr (shown d m)⟩

/-- Open the single claim at the refund step. A successful execution
ends in tag 9 and cannot open a tag 11 claim. The failed branch gives
back the very witness the closing used, with its root and deposit. -/
theorem ExecutionBatch.at_refund {root payer salt : Dg} {amount : Word}
    (nb : ¬ Book.Broken H Q)
    (opened : ChainIn H Q Dg.zero (stuckOf root payer salt amount kCall))
    (asked : Q acc (chain H (stuckOf root payer salt amount kCall)))
    (h : ExecutionBatch H Q be inst acc (H acc (chain H (stuckOf root payer salt amount kCall))) 1#64 ds) :
    ∃ p, ds = [.stuck root payer salt amount kCall p] ∧
      StuckBatch H Q be inst acc (H acc (chain H (stuckOf root payer salt amount kCall))) 1#64
        [.stuck root payer salt amount kCall p] := by
  rcases h with ok | ⟨r, k, s, n, p, _, rfl, valid, hashed, links, finalEq⟩
  · obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp (show ds.length = 1 from ok.size)
    obtain ⟨tx, slot, fee, items, e, rfl⟩ := ok.evidence d (List.mem_singleton_self _)
    have eq := (block_inj nb ok.hashed.1 asked ok.endAt).2
    have blocks := chain_eq nb (ok.asked _ (List.mem_singleton_self _)).claim opened eq
    change evBlocks H tx slot fee items = _ at blocks
    have last := congrArg List.getLast? blocks
    rw [last_ev] at last
    simp [stuckOf, evEnd] at last
  · have eq := (block_inj nb links.1 asked finalEq).2
    have blocks := chain_eq nb hashed.claim opened eq
    change stuckOf r k s n kCall = _ at blocks
    simp only [stuckOf, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at blocks
    obtain ⟨rfl, rfl, rfl, rfl⟩ := blocks
    exact ⟨p, rfl, _, _, _, _, p, rfl, rfl, valid, hashed, links, finalEq⟩

#assert_std_axioms StuckHeld.held ExecutionHeld.held ExecutionHeld.of_same_exec StuckBatch.result
  ExecutionBatch.result ExecutionBatch.at_refund

end PanZk.Zkvm.SolanaSquared.Closing
