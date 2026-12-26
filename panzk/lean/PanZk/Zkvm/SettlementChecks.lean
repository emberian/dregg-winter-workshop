-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.FinancialNonGriefdomCapstone

/-! Check the actual ordered fills, note inputs and ledger entries used by
the settlement theorems. Each fill is priced at the state left by its predecessor. -/

namespace PanZk.Zkvm.SolanaSquared

/-- Test all entries, including any shadowed by a duplicate key. -/
def bearerEntriesOK (cfg : Config) (a : Asset) (l : Ledger) : Bool :=
  l.all fun (k, entry) => match entry with
    | .mint _ b _ _ => decide (b ≠ a)
    | .vk v => portSolvent cfg k v.port
    | .svm .. => true

theorem bearerEntriesOK_iff (cfg : Config) (a : Asset) (l : Ledger) :
    bearerEntriesOK cfg a l = true ↔ Unminted a l ∧ EntriesPortSolvent cfg l := by
  rw [bearerEntriesOK, List.all_eq_true]
  constructor
  · intro ok
    constructor
    · intro e mem n b m d eq
      have check := ok e mem
      simpa [eq] using check
    · intro e mem v eq
      have check := ok e mem
      simpa [eq] using check
  · rintro ⟨unminted, solvent⟩ ⟨k, entry⟩ mem
    cases entry with
    | svm => rfl
    | mint n b m d => exact decide_eq_true (unminted _ mem n b m d rfl)
    | vk v => exact solvent _ mem v rfl

theorem checked_bearer_batch {P : Type} {cfg : Config} {be : Backend P} {a : Asset}
    {s t : L2State} {acts : List (Action P)}
    (noMint : ∀ k, cfg.assetOf k ≠ a) (checked : bearerEntriesOK cfg a s.accounts = true)
    (ran : applyAll cfg be s acts = some t) :
    Unminted a t.accounts ∧ EntriesPortSolvent cfg t.accounts := by
  obtain ⟨u, ps⟩ := (bearerEntriesOK_iff ..).mp checked
  exact applyAll_subAsset_inv noMint acts ran u ps

#tooth shadowed_mint_rejected : ∀ (cfg : Config) (a : Asset) (k : Key) (v : Account)
    (n m : Nat) (d : Digest) (rest : Ledger),
    bearerEntriesOK cfg a ((k, v) :: (k, .mint n a m d) :: rest) = false := by
  intro cfg a k v n m d rest
  simp [bearerEntriesOK]

end PanZk.Zkvm.SolanaSquared

namespace PanZk.Zkvm.FinancialNonGriefdom
open ScoringDealer

/-- Characterize the sequential checker, including the otherwise invisible
denominator check. The empty list consumes no denominator. -/
theorem checkFills_iff (P : Potential) (k k' den : Nat) (s : DealerState) (fs : List FillWithFee) :
    checkFills P k k' den s fs = true ↔ (fs = [] ∨ 0 < den) ∧ Filled P k k' den s fs := by
  constructor
  · intro ok
    refine ⟨?_, filled_of_checks ok⟩
    cases fs with
    | nil => exact .inl rfl
    | cons f fs =>
      rw [checkFills] at ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      exact .inr ok.1.1.1.1
  · induction fs generalizing s with
    | nil => exact fun _ => rfl
    | cons f fs ih =>
      rintro ⟨pos, head, tail⟩
      have hd := pos.resolve_left (List.cons_ne_nil _ _)
      obtain ⟨fee, hr, hw, supply, ⟨i, hi, zero⟩, debit⟩ := head
      rw [checkFills]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        List.any_eq_true, beq_iff_eq]
      refine ⟨⟨⟨⟨hd, fee, hr, hw, debit⟩, supply⟩, _, List.getElem_mem hi, ?_⟩,
        ih _ ⟨.inr hd, tail⟩⟩
      simpa [valueAt, List.getElem?_eq_getElem hi] using zero

theorem checked_fill_head {P : Potential} {k k' den : Nat} {s : DealerState}
    {f : FillWithFee} {fs : List FillWithFee}
    (ok : checkFills P k k' den s (f :: fs) = true) :
    f.admissible P k k' den s ∧ checkFills P k k' den (f.effectiveFill.next s) fs = true := by
  exact ⟨(filled_of_checks ok).1, (Bool.and_eq_true_iff.mp ok).2⟩

theorem checked_effective_path {P : Potential} {k k' den : Nat} {s : DealerState} {fs : List FillWithFee}
    (ok : checkFills P k k' den s fs = true) :
    admissiblePath P s (fs.map (·.effectiveFill)) := by
  induction fs generalizing s with
  | nil => trivial
  | cons f fs ih =>
    obtain ⟨head, tail⟩ := checked_fill_head ok
    exact ⟨FillWithFee.effective_admissible head, ih tail⟩

#tooth missing_delivery_column : ∀ (P : Potential) (k k' den : Nat) (s : DealerState)
    (f : FillWithFee) (fs : List FillWithFee), f.fill.deliver.length < s.inventory.length →
    checkFills P k k' den s (f :: fs) = false := by
  intro P k k' den s f fs short
  apply Bool.eq_false_iff.mpr
  intro ok
  exact Nat.ne_of_lt short (checked_fill_head ok).1.2.2.1

#tooth zero_fee_denominator_refused : ∀ (P : Potential) (k k' : Nat) (s : DealerState)
    (f : FillWithFee) (fs : List FillWithFee), checkFills P k k' 0 s (f :: fs) = false := by
  intro P k k' s f fs
  simp [Bool.eq_false_iff, checkFills_iff]

end PanZk.Zkvm.FinancialNonGriefdom

namespace PanZk.Zkvm.Rights.BearerSeries
variable {A H : Type} [DecidableEq A] [DecidableEq H] {cash claimAsset : A} {due : Nat}

/-- Only waiting is anonymous in the bearer series. Its payout vector
also vanishes pointwise, even for holders outside a supplied list. -/
theorem anonymous_free {s t : State H} {x : Act H A}
    (st : Step cash claimAsset due s x t) (anon : x.who = none) :
    x.Free ∧ (∀ h a, x.paidTo h a = 0) ∧ s.now ≤ t.now := by
  cases st with
  | wait _ later => exact ⟨⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl, later⟩
  | _ => contradiction

theorem mature_exit_preserved {s t : State H} {x : Act H A}
    (st : Step cash claimAsset due s x t) :
    let c := component (H := H) cash claimAsset due
    (c.terms ()).WeaklyImproves (c.view () s) (c.view () t) := by
  have later : s.now ≤ t.now := by
    cases st with
    | wait _ h => exact h
    | _ => exact Nat.le_refl _
  intro c p openNow
  obtain ⟨mature, rfl⟩ := exit_some (s := s) (cash := cash) (claimAsset := claimAsset)
    (dueSlot := due) openNow
  exact ⟨_, exit_due (s := t) (Nat.le_trans mature later), fun _ => Nat.le_refl _⟩

end PanZk.Zkvm.Rights.BearerSeries

open PanZk.Zkvm.SolanaSquared PanZk.Zkvm.FinancialNonGriefdom PanZk.Zkvm.Rights.BearerSeries
#assert_std_axioms bearerEntriesOK_iff checked_bearer_batch shadowed_mint_rejected
  checkFills_iff checked_fill_head checked_effective_path missing_delivery_column
  zero_fee_denominator_refused anonymous_free mature_exit_preserved
