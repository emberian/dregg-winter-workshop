-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredIdeal
import PanZk.Zkvm.SolanaSquaredBook.Sound

/-!
# From the first account records to the keys of a running ledger

The address number is an input to creation. It is not the account's update nonce.
At genesis the caller supplies the numbers, and `check` recomputes every key
account's address from its own fields. On a later snapshot the commitments and
keys can have changed. We use the intervening actions instead of rechecking it.

`Origins` keeps the exact first key of each initial account, in addition to
`AllHomed` for all accounts including those made later. A receipt chooses a
backend per batch. Moving this evidence to another backend only requires
agreement on the handovers in the run. In particular a deposit-only batch
cannot change which keys authorized past upgrades.
-/

namespace PanZk.Zkvm.SolanaSquared.Home

open Book

set_option autoImplicit false

variable {P : Type} {H : Comp} {Q : Asked} {ds : List Deposit}
  {cfg : Config} {be target : Backend P} {g s t : L2State} {acts : List (Action P)}

/-- Check all the initial records, including any with a floor or a funded port.
The book's `Good` checks record widths, balances and distinct locations separately. -/
def check (H : Comp) (number : Key → Word) (accounts : Ledger) : Bool :=
  accounts.all fun (k, a) => match a with
    | .vk v => v.nonce == 0 && k == wide (chain H (homeOf v.floor.isSome (nar v.vk)
        ((v.floor.map nar).getD Dg.zero) (nar v.commitment) (number k)))
    | _ => true

/-- A passing row is at the address of this very key and commitment. -/
theorem checked_key {number : Key → Word} (checked : check H number g.accounts = true)
    {k : Key} {v : VkAccount} (atKey : get k g.accounts = some (.vk v)) :
    v.nonce = 0 ∧ k = (bookCfg H Q ds).home v.vk v.floor v.commitment (number k).toNat := by
  have row := List.all_eq_true.mp checked (k, .vk v) (mem_key_of_get atKey)
  simpa only [bookCfg, w64_of, Bool.and_eq_true, beq_iff_eq] using row

/-- No replacement origin is chosen after a rotation. -/
structure Origins (cfg : Config) (be : Backend P) (g s : L2State) : Prop where
  all : AllHomed cfg be s
  first : ∀ k v, get k g.accounts = some (.vk v) →
    ∃ w, get k s.accounts = some (.vk w) ∧ w.floor = v.floor ∧ Handed cfg be k v.vk w.vk

theorem begin_at {number : Key → Word} (checked : check H number g.accounts = true) :
    Origins (bookCfg H Q ds) be g g where
  all k v h := ⟨v.vk, v.commitment, (number k).toNat, (checked_key (Q := Q) (ds := ds) checked h).2, .here _⟩
  first _ v h := ⟨v, h, rfl, .here _⟩

/-- Only an actual upgrade needs handover evidence in the target backend. -/
def Covers (cfg : Config) (be target : Backend P) (acts : List (Action P)) : Prop :=
  ∀ k next skip auth p, .upgrade k next skip auth p ∈ acts → ∀ old n,
    be.handover old (cfg.handoverTx k n next) k n next auth = true →
    target.handover old (cfg.handoverTx k n next) k n next auth = true

/-- Backends may use different leg checks. Keeping the handover
verifier suffices for all upgrades, including skipped nonces. -/
theorem Covers.of_same_handover (same : be.handover = target.handover) :
    Covers cfg be target acts := by
  intro k next skip auth p _ old n accepted
  rwa [← same]

/-- With no upgrade, even the handover verifier can be replaced. -/
theorem Covers.of_no_upgrades
    (none : ∀ k next skip auth p, Action.upgrade k next skip auth p ∉ acts) :
    Covers cfg be target acts := by
  intro k next skip auth p mem
  exact (none k next skip auth p mem).elim

theorem Origins.advance (start : Origins cfg target g s)
    (run : applyAll cfg be s acts = some t) (covers : Covers cfg be target acts) :
    Origins cfg target g t := by
  induction acts generalizing s with
  | nil => obtain rfl := Option.some.inj run; exact start
  | cons act tail ih =>
    simp only [applyAll] at run
    split at run
    · cases run
    rename_i m step
    have old : ∀ k v, get k s.accounts = some (.vk v) →
        ∃ w, get k m.accounts = some (.vk w) ∧ w.floor = v.floor ∧
          ∀ vk₀, Handed cfg target k vk₀ v.vk → Handed cfg target k vk₀ w.vk := by
      intro k v hv
      obtain ⟨w, hw, floor, how⟩ := vkAccount_needs_its_key step hv
      refine ⟨w, hw, floor, fun vk₀ h => ?_⟩
      rcases how with rfl | ⟨e, _, u⟩ | ⟨vk, skip, auth, p, rfl, u⟩ | ⟨d, _, _, rfl⟩
      · exact h
      · rw [u.vk_eq]; exact h
      · rw [u.after]
        exact .next h (v.nonce + skip) auth (covers k vk skip auth p List.mem_cons_self _ _ u.handover)
      · exact h
    apply ih (s := m) _ run (fun k vk skip auth p mem => covers k vk skip auth p (List.mem_cons_of_mem _ mem))
    constructor
    · intro k w hw
      by_cases found : ∃ v, get k s.accounts = some (.vk v)
      · obtain ⟨v, hv⟩ := found
        obtain ⟨u, hu, floor, keep⟩ := old k v hv
        obtain rfl := Account.vk.inj (Option.some.inj (hw.symm.trans hu))
        obtain ⟨vk, cm, n, addr, h⟩ := start.all k v hv
        exact ⟨vk, cm, n, by rw [floor]; exact addr, keep vk h⟩
      · obtain ⟨n, _, _, addr, _⟩ := vk_by_create step (fun v hv => found ⟨v, hv⟩) hw
        exact ⟨w.vk, w.commitment, n, addr, .here _⟩
    · intro k v hv
      obtain ⟨u, hu, floor, h⟩ := start.first k v hv
      obtain ⟨w, hw, floor', keep⟩ := old k u hu
      exact ⟨w, hw, floor'.trans floor, keep v.vk h⟩

/-- The actual batch, with its own verifier for both debits and handovers. -/
theorem Origins.ideal (start : Origins cfg be g s) (run : applyAll cfg be s acts = some t) :
    Ideal.Run (fun st a k => Agreed cfg be st k a) L2State.ideal cfg be s acts t ∧
    Origins cfg be g t := by
  obtain ⟨ideal, _, _⟩ := every_run_is_ideal acts run start.all
  exact ⟨ideal, start.advance run (.of_same_handover rfl)⟩

#assert_std_axioms Covers.of_same_handover Covers.of_no_upgrades checked_key begin_at Origins.advance Origins.ideal

end PanZk.Zkvm.SolanaSquared.Home
