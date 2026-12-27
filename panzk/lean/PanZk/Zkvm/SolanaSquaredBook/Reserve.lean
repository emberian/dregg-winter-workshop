-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Liveness
import PanZk.Zkvm.PrivateL3Svm

/-!
# The reserve of a token has what the accounts here have

The vault above keeps the tokens of a mint in one reserve, and pays an exit of them from it. The ledger's state has no count of that reserve: what its accounts hold of the mint's asset is the
count.

* `held_is_what_came`: over any batches, what the accounts hold of an asset of the layer above is what they held, and what the entries taken in brought, less what the exits take.
* `tokens_covered`: that is never below nothing, so from a ledger that began without any, **no more tokens of an asset ever left than came**, whoever made the batches and whatever the
  transactions in them say.
* `one_entry_an_asset` (`Commit`): an asset is of one mint, among those that are registered, and of one number of decimals.
* `tooth_tokens_out_of_nothing`: an exit of tokens from accounts that give up none does not end.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.PrivateL3 (paidIn supply_gains)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Type} {cfg : Config} {be : Backend P}

/-- No account of the book's owes an asset of the layer above: a mint has none, and a port is of balances. -/
theorem tokens_nonneg {s : L2State} (g : Good s) (w : StateIn H Q s) {a : Asset} (l1 : fromL1 a = true) : 0 ≤ supply s a := by
  have ne : native ≠ a := (ne_native_of_fromL1 l1).symm
  unfold supply
  rw [ite_eq_right ne, Int.add_zero]
  have each : ∀ e ∈ s.accounts, 0 ≤ net e.2.holds a := by
    intro e m
    have good := g.ledger.accounts e m
    have mint := w.mints e m
    generalize e.2 = v at good mint
    cases good with
    | svm l x => simp [Account.holds, net, ne]
    | token l b n x => simp only [Account.holds, net, ite_eq_right ne]; split <;> omega
    | mint l b n x =>
      have own : b ≠ a := fun q => by
        have := (mint l b n x rfl).1.2
        rw [q, l1] at this; cases this
      simp [Account.holds, net, ne, own]
    | vk v h => exact net_nonneg_of_solvent (solvent_of_good h.port)
  generalize s.accounts = l at each
  induction l with
  | nil => exact Int.le_refl _
  | cons e l ih =>
    show 0 ≤ net (e.2.holds ++ SolanaSquared.held l) a
    rw [net_append]
    have := each e List.mem_cons_self
    have := ih fun x m => each x (List.mem_cons_of_mem _ m)
    omega

/-- **What the accounts hold of an asset is what came of it less what left**, over a proved batch: `x.exits` are its exits, and the entries it took are the queue's from the state's count on. -/
theorem held_is_what_came [Nonempty P] (bc : BookCfg H Q cfg) {pre inst post : Dg} {x : Left} (sigs : TakesSigs H Q be inst) (h : BookStep H Q pre inst post x)
    (held : ∀ y ∈ x.claims, Held H Q be inst y) {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = pre)
    (nd : NextDeposits H Q cfg s.inbox x.deposits) :
    Broken H Q ∨ ∃ s', Good s' ∧ StateIn H Q s' ∧ RootIn H Q s' ∧ rootOf H s' = post ∧ s.inbox ≤ s'.inbox ∧
      ∀ a, supply s' a = supply s a + paidIn cfg s.inbox s'.inbox a - net (amounts (x.exits.map fun e => e.pays H)) a := by
  refine (step_refines bc sigs h held g w ri e nd).imp id ?_
  rintro ⟨acts, s', run, g', w', r', e', _, ex⟩
  exact ⟨s', g', w', r', e', (supply_gains native acts run).1, fun a => by rw [← ex]; exact (supply_gains a acts run).2⟩

/-- Proved batches, one after another, from a state the book keeps, with all that they paid. -/
inductive Batches (H : Comp) (Q : Asked) (cfg : Config) (be : Backend P) (inst : Dg) : L2State → List Crossing → L2State → Prop where
  | nil (s : L2State) : Batches H Q cfg be inst s [] s
  | cons {s t u : L2State} {x : Left} {es : List Crossing} (step : BookStep H Q (rootOf H s) inst (rootOf H t) x) (held : ∀ y ∈ x.claims, Held H Q be inst y)
      (nd : NextDeposits H Q cfg s.inbox x.deposits)
      (is : ∃ acts, applyAll cfg be s acts = some t ∧ acts.flatMap exitsOf = x.exits.map fun e => e.pays H) (good : Good t) (within : StateIn H Q t)
      (rest : Batches H Q cfg be inst t es u) : Batches H Q cfg be inst s (x.exits ++ es) u

theorem Batches.moves {inst : Dg} {s t : L2State} {es : List Crossing} (h : Batches H Q cfg be inst s es t) (a : Asset) :
    s.inbox ≤ t.inbox ∧ supply t a = supply s a + paidIn cfg s.inbox t.inbox a - net (amounts (es.map fun e => e.pays H)) a := by
  suffices ∃ acts, applyAll cfg be s acts = some t ∧ acts.flatMap exitsOf = es.map fun e => e.pays H by
    obtain ⟨acts, run, ex⟩ := this
    rw [← ex]; exact supply_gains a acts run
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons _ _ _ is _ _ _ ih =>
    obtain ⟨as, r, e⟩ := is
    obtain ⟨bs, r', e'⟩ := ih
    exact ⟨as ++ bs, applyAll_append r r', by rw [List.flatMap_append, e, e', List.map_append]⟩

/-- **No more tokens leave than came.** From a state that has none of the asset, whatever batches were proved and whoever made them: all that their exits take of it is no more than the entries
that the ledger took brought. So the reserve above, which has those, pays every one of the exits. -/
theorem tokens_covered {inst : Dg} {s t : L2State} {es : List Crossing} (h : Batches H Q cfg be inst s es t) (g : Good t) (w : StateIn H Q t) {a : Asset} (l1 : fromL1 a = true)
    (none_ : supply s a = 0) : net (amounts (es.map fun e => e.pays H)) a ≤ paidIn cfg s.inbox t.inbox a := by
  have m := (h.moves a).2
  have n := tokens_nonneg g w l1
  omega

/-- A ledger whose accounts were lamports alone began with none of any token. -/
theorem none_at_first {s : L2State} {a : Asset} (l1 : fromL1 a = true) (plain : ∀ e ∈ s.accounts, net e.2.holds a = 0) : supply s a = 0 := by
  unfold supply
  rw [ite_eq_right (ne_native_of_fromL1 l1).symm, Int.add_zero]
  generalize s.accounts = l at plain
  induction l with
  | nil => rfl
  | cons e l ih =>
    show net (e.2.holds ++ SolanaSquared.held l) a = 0
    rw [net_append, plain e List.mem_cons_self, ih fun x m => plain x (List.mem_cons_of_mem _ m)]; rfl

/-- **An exit of tokens that no account gave up does not end**: after `send` of `n` tokens in a transaction that moved nothing else, `finish` is no step. -/
#tooth tooth_tokens_out_of_nothing : ∀ {c c' c'' : Cx} {x y : Left}, c.fv = 0#64 → Step H Q 20 c x c' → (∃ e ∈ x.exits, e.n ≠ 0#64) → ¬ Step H Q 10 c' y c'' := by
  intro c c' c'' x y none_ send some_ fin
  cases send with
  | send _ e rest fa' fv' _ _ _ _ flow =>
    obtain ⟨z, m, nz⟩ := some_
    rw [List.mem_singleton.1 m] at nz
    cases fin with
    | finish _ _ _ _ _ _ _ _ other =>
      rcases flow with ⟨q | q, _, _⟩ | ⟨_, _, _, _, _, ev⟩
      · exact mintAsset_ne_native H e.kind e.data q
      · exact nz q
      · rw [none_, BitVec.zero_add] at ev
        exact nz (ev.symm.trans other)

#assert_std_axioms tokens_nonneg held_is_what_came Batches.moves tokens_covered none_at_first tooth_tokens_out_of_nothing

end PanZk.Zkvm.SolanaSquared.Book
