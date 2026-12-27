-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettledData

/-!
# Who has the data of batches that settled at once

A settlement of several batches names one data root, the chain of the batches' own (`spanData`, `quorum_seat::span_data`). So the word that settles them says of each batch's data what
the word of a batch alone says.

* `spanData_inj`: the chain is of one list of roots, unless the blocks hashed are `Broken`.
* `runsAll`: bodies one after another take the ledger from the root before the first to the root after the last.
* `settled_span_is_held`: honest seats with more than a third of all the stake each hold a body for every batch of the span, in order, which together take the ledger from the span's root before to its
  root after.
* `served_batch_is_the_spans`: whoever has the list of roots under the signed one and a body with the root at a place has the body that such a seat holds of that batch, or two bodies with one root.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.FocilInclusionList (quorumStake totalStake)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {B : Type}

/-- The data root of several batches with the roots `ds`. -/
def spanData (H : Comp) (ds : List Dg) : Dg := chain H ds

/-- A span always starts at zero. The level-zero signature of a batch
    alone uses its original data root (SettledData), not a new span signature. -/
theorem spanData_singleton (d : Dg) : spanData H [d] = H Dg.zero d := rfl

theorem spanData_pair (a b : Dg) : spanData H [a, b] = H (H Dg.zero a) b := rfl

theorem spanData_inj (nb : ¬ Broken H Q) {ds es : List Dg} (hd : ChainIn H Q Dg.zero ds) (he : ChainIn H Q Dg.zero es) (e : spanData H ds = spanData H es) : ds = es :=
  chain_eq nb hd he e

/-- The bodies `bs` one after another, from the root `pre` on. -/
def runsAll (runs : Dg → B → Option Dg) : Dg → List B → Option Dg
  | pre, [] => some pre
  | pre, b :: bs => (runs pre b).bind fun mid => runsAll runs mid bs

theorem runsAll_append (runs : Dg → B → Option Dg) (l m : List B) : ∀ pre, runsAll runs pre (l ++ m) = (runsAll runs pre l).bind fun mid => runsAll runs mid m := by
  induction l with
  | nil => intro pre; rfl
  | cons b l ih =>
    intro pre
    show (runs pre b).bind _ = ((runs pre b).bind _).bind _
    cases runs pre b with
    | none => rfl
    | some mid => exact ih mid

open Classical in
/-- **The data of batches that settled at once is held.** As `settled_data_is_held`, of a span: a seat keeps to it when it signs what it made from the bodies of all the batches. -/
theorem settled_span_is_held (nb : ¬ Broken H Q) {n : Nat} (c : Committee n) {t : Word} (enough : 2 * totalStake c.stake < 3 * t.toNat)
    (hq : QuorumIn H Q t c.places) {rootOf : B → Dg} {runs : Dg → B → Option Dg} {holds : Fin n → B → Prop} {bad : Fin n → Bool}
    (few : 3 * quorumStake c.stake bad < totalStake c.stake) {inst : Dg}
    (keeps : ∀ v, bad v = false → Keeps H Q c (fun bs => spanData H (bs.map rootOf)) (runsAll runs) (fun v bs => ∀ b ∈ bs, holds v b) inst v)
    {s : Settled} (key : s.committee = quorumKey H t c.places) (approved : Approved H Q inst s) :
    (∃ t' i, OddBlock H Q t' i) ∨ ∃ (d : Dg) (k : Word), WordIn H Q inst s d k ∧ Says H Q s.committee k.toNat (settleWord H inst s d k) ∧
      totalStake c.stake < 3 * quorumStake c.stake fun v =>
        !bad v && decide (∃ bs : List B, (∀ b ∈ bs, holds v b) ∧ spanData H (bs.map rootOf) = d ∧ runsAll runs s.pre bs = some s.post) :=
  settled_data_is_held nb c enough hq few keeps key approved

/-- **A batch of the span that is served is the span's.** `ds` is the list of roots that hashes to the signed one, and `b` was served for the place `i` of it. -/
theorem served_batch_is_the_spans (nb : ¬ Broken H Q) {rootOf : B → Dg} {ds : List Dg} {held : List B} {d : Dg} (hd : ChainIn H Q Dg.zero ds)
    (hh : ChainIn H Q Dg.zero (held.map rootOf)) (listed : spanData H ds = d) (signed : spanData H (held.map rootOf) = d) {i : Nat} {b : B}
    (served : ds[i]? = some (rootOf b)) : ∃ x, held[i]? = some x ∧ (b = x ∨ (b ≠ x ∧ rootOf b = rootOf x)) := by
  rw [spanData_inj nb hd hh (listed.trans signed.symm), List.getElem?_map] at served
  cases h : held[i]? with
  | none => rw [h] at served; cases served
  | some x =>
    rw [h] at served
    have e : rootOf x = rootOf b := Option.some.inj served
    by_cases same : b = x
    · exact ⟨x, rfl, .inl same⟩
    · exact ⟨x, rfl, .inr ⟨same, e.symm⟩⟩

#assert_std_axioms spanData_inj runsAll_append settled_span_is_held served_batch_is_the_spans

end PanZk.Zkvm.SolanaSquared.Book
