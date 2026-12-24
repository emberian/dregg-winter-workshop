-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MarketRule
import PanZk.Zkvm.SolanaSquaredBook.Boundary
import PanZk.Zkvm.SolanaSquaredBook.Signature

/-!
# A number read under the root of a ledger

What `solana_squared::market_evidence` takes as evidence of a `Feed.ledger`: a record opened under a root that the receiver holds (`Opens`, `wind_out::account`),
a block of it, and a way from that block down the tree of hashes it is the root of (`Down`). So a word of what an account commits to is read, such as the price in a
pool's state, and nothing else of that state is shown.

* `opened_unique`, `down_unique`, `reading_unique`: under one root there is one block at the end of one way, or the hashes made hold a collision (`Broken`).
* `readings_agree`: two receivers with one history of roots never come to two numbers by a rule on ledgers, or `Broken`.
* `reading_is_the_ledgers`: the record is that of the account of the ledger with that root. Nobody's word is in it.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.MarketEvidence

open PanZk.Zkvm.SolanaSquared.MarketRule (Feed View Shown Rule shown_agree)

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-- `y` is under `x` at the end of a way, by hashes that were made: at each step which side is gone to, and the other side's digest. -/
def Down (H : Comp) (Q : Asked) : Dg → List (Bool × Dg) → Dg → Prop
  | x, [], y => x = y
  | x, (right, s) :: w, y => ∃ m, (if right then Q s m ∧ x = H s m else Q m s ∧ x = H m s) ∧ Down H Q m w y

theorem down_unique (nb : ¬ Broken H Q) : ∀ {w w' : List (Bool × Dg)} {x y y' : Dg}, w.map (·.1) = w'.map (·.1) → Down H Q x w y → Down H Q x w' y' → y = y'
  | [], [], _, _, _, _, h, h' => h.symm.trans h'
  | [], _ :: _, _, _, _, e, _, _ => by simp at e
  | _ :: _, [], _, _, _, e, _, _ => by simp at e
  | (r, s) :: w, (r', s') :: w', x, y, y', e, ⟨m, h, d⟩, ⟨m', h', d'⟩ => by
    simp only [List.map_cons, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    have same : m = m' := by
      cases r with
      | true =>
        simp only [ite_true] at h h'
        exact (block_inj nb h.1 h'.1 (h.2.symm.trans h'.2)).2
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h h'
        exact (block_inj nb h.1 h'.1 (h.2.symm.trans h'.2)).1
    subst same
    exact down_unique nb e d d'

/-- **One place of one root has one record.** -/
theorem opened_unique (nb : ¬ Broken H Q) {root : Dg} {i : Nat} {R R' : List Dg} (h : Opens H Q root i R) (h' : Opens H Q root i R') : R = R' := by
  obtain ⟨k, acc, done, reg, x, y, _, _, hR, ⟨sibs, hl, p⟩, h₁, h₂, e⟩ := h
  obtain ⟨k', acc', done', reg', x', y', _, _, hR', ⟨sibs', hl', p'⟩, h₁', h₂', e'⟩ := h'
  have top := (List.cons.inj (chain_eq nb h₂ h₂' (e.symm.trans e'))).1
  have same := (List.cons.inj (chain_eq nb h₁ h₁' top)).1
  subst same
  exact chain_eq nb hR hR' (path_leaf nb (hl.trans hl'.symm) p p')

/-- What a receiver takes for the block at `way` under block `block` of the record at `k`, under `root`. -/
def Reading (H : Comp) (Q : Asked) (root k : Dg) (block : Nat) (way : List Bool) (y : Dg) : Prop :=
  ∃ (R : List Dg) (x : Dg) (w : List (Bool × Dg)), R.head? = some k ∧ Opens H Q root (slotOf k) R ∧ R[block]? = some x ∧ w.map (·.1) = way ∧ Down H Q x w y

/-- **One block is read at one place of one root**, or the hashes that were made hold a collision. -/
theorem reading_unique (nb : ¬ Broken H Q) {root k : Dg} {block : Nat} {way : List Bool} {y y' : Dg} (h : Reading H Q root k block way y)
    (h' : Reading H Q root k block way y') : y = y' := by
  obtain ⟨R, x, w, _, o, hx, hw, d⟩ := h
  obtain ⟨R', x', w', _, o', hx', hw', d'⟩ := h'
  obtain rfl := opened_unique nb o o'
  obtain rfl := Option.some.inj (hx.symm.trans hx')
  exact down_unique nb (hw.trans hw'.symm) d d'

/-- The roots that a receiver holds of ledgers: of each instance, the one after each slot. -/
abbrev Roots := Nat → Nat → Option Dg

/-- Evidence of a feed at a time, by the roots `S`. -/
def Evidence (H : Comp) (Q : Asked) (S : Roots) : Feed → Nat → Nat → Prop
  | .ledger inst key block way, t, n => ∃ root k y, S inst t = some root ∧ k.nat = key ∧ Reading H Q root k block way y ∧ y.nat = n
  | _, _, _ => False

theorem nat_inj {x y : Dg} (h : x.nat = y.nat) : x = y := Dg.nat_inj h

theorem evidence_unique (nb : ¬ Broken H Q) {S : Roots} : ∀ (f : Feed) (t x y : Nat), Evidence H Q S f t x → Evidence H Q S f t y → x = y
  | .ledger _ _ _ _, _, _, _, ⟨_, _, _, hr, hk, h, rfl⟩, ⟨_, _, _, hr', hk', h', rfl⟩ => by
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    obtain rfl := nat_inj (hk.trans hk'.symm)
    rw [reading_unique nb h h']
  | .solana _ _ _, _, _, _, h, _ => h.elim
  | .evm _ _ _, _, _, _, h, _ => h.elim

/-- **Two receivers of one ledger settle a market at one number**, whichever records each was shown, or a collision is among the hashes they made. -/
theorem readings_agree {S : Roots} {l l' : Shown} (ok : ∀ e ∈ l, Evidence H Q S e.1.1 e.1.2 e.2) (ok' : ∀ e ∈ l', Evidence H Q S e.1.1 e.1.2 e.2) {r : Rule} {x x' : Nat}
    (h : r.eval l.view = some x) (h' : r.eval l'.view = some x') : Broken H Q ∨ x = x' := by
  by_cases nb : Broken H Q
  · exact .inl nb
  · exact .inr (shown_agree (evidence_unique nb) ok ok' h h')

/-- **What is read is the ledger's own**: under the root of the ledger `s` the block is of the record of an account of `s`, at the key's place. -/
theorem reading_is_the_ledgers {root k y : Dg} {s : L2State} {block : Nat} {way : List Bool} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s)
    (e : root = rootOf H s) (b : Backed s) (h : Reading H Q root k block way y) :
    Broken H Q ∨ ∃ a ∈ s.accounts, slot a.1 = slotOf k ∧ (enc a.1 a.2).head? = some k ∧ ∃ x v, (enc a.1 a.2)[block]? = some x ∧ v.map (·.1) = way ∧ Down H Q x v y := by
  obtain ⟨R, x, v, hk, o, hx, hv, d⟩ := h
  rcases read_true g w ri e b o with br | ⟨a, ha, sl, rfl⟩
  · exact .inl br
  · exact .inr ⟨a, ha, sl, hk, x, v, hx, hv, d⟩

/-- A way of two steps, and what it is to go it: the right side of the left side of `H (H a b) c` is `b`. -/
theorem way_example (a b c : Dg) (h₁ : Q (H a b) c) (h₂ : Q a b) : Down H Q (H (H a b) c) [(false, c), (true, a)] b :=
  ⟨H a b, ⟨h₁, rfl⟩, b, ⟨h₂, rfl⟩, rfl⟩

#assert_std_axioms down_unique opened_unique reading_unique evidence_unique readings_agree reading_is_the_ledgers way_example

end PanZk.Zkvm.SolanaSquared.Book.MarketEvidence
