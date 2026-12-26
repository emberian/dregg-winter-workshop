-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.WindOut

/-!
# Who leaves with what they kept

`WindOut` says that a frozen vault pays whoever shows it a path from the settled root to their record, and that there is one for every account of the ledger. It begins with the ledger in hand, which the
operator has. Here is what a holder has instead: a `Page`, which is one record, 32 siblings and four digests, as `solana-squared account` prints it and a wallet keeps it. Whether it is good anybody finds out
by hashing it up to a root and comparing that with the vault's (`Page.root`; in the node `Opening::root` and `ops::account_kept`).

* `holder_leaves_with_a_page`: **whoever kept a page under the last settled root has a run that pays them, and it needs nobody.** Once the vault's time is over anybody freezes it, and then, whatever others
  did in it meanwhile, the page and what the account's key gives pay all that the account still has. The ledger occurs in no move of it and is given to nobody: that there was one (`Under`) is what the
  settlements left, and nothing is asked of who has it.
* `signer_leaves_with_a_page`: the same for the account of an Ed25519 key, whole: a page and one signature.
* `settled_page_stays`: a page is good until the next batch settles. In a frozen vault none does, so there it is good for ever.
* `follower_has_the_settled_ledger`: **a follower is misled by nobody.** Whoever has some ledger, from whatever server and by whatever data, whose root is the vault's, has the records of the settled one, all
  of them and no others, or two different blocks that were hashed have one digest. So `Ledger::replay` needs no theorem of its own: the root is compared after each batch.
* `follower_shows_a_page`: and it can give every holder their page under the vault's root. This is how a wallet that was away while batches settled has a good one again.

What is left to be hoped for is thereby one thing, and no server of the operator's: that the holder was shown a page after the last batch settled, or that one follower anywhere has the batches up to it. A
page of an earlier root pays nothing (the vault compares), and a committee that certified a batch and gave its data to nobody has still locked everybody whose page is older.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {M : Type} {N : Native M} {vault : Dg}

/-! ## A page -/

/-- What is over the leaf `v` at the place `i`, by its siblings. -/
def climb (H : Comp) : List Dg → Nat → Dg → Dg
  | [], _, v => v
  | s :: l, i, v => climb H l (i / 2) (if i % 2 = 1 then H s v else H v s)

/-- The blocks that `climb` hashes were asked. -/
def ClimbIn (H : Comp) (Q : Asked) : List Dg → Nat → Dg → Prop
  | [], _, _ => True
  | s :: l, i, v => (if i % 2 = 1 then Q s v else Q v s) ∧ ClimbIn H Q l (i / 2) (if i % 2 = 1 then H s v else H v s)

theorem path_is_climb : ∀ (l : List Dg) (i : Nat) (v r : Dg), Path H Q l i v r ↔ i < 2 ^ l.length ∧ ClimbIn H Q l i v ∧ climb H l i v = r
  | [], i, v, r => by simp [Path, ClimbIn, climb]
  | s :: l, i, v, r => by
    have half : i / 2 < 2 ^ l.length ↔ i < 2 ^ (l.length + 1) := by rw [Nat.pow_succ]; omega
    by_cases m : i % 2 = 1
    · simp only [Path, ClimbIn, climb, m, ite_true, path_is_climb l, List.length_cons, half]
      exact ⟨fun ⟨a, b, c, d⟩ => ⟨b, ⟨a, c⟩, d⟩, fun ⟨b, ⟨a, c⟩, d⟩ => ⟨a, b, c, d⟩⟩
    · simp only [Path, ClimbIn, climb, m, ite_false, path_is_climb l, List.length_cons, half]
      exact ⟨fun ⟨a, b, c, d⟩ => ⟨b, ⟨a, c⟩, d⟩, fun ⟨b, ⟨a, c⟩, d⟩ => ⟨a, b, c, d⟩⟩

/-- What a holder keeps of an account: its record, the siblings of its places, and what else a ledger's root is of. -/
structure Page where
  record : List Dg
  /-- Of its place in the ledger's tree, and in each tree under that one, where another account shares the place so far. -/
  siblings : List (List Dg)
  done : Dg
  registry : Dg
  /-- The fees and the inbox; and the vault, the slot and the bond pool. -/
  counts : Dg
  sums : Dg

/-- The number of the record's address. -/
def Page.place (p : Page) : Nat := slotOf (p.record.headD Dg.zero)

/-- From the record's digest `v` up through the trees `l`, the one of the digit `q` first: the root of that. -/
def climbs (H : Comp) (i : Nat) (v : Dg) : Nat → List (List Dg) → Dg
  | _, [] => v
  | q, [s] => climb H s (digit q (placeOf H i)) v
  | q, s :: t :: l => climb H s (digit q (placeOf H i)) (H Dg.zero (climbs H i v (q + 1) (t :: l)))

/-- The blocks of it were asked. -/
def ClimbsIn (H : Comp) (Q : Asked) (i : Nat) (v : Dg) : Nat → List (List Dg) → Prop
  | _, [] => False
  | q, [s] => s.length = 32 ∧ ClimbIn H Q s (digit q (placeOf H i)) v
  | q, s :: t :: l => s.length = 32 ∧ Q Dg.zero (climbs H i v (q + 1) (t :: l)) ∧ ClimbIn H Q s (digit q (placeOf H i)) (H Dg.zero (climbs H i v (q + 1) (t :: l))) ∧
      ClimbsIn H Q i v (q + 1) (t :: l)

/-- What is found under a root is what climbs to it. -/
theorem climbs_found {i : Nat} {v : Dg} : ∀ {l : List (List Dg)} {q : Nat}, ClimbsIn H Q i v q l →
    ∃ (u : Dg) (s : List Dg), s.length = 32 ∧ Path H Q s (digit q (placeOf H i)) u (climbs H i v q l) ∧ Found H Q i v (q + 1) u
  | [s], q, ⟨len, up⟩ => ⟨v, s, len, (path_is_climb ..).2 ⟨by rw [len]; exact digit_lt _ _, up, rfl⟩, .here _⟩
  | s :: t :: l, q, ⟨len, a, up, rest⟩ => by
    obtain ⟨u, s', len', path, found⟩ := climbs_found rest
    exact ⟨_, s, len, (path_is_climb ..).2 ⟨by rw [len]; exact digit_lt _ _, up, rfl⟩, .down _ _ u s' len' path a found⟩

theorem found_climbs {i : Nat} {v : Dg} {q : Nat} {u : Dg} (h : Found H Q i v q u) : ∀ {p : Nat} {s : List Dg} {r : Dg}, q = p + 1 → s.length = 32 →
    Path H Q s (digit p (placeOf H i)) u r → ∃ l, ClimbsIn H Q i v p l ∧ climbs H i v p l = r := by
  induction h with
  | here q =>
    intro p s r _ len path
    obtain ⟨_, up, e⟩ := (path_is_climb ..).1 path
    exact ⟨[s], ⟨len, up⟩, e⟩
  | down q T u sibs len' path' hT rest ih =>
    intro p s r e len path
    subst e
    obtain ⟨l, inn, e⟩ := ih rfl len' path'
    obtain ⟨_, up, er⟩ := (path_is_climb ..).1 path
    cases l with
    | nil => exact inn.elim
    | cons t l =>
      subst e
      exact ⟨s :: t :: l, ⟨len, hT, up, inn⟩, er⟩

def Page.accounts (H : Comp) (p : Page) : Dg := climbs H p.place (chain H p.record) 0 p.siblings

/-- The root of the ledger that has it. -/
def Page.root (H : Comp) (p : Page) : Dg := chain H [chain H [p.accounts H, p.done, p.counts], p.registry, p.sums]

/-- **The page is good under `root`**: it has the shape, and hashed up it gives the root. `asked` is that hashing it was done, and nothing that anybody else has to do. -/
structure Page.Shows (H : Comp) (Q : Asked) (p : Page) (root : Dg) : Prop where
  two : 2 ≤ p.record.length
  asked : ChainIn H Q Dg.zero p.record ∧ ClimbsIn H Q p.place (chain H p.record) 0 p.siblings ∧ ChainIn H Q Dg.zero [p.accounts H, p.done, p.counts] ∧
    ChainIn H Q Dg.zero [chain H [p.accounts H, p.done, p.counts], p.registry, p.sums]
  root : p.root H = root

/-- What the vault is shown by a page is what an escape shows. -/
theorem Page.Shows.opens {p : Page} {root : Dg} (h : p.Shows H Q root) : Opens H Q root p.place p.record := by
  obtain ⟨hr, ⟨a, b, c, d⟩, e⟩ := h
  refine ⟨p.record.headD Dg.zero, p.accounts H, p.done, p.registry, p.counts, p.sums, ?_, rfl, a, ⟨hr, climbs_found b⟩, c, d, e.symm⟩
  cases q : p.record with
  | nil => rw [q] at hr; simp at hr
  | cons x l => rfl

/-- And whatever opens has a page. -/
theorem Opens.page {root : Dg} {i : Nat} {R : List Dg} (h : Opens H Q root i R) : ∃ p : Page, p.record = R ∧ p.place = i ∧ p.Shows H Q root := by
  obtain ⟨k, acc, done, reg, x, y, hh, rfl, hR, ⟨two, u, s, len, path, found⟩, h₁, h₂, rfl⟩ := h
  have hk : R.headD Dg.zero = k := by cases R with
    | nil => cases hh
    | cons _ _ => simpa using hh
  obtain ⟨sibs, up, rfl⟩ := found_climbs found rfl len path
  refine ⟨⟨R, sibs, done, reg, x, y⟩, rfl, by simp only [Page.place, hk], ⟨two, ⟨hR, ?_, ?_, ?_⟩, ?_⟩⟩
  all_goals simp only [Page.root, Page.accounts, Page.place, hk]
  · exact up
  · exact h₁
  · exact h₂

/-! ## A frozen vault, whoever else is paid first -/

theorem Later.reached {v w : Vault} (r : Reached H Q N vault v) (l : Later H Q N vault v w) : Reached H Q N vault w := by
  induction l with
  | here => exact r
  | then_ now _ m ih => exact .then_ now ih m

/-- **A page is good until the next batch settles.** Of a frozen vault nothing that anybody does changes the root, what batches took in, or what they paid. -/
theorem settled_page_stays {v w : Vault} (l : Later H Q N vault v w) (f : v.frozen = true) :
    w.frozen = true ∧ w.root = v.root ∧ w.deposits = v.deposits ∧ w.inbox = v.inbox ∧ w.exits = v.exits := by
  induction l with
  | here => exact ⟨f, rfl, rfl, rfl, rfl⟩
  | then_ now _ m ih =>
    obtain ⟨g, a, b, c, d⟩ := ih
    obtain ⟨g', a', b', c', d'⟩ := frozen_for_good m g
    exact ⟨g', a'.trans a, b'.trans b, c'.trans c, d'.trans d⟩

theorem Under.later {v w : Vault} {s : L2State} (u : Under H Q v s) (l : Later H Q N vault v w) (f : v.frozen = true) : Under H Q w s := by
  obtain ⟨_, a, b, c, d⟩ := settled_page_stays l f
  exact ⟨u.good, u.within, u.asked, by rw [a]; exact u.root, u.backed, by unfold Vault.taken; rw [b, c, d]; exact u.vault⟩

/-- **Whoever kept a page under the last settled root has a run that pays them.** When the lease and the slots past it are over anybody freezes the vault; and after that, whatever others did there, the page
and what the key of the account gives (`Takes`) pay up to all that the account still has. -/
theorem holder_leaves_with_a_page (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) {s : L2State} (u : Under H Q v s) {p : Page} (kept : p.Shows H Q v.root)
    (live : v.frozen = false) {now : Nat} (late : v.settledAt + v.lease + v.wind < now) :
    Moves H Q N vault now v [] { v with frozen := true } ∧
      ∀ w, Later H Q N vault { v with frozen := true } w → ∀ t to q n, Takes H Q N vault p.record (out w.escaped p.place) q to n → 0 < n →
        out w.escaped p.place + n ≤ lamportsOf p.record → ∃ w', Moves H Q N vault t w [(to, n)] w' := by
  have freeze : Moves H Q N vault now v [] { v with frozen := true } := .windOut v live late
  refine ⟨freeze, fun w l t to q n takes pos fits => ?_⟩
  have r : Reached H Q N vault { v with frozen := true } := .then_ now h freeze
  have u' : Under H Q { v with frozen := true } s := ⟨u.good, u.within, u.asked, u.root, u.backed, u.vault⟩
  obtain ⟨g, same, _⟩ := settled_page_stays l rfl
  have uw := u'.later l rfl
  have opens : Opens H Q w.root p.place p.record := by rw [same]; exact kept.opens
  obtain ⟨e, he, hp, hr⟩ := opens_account nb uw opens
  rw [← hr, lamportsOf_enc (u.good.ledger.accounts e he), ← hp] at fits
  rw [← hr, ← hp] at takes
  exact ((no_permanent_lock_under_dead_committee nb (l.reached r) t).2 g uw).2.2.1 e he q to n takes pos fits

/-- **A page and one signature.** The account of an Ed25519 key, all that it still has, to whom the key names. -/
theorem signer_leaves_with_a_page (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) {s : L2State} (u : Under H Q v s) {p : Page} (kept : p.Shows H Q v.root)
    (live : v.frozen = false) {now : Nat} (late : v.settledAt + v.lease + v.wind < now) {k m fl cm pt to : Dg} {pk : Digest} (is : p.record = [k, N.vk (.signer pk), m, fl, cm, pt]) (keyed : Keyed m)
    (made : N.made (.signer pk) = true) (signed : N.signs pk (wide (consentFor H vault k to)) = true) :
    Moves H Q N vault now v [] { v with frozen := true } ∧
      ∀ w, Later H Q N vault { v with frozen := true } w → out w.escaped p.place < lamportsOf p.record → ∀ t,
        ∃ w', Moves H Q N vault t w [(to, lamportsOf p.record - out w.escaped p.place)] w' := by
  obtain ⟨freeze, pays⟩ := holder_leaves_with_a_page nb h u kept live late
  refine ⟨freeze, fun w l some_ t => pays w l t to (some (.signer pk)) _ ?_ (by omega) (by omega)⟩
  rw [is]
  exact .signer k m fl cm pt to _ pk keyed made signed

/-! ## A follower -/

/-- **A follower is misled by nobody.** `t` is any ledger that somebody made, of whatever they were given, and hashed: if its root is the vault's, its records are those of the settled ledger `s`. -/
theorem follower_has_the_settled_ledger (nb : ¬ Broken H Q) {v : Vault} {s t : L2State} (u : Under H Q v s) (good : GoodLedger t.accounts) (within : LedgerIn H Q t.accounts) (asked : RootIn H Q t)
    (root : rootOf H t = v.root) (R : List Dg) : (∃ e ∈ t.accounts, enc e.1 e.2 = R) ↔ ∃ e ∈ s.accounts, enc e.1 e.2 = R := by
  constructor
  · rintro ⟨e, he, rfl⟩
    have o := state_opens nb good within asked he
    rw [root] at o
    obtain ⟨x, hx, _, q⟩ := opens_account nb u o
    exact ⟨x, hx, q⟩
  · rintro ⟨e, he, rfl⟩
    have o := account_opens nb u he
    rw [← root] at o
    obtain ⟨x, hx, _, q⟩ := opens_state nb good within asked o
    exact ⟨x, hx, q⟩

/-- **And it shows every holder their page**, good under the vault's root. -/
theorem follower_shows_a_page (nb : ¬ Broken H Q) {v : Vault} {s t : L2State} (u : Under H Q v s) (good : GoodLedger t.accounts) (within : LedgerIn H Q t.accounts) (asked : RootIn H Q t)
    (root : rootOf H t = v.root) {e : Key × Account} (mine : e ∈ s.accounts) : ∃ x ∈ t.accounts, ∃ p : Page, p.record = enc x.1 x.2 ∧ p.record = enc e.1 e.2 ∧ p.Shows H Q v.root := by
  obtain ⟨x, hx, q⟩ := (follower_has_the_settled_ledger nb u good within asked root _).2 ⟨e, mine, rfl⟩
  have o := state_opens nb good within asked hx
  rw [root] at o
  obtain ⟨p, a, _, b⟩ := o.page
  exact ⟨x, hx, p, a, a.trans q, b⟩

#assert_std_axioms path_is_climb Page.Shows.opens Opens.page settled_page_stays holder_leaves_with_a_page signer_leaves_with_a_page follower_has_the_settled_ledger follower_shows_a_page

end PanZk.Zkvm.SolanaSquared.Book
