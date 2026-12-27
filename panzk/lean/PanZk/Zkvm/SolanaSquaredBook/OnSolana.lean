-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Follow

/-!
# What Solana keeps of the ledger

`WindOut` pays whoever shows a path from the settled root to their record, and `Follow` says that a page is enough. Both begin with somebody who has the ledger: `Under H Q v s` says that there
is one under the vault's root, and nothing says where. A batch whose data its signers gave to nobody leaves a root that nobody can open.

Here the vault keeps what opens its root. With each batch it is shown the records that the batch wrote, puts them into the accounts' tree itself (`Puts`), and keeps them (`Table`), with the four
blocks that the root is of beside that tree.

* `Table.Shown.has`: **what the vault keeps is the ledger.** If it kept the ledger before a batch (`Table.Has`), and the batch was shown from the old root to the new one, it keeps the ledger after it:
  every leaf of the accounts' tree is the digest of the last record kept under that key, and nothing else is.
* `loaded_has`: the first table is loaded by the same check, from an empty tree.
* `Table.Has.cells`: one cell for each key, with its last record, is enough.
* `Table.Has.record`, `Table.Has.only`: the last record kept under a key is that key's account, and every account is there.
* `Table.Has.page`: every holder's page is made of what is kept: the record, and the four blocks.
* `kept_names_one_ledger`: two ledgers that the same `Table` has are of the same records.
* `every_batch_can_be_shown`: a batch that removes no account can be shown, by as many records as it changed accounts.
* `every_kernel_batch_can_be_shown`: and no action of the kernel removes one (`apply_keeps`). So the rule stops no batch.

Nobody's word is in it: no signer, no keeper, no backend.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {M : Type} {N : Native M} {vault : Dg}

/-- The last of `rs` whose first block is the key numbered `i`. -/
def lastAt (rs : List (List Dg)) (i : Nat) : Option (List Dg) :=
  rs.reverse.find? fun R => R.head?.map slotOf == some i

/-- What the vault keeps of the ledger beside its root: every record that a settled batch wrote, the latest last, and the four blocks that the root is of beside the accounts' tree. -/
structure Table where
  records : List (List Dg)
  done : Dg
  registry : Dg
  /-- The fees and the inbox; and the vault, the slot and the bond pool (`Page.counts`, `Page.sums`). -/
  counts : Dg
  sums : Dg

/-- The leaf of the accounts' tree at the place numbered `i`, by what is kept. -/
def Table.leaf (H : Comp) (t : Table) (i : Nat) : Dg :=
  match lastAt t.records i with
  | some R => chain H R
  | none => Dg.zero

/-- The root that what is kept hashes to. -/
noncomputable def Table.root (H : Comp) (t : Table) : Dg :=
  chain H [chain H [mapRoot H (t.leaf H), t.done, t.counts], t.registry, t.sums]

/-- What is kept after a batch that wrote `ws` and left the four blocks `d r c m`. -/
def Table.wrote (t : Table) (ws : List (List Dg)) (d r c m : Dg) : Table := ⟨t.records ++ ws, d, r, c, m⟩

/-- **The vault keeps the ledger `s`.** -/
structure Table.Has (H : Comp) (Q : Asked) (t : Table) (s : L2State) : Prop where
  leaves : ∀ i, accLeaf H s.accounts i = t.leaf H i
  hashed : ∀ R ∈ t.records, ChainIn H Q Dg.zero R
  done : t.done = mapRoot H (setLeaf H s.done)
  registry : t.registry = mapRoot H (setLeaf H s.registry)
  counts : t.counts = ⟨w64 s.fees, w64 s.inbox, 0#64, 0#64⟩
  sums : t.sums = ⟨vaultW s.vault, w64 s.slot, w64 s.bondPool, 0#64⟩

/-- **What the vault finds when it puts records itself.** From the accounts' root `a`, each record of `ws` in order six blocks and no other number, is put at its key's place, over the leaf `old` that was there or over nothing,
and the root after all of them is `c`. -/
inductive Puts (H : Comp) (Q : Asked) : Dg → List (List Dg) → Dg → Prop where
  | nil (a : Dg) : Puts H Q a [] a
  | cons {a b c : Dg} {R : List Dg} {ws : List (List Dg)} (k old : Dg) (head : R.head? = some k) (six : R.length = 6) (hashed : ChainIn H Q Dg.zero R)
      (was : old = Dg.zero ∨ Val H Q (slotOf k) old) (put : Put H Q (slotOf k) old (chain H R) a b) (rest : Puts H Q b ws c) : Puts H Q a (R :: ws) c

/-- **A batch is shown.** The root `pre` is of an accounts' tree `a`; the records `ws` put into it give `b`; and `post` is the root of `b` with the blocks `d r c m`. -/
def Table.Shown (H : Comp) (Q : Asked) (pre post : Dg) (ws : List (List Dg)) (d r c m : Dg) : Prop :=
  ∃ a d₀ r₀ c₀ m₀ b : Dg, ChainIn H Q Dg.zero [a, d₀, c₀] ∧ ChainIn H Q Dg.zero [chain H [a, d₀, c₀], r₀, m₀] ∧ pre = chain H [chain H [a, d₀, c₀], r₀, m₀] ∧
    Puts H Q a ws b ∧ ChainIn H Q Dg.zero [b, d, c] ∧ ChainIn H Q Dg.zero [chain H [b, d, c], r, m] ∧ post = chain H [chain H [b, d, c], r, m]

/-! ## The last record of a key -/

theorem first_of_enc (k : Key) (a : Account) : (enc k a).head? = some (nar k) := by
  cases a with
  | svm l t x => cases t with
    | none => rfl
    | some t => obtain ⟨_, _⟩ := t; rfl
  | mint => rfl
  | vk => rfl

/-- A record of the ledger is six blocks. -/
theorem enc_six (k : Key) (a : Account) : (enc k a).length = 6 := by
  cases a with
  | svm l t x => cases t with
    | none => rfl
    | some t => obtain ⟨_, _⟩ := t; rfl
  | mint => rfl
  | vk => rfl

theorem lastAt_append (rs ws : List (List Dg)) (i : Nat) : lastAt (rs ++ ws) i = (lastAt ws i).or (lastAt rs i) := by
  unfold lastAt; rw [List.reverse_append, List.find?_append]

theorem lastAt_one {R : List Dg} {k : Dg} (h : R.head? = some k) (i : Nat) : lastAt [R] i = if i = slotOf k then some R else none := by
  unfold lastAt
  by_cases e : i = slotOf k
  · subst e; simp [h]
  · simp [h, e, Ne.symm e]

theorem lastAt_some {rs : List (List Dg)} {i : Nat} {R : List Dg} (h : lastAt rs i = some R) : R ∈ rs ∧ ∃ k, R.head? = some k ∧ slotOf k = i := by
  refine ⟨List.mem_reverse.1 (List.mem_of_find?_eq_some h), ?_⟩
  have := List.find?_some h
  cases q : R.head? with
  | none => simp [q] at this
  | some k => exact ⟨k, rfl, by simpa [q] using this⟩

theorem lastAt_none {rs : List (List Dg)} {i : Nat} (h : lastAt rs i = none) {R : List Dg} (m : R ∈ rs) {k : Dg} (q : R.head? = some k) : slotOf k ≠ i := by
  have := List.find?_eq_none.1 h R (List.mem_reverse.2 m)
  simpa [q] using this

/-- The map `f` with the records `ws` put into it in order. -/
def over (H : Comp) (f : Nat → Dg) (ws : List (List Dg)) (i : Nat) : Dg :=
  match lastAt ws i with
  | some R => chain H R
  | none => f i

theorem over_cons {f : Nat → Dg} {R : List Dg} {k : Dg} (h : R.head? = some k) (ws : List (List Dg)) : over H f (R :: ws) = over H (set f (slotOf k) (chain H R)) ws := by
  funext i
  unfold over
  rw [show R :: ws = [R] ++ ws from rfl, lastAt_append, lastAt_one h]
  cases lastAt ws i with
  | some S => rfl
  | none => by_cases e : i = slotOf k <;> simp [set, e]

theorem leaf_wrote (t : Table) (ws : List (List Dg)) (d r c m : Dg) : (t.wrote ws d r c m).leaf H = over H (t.leaf H) ws := by
  funext i
  unfold Table.leaf over Table.wrote
  dsimp only
  rw [lastAt_append]
  cases lastAt ws i <;> rfl

/-- The leaf of an account that is there. -/
theorem leaf_of_mem {l : Ledger} (slots : l.Pairwise fun a b => slot a.1 ≠ slot b.1) {e : Key × Account} (m : e ∈ l) : accLeaf H l (slot e.1) = chain H (enc e.1 e.2) := by
  unfold accLeaf
  split
  · rename_i x hx
    rw [one_at_place slots (List.mem_of_find?_eq_some hx) m (by simpa using List.find?_some hx)]
  · rename_i hx
    exact absurd (List.find?_eq_none.1 hx e m) (by simp)

/-! ## What is shown is what is kept -/

theorem Puts.hashed {a c : Dg} {ws : List (List Dg)} (h : Puts H Q a ws c) : ∀ R ∈ ws, ChainIn H Q Dg.zero R := by
  induction h with
  | nil => intro R m; cases m
  | cons _ _ _ _ q _ _ _ ih =>
    intro R m
    rcases List.mem_cons.1 m with rfl | m
    · exact q
    · exact ih R m

/-- Records put one after another, from the root of a map, end at the root of that map with them in it. -/
theorem Puts.over (nb : ¬ Broken H Q) {a c : Dg} {ws : List (List Dg)} (h : Puts H Q a ws c) :
    ∀ {f : Nat → Dg}, WholeIn H Q f → a = mapRoot H f → c = mapRoot H (over H f ws) ∧ WholeIn H Q (over H f ws) := by
  induction h with
  | nil => intro f w e; exact ⟨e, w⟩
  | cons k old head six hashed was put _ ih =>
    intro f w e
    obtain ⟨_, e', w'⟩ := put_opens nb was (val_of head (by omega) hashed) put w e
    rw [over_cons head]
    exact ih w' e'

/-- The five digests that a ledger's root is of. -/
theorem root_is (nb : ¬ Broken H Q) {s : L2State} (ri : RootIn H Q s) {a d r c m : Dg} (low : ChainIn H Q Dg.zero [a, d, c]) (top : ChainIn H Q Dg.zero [chain H [a, d, c], r, m])
    (e : rootOf H s = chain H [chain H [a, d, c], r, m]) : a = mapRoot H (accLeaf H s.accounts) ∧ d = mapRoot H (setLeaf H s.done) ∧ r = mapRoot H (setLeaf H s.registry) ∧
      c = ⟨w64 s.fees, w64 s.inbox, 0#64, 0#64⟩ ∧ m = ⟨vaultW s.vault, w64 s.slot, w64 s.bondPool, 0#64⟩ := by
  have t := chain_eq nb top ri.2 (by rw [← e]; simp only [rootOf, headerRoot, header, commit, nar_wide])
  simp only [header, commit, nar_wide, List.cons.injEq, and_true] at t
  have b := chain_eq nb low ri.1 t.1
  simp only [List.cons.injEq, and_true] at b
  exact ⟨b.1, b.2.1, t.2.1, b.2.2, t.2.2⟩

/-- What is kept hashes to the root of the ledger it has. -/
theorem Table.Has.root {t : Table} {s : L2State} (h : t.Has H Q s) : rootOf H s = t.root H := by
  have e : t.leaf H = accLeaf H s.accounts := funext fun i => (h.leaves i).symm
  simp only [rootOf, headerRoot, header, commit, nar_wide, Table.root, e, h.done, h.registry, h.counts, h.sums]

/-- **What the vault keeps is the ledger.** `s` and `s'` are any ledgers under the roots before and after the batch (`settled_batch_is_the_runtimes` gives the second). -/
theorem Table.Shown.has (nb : ¬ Broken H Q) {pre post : Dg} {ws : List (List Dg)} {d r c m : Dg} (sh : Table.Shown H Q pre post ws d r c m) {s s' : L2State} {t : Table}
    (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = pre) (w' : StateIn H Q s') (ri' : RootIn H Q s') (e' : rootOf H s' = post)
    (h : t.Has H Q s) : (t.wrote ws d r c m).Has H Q s' := by
  obtain ⟨a, d₀, r₀, c₀, m₀, b, low, top, rfl, puts, low', top', rfl⟩ := sh
  obtain ⟨ea, _⟩ := root_is nb ri low top e
  obtain ⟨eb, ed, er, ec, em⟩ := root_is nb ri' low' top' e'
  obtain ⟨eo, wo⟩ := puts.over nb w.ledger.tree ea
  have same : accLeaf H s'.accounts = over H (accLeaf H s.accounts) ws := whole_inj nb w'.ledger.tree wo (eb.symm.trans eo)
  have was : accLeaf H s.accounts = t.leaf H := funext h.leaves
  refine ⟨fun i => by rw [same, was, leaf_wrote], fun R m => ?_, ed, er, ec, em⟩
  exact (List.mem_append.1 m).elim (h.hashed R) (puts.hashed R)

/-- What is kept of a ledger is kept of every ledger with its root. -/
theorem Table.Has.same_root (nb : ¬ Broken H Q) {t : Table} {s s' : L2State} (w : StateIn H Q s) (ri : RootIn H Q s) (w' : StateIn H Q s') (ri' : RootIn H Q s')
    (e : rootOf H s' = rootOf H s) (h : t.Has H Q s) : t.Has H Q s' := by
  have top := ri.2
  simp only [header, commit, nar_wide] at top
  obtain ⟨ea, ed, er, ec, em⟩ := root_is nb ri' ri.1 top (by rw [e]; simp only [rootOf, headerRoot, header, commit, nar_wide])
  have same := whole_inj nb w.ledger.tree w'.ledger.tree ea
  exact ⟨fun i => by rw [← same]; exact h.leaves i, h.hashed, h.done.trans ed, h.registry.trans er, h.counts.trans ec, h.sums.trans em⟩

/-- The tree without a leaf is of 32 blocks, and they are constants: each is a level's bare node beside itself. -/
theorem empty_whole (bare : ∀ i < 32, Q (treeRoot H i fun _ => Dg.zero) (treeRoot H i fun _ => Dg.zero)) : WholeIn H Q fun _ => Dg.zero := by
  have up_ : ∀ (n : Nat) (x : Dg), treeRoot H n (fun _ => H x x) = treeRoot H (n + 1) fun _ => x := fun _ _ => rfl
  have flat : ∀ (n : Nat) (x : Dg), (∀ i < n, Q (treeRoot H i fun _ => x) (treeRoot H i fun _ => x)) → TreeIn H Q n fun _ => x := by
    intro n
    induction n with
    | zero => intro x _; trivial
    | succ n ih => intro x h; exact ⟨fun _ _ => h 0 (Nat.succ_pos n), ih (H x x) fun i hi => by rw [up_]; exact h (i + 1) (Nat.succ_lt_succ hi)⟩
  have none_ : ∀ d j, only H 0 d (fun _ => Dg.zero) j = Dg.zero := fun d j => by unfold only; split <;> rfl
  refine ⟨fun i h => absurd rfl h, ?_, fun d => .of_not_two ?_⟩
  · rw [show (fun d => cell H 7 1 (only H 0 d fun _ => Dg.zero)) = fun _ => Dg.zero from funext fun d => cell_none (none_ d)]
    exact flat 32 _ bare
  · rintro ⟨i, _, _, hi, _⟩; exact hi (none_ d i)

/-- **A table that exists already is loaded by the same check, from an empty tree**: whoever shows the records `ws`, if they end at the root of a ledger, the table of them has it. So the first table is
on nobody's word either. -/
theorem loaded_has (nb : ¬ Broken H Q) (bare : ∀ i < 32, Q (treeRoot H i fun _ => Dg.zero) (treeRoot H i fun _ => Dg.zero)) {ws : List (List Dg)} {b d r c m : Dg} (puts : Puts H Q (mapRoot H fun _ => Dg.zero) ws b)
    (low : ChainIn H Q Dg.zero [b, d, c]) (top : ChainIn H Q Dg.zero [chain H [b, d, c], r, m]) {s : L2State} (w : StateIn H Q s) (ri : RootIn H Q s)
    (e : rootOf H s = chain H [chain H [b, d, c], r, m]) : (⟨ws, d, r, c, m⟩ : Table).Has H Q s := by
  obtain ⟨eb, ed, er, ec, em⟩ := root_is nb ri low top e
  obtain ⟨eo, wo⟩ := puts.over nb (empty_whole bare) rfl
  have same : accLeaf H s.accounts = over H (fun _ => Dg.zero) ws := whole_inj nb w.ledger.tree wo (eb.symm.trans eo)
  exact ⟨fun i => congrFun same i, puts.hashed, ed, er, ec, em⟩

/-- **One cell for each key is enough**: a table of some of the records, with the same last one under every key, has the same ledger. -/
theorem Table.Has.cells {t t' : Table} {s : L2State} (h : t.Has H Q s) (some_ : ∀ R ∈ t'.records, R ∈ t.records) (last : ∀ i, lastAt t'.records i = lastAt t.records i)
    (blocks : t'.done = t.done ∧ t'.registry = t.registry ∧ t'.counts = t.counts ∧ t'.sums = t.sums) : t'.Has H Q s := by
  obtain ⟨a, b, c, d⟩ := blocks
  refine ⟨fun i => ?_, fun R m => h.hashed R (some_ R m), a.trans h.done, b.trans h.registry, c.trans h.counts, d.trans h.sums⟩
  rw [h.leaves i]; unfold Table.leaf; rw [last i]

/-- **Every account's record is the last one kept under its key.** -/
theorem Table.Has.record (nb : ¬ Broken H Q) {t : Table} {s : L2State} (g : Good s) (w : StateIn H Q s) (h : t.Has H Q s) {e : Key × Account} (m : e ∈ s.accounts) :
    lastAt t.records (slot e.1) = some (enc e.1 e.2) := by
  have q := w.ledger.records e m
  have k := h.leaves (slot e.1)
  rw [leaf_of_mem g.ledger.slots m] at k
  unfold Table.leaf at k
  split at k
  · rename_i R l
    rw [l, chain_eq nb q (h.hashed R (lastAt_some l).1) k]
  · exact absurd k ((enc_val q).ne_zero nb)

/-- **And nothing else is kept last.** -/
theorem Table.Has.only (nb : ¬ Broken H Q) {t : Table} {s : L2State} (g : Good s) (w : StateIn H Q s) (h : t.Has H Q s) {i : Nat} {R : List Dg} (l : lastAt t.records i = some R) :
    ∃ e ∈ s.accounts, slot e.1 = i ∧ enc e.1 e.2 = R := by
  obtain ⟨m, k, hh, rfl⟩ := lastAt_some l
  have leaf := h.leaves (slotOf k)
  unfold Table.leaf at leaf
  rw [l] at leaf
  obtain ⟨a, ga, ea⟩ := get_of_leaf nb (h.hashed R m) hh g.ledger.keys w.ledger.records leaf
  exact ⟨_, mem_of_get_at ga, slot_wide k, ea⟩

/-- **Every holder's page is made of what is kept.** -/
theorem Table.Has.page (nb : ¬ Broken H Q) {v : Vault} {t : Table} {s : L2State} (u : Under H Q v s) (h : t.Has H Q s) {e : Key × Account} (m : e ∈ s.accounts) :
    ∃ p : Page, lastAt t.records p.place = some p.record ∧ p.record = enc e.1 e.2 ∧ p.done = t.done ∧ p.registry = t.registry ∧ p.counts = t.counts ∧ p.sums = t.sums ∧
      p.Shows H Q v.root := by
  obtain ⟨p, hr, hp, sh⟩ := (account_opens nb u m).page
  obtain ⟨_, ed, er, ec, em⟩ := root_is nb u.asked sh.asked.2.2.1 sh.asked.2.2.2 (u.root.symm.trans sh.root.symm)
  exact ⟨p, by rw [hp, hr]; exact h.record nb u.good u.within m, hr, ed.trans h.done.symm, er.trans h.registry.symm, ec.trans h.counts.symm, em.trans h.sums.symm, sh⟩

/-- **What is kept names one ledger.** -/
theorem kept_names_one_ledger (nb : ¬ Broken H Q) {t : Table} {s s' : L2State} (g : Good s) (w : StateIn H Q s) (h : t.Has H Q s) (g' : Good s') (w' : StateIn H Q s') (h' : t.Has H Q s')
    (R : List Dg) : (∃ e ∈ s.accounts, enc e.1 e.2 = R) ↔ ∃ e ∈ s'.accounts, enc e.1 e.2 = R := by
  have half : ∀ {s s' : L2State}, Good s → StateIn H Q s → t.Has H Q s → Good s' → StateIn H Q s' → t.Has H Q s' → (∃ e ∈ s.accounts, enc e.1 e.2 = R) → ∃ e ∈ s'.accounts, enc e.1 e.2 = R := by
    rintro s s' g w h g' w' h' ⟨e, m, rfl⟩
    obtain ⟨x, mx, _, q⟩ := h'.only nb g' w' (h.record nb g w m)
    exact ⟨x, mx, q⟩
  exact ⟨half g w h g' w' h', half g' w' h' g w h⟩

/-! ## Every batch can be shown -/

/-- What is put under a leaf ends at the leaf of the map with it there. -/
theorem rises_to {i : Nat} {w : Dg} (w0 : w ≠ Dg.zero) : ∀ {n q : Nat} {f : Nat → Dg}, q + n = 8 → (∀ j, f j ≠ Dg.zero → Val H All j (f j)) →
    (∀ j, f j ≠ Dg.zero → placeOf H j = placeOf H i → j = i) → KeysUnder H q (placeOf H i) f → Rises H All i (f i) w q (cell H n q f) (cell H n q (set f i w)) := by
  have alone : ∀ {n q : Nat} {f : Nat → Dg}, (∀ j, f j ≠ Dg.zero → j = i) → Rises H All i (f i) w q (cell H n q f) (cell H n q (set f i w)) := fun {n q f} o => by
    have s : Sole (set f i w) i := ⟨by rw [set_self]; exact w0, fun j hj => Classical.byContradiction fun e => e (o j (by rwa [set_else e] at hj))⟩
    have e : cell H n q f = f i := by
      by_cases z : f i = Dg.zero
      · rw [cell_none fun j => Classical.byContradiction fun h => h (by rw [o j h]; exact z), z]
      · exact cell_sole ⟨z, o⟩
    rw [cell_sole s, set_self, e]; exact .here q
  intro n
  induction n with
  | zero =>
    intro q f hn vals free fits
    obtain rfl : q = 8 := by omega
    exact alone fun j hj => free j hj (eq_of_digits (Dg.nat_lt _) (Dg.nat_lt _) (fits j hj))
  | succ n ih =>
    intro q f hn vals free fits
    have sub := ih (q := q + 1) (f := only H q (digit q (placeOf H i)) f) (by omega) (vals_only vals) (fun j hj => free j (only_ne hj).2) fits.only
    rw [show only H q (digit q (placeOf H i)) f i = f i by simp [only]] at sub
    obtain ⟨sibs, len, p, p'⟩ := path_of (H := H) 32 (fun d => cell H n (q + 1) (only H q d f)) (digit q (placeOf H i)) (digit_lt _ _)
    have p' := p' (cell H n (q + 1) (set (only H q (digit q (placeOf H i)) f) i w))
    rw [← cells_set] at p'
    rcases forms f with z | ⟨j, s⟩ | t
    · exact alone fun j hj => absurd (z j) hj
    · by_cases ji : j = i
      · subst ji; exact alone s.2
      · have z : f i = Dg.zero := Classical.byContradiction fun h => ji (s.2 i h).symm
        have ef : f = lone j (f j) := by
          funext a
          by_cases ea : a = j
          · subst ea; simp [lone, set]
          · rw [show lone j (f j) a = Dg.zero by simp [lone, set, ea]]
            exact Classical.byContradiction fun h => ea (s.2 a h)
        have lv : level H n q f = treeRoot H 32 (set (fun _ => Dg.zero) (digit q (placeOf H j)) (f j)) := by
          have := cells_lone (H := H) (n := n) (q := q) (i := j) s.1
          rw [← ef] at this
          rw [level, this]
        have t' : Two (set f i w) := ⟨i, j, Ne.symm ji, by rw [set_self]; exact w0, by rw [set_else ji]; exact s.1⟩
        rw [cell_sole s, cell_two t']
        exact .split q j (f j) _ _ _ _ sibs (by omega) z (vals j s.1) lv (treeIn_all 32 _) len p p' trivial sub
    · rw [cell_two t, cell_two (two_set t w0)]
      exact .down q _ _ _ _ sibs len p p' trivial trivial sub

/-- **A record can be put into any map**, whatever other keys it has, but for a key that is another and whose hash is the same; and the root after it is that of the map with it there. -/
theorem put_to {f : Nat → Dg} (i : Nat) {w : Dg} (w0 : w ≠ Dg.zero) (vals : ∀ j, f j ≠ Dg.zero → Val H All j (f j)) (free : ∀ j, f j ≠ Dg.zero → placeOf H j = placeOf H i → j = i) :
    Put H All i (f i) w (mapRoot H f) (mapRoot H (set f i w)) := by
  have fits : KeysUnder H 0 (placeOf H i) f := fun _ _ r hr => absurd hr (Nat.not_lt_zero r)
  have sub := rises_to (H := H) (i := i) w0 (n := 7) (q := 1) (f := only H 0 (digit 0 (placeOf H i)) f) rfl (vals_only vals) (fun j hj => free j (only_ne hj).2) fits.only
  rw [show only H 0 (digit 0 (placeOf H i)) f i = f i by simp [only]] at sub
  obtain ⟨sibs, len, p, p'⟩ := path_of (H := H) 32 (fun d => cell H 7 1 (only H 0 d f)) (digit 0 (placeOf H i)) (digit_lt _ _)
  have p' := p' (cell H 7 1 (set (only H 0 (digit 0 (placeOf H i)) f) i w))
  rw [← cells_set] at p'
  exact ⟨_, _, sibs, len, p, p', sub⟩

/-- Records of keys `P`, no two of which hash to one place, can be put into any map of such keys. -/
theorem puts_to {P : Nat → Prop} (apart : ∀ i j, P i → P j → placeOf H i = placeOf H j → i = j) : ∀ (ws : List (List Dg)) {f : Nat → Dg},
    (∀ R ∈ ws, ∃ k, R.head? = some k ∧ R.length = 6 ∧ chain H R ≠ Dg.zero ∧ P (slotOf k)) → (∀ j, f j ≠ Dg.zero → Val H All j (f j)) → (∀ j, f j ≠ Dg.zero → P j) →
      Puts H All (mapRoot H f) ws (mapRoot H (over H f ws))
  | [], f, _, _, _ => .nil _
  | R :: ws, f, hw, vals, keys => by
    obtain ⟨k, head, six, ne, pk⟩ := hw R List.mem_cons_self
    have v : Val H All (slotOf k) (chain H R) := val_of head (by omega) (chainIn_all _ _)
    rw [over_cons head]
    refine .cons k (f (slotOf k)) head six (chainIn_all _ _) ?_ (put_to _ ne vals fun j hj e => apart j _ (keys j hj) pk e)
      (puts_to apart ws (fun S m => hw S (List.mem_cons_of_mem _ m)) (vals_set vals v) fun j hj => ?_)
    · by_cases z : f (slotOf k) = Dg.zero
      · exact .inl z
      · exact .inr (vals _ z)
    · by_cases e : j = slotOf k
      · subst e; exact pk
      · rw [set_else e] at hj; exact keys j hj

/-- What a leaf of the accounts' tree is of. -/
theorem account_at {l : Ledger} {i : Nat} (h : accLeaf H l i ≠ Dg.zero) : ∃ e ∈ l, slot e.1 = i ∧ accLeaf H l i = chain H (enc e.1 e.2) := by
  unfold accLeaf at h ⊢
  split at h
  · rename_i e f
    exact ⟨e, List.mem_of_find?_eq_some f, by simpa using List.find?_some f, rfl⟩
  · exact absurd rfl h

/-- **The rule stops no batch.** Two ledgers of which the second has every account of the first, changed or not: the second is shown from the first, by one record for each account that differs.
`apart` is that no two addresses of the second hash to one place. -/
theorem every_batch_can_be_shown {s s' : L2State} (g' : Good s') (apart : ∀ e ∈ s'.accounts, ∀ x ∈ s'.accounts, H Dg.zero (nar e.1) = H Dg.zero (nar x.1) → nar e.1 = nar x.1)
    (stays : ∀ i, accLeaf H s.accounts i ≠ Dg.zero → accLeaf H s'.accounts i ≠ Dg.zero) :
    ∃ ws : List (List Dg), Table.Shown H All (rootOf H s) (rootOf H s') ws (mapRoot H (setLeaf H s'.done)) (mapRoot H (setLeaf H s'.registry))
        ⟨w64 s'.fees, w64 s'.inbox, 0#64, 0#64⟩ ⟨vaultW s'.vault, w64 s'.slot, w64 s'.bondPool, 0#64⟩ ∧
      ws.length = ((s'.accounts.filter fun x => accLeaf H s.accounts (slot x.1) != chain H (enc x.1 x.2)).length) := by
  have slots := g'.ledger.slots
  let new := s'.accounts.filter fun x => accLeaf H s.accounts (slot x.1) != chain H (enc x.1 x.2)
  have mem : ∀ {x}, x ∈ new ↔ x ∈ s'.accounts ∧ accLeaf H s.accounts (slot x.1) ≠ chain H (enc x.1 x.2) := by simp [new]
  let ws := new.map fun x => enc x.1 x.2
  have keys : ∀ i, accLeaf H s.accounts i ≠ Dg.zero → ∃ e ∈ s'.accounts, slot e.1 = i := fun i hi => by
    obtain ⟨e, m, h, _⟩ := account_at (stays i hi); exact ⟨e, m, h⟩
  have far : ∀ i j, (∃ e ∈ s'.accounts, slot e.1 = i) → (∃ e ∈ s'.accounts, slot e.1 = j) → placeOf H i = placeOf H j → i = j := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨x, hx, rfl⟩ same
    have := Dg.nat_inj same
    rw [show slot e.1 = slotOf (nar e.1) from rfl, show slot x.1 = slotOf (nar x.1) from rfl, dgOf_slotOf, dgOf_slotOf] at this
    exact congrArg slotOf (apart e he x hx this)
  have puts := puts_to (H := H) far ws (f := accLeaf H s.accounts) (fun R m => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
    obtain ⟨hx, ne⟩ := mem.1 hx
    refine ⟨nar x.1, first_of_enc _ _, enc_six _ _, fun z => ?_, x, hx, rfl⟩
    exact stays (slot x.1) (by rw [z] at ne; exact ne) (by rw [leaf_of_mem slots hx, z])) (fun j hj => by
    obtain ⟨e, _, rfl, v⟩ := account_at hj
    rw [v]; exact enc_val (chainIn_all _ _)) keys
  have all : over H (accLeaf H s.accounts) ws = accLeaf H s'.accounts := by
    funext i
    unfold over
    split
    · rename_i R l
      obtain ⟨m, k, hh, rfl⟩ := lastAt_some l
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
      rw [first_of_enc] at hh
      rw [← Option.some.inj hh]
      exact (leaf_of_mem slots (mem.1 hx).1).symm
    · rename_i l
      have same : ∀ x ∈ s'.accounts, slot x.1 = i → accLeaf H s.accounts i = accLeaf H s'.accounts i := by
        rintro x hx rfl
        rw [leaf_of_mem slots hx]
        exact Classical.byContradiction fun ne => lastAt_none l (List.mem_map.2 ⟨x, mem.2 ⟨hx, ne⟩, rfl⟩) (first_of_enc _ _) rfl
      by_cases z : accLeaf H s'.accounts i = Dg.zero
      · rw [z]; exact Classical.byContradiction fun h => stays i h z
      · obtain ⟨x, hx, e, _⟩ := account_at z
        exact same x hx e
  rw [all] at puts
  refine ⟨ws, ⟨_, mapRoot H (setLeaf H s.done), mapRoot H (setLeaf H s.registry), ⟨w64 s.fees, w64 s.inbox, 0#64, 0#64⟩, ⟨vaultW s.vault, w64 s.slot, w64 s.bondPool, 0#64⟩, _,
    chainIn_all _ _, chainIn_all _ _, ?_, puts, chainIn_all _ _, chainIn_all _ _, ?_⟩, List.length_map _⟩ <;> simp only [rootOf, headerRoot, header, commit, nar_wide]

section Kernel

variable {P : Type} {cfg : Config} {be : Backend P}

theorem put_keeps {k j : Key} {v : Account} {l : Ledger} (h : get j l ≠ none) : get j (put k v l) ≠ none := by
  rw [get_put]; split
  · simp
  · exact h

theorem writeAll_keeps {j : Key} : ∀ (ws : List (Key × Account)) {l l' : Ledger} {x : Balances}, writeAll cfg l ws = some (l', x) → get j l ≠ none → get j l' ≠ none
  | [], l, l', x, h, k => by
    simp only [writeAll, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact k
  | (i, v) :: ws, l, l', x, h, k => by
    simp only [writeAll] at h
    split at h
    · cases h
    rename_i l₁ y e
    split at h
    · cases h
    rename_i l₂ z e'
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact writeAll_keeps ws e' (by rw [(write_held e native).2]; exact put_keeps k)

theorem legAllCfg_keeps {tx : Digest} {slot : Nat} {j : Key} : ∀ (gs : List (Leg P)) {l l' : Ledger}, legAllCfg cfg be tx slot l gs = some l' → get j l ≠ none → get j l' ≠ none
  | [], l, l', h, k => by simp only [legAllCfg, Option.some.injEq] at h; rw [← h]; exact k
  | g :: gs, l, l', h, k => by
    simp only [legAllCfg] at h
    split at h
    · cases h
    rename_i l₁ e
    refine legAllCfg_keeps gs h ?_
    unfold legCfg at e
    split at e
    · split at e
      · rw [← Option.some.inj e]; exact put_keeps k
      · cases e
    · cases e

/-- **No action removes an account.** A program that closes an account leaves a record of no lamports there. -/
theorem apply_keeps {s s' : L2State} {a : Action P} (h : apply cfg be s a = some s') {j : Key} (k : get j s.accounts ≠ none) : get j s'.accounts ≠ none := by
  cases a with
  | exec e =>
    obtain ⟨_, _, l, x, l', hw, hl, _, _, rfl⟩ := clear_some (exec_clears h).2
    exact legAllCfg_keeps _ hl (writeAll_keeps _ hw k)
  | register vk => simp only [apply, Option.some.injEq] at h; rw [← h]; exact k
  | create vk floor c n p => obtain ⟨_, _, _, _, rfl⟩ := create_some h; exact put_keeps k
  | upgrade i vk skip auth p => obtain ⟨_, _, _, rfl⟩ := upgrade_some h; exact put_keeps k
  | deposit =>
    simp only [apply] at h
    split at h
    · cases h
    split at h
    · cases h
    rw [← Option.some.inj h]; exact put_keeps k
  | refund d =>
    simp only [apply] at h
    split at h
    · rw [← Option.some.inj h]; exact k
    · cases h
  | tick => simp only [apply, Option.some.injEq] at h; rw [← h]; exact k
  | draw n =>
    simp only [apply] at h
    split at h
    · rw [← Option.some.inj h]; exact k
    · cases h

theorem applyAll_keeps {j : Key} : ∀ (acts : List (Action P)) {s s' : L2State}, applyAll cfg be s acts = some s' → get j s.accounts ≠ none → get j s'.accounts ≠ none
  | [], s, s', h, k => by simp only [applyAll, Option.some.injEq] at h; rw [← h]; exact k
  | a :: acts, s, s', h, k => by
    simp only [applyAll] at h
    split at h
    · cases h
    rename_i m e
    exact applyAll_keeps acts h (apply_keeps e k)

/-- **Whatever the kernel does in a batch can be shown**, by one record for each account that it changed or made. -/
theorem every_kernel_batch_can_be_shown (nb : ¬ Broken H Q) {acts : List (Action P)} {s s' : L2State} (run : applyAll cfg be s acts = some s') (g' : Good s') (w' : StateIn H Q s') :
    ∃ ws : List (List Dg), Table.Shown H All (rootOf H s) (rootOf H s') ws (mapRoot H (setLeaf H s'.done)) (mapRoot H (setLeaf H s'.registry))
        ⟨w64 s'.fees, w64 s'.inbox, 0#64, 0#64⟩ ⟨vaultW s'.vault, w64 s'.slot, w64 s'.bondPool, 0#64⟩ ∧
      ws.length = ((s'.accounts.filter fun x => accLeaf H s.accounts (slot x.1) != chain H (enc x.1 x.2)).length) := by
  have asked : ∀ e ∈ s'.accounts, Q Dg.zero (nar e.1) := fun e m => by
    have := (enc_val (w'.ledger.records e m)).asked
    rwa [show slot e.1 = slotOf (nar e.1) from rfl, dgOf_slotOf] at this
  refine every_batch_can_be_shown g' (fun e he x hx q => (block_inj nb (asked e he) (asked x hx) q).2) fun i hi => ?_
  obtain ⟨e, m, rfl, _⟩ := account_at hi
  obtain ⟨a, ga⟩ := Option.ne_none_iff_exists'.1 (applyAll_keeps acts run (get_ne_none m))
  have there := mem_of_get_at ga
  rw [leaf_of_mem g'.ledger.slots there]
  exact (enc_val (w'.ledger.records _ there)).ne_zero nb

end Kernel

#assert_std_axioms Table.Has.root Table.Shown.has Table.Has.same_root empty_whole loaded_has Table.Has.cells Table.Has.record Table.Has.only Table.Has.page kept_names_one_ledger put_to every_batch_can_be_shown apply_keeps every_kernel_batch_can_be_shown

end PanZk.Zkvm.SolanaSquared.Book
