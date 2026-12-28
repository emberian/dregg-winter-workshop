-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Hashing

/-!
# The board of gifts to people who have not joined

A gift is lamports in the directory's account that one web account may claim. The board is a tree of 64 levels over the
gifts, by the first word of a digest of the gift's id. A leaf is empty, `open_`, `approved` or `closed`, each a chain of
another length over the gift's terms, so that no two of them are the same digest unless a hash broke.

* `lock` turns an empty leaf into an open one and takes the value in.
* `approve` names, once and before the term, the note that will be paid and who the release seats answer.
* `graduate` pays the approved note. `refund` pays the sender's, after the term, where nobody was approved. Both close.

`Acts` is any number of acts, one after another: a place that paid stays closed through all of them (`Acts.closed`), so that each place
pays once at most (`Acts.pays_once`).

`Books` ties a tree of leaves to the list of the gifts that are held and to the word `held`. `Books.step` is the whole
account: whatever act the leaf paths admit, the word stays the sum of the values of the gifts that are held.
`closed_admits_nothing` is the other half: a gift that was paid is never paid again, by either way out.
-/
namespace PanZk.Zkvm.SolanaSquared.GiftBoard

open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-- What a sender signs. `policy` hides whom it is for, `sealed` is of what the release seats keep, `lock` is of the seed they
release, `notes` is the account of private notes, and `back`, `backMemo` are the sender's own note and its record. -/
structure Terms where
  id : Dg
  policy : Dg
  sealed_ : Dg
  lock : Dg
  notes : Dg
  back : Dg
  backMemo : Dg
  value : Word
  expires : Word

def Terms.blocks (t : Terms) : List Dg :=
  [t.id, t.policy, t.sealed_, t.lock, t.notes, t.back, t.backMemo, ⟨t.value, t.expires, 0#64, 0#64⟩]

def Terms.commit (H : Comp) (t : Terms) : Dg := chain H t.blocks

/-- The claimant's note, its record, and the one-time key that the release seats seal to. -/
structure Payee where
  note : Dg
  memo : Dg
  to : Dg

inductive Stage where
  | open_
  | approved (p : Payee)

def openBlocks (H : Comp) (t : Terms) : List Dg := [t.commit H]
def approvedBlocks (H : Comp) (t : Terms) (p : Payee) : List Dg := [t.commit H, p.note, p.memo, p.to]
def closedBlocks (H : Comp) (t : Terms) : List Dg := [t.commit H, t.commit H]

def Stage.blocks (H : Comp) (t : Terms) : Stage → List Dg
  | .open_ => openBlocks H t
  | .approved p => approvedBlocks H t p

def Stage.leaf (H : Comp) (t : Terms) (s : Stage) : Dg := chain H (s.blocks H t)
def closedLeaf (H : Comp) (t : Terms) : Dg := chain H (closedBlocks H t)

/-- Where a gift is on the board. -/
def slotOf (H : Comp) (id : Dg) : Nat := (H Dg.zero id).a.toNat

/-- The blocks under a leaf were asked. -/
structure Asks (H : Comp) (Q : Asked) (t : Terms) (l : List Dg) : Prop where
  terms : ChainIn H Q Dg.zero t.blocks
  leaf : ChainIn H Q Dg.zero l

inductive Act where
  | lock (t : Terms)
  | approve (t : Terms) (p : Payee)
  | graduate (t : Terms) (p : Payee)
  | refund (t : Terms)

def Act.terms : Act → Terms
  | .lock t | .approve t _ | .graduate t _ | .refund t => t

/-- The blocks of the leaf that an act finds. Nothing for an empty one. -/
def Act.before (H : Comp) : Act → List Dg
  | .lock _ => []
  | .approve t _ | .refund t => openBlocks H t
  | .graduate t p => approvedBlocks H t p

/-- The blocks of the leaf that an act leaves. -/
def Act.after (H : Comp) : Act → List Dg
  | .lock t => openBlocks H t
  | .approve t p => approvedBlocks H t p
  | .graduate t _ | .refund t => closedBlocks H t

/-- The word of what the account holds for gifts, before and after. -/
def Act.Moves : Act → Word → Word → Prop
  | .lock t, held, held' => 0 < t.value.toNat ∧ t.value.toNat < 2 ^ 62 ∧ held.toNat < 2 ^ 62 ∧ held' = held + t.value
  | .approve _ _, held, held' => held' = held
  | .graduate t _, held, held' | .refund t, held, held' => t.value.toNat ≤ held.toNat ∧ held' = held - t.value

/-- What an account gains by an act, as the ledger's word for it. -/
def Act.gain : Act → Word
  | .lock t => t.value
  | .approve _ _ => 0#64
  | .graduate t _ | .refund t => 0#64 - t.value

section
variable {H : Comp} {Q : Asked}

theorem terms_inj (nb : ¬ Book.Broken H Q) {t u : Terms} (ht : ChainIn H Q Dg.zero t.blocks) (hu : ChainIn H Q Dg.zero u.blocks)
    (e : t.commit H = u.commit H) : t = u := by
  have h := chain_eq nb ht hu e
  cases t; cases u
  simp only [Terms.blocks, List.cons.injEq, Dg.mk.injEq, and_true] at h
  simp only [Terms.mk.injEq]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/-- Two leaves that are the same digest are of the same terms and the same stage. -/
theorem stage_inj (nb : ¬ Book.Broken H Q) {t u : Terms} {s r : Stage} (ht : Asks H Q t (s.blocks H t)) (hu : Asks H Q u (r.blocks H u))
    (e : s.leaf H t = r.leaf H u) : t = u ∧ s = r := by
  have h := chain_eq nb ht.leaf hu.leaf e
  cases s <;> cases r
  · exact ⟨terms_inj nb ht.terms hu.terms (List.cons.inj h).1, rfl⟩
  · exact absurd (congrArg List.length h) (by simp [Stage.blocks, openBlocks, approvedBlocks])
  · exact absurd (congrArg List.length h) (by simp [Stage.blocks, openBlocks, approvedBlocks])
  · rename_i p q
    simp only [Stage.blocks, approvedBlocks, List.cons.injEq, and_true] at h
    cases p; cases q
    obtain ⟨h₀, h₁, h₂, h₃⟩ := h
    dsimp only at h₁ h₂ h₃
    subst h₁ h₂ h₃
    exact ⟨terms_inj nb ht.terms hu.terms h₀, rfl⟩

/-- No act finds a leaf that was closed: nothing is paid twice, whichever way out paid it. -/
theorem closed_admits_nothing (nb : ¬ Book.Broken H Q) {t : Terms} (closed : ChainIn H Q Dg.zero (closedBlocks H t))
    (a : Act) (asked : ChainIn H Q Dg.zero (a.before H)) : chain H (a.before H) ≠ closedLeaf H t := by
  intro e
  have h := congrArg List.length (chain_eq nb asked closed e)
  cases a <;> simp [Act.before, openBlocks, approvedBlocks, closedBlocks] at h

/-- A gift that the account holds: its place, its terms and how far it is. -/
structure Held where
  at_ : Nat
  terms : Terms
  stage : Stage

/-- The leaves `f`, the word `held`, and the list of the gifts that make it up. Every other leaf is empty or closed. -/
structure Books (H : Comp) (Q : Asked) (f : Nat → Dg) (held : Word) (l : List Held) : Prop where
  nodup : (l.map (·.at_)).Nodup
  leaf : ∀ g ∈ l, f g.at_ = g.stage.leaf H g.terms ∧ Asks H Q g.terms (g.stage.blocks H g.terms)
  sum : (l.map (·.terms.value.toNat)).sum = held.toNat
  whole : ∀ i, f i ≠ Dg.zero → (∃ g ∈ l, g.at_ = i) ∨ ∃ t, f i = closedLeaf H t ∧ ChainIn H Q Dg.zero (closedBlocks H t)

theorem Books.empty : Books H Q (fun _ => Dg.zero) 0#64 [] :=
  ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil, rfl, fun _ h => absurd rfl h⟩

/-- What an act leaves of the list of gifts that are held. -/
def Act.next (H : Comp) (a : Act) (l : List Held) : List Held :=
  let i := slotOf H a.terms.id
  match a with
  | .lock t => ⟨i, t, .open_⟩ :: l
  | .approve t p => ⟨i, t, .approved p⟩ :: l.filter (·.at_ ≠ i)
  | .graduate _ _ | .refund _ => l.filter (·.at_ ≠ i)

/-- An act that finds what it says at its place, as the two paths of a proof establish. -/
structure Taken (H : Comp) (Q : Asked) (f : Nat → Dg) (held held' : Word) (a : Act) : Prop where
  found : f (slotOf H a.terms.id) = chain H (a.before H)
  before : ChainIn H Q Dg.zero (a.before H)
  after : ChainIn H Q Dg.zero (a.after H)
  terms : ChainIn H Q Dg.zero a.terms.blocks
  moves : a.Moves held held'

private theorem filter_other {l : List Held} {g : Held} (nd : (l.map (·.at_)).Nodup) (m : g ∈ l) :
    (l.map (·.terms.value.toNat)).sum = g.terms.value.toNat + ((l.filter (·.at_ ≠ g.at_)).map (·.terms.value.toNat)).sum := by
  induction l with
  | nil => exact absurd m List.not_mem_nil
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.1 m with rfl | m
    · have all : l.filter (·.at_ ≠ g.at_) = l := List.filter_eq_self.2 fun y hy => by
        simpa using fun e => nd.1 (List.mem_map.2 ⟨y, hy, e⟩)
      rw [List.filter_cons_of_neg (by simp), all, List.map_cons, List.sum_cons]
    · have ne : x.at_ ≠ g.at_ := fun e => nd.1 (List.mem_map.2 ⟨g, m, e.symm⟩)
      rw [List.filter_cons_of_pos (by simpa using ne), List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih nd.2 m]
      omega

private theorem nodup_filter {l : List Held} (nd : (l.map (·.at_)).Nodup) (i : Nat) :
    ((l.filter (·.at_ ≠ i)).map (·.at_)).Nodup :=
  nd.sublist ((List.filter_sublist).map _)

/-- Leaves away from the act's place are as they were. -/
private theorem others {f : Nat → Dg} {l : List Held} {i : Nat} {v : Dg}
    (leaf : ∀ g ∈ l, f g.at_ = g.stage.leaf H g.terms ∧ Asks H Q g.terms (g.stage.blocks H g.terms)) :
    ∀ g ∈ l.filter (·.at_ ≠ i), Book.set f i v g.at_ = g.stage.leaf H g.terms ∧ Asks H Q g.terms (g.stage.blocks H g.terms) := by
  intro g m
  obtain ⟨m, ne⟩ := List.mem_filter.1 m
  have ne : g.at_ ≠ i := by simpa using ne
  obtain ⟨e, a⟩ := leaf g m
  exact ⟨by rw [Book.set, ite_eq_right ne]; exact e, a⟩

/-- A place other than the act's keeps what `whole` says of it. -/
private theorem whole_other {f : Nat → Dg} {l m : List Held} {i j : Nat} {v : Dg} (ne : j ≠ i)
    (whole : ∀ i, f i ≠ Dg.zero → (∃ g ∈ l, g.at_ = i) ∨ ∃ t, f i = closedLeaf H t ∧ ChainIn H Q Dg.zero (closedBlocks H t))
    (sub : ∀ g ∈ l, g.at_ ≠ i → g ∈ m) (h : Book.set f i v j ≠ Dg.zero) :
    (∃ g ∈ m, g.at_ = j) ∨ ∃ t, Book.set f i v j = closedLeaf H t ∧ ChainIn H Q Dg.zero (closedBlocks H t) := by
  rw [Book.set, ite_eq_right ne] at h ⊢
  exact (whole j h).imp (fun ⟨g, m, e⟩ => ⟨g, sub g m (e ▸ ne), e⟩) id

/-- **The account of gifts.** An act that the board admits keeps the books: the word is the sum of what is held, a lock adds its
gift, and each way out removes one gift that was there, with its value. -/
theorem Books.step (nb : ¬ Book.Broken H Q) {f : Nat → Dg} {held held' : Word} {l : List Held} {a : Act}
    (b : Books H Q f held l) (k : Taken H Q f held held' a) :
    Books H Q (Book.set f (slotOf H a.terms.id) (chain H (a.after H))) held' (a.next H l) := by
  have listed : a.before H ≠ [] → ∃ g ∈ l, g.at_ = slotOf H a.terms.id := fun ne => by
    rcases b.whole (slotOf H a.terms.id) (by rw [k.found]; exact chain_ne_zero nb k.before ne) with h | ⟨t, e, asked⟩
    · exact h
    · exact absurd (k.found.symm.trans e) (closed_admits_nothing nb asked a k.before)
  -- the gift in the list at this place is the one that the act names
  have named : ∀ (s : Stage), a.before H = s.blocks H a.terms → a.before H ≠ [] →
      ∃ g ∈ l, g.at_ = slotOf H a.terms.id ∧ g.terms = a.terms := fun s e ne => by
    obtain ⟨g, m, at_⟩ := listed ne
    obtain ⟨leaf, asks⟩ := b.leaf g m
    have same : g.stage.leaf H g.terms = s.leaf H a.terms := by
      rw [← leaf, at_, k.found, e]; rfl
    exact ⟨g, m, at_, (stage_inj nb asks ⟨k.terms, e ▸ k.before⟩ same).1⟩
  have out : ∀ (s : Stage), a.before H = s.blocks H a.terms → a.before H ≠ [] → a.terms.value.toNat ≤ held.toNat → held' = held - a.terms.value →
      ((l.filter (·.at_ ≠ slotOf H a.terms.id)).map (·.terms.value.toNat)).sum = held'.toNat := fun s e ne le eq => by
    obtain ⟨g, m, at_, t⟩ := named s e ne
    have h := filter_other b.nodup m
    rw [b.sum, t, at_] at h
    rw [eq, BitVec.toNat_sub_of_le (BitVec.le_def.2 le)]
    omega
  have paid : ∀ t : Terms, a.after H = closedBlocks H t → ∀ j, Book.set f (slotOf H a.terms.id) (chain H (a.after H)) j ≠ Dg.zero →
      (∃ g ∈ l.filter (·.at_ ≠ slotOf H a.terms.id), g.at_ = j) ∨
        ∃ t, Book.set f (slotOf H a.terms.id) (chain H (a.after H)) j = closedLeaf H t ∧ ChainIn H Q Dg.zero (closedBlocks H t) := fun t e j h => by
    by_cases ne : j = slotOf H a.terms.id
    · exact .inr ⟨t, by rw [Book.set, ite_eq_left ne, e]; rfl, e ▸ k.after⟩
    · exact whole_other ne b.whole (fun g m o => List.mem_filter.2 ⟨m, by simpa using o⟩) h
  cases a with
  | lock t =>
    obtain ⟨_, small, room, rfl⟩ := k.moves
    have fresh : ∀ g ∈ l, g.at_ ≠ slotOf H t.id := fun g m e => by
      obtain ⟨leaf, asks⟩ := b.leaf g m
      have z : g.stage.leaf H g.terms = Dg.zero := by rw [← leaf, e]; exact k.found
      exact chain_ne_zero nb asks.leaf (by cases g.stage <;> simp [Stage.blocks, openBlocks, approvedBlocks]) z
    refine ⟨?_, ?_, ?_, fun j h => ?_⟩
    · simp only [Act.next, Act.terms, List.map_cons, List.nodup_cons]
      exact ⟨fun h => by obtain ⟨g, m, e⟩ := List.mem_map.1 h; exact fresh g m e, b.nodup⟩
    · intro g m
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨by simp [Book.set, Act.terms, Act.after, Stage.leaf, Stage.blocks], k.terms, k.after⟩
      · obtain ⟨leaf, asks⟩ := b.leaf g m
        exact ⟨(ite_eq_right (fresh g m)).trans leaf, asks⟩
    · simp only [Act.next, List.map_cons, List.sum_cons, b.sum]
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
    · by_cases ne : j = slotOf H t.id
      · exact .inl ⟨_, List.mem_cons_self, ne.symm⟩
      · exact whole_other ne b.whole (fun g m _ => List.mem_cons_of_mem _ m) h
  | approve t p =>
    obtain rfl : held' = held := k.moves
    obtain ⟨g, m, at_, e⟩ := named .open_ rfl (by simp [Act.before, openBlocks])
    refine ⟨?_, ?_, ?_, fun j h => ?_⟩
    · simp only [Act.next, Act.terms, List.map_cons, List.nodup_cons]
      exact ⟨fun h => by obtain ⟨g, m, e⟩ := List.mem_map.1 h; simpa [e] using (List.mem_filter.1 m).2, nodup_filter b.nodup _⟩
    · intro g m
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨by simp [Book.set, Act.terms, Act.after, Stage.leaf, Stage.blocks], k.terms, k.after⟩
      · exact others b.leaf g m
    · have h := filter_other b.nodup m
      rw [at_, e] at h
      simp only [Act.next, Act.terms, List.map_cons, List.sum_cons] at h ⊢
      rw [← h, b.sum]
    · by_cases ne : j = slotOf H t.id
      · exact .inl ⟨_, List.mem_cons_self, ne.symm⟩
      · exact whole_other ne b.whole (fun g m o => List.mem_cons_of_mem _ (List.mem_filter.2 ⟨m, by simpa using o⟩)) h
  | graduate t p =>
    exact ⟨nodup_filter b.nodup _, others b.leaf, out (.approved p) rfl (by simp [Act.before, approvedBlocks]) k.moves.1 k.moves.2, paid t rfl⟩
  | refund t =>
    exact ⟨nodup_filter b.nodup _, others b.leaf, out .open_ rfl (by simp [Act.before, openBlocks]) k.moves.1 k.moves.2, paid t rfl⟩

/-- Acts one after another, each on the leaves that the one before it left. -/
inductive Acts (H : Comp) (Q : Asked) : (Nat → Dg) → Word → List Act → (Nat → Dg) → Word → Prop
  | nil (f : Nat → Dg) (held : Word) : Acts H Q f held [] f held
  | cons {f g : Nat → Dg} {held held' last : Word} {a : Act} {l : List Act} (one : Taken H Q f held held' a)
      (rest : Acts H Q (Book.set f (slotOf H a.terms.id) (chain H (a.after H))) held' l g last) : Acts H Q f held (a :: l) g last

/-- Whether an act pays its gift out. -/
def Act.pays : Act → Bool
  | .graduate _ _ | .refund _ => true
  | .lock _ | .approve _ _ => false

theorem Act.pays_closes (H : Comp) {a : Act} (h : a.pays = true) : a.after H = closedBlocks H a.terms := by
  cases a <;> first | rfl | exact absurd h (by simp [Act.pays])

/-- **A place that paid is closed for good**: no later act is of it, however many there are. -/
theorem Acts.closed (nb : ¬ Book.Broken H Q) {f g : Nat → Dg} {held last : Word} {l : List Act} (h : Acts H Q f held l g last)
    {i : Nat} {t : Terms} (e : f i = closedLeaf H t) (q : ChainIn H Q Dg.zero (closedBlocks H t)) :
    g i = closedLeaf H t ∧ ∀ a ∈ l, slotOf H a.terms.id ≠ i := by
  induction h with
  | nil f held => exact ⟨e, fun _ m => absurd m List.not_mem_nil⟩
  | @cons f g held held' last a l one rest ih =>
    have ne : slotOf H a.terms.id ≠ i := fun s =>
      closed_admits_nothing nb q a one.before (one.found.symm.trans ((congrArg f s).trans e))
    obtain ⟨e', all⟩ := ih ((ite_eq_right (Ne.symm ne)).trans e)
    exact ⟨e', fun b m => (List.mem_cons.1 m).elim (fun h => h ▸ ne) (all b)⟩

/-- **Each place pays once at most**, over any acts and by whichever way out. -/
theorem Acts.pays_once (nb : ¬ Book.Broken H Q) {f g : Nat → Dg} {held last : Word} {l : List Act} (h : Acts H Q f held l g last) :
    ((l.filter Act.pays).map fun a => slotOf H a.terms.id).Nodup := by
  induction h with
  | nil f held => exact List.nodup_nil
  | @cons f g held held' last a l one rest ih =>
    cases p : a.pays with
    | false => rw [List.filter_cons_of_neg (by simp [p])]; exact ih
    | true =>
      rw [List.filter_cons_of_pos p, List.map_cons, List.nodup_cons]
      have c := a.pays_closes H p
      have all := (rest.closed nb (i := slotOf H a.terms.id) (t := a.terms) (by rw [Book.set, ite_eq_left rfl, c]; rfl) (c ▸ one.after)).2
      exact ⟨fun m => by obtain ⟨b, mb, e⟩ := List.mem_map.1 m; exact all b (List.mem_filter.1 mb).1 e, ih⟩

/-- The books are kept through any acts. -/
theorem Acts.books (nb : ¬ Book.Broken H Q) {f g : Nat → Dg} {held last : Word} {l : List Act} (h : Acts H Q f held l g last)
    {m : List Held} (b : Books H Q f held m) : ∃ m', Books H Q g last m' := by
  induction h generalizing m with
  | nil f held => exact ⟨m, b⟩
  | cons one rest ih => exact ih (b.step nb one)

/-- The gain of the account in the ledger is the change of the word, so an account that began with nothing for gifts holds the sum. -/
theorem gain_is_the_change {a : Act} {held held' : Word} (h : a.Moves held held') : held' = held + a.gain := by
  cases a with
  | lock t => exact h.2.2.2
  | approve t p => simpa [Act.gain, Act.Moves] using h
  | graduate t p => rw [h.2, Act.gain]; simp [BitVec.sub_eq_add_neg]
  | refund t => rw [h.2, Act.gain]; simp [BitVec.sub_eq_add_neg]

end

#assert_std_axioms terms_inj stage_inj closed_admits_nothing Books.empty Books.step Acts.closed Acts.pays_once Acts.books gain_is_the_change

end PanZk.Zkvm.SolanaSquared.GiftBoard
