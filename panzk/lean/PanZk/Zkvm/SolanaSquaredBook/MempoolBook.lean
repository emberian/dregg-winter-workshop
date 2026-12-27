-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Mempool
import PanZk.Zkvm.SolanaSquaredBook.Sound
import PanZk.Zkvm.SolanaSquaredShown

/-!
# A proof of the step book is of a batch of entries alone

The book's items are entries of the queue and other things: a transaction somebody signed below, a new account, a change of key, a tick of the ledger's
clock. A vault whose mempool is Solana takes the first kind alone. L1 sees no item, but the proof's first output is how many actions the batch has, and
its flows name the entries and what went back. An entry is one action, and a call that ran is two, itself and its transaction. So L1 adds up what the
entries alone come to (`owes`) and compares.

* `acts_at_least`: no batch has fewer actions than that, and one with anything else in it has more.
* `entries_alone`: a batch that has exactly as many is `Took`: entries taken one after another, each call run or given back with a claim that it does not run.
* `solana_settles`: so with those claims shown, the state after it is the replay of the entries, which whoever reads Solana computes.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

open PanZk.Zkvm.SolanaSquared.Mempool (Took Law Faithful Keeps replay credit took_is_replay)

variable {H : Comp} {Q : Asked} {P : Type} {cfg : Config} {be : Backend P} {law : Law}

/-- The entry number `i` went back. -/
def wentBack (es : List Crossing) (i : Word) : Bool := es.any fun x => x.kind == kBack && x.data == ⟨i, 0#64, 0#64, 0#64⟩

/-- **The actions that the entries `ds` come to**, the first of them number `i`, when `es` went out: one each, and one more for a call that did not go
back. What L1 compares with the proof's first output. -/
def owes (es : List Crossing) : Word → List Crossing → Nat
  | _, [] => 0
  | i, d :: ds => (if d.kind = kCall ∧ wentBack es i = false then 2 else 1) + owes es (i + 1#64) ds

/-- What goes back in a run has a number at or past `i`. -/
def BackFrom (i : Nat) (es : List Crossing) : Prop := ∀ x ∈ es, x.kind = kBack → ∃ j : Word, x.data = ⟨j, 0#64, 0#64, 0#64⟩ ∧ i ≤ j.toNat

theorem BackFrom.mono {i j : Nat} {es : List Crossing} (h : BackFrom j es) (le : i ≤ j) : BackFrom i es := fun x m k => by
  obtain ⟨w, e, g⟩ := h x m k; exact ⟨w, e, Nat.le_trans le g⟩

theorem not_back {i : Word} {es : List Crossing} (h : BackFrom (i.toNat + 1) es) : wentBack es i = false := by
  unfold wentBack
  rw [List.any_eq_false]
  intro x m q
  simp only [Bool.and_eq_true, beq_iff_eq] at q
  obtain ⟨j, e, g⟩ := h x m q.1
  rw [q.2] at e
  simp only [Dg.mk.injEq, and_true] at e
  subst e; omega

theorem no_back {es : List Crossing} (h : ∀ e ∈ es, e.kind ≠ kBack) (i : Word) : wentBack es i = false :=
  List.any_eq_false.2 fun e m q => by simp only [Bool.and_eq_true, beq_iff_eq] at q; exact h e m q.1

theorem wentBack_append (a b : List Crossing) (i : Word) : wentBack (a ++ b) i = (wentBack a i || wentBack b i) := List.any_append

theorem next_word {i : Word} (room : i + 1#64 ≠ 0#64) : (i + 1#64).toNat = i.toNat + 1 := by
  have a := i.isLt
  have : i.toNat + 1 ≠ 2 ^ 64 := fun e => room (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add]; simp [e]))
  rw [BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The numbers of `ds` from `i` on are words, none of them past the last. -/
def Fits (i : Word) (ds : List Crossing) : Prop := i.toNat + ds.length < 2 ^ 64

/-- The nonzero increment required by entry steps rules out precisely the carry
that would make the suffix start again at zero. -/
theorem fits_cons_iff {i : Word} {d : Crossing} {ds : List Crossing} :
    Fits i (d :: ds) ↔ i + 1#64 ≠ 0#64 ∧ Fits (i + 1#64) ds := by
  simp only [Fits, List.length_cons]
  constructor
  · intro h
    have e : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    exact ⟨fun z => by rw [z] at e; simp at e, by omega⟩
  · rintro ⟨room, h⟩
    rw [next_word room] at h
    omega

/-- What went back before the entries `ds` is nothing to them. -/
theorem owes_skip {a b : List Crossing} : ∀ {ds : List Crossing} {i : Word}, Fits i ds → (∀ j : Word, i.toNat ≤ j.toNat → wentBack a j = false) →
    owes (a ++ b) i ds = owes b i ds
  | [], _, _, _ => rfl
  | d :: ds, i, f, h => by
    obtain ⟨room, tail⟩ := fits_cons_iff.mp f
    have ei := next_word room
    unfold owes
    rw [wentBack_append, h i (Nat.le_refl _), Bool.false_or, owes_skip tail
      fun j g => h j (by omega)]

theorem back_word (back : Dg) (n i j : Word) : wentBack [givenBack back n i] j = decide (i = j) := by
  simp only [wentBack, givenBack, List.any_cons, List.any_nil, Bool.or_false, beq_self_eq_true, Bool.true_and]
  by_cases e : i = j <;> simp [e]

/-- What the run from `c` has at least, when it is between actions and when it is in one. -/
structure Least (c : Cx) (x : Left) : Prop where
  back : BackFrom c.inbox.toNat x.exits
  fits : Fits c.inbox x.deposits
  acts : owes x.exits c.inbox x.deposits + (if c.op = 0#64 then 0 else 1) ≤ x.acts

/-- **No batch has fewer actions than its entries come to.** -/
theorem acts_at_least {k : Nat} {c : Cx} {x : Left} {r : Dg} (run : Run H Q k c x r) : Least c x := by
  induction run with
  | halt c idle _ _ => exact ⟨fun _ m => (nomatch m), by have := c.inbox.isLt; simpa [Fits] using this, by simp [owes, idle]⟩
  | @more k k' c c' x y r step rest ih =>
    obtain ⟨hb, hf, ha⟩ := ih
    -- An item that takes no entry, gives none back, and has as many actions as it ends.
    have plain : c'.inbox = c.inbox → x.deposits = [] → (∀ e ∈ x.exits, e.kind ≠ kBack) →
        (if c.op = 0#64 then 0 else 1) ≤ x.acts + (if c'.op = 0#64 then 0 else 1) → Least c (x.add y) := fun ei hd he hn => by
      rw [ei] at hb hf ha
      refine ⟨fun e m k => (List.mem_append.1 m).elim (fun m => absurd k (he e m)) fun m => hb e m k, by simpa [Left.add, hd] using hf, ?_⟩
      simp only [Left.add, hd, List.nil_append]
      rw [owes_skip hf fun j _ => no_back he j]
      omega
    -- An item that is an entry, and is done with it or, a call, goes on.
    have entry : ∀ (d : Crossing), c.op = 0#64 → c.inbox + 1#64 ≠ 0#64 → c'.inbox = c.inbox + 1#64 → x.deposits = [d] → x.acts = 1 →
        ((∀ e ∈ x.exits, e.kind ≠ kBack) ∧ (d.kind = kCall → c'.op ≠ 0#64) ∨ (∃ b n, x.exits = [givenBack b n c.inbox]) ∧ c'.op = 0#64) → Least c (x.add y) :=
      fun d idle room ei hd hn how => by
        have en := next_word room
        rw [ei] at hb hf ha
        rw [en] at hb
        have f : Fits c.inbox (d :: y.deposits) := fits_cons_iff.mpr ⟨room, hf⟩
        have none_ : wentBack y.exits c.inbox = false := not_back hb
        refine ⟨?_, by simpa [Left.add, hd] using f, ?_⟩
        · intro e m k
          rcases List.mem_append.1 m with m | m
          · rcases how with ⟨z, _⟩ | ⟨⟨b, n, z⟩, _⟩
            · exact absurd k (z e m)
            · rw [z] at m; rw [List.mem_singleton.1 m]; exact ⟨_, rfl, Nat.le_refl _⟩
          · exact (hb.mono (Nat.le_succ _)) e m k
        · simp only [Left.add, hd, hn, List.cons_append, List.nil_append, idle, ite_true, Nat.add_zero, owes]
          have skip : owes (x.exits ++ y.exits) (c.inbox + 1#64) y.deposits = owes y.exits (c.inbox + 1#64) y.deposits :=
            owes_skip hf fun j g => by
              rcases how with ⟨z, _⟩ | ⟨⟨b, n, z⟩, _⟩
              · exact no_back z j
              · rw [z, back_word]
                exact decide_eq_false fun q => by rw [← q, en] at g; omega
          rw [skip, wentBack_append, none_, Bool.or_false]
          rcases how with ⟨z, call⟩ | ⟨⟨b, n, z⟩, _⟩
          · rw [no_back z]
            by_cases kd : d.kind = kCall
            · rw [ite_eq_right (call kd)] at ha
              split <;> omega
            · rw [ite_eq_right fun q => kd q.1]; omega
          · rw [z, back_word, ite_eq_right (by simp)]; omega
    cases step with
    | tick _ idle | register _ _ _ idle | mint _ _ _ idle | bridge _ _ _ _ idle | create _ _ _ _ _ _ _ _ _ _ idle | upgrade _ _ _ _ _ _ _ _ _ _ _ idle =>
      exact plain rfl rfl (fun _ m => nomatch m) (by simp [idle])
    | begin _ _ _ _ idle => exact plain rfl rfl (fun _ m => nomatch m) (by simp [idle])
    | draw _ _ idle => exact plain rfl rfl (fun _ m => by rw [List.mem_singleton.1 m]; exact show kValue ≠ kBack by decide) (by simp [idle])
    | write _ _ _ _ _ _ _ _ _ _ _ _ _ first => exact plain rfl rfl (fun _ m => nomatch m) (by simp [first])
    | leg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ opened => exact plain rfl rfl (fun _ m => nomatch m) (by simp [opened])
    | exit _ e _ opened _ _ _ _ own => exact plain rfl rfl (fun _ m => by rw [List.mem_singleton.1 m]; exact own) (by simp [opened])
    | finish _ _ _ opened => exact plain rfl rfl (fun _ m => nomatch m) (by simp [opened])
    | deposit _ _ _ _ _ _ _ _ _ _ _ idle room => exact entry _ idle room rfl rfl rfl (.inl ⟨(fun _ m => nomatch m), fun e => absurd e (show kValue ≠ kCall by decide)⟩)
    | credit _ _ _ _ _ _ _ _ idle room => exact entry _ idle room rfl rfl rfl (.inl ⟨(fun _ m => nomatch m), fun e => absurd e (show kValue ≠ kCall by decide)⟩)
    | arrive _ _ _ _ _ _ _ _ idle room => exact entry _ idle room rfl rfl rfl (.inl ⟨(fun _ m => nomatch m), fun e => absurd e (show kAccount ≠ kCall by decide)⟩)
    | tokens _ _ _ _ _ kind token _ idle room =>
      exact entry _ idle room rfl rfl rfl (.inl ⟨fun _ m => by rw [List.mem_singleton.1 m]; exact fun e : kind = kBack => absurd (e ▸ token) (by decide),
        fun e : kind = kCall => absurd (e ▸ token) (by decide)⟩)
    | bring _ _ _ _ _ _ _ _ _ _ _ _ kind token _ idle room =>
      exact entry _ idle room rfl rfl rfl (.inl ⟨(fun _ m => nomatch m), fun e : kind = kCall => absurd (e ▸ token) (by decide)⟩)
    | send _ z _ _ _ opened _ token =>
      exact plain rfl rfl (fun e m => by rw [List.mem_singleton.1 m]; exact fun e : z.kind = kBack => absurd (e ▸ token) (by decide)) (by simp [opened])
    | bounce _ _ back _ n _ _ idle room => exact entry _ idle room rfl rfl rfl (.inr ⟨⟨back, n, rfl⟩, idle⟩)
    | call _ _ _ _ _ _ _ _ _ _ _ idle room => exact entry _ idle room rfl rfl rfl (.inl ⟨(fun _ m => nomatch m), fun _ => show (1#64 : Word) ≠ 0#64 by decide⟩)

/-- Entry numbering cannot wrap on a run, including a run that returns a deposit. -/
theorem run_deposits_fit {k : Nat} {c : Cx} {x : Left} {r : Dg} (run : Run H Q k c x r) :
    Fits c.inbox x.deposits := (acts_at_least run).fits

/-- The account digest binds its owner and data. `runsOwner` is fixed by the ledger and
the authenticated openings of these digests. A ledger without Solana execution can
answer false for every digest without opening any of them. -/
def Stuck (cfg : Config) (law : Law) (runsOwner : Digest → Bool) (s : L2State) (d : Deposit) : Prop :=
  credit cfg s d = none ∨
  (∃ v m, credit cfg s d = some v ∧ d.call = some m ∧ law v m = none) ∨
  (d.call = none ∧ ∃ x, d.account = some x ∧ runsOwner x = false)

variable {runsOwner : Digest → Bool}

/-- An account can go back if its place is taken or its owner cannot run. -/
theorem account_stuck_iff {s : L2State} {k x : Dg} {n : Word} :
    Stuck cfg law runsOwner s (entryOf k x n kAccount) ↔
      credit cfg s (entryOf k x n kAccount) = none ∨ runsOwner (wide x) = false := by
  simp [Stuck, entryOf, show kAccount ≠ kCall by decide]

/-- Even if a different owner is missing, a registered owner keeps its free place. -/
#tooth tooth_active_owner_cannot_be_sent_back :
    ∀ (ownerOf : Digest → Key) (programs : List Key) (s v : L2State) (k x : Dg) (n : Word),
    ownerOf (wide x) ∈ programs → credit cfg s (entryOf k x n kAccount) = some v →
    ¬ Stuck cfg law (fun a => programs.contains (ownerOf a)) s (entryOf k x n kAccount) := by
  intro ownerOf programs s v k x n active room
  rw [account_stuck_iff, room]
  simp [active]

/-- An accepted refusal of the next entry must hold in the state named by its root.
For succinct proofs use the questions shown in the run (`honest_only`). For native
claims the runtime checks the reason. The default is the strict rule used by
entries-only replay, where a creditable account cannot be sent back. -/
def Honest (H : Comp) (Q : Asked) (cfg : Config) (be : Backend P) (law : Law)
    (runsOwner : Digest → Bool := fun _ => true) : Prop :=
  ∀ (s : L2State) (d : Deposit) (p : P), Good s → StateIn H Q s → RootIn H Q s →
    cfg.deposits[s.inbox]? = some d → be.stuck (wide (rootOf H s)) d p = true → Stuck cfg law runsOwner s d

/-- Restrict the verifier to the questions actually asked. -/
theorem honest_only {C : List (Question P)} :
    Honest H Q cfg (be.only C) law runsOwner ↔ ∀ (s : L2State) (d : Deposit) (p : P),
      Good s → StateIn H Q s → RootIn H Q s → cfg.deposits[s.inbox]? = some d →
      Question.stuck (wide (rootOf H s)) d p ∈ C → be.stuck (wide (rootOf H s)) d p = true → Stuck cfg law runsOwner s d :=
  ⟨fun h s d p g w r next m ok => h s d p g w r next (only_stuck.2 ⟨m, ok⟩),
   fun h s d p g w r next ok => h s d p g w r next (only_stuck.1 ok).1 (only_stuck.1 ok).2⟩

/-- The step book also permits `arrive` wherever there is room. Deterministic replay
therefore needs the strict rule. Both account doors refuse crossings in entries-only
mode (`V_ENTRIES`), so the additional reason cannot apply to any of its entries. -/
theorem Honest.for_entries (h : Honest H Q cfg be law runsOwner)
    (doors : ∀ d ∈ cfg.deposits, d.account = none) : Honest H Q cfg be law := by
  intro s d p g w r next ok
  rcases h s d p g w r next ok with no | call | ⟨_, x, acc, _⟩
  · exact .inl no
  · exact .inr (.inl call)
  · rw [doors d (List.mem_of_getElem? next)] at acc
    cases acc

/-- In entries-only replay a refused entry that could credit must be a failed call. -/
theorem Honest.failed_call (h : Honest H Q cfg be law) {s v : L2State} {d : Deposit} {p : P}
    (g : Good s) (w : StateIn H Q s) (r : RootIn H Q s) (next : cfg.deposits[s.inbox]? = some d)
    (ok : be.stuck (wide (rootOf H s)) d p = true) (cr : credit cfg s d = some v) :
    ∃ m, d.call = some m ∧ law v m = none := by
  rcases h s d p g w r next ok with no | ⟨u, m, paid, call, failed⟩ | ⟨_, _, _, off⟩
  · rw [cr] at no
    cases no
  · rw [cr] at paid
    cases paid
    exact ⟨m, call, failed⟩
  · cases off

/-- The root of a state is hashed when that of its counters is. -/
theorem Rel.rootIn {c : Cx} {s : L2State} (h : Rel H Q c s) (h₁ : ChainIn H Q Dg.zero (accBlocks c)) (h₂ : ChainIn H Q Dg.zero (topBlocks H c)) :
    RootIn H Q s := by
  refine ⟨?_, ?_⟩
  · rw [← h.acc, ← h.done, h.fees, h.inbox, w64_of, w64_of]; exact h₁
  · have e : nar (header (commit H) s).accountTreeRoot = chain H (accBlocks c) := by
      simp only [header, commit, nar_wide, accBlocks, h.acc, h.done, h.fees, h.inbox, w64_of]
    rw [e, ← h.reg, h.vault.1, vaultW, ofInt_toNat, h.slot, w64_of, h.bond]; exact h₂

/-- What is left of a run whose actions are its entries' alone, `n` of them. -/
def Ends (H : Comp) (Q : Asked) (cfg : Config) (be : Backend P) (law : Law) (s : L2State) (n : Nat) (r : Dg) : Prop :=
  ∃ (as : List (Action P)) (s' : L2State), Took cfg be law s as s' ∧ s'.inbox = s.inbox + n ∧ Good s' ∧ StateIn H Q s' ∧ RootIn H Q s' ∧ rootOf H s' = r

/-- One entry before the rest. -/
theorem Ends.before {s t : L2State} {n : Nat} {r : Dg} (h : Ends H Q cfg be law t n r) (ei : t.inbox = s.inbox + 1)
    (one : ∀ as s', Took cfg be law t as s' → ∃ as', Took cfg be law s as' s') : Ends H Q cfg be law s (n + 1) r := by
  obtain ⟨as, s', took, en, rel⟩ := h
  obtain ⟨as', took'⟩ := one as s' took
  exact ⟨as', s', took', by omega, rel⟩

/-- The equality passes to the rest of the run. -/
theorem owes_rest {c c' : Cx} {x y : Left} (l : Least c' y) (d : Crossing) (_idle : c.op = 0#64) (room : c.inbox + 1#64 ≠ 0#64)
    (ei : c'.inbox = c.inbox + 1#64) (hd : x.deposits = [d]) (hn : x.acts = 1)
    (he : x.exits = [] ∨ (∃ b n, x.exits = [givenBack b n c.inbox]) ∨ (∀ e ∈ x.exits, e.kind ≠ kBack) ∧ d.kind ≠ kCall)
    (exact_ : (x.add y).acts = owes (x.add y).exits c.inbox (x.add y).deposits) :
    y.acts = owes y.exits c'.inbox y.deposits + (if d.kind = kCall ∧ x.exits = [] then 1 else 0) := by
  have en := next_word room
  have hf := l.fits
  have none_ : wentBack y.exits c.inbox = false := not_back (by have := l.back; rwa [ei, en] at this)
  simp only [Left.add, hd, hn, List.cons_append, List.nil_append, owes] at exact_
  rw [← ei, owes_skip hf fun j g => by
    rcases he with z | ⟨b, n, z⟩ | ⟨z, _⟩
    · rw [z]; rfl
    · rw [z, back_word]
      exact decide_eq_false fun q => by rw [← q, ei, en] at g; omega
    · exact no_back z j] at exact_
  rw [wentBack_append, none_, Bool.or_false] at exact_
  rcases he with z | ⟨b, n, z⟩ | ⟨_, kd⟩
  · rw [z] at exact_ ⊢
    by_cases kd : d.kind = kCall
    · simp only [kd, wentBack, List.any_nil, and_self, ite_true] at exact_ ⊢; omega
    · simp only [kd, false_and, ite_false] at exact_ ⊢; omega
  · rw [z, back_word, ite_eq_right (by simp)] at exact_
    rw [z, ite_eq_right (by simp)]; omega
  · simp only [kd, false_and, ite_false] at exact_ ⊢; omega

/-- **A run that has just as many actions as its entries come to is of entries alone.** -/
theorem run_entries [Nonempty P] (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) (honest : Honest H Q cfg be law) {inst : Dg} (sigs : TakesSigs H Q be inst)
    {k : Nat} {c : Cx} {x : Left} {r : Dg} (run : Run H Q k c x r) : c.inst = inst → (∀ y ∈ x.claims, Held H Q be inst y) →
      (∀ s, c.op = 0#64 → x.acts = owes x.exits c.inbox x.deposits → Rel H Q c s → NextDeposits H Q cfg s.inbox x.deposits → Ends H Q cfg be law s x.deposits.length r) ∧
      ∀ s salt items gs l₁ l, x.acts = owes x.exits c.inbox x.deposits + 1 → Mid H Q cfg be c s salt items gs l₁ l → EvItem.posted ∈ items →
        c.wr = 1#64 ∨ c.wr = 2#64 → NextDeposits H Q cfg s.inbox x.deposits →
        ∃ (a : Action P) (t : L2State), Ordered a ∧ apply cfg be s a = some t ∧ t.inbox = s.inbox ∧ Ends H Q cfg be law t x.deposits.length r := by
  induction run with
  | halt c idle h₁ h₂ =>
    exact fun _ _ => ⟨fun s _ _ h _ => ⟨[], s, .done s, rfl, h.good, h.within, h.rootIn h₁ h₂, h.root⟩, fun _ _ _ _ _ _ _ h _ _ _ => absurd idle h.busy⟩
  | @more k k' c c' x y r step rest ih =>
    intro hi held
    subst hi
    have hx : ∀ z ∈ x.claims, Held H Q be c.inst z := fun z m => held z (List.mem_append_left _ m)
    have hy : ∀ z ∈ y.claims, Held H Q be c.inst z := fun z m => held z (List.mem_append_right _ m)
    have least := acts_at_least rest
    have suffixFit := run_deposits_fit rest
    -- An item that is no entry's leaves too many.
    have other : c'.inbox = c.inbox → x.deposits = [] → x.exits = [] → 1 ≤ x.acts + (if c'.op = 0#64 then 0 else 1) →
        (x.add y).acts = owes (x.add y).exits c.inbox (x.add y).deposits → False := fun ei hd he hn e => by
      have a := least.acts
      rw [ei] at a
      simp only [Left.add, hd, he, List.nil_append] at e
      omega
    cases step with
    | tick _ idle | register _ _ _ idle | mint _ _ _ idle | bridge _ _ _ _ idle | create _ _ _ _ _ _ _ _ _ _ idle | upgrade _ _ _ _ _ _ _ _ _ _ _ idle =>
      exact ⟨fun _ _ e _ _ => (other rfl rfl rfl (by simp) e).elim, fun _ _ _ _ _ _ _ h _ _ _ => absurd idle h.busy⟩
    | draw _ _ idle =>
      refine ⟨fun _ _ e _ _ => ?_, fun _ _ _ _ _ _ _ h _ _ _ => absurd idle h.busy⟩
      have a := least.acts
      simp only [Left.add, List.nil_append] at e
      rw [owes_skip least.fits fun j _ => no_back (fun _ m => by rw [List.mem_singleton.1 m]; exact show kValue ≠ kBack by decide) j] at e
      simp only at a e
      omega
    | begin _ _ _ _ idle => exact ⟨fun _ _ e _ _ => (other rfl rfl rfl (by simp) e).elim, fun _ _ _ _ _ _ _ h _ _ _ => absurd idle h.busy⟩
    | deposit _ k vk m fl cm pt pt' acc' data n idle room tag amount paid held_ old new put =>
      obtain ⟨go, _⟩ := ih rfl hy
      refine ⟨fun s _ e h nd => ?_, fun _ _ _ _ _ _ _ h _ _ _ => absurd idle h.busy⟩
      obtain ⟨⟨d, first, is⟩, nd⟩ := NextDeposits.tail nd
      rw [is.value] at first
      obtain ⟨t, ap, h'⟩ := deposit_refines (be := be) nb bc h room tag amount paid held_ old new put first
      have e' := owes_rest least _ idle room rfl rfl rfl (.inl rfl) e
      have ei : t.inbox = s.inbox + 1 := by rw [h'.inbox, succ_word room, ← h.inbox]
      exact (go t idle (by simpa [show kValue ≠ kCall by decide] using e') h' (by rw [ei]; exact nd)).before ei fun _ _ took => ⟨_, .value _ first rfl ap took⟩
    | credit _ k x₀ m acc' data there n idle room amount kind fresh total held_ old new put =>
      obtain ⟨go, _⟩ := ih rfl hy
      refine ⟨fun s _ e h nd => ?_, fun _ _ _ _ _ _ _ h _ _ _ => absurd idle h.busy⟩
      obtain ⟨⟨d, first, is⟩, nd⟩ := NextDeposits.tail nd
      rw [is.value] at first
      obtain ⟨t, ap, h'⟩ := credit_refines (be := be) nb bc h room amount kind fresh total held_ old new put first
      have e' := owes_rest least _ idle room rfl rfl rfl (.inl rfl) e
      have ei : t.inbox = s.inbox + 1 := by rw [h'.inbox, succ_word room, ← h.inbox]
      exact (go t idle (by simpa [show kValue ≠ kCall by decide] using e') h' (by rw [ei]; exact nd)).before ei fun _ _ took => ⟨_, .value _ first rfl ap took⟩
    | arrive _ k acc' back what l n there idle room amount fresh total held_ old new put hd =>
      obtain ⟨go, _⟩ := ih rfl hy
      refine ⟨fun s _ e h nd => ?_, fun _ _ _ _ _ _ _ h _ _ _ => absurd idle h.busy⟩
      obtain ⟨⟨d, first, is⟩, nd⟩ := NextDeposits.tail nd
      rw [is.account nb hd] at first
      obtain ⟨t, ap, h'⟩ := arrive_refines (be := be) nb bc h room amount fresh total held_ old new put first
      have e' := owes_rest least _ idle room rfl rfl rfl (.inl rfl) e
      have ei : t.inbox = s.inbox + 1 := by rw [h'.inbox, succ_word room, ← h.inbox]
      exact (go t idle (by simpa [show kAccount ≠ kCall by decide] using e') h' (by rw [ei]; exact nd)).before ei fun _ _ took => ⟨_, .value _ first rfl ap took⟩
    | tokens _ k back mint n kind token low idle room hd hb why_ =>
      obtain ⟨go, _⟩ := ih rfl hy
      refine ⟨fun s _ e h nd => ?_, fun _ _ _ _ _ _ _ h _ _ _ => absurd idle h.busy⟩
      obtain ⟨⟨d, first, is⟩, nd⟩ := NextDeposits.tail nd
      rw [is.tokens nb token hd] at first
      obtain ⟨no, t, ap, h'⟩ := tokens_refines (be := be) nb bc h room why_ first
      have why : credit cfg s ⟨mintAsset H kind mint, n.toNat, wide k, none, none, some (bridgeReg (bridgeOf H mint kind))⟩ = none := by simp only [credit, no, Option.map_none]
      have call : kind ≠ kCall := fun e => by rw [e] at token; exact absurd token (by decide)
      have back_ : kind ≠ kBack := fun e => by rw [e] at token; exact absurd token (by decide)
      have e' := owes_rest least _ idle room rfl rfl rfl (.inr (.inr ⟨fun _ m => by rw [List.mem_singleton.1 m]; exact back_, call⟩)) e
      have ei : t.inbox = s.inbox + 1 := by rw [h'.inbox, succ_word room, ← h.inbox]
      exact (go t idle (by simpa [call] using e') h' (by rw [ei]; exact nd)).before ei fun _ _ took => ⟨_, .refund _ first rfl why ap took⟩
    | bring _ k vk m fl cm pt pt' acc' back mint n kind token low idle room tag amount used paid hb known old new put hd =>
      obtain ⟨go, _⟩ := ih rfl hy
      refine ⟨fun s _ e h nd => ?_, fun _ _ _ _ _ _ _ h _ _ _ => absurd idle h.busy⟩
      obtain ⟨⟨d, first, is⟩, nd⟩ := NextDeposits.tail nd
      rw [is.tokens nb token hd] at first
      obtain ⟨t, ap, h'⟩ := bring_refines (be := be) nb bc h room tag amount used paid hb known old new put first
      have call : kind ≠ kCall := fun e => by rw [e] at token; exact absurd token (by decide)
      have e' := owes_rest least _ idle room rfl rfl rfl (.inl rfl) e
      have ei : t.inbox = s.inbox + 1 := by rw [h'.inbox, succ_word room, ← h.inbox]
      exact (go t idle (by simpa [call] using e') h' (by rw [ei]; exact nd)).before ei fun _ _ took => ⟨_, .value _ first rfl ap took⟩
    | bounce _ k back s₀ n kind more idle room amount hd h₁ h₂ hs =>
      obtain ⟨go, _⟩ := ih rfl hy
      refine ⟨fun s _ e h nd => ?_, fun _ _ _ _ _ _ _ h _ _ _ => absurd idle h.busy⟩
      obtain ⟨⟨d, first, is⟩, next⟩ := NextDeposits.tail nd
      have e' := owes_rest least _ idle room rfl rfl rfl (.inr (.inl ⟨_, _, rfl⟩)) e
      obtain ⟨p, hp⟩ := stuck_held (held_list nb hs (hx _ (List.mem_singleton.2 rfl)))
      rw [← h.root] at hp
      rcases more with rfl | rfl
      · rw [is.call nb hd] at first
        obtain ⟨t, ap, h'⟩ := back_rel (be := be) h room first (.inr (.inl rfl))
        have ei : t.inbox = s.inbox + 1 := by rw [h'.inbox, succ_word room, ← h.inbox]
        have rest_ := go t idle (by simpa using e') h' (by rw [ei]; exact next)
        refine rest_.before ei fun _ _ took => ⟨_, .returned _ _ first rfl (fun v cr => ?_) ap took⟩
        have ent : entryOf k s₀ n kCall = ⟨native, n.toNat, wide k, some (wide s₀), none, none⟩ := if_pos rfl
        rw [ent] at hp
        obtain ⟨m, q, no⟩ := honest.failed_call h.good h.within (h.rootIn h₁ h₂) first hp cr
        simp only [Option.some.injEq] at q
        rw [q]; exact no
      · rw [is.account nb hd] at first
        obtain ⟨t, ap, h'⟩ := back_rel (be := be) h room first (.inr (.inr rfl))
        have ei : t.inbox = s.inbox + 1 := by rw [h'.inbox, succ_word room, ← h.inbox]
        have rest_ := go t idle (by simpa using e') h' (by rw [ei]; exact next)
        have ent : entryOf k s₀ n kAccount = ⟨native, n.toNat, wide k, none, some (wide s₀), none⟩ := ite_eq_right (by decide)
        refine rest_.before ei fun _ _ took => ⟨_, .refund _ first rfl ?_ ap took⟩
        cases cr : credit cfg s ⟨native, n.toNat, wide k, none, some (wide s₀), none⟩ with
        | none => rfl
        | some v =>
          rw [ent] at hp
          obtain ⟨m, q, _⟩ := honest.failed_call h.good h.within (h.rootIn h₁ h₂) first hp cr
          cases q
    | call _ k x₀ m acc' back s₀ tx pay there n idle room amount kind fresh total held_ old new put hd hs hn he =>
      obtain ⟨_, go⟩ := ih rfl hy
      refine ⟨fun s _ e h nd => ?_, fun _ _ _ _ _ _ _ h _ _ _ => absurd idle h.busy⟩
      obtain ⟨⟨d, first, is⟩, nd⟩ := NextDeposits.tail nd
      rw [is.call nb hd] at first
      obtain ⟨t, ap, h'⟩ := credit_refines (be := be) nb bc h room amount kind fresh total held_ old new put first
      have ei : t.inbox = s.inbox + 1 := by rw [h'.inbox, succ_word room, ← h.inbox]
      have e' := owes_rest least _ idle room rfl rfl rfl (.inl rfl) e
      obtain ⟨a, u, ⟨ex, p, rfl, o, w⟩, run, same, rest_⟩ := go t (H s₀ pay) [.posted] [] _ _ (by simpa using e')
        (open_refines (o := [.posted]) h' hn he (by decide) (.inr rfl) fun _ => ⟨s₀, pay, _, rfl, hs, by omega, by rw [ei]; exact first, rfl⟩)
        (List.mem_singleton.2 rfl) (.inr rfl) (by rw [ei]; exact nd)
      exact rest_.before (same.trans ei) fun _ _ took => ⟨_, .ran _ _ ex p first rfl ap o w run took⟩
    | write _ k x₀ m x' m' acc' there fn' fa₁ fv₁ fa' fv' first kind gone ok lamports out in_ old new put hw ha hn minted he =>
      obtain ⟨_, go⟩ := ih rfl hy
      refine ⟨fun _ idle _ _ _ => by rw [idle] at first; exact absurd first (by decide), fun s salt items gs l₁ l e h mem _ nd => ?_⟩
      obtain ⟨it, l', _, h'⟩ := write_refines nb bc h first kind gone ok lamports out in_ old new put hw ha hn minted he
      exact go s salt _ _ _ _ (by simpa [Left.add] using e) h' (List.mem_append_left _ mem) (.inl rfl) nd
    | leg _ k vk m fl cm pt cm' pt' acc' d0 a d1 fn' fa' fv' signed opened n later tag room moved lamports flow old new put u good hl hn he sig =>
      obtain ⟨_, go⟩ := ih rfl hy
      refine ⟨fun _ idle _ _ _ => absurd idle opened, fun s salt items gs l₁ l e h mem w nd => ?_⟩
      obtain ⟨it, g, l', _, h'⟩ := leg_refines nb h sigs later tag room moved lamports flow old new put good hl hn he sig hx
      exact go s salt _ _ _ _ (by simpa [Left.add] using e) h' (List.mem_append_left _ mem) w nd
    | exit _ z rest_ opened amount small held_ told own _ hp owed_ he =>
      obtain ⟨_, go⟩ := ih rfl hy
      refine ⟨fun _ idle _ _ _ => absurd idle opened, fun s salt items gs l₁ l e h mem w nd => ?_⟩
      refine go s salt _ _ _ _ ?_ (exit_refines h amount small held_ he) (List.mem_append_left _ mem) w nd
      have skip : owes ([z] ++ y.exits) c.inbox y.deposits = owes y.exits c.inbox y.deposits := owes_skip suffixFit fun j _ => by
        simp [wentBack, own]
      simp only [Left.add, List.nil_append, Nat.zero_add] at e
      rw [e, skip]
    | send _ z rest_ fa' fv' opened amount token low flow hb known hp owed_ he =>
      obtain ⟨_, go⟩ := ih rfl hy
      refine ⟨fun _ idle _ _ _ => absurd idle opened, fun s salt items gs l₁ l e h mem w nd => ?_⟩
      refine go s salt _ _ _ _ ?_ (send_refines bc h (mintAsset_fromL1 H z.kind z.data) amount flow he) (List.mem_append_left _ mem) w nd
      have own : z.kind ≠ kBack := fun e => by rw [e] at token; exact absurd token (by decide)
      have skip : owes ([z] ++ y.exits) c.inbox y.deposits = owes y.exits c.inbox y.deposits := owes_skip suffixFit fun j _ => by
        simp [wentBack, own]
      simp only [Left.add, List.nil_append, Nat.zero_add] at e
      rw [e, skip]
    | finish _ fee done' opened some_ ran amount native other_ fees named paid put he =>
      obtain ⟨go, _⟩ := ih rfl hy
      refine ⟨fun _ idle _ _ _ => absurd idle opened, fun s salt items gs l₁ l e h mem w nd => ?_⟩
      obtain ⟨a, t, _, ord, ap, h'⟩ := finish_refines nb bc h amount some_ native other_ fees named put he hx
      have same : t.inbox = s.inbox := h'.inbox.trans h.base.inbox.symm
      refine ⟨a, t, ord mem (w.resolve_right ran), ap, same, go t rfl ?_ h' (by rw [same]; exact nd)⟩
      simp only [Left.add, List.nil_append] at e
      show y.acts = owes y.exits c.inbox y.deposits
      omega

/-- **A batch with just as many actions as its entries come to is of entries alone.** -/
theorem entries_alone [Nonempty P] (bc : BookCfg H Q cfg) (honest : Honest H Q cfg be law) {pre inst post : Dg} {x : Left} (sigs : TakesSigs H Q be inst)
    (h : BookStep H Q pre inst post x) (held : ∀ y ∈ x.claims, Held H Q be inst y) {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s)
    (e : rootOf H s = pre) (nd : NextDeposits H Q cfg s.inbox x.deposits) (count : x.acts = owes x.exits (w64 s.inbox) x.deposits) :
    Broken H Q ∨ Ends H Q cfg be law s x.deposits.length post := by
  by_cases nb : Broken H Q
  · exact .inl nb
  · obtain ⟨k, c, op, ci, h₁, h₂, ep, run⟩ := h
    have rel := rel_of_root nb g w ri h₁ h₂ (ep.trans e.symm)
    exact .inr ((run_entries nb bc honest sigs run ci held).1 s op (by rw [count, rel.inbox, w64_of]) rel nd)

/-- **The state after a settled batch is what Solana's entries make of the state before.** L1, or anybody, holds the entries, compares the count, and has the claims
shown. Then the root settled is that of the replay of as many entries as the proof says it took, the next ones, and nobody but the entries has a say in it. -/
theorem solana_settles [Nonempty P] (bc : BookCfg H Q cfg) (honest : Honest H Q cfg be law) (faithful : Faithful cfg be law) (keeps : Keeps law)
    {pre inst post : Dg} {x : Left} (sigs : TakesSigs H Q be inst) (h : BookStep H Q pre inst post x) (held : ∀ y ∈ x.claims, Held H Q be inst y)
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = pre) (nd : NextDeposits H Q cfg s.inbox x.deposits)
    (count : x.acts = owes x.exits (w64 s.inbox) x.deposits) :
    Broken H Q ∨ post = rootOf H (replay cfg law s ((cfg.deposits.drop s.inbox).take x.deposits.length)) := by
  refine (entries_alone bc honest sigs h held g w ri e nd count).imp id ?_
  rintro ⟨as, s', took, en, _, _, _, rfl⟩
  have is := (took_is_replay faithful keeps took).2
  rw [en, Nat.add_sub_cancel_left] at is
  exact congrArg (rootOf H) is

/-- **One more action than the entries come to, and something else is in the batch**: a tick between two entries is such. -/
#tooth tooth_a_tick_is_counted : ∀ {k : Nat} {c c' : Cx} {y : Left} {r : Dg}, Step H Q 4 c { acts := 1 } c' → Run H Q k c' y r → c'.op = 0#64 →
    c'.inbox = c.inbox → owes y.exits c.inbox y.deposits < (Left.add { acts := 1 } y).acts := by
  intro k c c' y r _ run op ei
  have := (acts_at_least run).acts
  rw [op, ei] at this
  simp only [ite_true] at this
  simp only [Left.add]; omega

#assert_std_axioms account_stuck_iff tooth_active_owner_cannot_be_sent_back honest_only Honest.for_entries Honest.failed_call
  acts_at_least owes_rest run_entries entries_alone solana_settles tooth_a_tick_is_counted

end PanZk.Zkvm.SolanaSquared.Book
