-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Boundary
import PanZk.Zkvm.SolanaSquaredBook.MempoolBook

/-!
# What keeps a queue of sealed entries moving

`Mempool.lean` has the queue whose first entry waits until its key holders open it, or `keys` slots are over. `Boundary.lean` has the port whose batches may leave no
entry behind that is older than the window. Here they are one machine (`Mail`), as they are one account on L1: a batch takes resolved entries alone, and the oldest one left behind,
resolved or not, is what the window is counted from.

* `silence_never_freezes`: **key holders who say nothing stop no batch**, where the window is as long as the keys' slots and a margin to settle in. In whatever
  slot, anybody's calls resolve all that is older than the keys' slots, and what is left behind is too young, for the whole margin, to be in a batch's way.
  `l1_silence_never_freezes`: the L1 program's rule, `slot + window + keys`, has its window for the margin, whatever the two numbers are.
  What else a settlement asks is never a key holder's: of a vault of entries alone a proof and nobody's word, of another its committee's quorum, and without that one the vault is
  frozen and pays (`WindOut`). `tooth_a_window_shorter_than_the_keys`: with a shorter window there are slots in which no batch settles, whoever tries.
* `every_posted_entry_progresses`: **an entry pays, runs, or goes back.** There is no fourth end, and whoever has the state and the entry can make the batch of that one
  entry. `the_whole_queue_progresses`: so of any number of them.
* `solana_alone_opens_the_vault`: **whoever leaves a frozen vault of entries alone needs Solana and nothing else.** Batches settled by proofs, from an empty queue, left the
  root of the replay of the entries they took. That state is computed from the entries, and it opens every account under the vault's root.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

open PanZk.Zkvm.SolanaSquared.Mempool (Queue Post Sealing Word_ Turn Law Faithful Keeps Shown Took Settled take replay credit back took_is_replay
  settled_is_replay anybody_can_settle take_inbox apply_deposit)

variable {H : Comp} {Q : Asked} {M : Type} {N : Native M} {vault : Dg}

/-! ## One account: the port and its queue -/

section Machine

variable {K X C E : Type} (S : Sealing K X C E) (n t keys : Nat) (says : Nat → Word_ K X → Prop) [∀ i w, Decidable (says i w)]

/-- The port, and what its entries are and became. -/
structure Mail (C E : Type) where
  p : Port
  q : Queue C E

/-- One instruction in slot `now`, with whom it pays. -/
inductive Goes (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (now : Nat) : Mail C E → List (Dg × Nat) → Mail C E → Prop where
  | post (m : Mail C E) (x : Post C E) (back : Dg) (l : Nat) (live : m.p.v.frozen = false) :
      Goes H Q N vault now m [] ⟨⟨{ m.p.v with deposits := m.p.v.deposits ++ [(back, l)], lamports := m.p.v.lamports + l }, m.p.sent ++ [m.p.counts now], m.p.window, m.p.gap⟩,
        { m.q with posts := m.q.posts ++ [(m.p.counts now, x)] }⟩
  /-- The first entry that waits becomes what its post allows. -/
  | resolve (m : Mail C E) (q' : Queue C E) (turn : Turn S n t keys says now m.q q') (same : q'.posts = m.q.posts) : Goes H Q N vault now m [] ⟨m.p, q'⟩
  /-- A batch takes resolved entries alone; a claim, a freeze, a reclaim and a way out take none. -/
  | vault (m : Mail C E) (ps : List (Dg × Nat)) (p' : Port) (a : Acts H Q N vault now m.p ps p') (same : p'.v.deposits = m.p.v.deposits)
      (resolved : p'.v.inbox = m.p.v.inbox ∨ p'.v.inbox ≤ m.q.outs.length) : Goes H Q N vault now m ps ⟨p', m.q⟩

/-- The two after some instructions, the last of them in slot `clock`. -/
inductive Running (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) : Nat → Mail C E → Prop where
  | opened (root : Dg) (lease wind window gap : Nat) :
      Running H Q N vault 0 ⟨⟨⟨[], 0, [], root, 0, lease, wind, false, [], [], [], [], 0, []⟩, [], window, gap⟩, ⟨[], []⟩⟩
  | then_ {clock : Nat} {m m' : Mail C E} {ps : List (Dg × Nat)} (now : Nat) (on : clock ≤ now) (h : Running H Q N vault clock m)
      (g : Goes S n t keys says H Q N vault now m ps m') : Running H Q N vault now m'

variable {S n t keys says}

/-- The two halves are what their files say, and have the same entries. -/
structure Paired (S : Sealing K X C E) (n t keys : Nat) (says : Nat → Word_ K X → Prop) [∀ i w, Decidable (says i w)] (H : Comp) (Q : Asked) (N : Native M)
    (vault : Dg) (clock : Nat) (m : Mail C E) : Prop where
  port : ∃ c, c ≤ clock ∧ Since H Q N vault c m.p
  queue : Mempool.Since S n t keys says clock m.q
  slots : m.q.posts.map (·.1) = m.p.sent
  resolved : m.p.v.inbox ≤ m.q.outs.length

theorem running_paired {clock : Nat} {m : Mail C E} (h : Running S n t keys says H Q N vault clock m) : Paired S n t keys says H Q N vault clock m := by
  induction h with
  | opened root lease wind window gap => exact ⟨⟨0, Nat.le_refl _, .opened root 0 0 lease wind window gap (Nat.le_refl _)⟩, .start, rfl, Nat.le_refl _⟩
  | @then_ clock m m' ps now on _ g ih =>
    obtain ⟨c, le, port⟩ := ih.port
    cases g with
    | post x back l live => exact ⟨⟨now, Nat.le_refl _, .then_ now (Nat.le_trans le on) port (.send _ back l live)⟩, .turn (.wait ih.queue on) (.post _ x _ (m.p.counts_from now)), by simp [ih.slots], ih.resolved⟩
    | resolve q' turn same =>
      refine ⟨⟨c, Nat.le_trans le on, port⟩, .turn (.wait ih.queue on) turn, by rw [same]; exact ih.slots, Nat.le_trans ih.resolved ?_⟩
      cases turn <;> simp
    | vault ps p' a same resolved =>
      refine ⟨⟨now, Nat.le_refl _, .then_ now (Nat.le_trans le on) port a⟩, .wait ih.queue on, ?_, ?_⟩
      · cases a with
        | send back l live => have := congrArg List.length same; simp at this
        | settle => exact ih.slots
        | rest => exact ih.slots
      · rcases resolved with e | r
        · rw [e]; exact ih.resolved
        · exact r

/-! ## Silence -/

/-- What anybody's calls do to the queue in slot `now`, on nobody's word: a clear entry passes, and one whose time is over is void. -/
inductive Alone (S : Sealing K X C E) (keys now : Nat) : Queue C E → Queue C E → Prop where
  | none_ (q : Queue C E) : Alone S keys now q q
  | pass {q r : Queue C E} (s : Nat) (d : Deposit) (at_ : q.posts[q.outs.length]? = some (s, .clear d))
      (rest : Alone S keys now { q with outs := q.outs ++ [d] } r) : Alone S keys now q r
  | expired {q r : Queue C E} (s : Nat) (to : Key) (l : Nat) (c : C) (e : E) (at_ : q.posts[q.outs.length]? = some (s, .sealed to l c e))
      (late : s + keys < now) (rest : Alone S keys now { q with outs := q.outs ++ [Mempool.sealedAs to l S.void] } r) : Alone S keys now q r

/-- They are instructions of the machine, and pay nobody. -/
theorem Alone.runs {now : Nat} {q r : Queue C E} (a : Alone S keys now q r) : ∀ {p : Port} {clock : Nat}, clock ≤ now →
    Running S n t keys says H Q N vault clock ⟨p, q⟩ → ∃ c, c ≤ now ∧ Running S n t keys says H Q N vault c ⟨p, r⟩ := by
  induction a with
  | none_ q => intro p clock on h; exact ⟨clock, on, h⟩
  | pass s d at_ _ ih => intro p clock on h; exact ih (Nat.le_refl _) (.then_ now on h (.resolve _ _ (.pass _ s d at_) rfl))
  | expired s to l c e at_ late _ ih => intro p clock on h; exact ih (Nat.le_refl _) (.then_ now on h (.resolve _ _ (.expired _ s to l c e at_ late) rfl))

/-- **Anybody resolves all that is old**: what is left waiting, if anything, was posted within the keys' slots. -/
theorem alone_resolves (S : Sealing K X C E) (keys now : Nat) : ∀ (k : Nat) (q : Queue C E), q.posts.length - q.outs.length ≤ k → q.outs.length ≤ q.posts.length →
    ∃ r, Alone S keys now q r ∧ r.posts = q.posts ∧ q.outs.length ≤ r.outs.length ∧ r.outs.length ≤ q.posts.length ∧
      ∀ s x, r.posts[r.outs.length]? = some (s, x) → now ≤ s + keys
  | 0, q, h, le => ⟨q, .none_ q, rfl, Nat.le_refl _, le, fun s x at_ => by have := (List.getElem?_eq_some_iff.1 at_).1; omega⟩
  | k + 1, q, h, le => by
    by_cases all : q.outs.length = q.posts.length
    · exact ⟨q, .none_ q, rfl, Nat.le_refl _, le, fun s x at_ => by have := (List.getElem?_eq_some_iff.1 at_).1; omega⟩
    have lt : q.outs.length < q.posts.length := by omega
    obtain ⟨⟨s, x⟩, at_⟩ : ∃ x, q.posts[q.outs.length]? = some x := ⟨_, List.getElem?_eq_getElem lt⟩
    by_cases late : s + keys < now
    · have go : ∀ d, ∃ r, Alone S keys now { q with outs := q.outs ++ [d] } r ∧ r.posts = q.posts ∧ q.outs.length ≤ r.outs.length ∧
          r.outs.length ≤ q.posts.length ∧ ∀ s x, r.posts[r.outs.length]? = some (s, x) → now ≤ s + keys := fun d => by
        obtain ⟨r, a, e, l, m, y⟩ := alone_resolves S keys now k { q with outs := q.outs ++ [d] }
          (by simp only [List.length_append, List.length_singleton]; omega) (by simp only [List.length_append, List.length_singleton]; omega)
        exact ⟨r, a, e, by simp only [List.length_append, List.length_singleton] at l; omega, m, y⟩
      cases x with
      | clear d => obtain ⟨r, a, y⟩ := go d; exact ⟨r, .pass s d at_ a, y⟩
      | sealed to l c e => obtain ⟨r, a, y⟩ := go (Mempool.sealedAs to l S.void); exact ⟨r, .expired s to l c e at_ late a, y⟩
    · refine ⟨q, .none_ q, rfl, Nat.le_refl _, le, fun s' x' at' => ?_⟩
      rw [at_] at at'; cases at'; omega

theorem amt_take_mono (l : List (Dg × Nat)) {i j : Nat} (h : i ≤ j) : amt (l.take i) ≤ amt (l.take j) := by
  have := amt_take_drop (l.take j) i
  rw [List.take_take, Nat.min_eq_left h] at this
  omega

/-- **Key holders who say nothing never freeze a vault.** The window is as long as the keys' slots and a margin. Then in any slot `now` anybody's calls, on nobody's word,
bring the queue to where a batch of all that is resolved settles in every slot of the margin after it, whatever root and covered exits it has; one without exits is always
covered. And from that slot nobody can freeze the vault until the lease and the slots past it are over again. -/
theorem silence_never_freezes {clock now margin : Nat} {m : Mail C E} (h : Running S n t keys says H Q N vault clock m) (on : clock ≤ now)
    (live : m.p.v.frozen = false) (regime : keys + margin ≤ m.p.window) :
    ∃ q', Alone S keys now m.q q' ∧ q'.posts = m.q.posts ∧ (∃ c, c ≤ now ∧ Running S n t keys says H Q N vault c ⟨m.p, q'⟩) ∧
      amt m.p.v.exits ≤ amt (m.p.v.deposits.take q'.outs.length) ∧
      ∀ later es root', now ≤ later → later ≤ now + margin → amt (m.p.v.exits ++ es) ≤ amt (m.p.v.deposits.take q'.outs.length) →
        let p' : Port := ⟨{ m.p.v with inbox := q'.outs.length, exits := m.p.v.exits ++ es, root := root', settledAt := later }, m.p.sent, m.p.window, m.p.gap⟩
        Goes S n t keys says H Q N vault later ⟨m.p, q'⟩ [] ⟨p', q'⟩ ∧
          ∀ {last ps v'}, last ≤ later + m.p.v.lease + m.p.v.wind → Moves H Q N vault last p'.v ps v' → v'.frozen = false := by
  have pr := running_paired h
  obtain ⟨c, _, port⟩ := pr.port
  have timed := since_timed port
  have k := reached_kept (port_reached port)
  have len : m.q.posts.length = m.p.v.deposits.length := by rw [← timed.all, ← pr.slots, List.length_map]
  have le := (Mempool.in_order pr.queue).1
  obtain ⟨q', a, same, more, fits, young⟩ := alone_resolves S keys now _ m.q (Nat.le_refl _) le
  have covered := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) k.covered) (amt_take_mono m.p.v.deposits (Nat.le_trans pr.resolved more))
  refine ⟨q', a, same, a.runs on h, covered, fun later es root' from_ to_ cov => ⟨?_, fun last mv => by refine tooth_no_early_freeze ?_ ?_ mv <;> assumption⟩⟩
  refine .vault ⟨m.p, q'⟩ [] _ (.settle m.p q'.outs.length es root' live (Nat.le_trans pr.resolved more) (by omega) cov fun s at_ => ?_) rfl (.inr (Nat.le_refl _))
  -- The first left behind was posted within the keys' slots.
  rw [← pr.slots, ← same, List.getElem?_map, Option.map_eq_some_iff] at at_
  obtain ⟨⟨s', x⟩, at_, rfl⟩ := at_
  have := young s' x at_
  show later ≤ s' + m.p.window
  omega

/-- The program's window is the vault's own and the keys' slots together, so the vault's own is the margin, whatever both are. -/
theorem l1_silence_never_freezes {clock now window : Nat} {m : Mail C E} (h : Running S n t keys says H Q N vault clock m) (on : clock ≤ now)
    (live : m.p.v.frozen = false) (rule : m.p.window = window + keys) :
    ∃ q', Alone S keys now m.q q' ∧ ∀ later root', now ≤ later → later ≤ now + window →
      Goes S n t keys says H Q N vault later ⟨m.p, q'⟩ []
        ⟨⟨{ m.p.v with inbox := q'.outs.length, exits := m.p.v.exits ++ [], root := root', settledAt := later }, m.p.sent, m.p.window, m.p.gap⟩, q'⟩ := by
  obtain ⟨q', a, _, _, cov, all⟩ := silence_never_freezes h on live (margin := window) (by omega)
  exact ⟨q', a, fun later root' f t => (all later [] root' f t (by rw [List.append_nil]; exact cov)).1⟩

end Machine

/-- **With a window shorter than the keys' slots, silence does stop every batch**: the entry posted in slot 0 is sealed and nobody opens it. In each slot past the window and
within the keys' nothing resolves it, and nothing settles without it. -/
#tooth tooth_a_window_shorter_than_the_keys : ∀ {K X : Type} (S : Sealing K X Unit Unit) (keys window lease wind now l : Nat) (back root : Dg) (to : Key),
    window < now → now ≤ keys →
    let m : Mail Unit Unit := ⟨⟨⟨[(back, l)], 0, [], root, 0, lease, wind, false, [], [], [], [], l, []⟩, [0], window, 0⟩, ⟨[(0, .sealed to l () ())], []⟩⟩
    ∀ ps m', Goes S 3 1 keys (fun _ (_ : Word_ K X) => False) H Q N vault now m ps m' → m'.p.v.settledAt = 0 ∧ m'.q.outs = [] := by
  intro K X S keys window lease wind now l back root to past within m ps m' g
  have silent : ∀ w : Word_ K X, ¬ Mempool.Vouched 3 1 (fun _ (_ : Word_ K X) => False) w := fun w v => by
    simp [Mempool.Vouched, FractalSolanaSquared.cnt] at v
  cases g with
  | post => exact ⟨rfl, rfl⟩
  | resolve q' turn same =>
    refine ⟨rfl, ?_⟩
    cases turn with
    | post => rfl
    | pass s d at_ => simp [m] at at_
    | opened s to l c e k x at_ early is word => exact absurd word (silent _)
    | refused s to l c e at_ word => exact absurd word (silent _)
    | expired s to l c e at_ late => simp [m] at at_; omega
  | vault ps p' a same resolved =>
    refine ⟨?_, rfl⟩
    cases a with
    | send => rfl
    | settle inbox' es root' live on recorded covered timely =>
      have z : inbox' = 0 := by
        rcases resolved with r | r
        · exact r
        · simpa [m] using r
      subst z
      have := timely 0 rfl
      simp only [m] at this
      omega
    | rest ps v' mv d i st => exact st

/-! ## An entry has three ends -/

section Entries

variable {P : Type} {cfg : Config} {be : Backend P} {law : Law}

/-- What becomes of the entry `d` in the state `s`, by the batch `as` of it alone, which leaves `u`. -/
inductive End_ (cfg : Config) (law : Law) (s : L2State) (d : Deposit) : List (Action P) → L2State → Prop where
  /-- Its account has the lamports, or came down whole. -/
  | paid (u : L2State) (c : credit cfg s d = some u) (plain : d.call = none) : End_ cfg law s d [.deposit] u
  /-- Its message ran, and did what the law says. -/
  | ran (v u : L2State) (m : Digest) (e : Exec P) (c : credit cfg s d = some v) (call : d.call = some m) (does : law v m = some u) :
      End_ cfg law s d [.deposit, .exec e] u
  /-- It went back: no account can take it, or its message does not run. Its lamports leave with the batch. -/
  | back_ (why : credit cfg s d = none ∨ ∃ v m, credit cfg s d = some v ∧ d.call = some m ∧ law v m = none) : End_ cfg law s d [.refund d] (back s)

/-- **Every entry of the queue comes to an end, whoever sent it and whatever it is**: it pays, it runs, or it goes back with all its lamports. The batch of it
alone is one the kernel takes, and it takes the entry in, so none is left that stops those behind it. -/
theorem every_posted_entry_progresses (hs : Shown cfg be law) (hk : Keeps law) {s : L2State} {d : Deposit} (next : cfg.deposits[s.inbox]? = some d) :
    ∃ as u, Took cfg be law s as u ∧ End_ cfg law s d as u ∧ u = take cfg law s d ∧ u.inbox = s.inbox + 1 := by
  have ti := take_inbox (cfg := cfg) hk s d
  have goes : (credited cfg s.accounts d = none ∨ d.call.isSome = true ∨ d.account.isSome = true) → apply cfg be s (.refund d) = some (back s) := fun c => by
    simp only [apply, next, true_and, c, ite_true, back]
  cases c : credit cfg s d with
  | none =>
    have no : credited cfg s.accounts d = none := by simpa [credit] using c
    have e : take cfg law s d = back s := by simp only [take, c]
    refine ⟨[.refund d], back s, ?_, .back_ (.inl c), e.symm, by rw [← e]; exact ti⟩
    cases k : d.call with
    | none => exact .refund d next k c (goes (.inl no)) (.done _)
    | some m => exact .returned d m next k (fun v h => by rw [c] at h; cases h) (goes (.inl no)) (.done _)
  | some v =>
    have dep : apply cfg be s .deposit = some v := by rw [apply_deposit next]; exact c
    cases k : d.call with
    | none =>
      have e : take cfg law s d = v := by simp only [take, c, k]
      exact ⟨[.deposit], v, .value d next k dep (.done _), .paid v c k, e.symm, by rw [← e]; exact ti⟩
    | some m =>
      cases l : law v m with
      | none =>
        have e : take cfg law s d = back s := by simp only [take, c, k, l, Option.getD_none]
        exact ⟨[.refund d], back s, .returned d m next k (fun v' h => by rw [c] at h; cases h; exact l) (goes (.inr (.inl (by rw [k]; rfl)))) (.done _),
          .back_ (.inr ⟨v, m, c, k, l⟩), e.symm, by rw [← e]; exact ti⟩
      | some w =>
        have e : take cfg law s d = w := by simp only [take, c, k, l, Option.getD_some]
        obtain ⟨x, p, o, wrote, run⟩ := hs v w m l (by rw [Mempool.credit_inbox c, Nat.add_sub_cancel, next]; exact k)
        exact ⟨[.deposit, .exec x], w, .ran d m x p next k dep o wrote run (.done _), .ran v w m x c k l, e.symm, by rw [← e]; exact ti⟩

/-- One batch after another is one. -/
theorem took_append {s u w : L2State} {as bs : List (Action P)} (h : Took cfg be law s as u) (h' : Took cfg be law u bs w) : Took cfg be law s (as ++ bs) w := by
  induction h with
  | done => exact h'
  | value d next kind h _ ih => exact .value d next kind h (ih h')
  | refund d next kind why h _ ih => exact .refund d next kind why h (ih h')
  | ran d m e p next kind h o w h₁ _ ih => exact .ran d m e p next kind h o w h₁ (ih h')
  | returned d m next kind why h _ ih => exact .returned d m next kind why h (ih h')

/-- **The queue never wedges**: from any state, a batch takes the next `k` entries, however many there are. -/
theorem the_whole_queue_progresses (hs : Shown cfg be law) (hk : Keeps law) : ∀ (k : Nat) {s : L2State}, s.inbox + k ≤ cfg.deposits.length →
    ∃ as u, Took cfg be law s as u ∧ u.inbox = s.inbox + k
  | 0, s, _ => ⟨[], s, .done s, rfl⟩
  | k + 1, s, h => by
    have next : cfg.deposits[s.inbox]? = some cfg.deposits[s.inbox] := List.getElem?_eq_getElem (by omega)
    obtain ⟨as, u, a, _, _, ei⟩ := every_posted_entry_progresses hs hk next
    obtain ⟨bs, w, b, ei'⟩ := the_whole_queue_progresses hs hk k (s := u) (by omega)
    exact ⟨as ++ bs, w, took_append a b, by omega⟩

/-! ## Solana alone -/

/-- The roots L1 settled one after another, by proofs of the step book of entries alone: `n` entries were taken when the root was `r`. -/
inductive Chained (H : Comp) (Q : Asked) (cfg : Config) (be : Backend P) (inst : Dg) (s₀ : L2State) : Dg → Nat → Prop where
  | empty : Chained H Q cfg be inst s₀ (rootOf H s₀) 0
  | batch {pre post : Dg} {n : Nat} {x : Left} (before : Chained H Q cfg be inst s₀ pre n) (proof : BookStep H Q pre inst post x)
      (held : ∀ y ∈ x.claims, Held H Q be inst y) (entries : NextDeposits H Q cfg n x.deposits) (count : x.acts = owes x.exits (w64 n) x.deposits) :
      Chained H Q cfg be inst s₀ post (n + x.deposits.length)

/-- **The settled root is of the replay of the entries**, which whoever has them computes. -/
theorem chained_is_replay [Nonempty P] (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) (honest : Honest H Q cfg be law) (faithful : Faithful cfg be law) (keeps : Keeps law)
    {inst : Dg} (sigs : TakesSigs H Q be inst) {s₀ : L2State} (z : s₀.inbox = 0) (g : Good s₀) (w : StateIn H Q s₀) (ri : RootIn H Q s₀) {r : Dg} {n : Nat}
    (h : Chained H Q cfg be inst s₀ r n) :
    let s := replay cfg law s₀ (cfg.deposits.take n)
    s.inbox = n ∧ Good s ∧ StateIn H Q s ∧ RootIn H Q s ∧ rootOf H s = r ∧ Settled cfg be law s₀ s := by
  induction h with
  | empty => exact ⟨z, g, w, ri, rfl, .start⟩
  | @batch pre post n x _ proof held entries count ih =>
    obtain ⟨en, g', w', ri', e, st⟩ := ih
    obtain ⟨as, s', took, en', g₁, w₁, ri₁, e₁⟩ := (entries_alone bc honest sigs proof held g' w' ri' e (by rw [en]; exact entries)
      (by rw [en]; exact count)).resolve_left nb
    have st' : Settled cfg be law s₀ s' := .batch st took
    have is := settled_is_replay faithful keeps z st'
    rw [en', en] at is
    rw [is] at en' g₁ w₁ ri₁ e₁ st'
    exact ⟨by rw [en', en], g₁, w₁, ri₁, e₁, st'⟩

theorem took_backed {s s' : L2State} {as : List (Action P)} (h : Took cfg be law s as s') : Backed s → Backed s' := by
  have one_ : ∀ {s u : L2State} {a : Action P}, apply cfg be s a = some u → Backed s → Backed u := fun {_ _ a} h b =>
    backed_stays (cfg := cfg) (be := be) (acts := [a]) (by simp only [applyAll, h]) b
  induction h with
  | done => exact id
  | value _ _ _ h _ ih => exact fun b => ih (one_ h b)
  | refund _ _ _ _ h _ ih => exact fun b => ih (one_ h b)
  | returned _ _ _ _ _ h _ ih => exact fun b => ih (one_ h b)
  | ran _ _ _ _ _ _ h _ _ h' _ ih => exact fun b => ih (one_ h' (one_ h b))

theorem settled_backed {s₀ s : L2State} (b₀ : Backed s₀) (h : Settled cfg be law s₀ s) : Backed s := by
  induction h with
  | start => exact b₀
  | batch _ b ih => exact took_backed b ih

/-- **Whoever leaves a frozen vault of entries alone needs Solana and nothing else.** The state `s` here is made of the entries the vault took and of nothing a committee,
an operator or a sender keeps. It is under the vault's root, so each of its accounts has a path to it, and each that its holder can move is paid. `sums`: the settled ledger's
vault is what L1 let batches take in less what they paid out, and holds what the accounts do. -/
theorem solana_alone_opens_the_vault [Nonempty P] (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) (honest : Honest H Q cfg be law) (faithful : Faithful cfg be law)
    (keeps : Keeps law) {inst : Dg} (sigs : TakesSigs H Q be inst) {s₀ : L2State} (z : s₀.inbox = 0) (g : Good s₀) (w : StateIn H Q s₀) (ri : RootIn H Q s₀)
    (b₀ : Backed s₀) {v : Vault} (h : Reached H Q N vault v) (settled : Chained H Q cfg be inst s₀ v.root v.inbox)
    (sums : net (replay cfg law s₀ (cfg.deposits.take v.inbox)).vault native = (v.taken : Int) - amt v.exits) :
    let s := replay cfg law s₀ (cfg.deposits.take v.inbox)
    Under H Q v s ∧ (∀ e ∈ s.accounts, Opens H Q v.root (slot e.1) (enc e.1 e.2)) ∧ Clock H Q v.root (w64 s.slot) ∧
      (v.frozen = true → ∀ now, ∀ e ∈ s.accounts, ∀ p to n, Takes H Q N vault (enc e.1 e.2) (out v.escaped (slot e.1)) p to n → 0 < n →
        out v.escaped (slot e.1) + n ≤ lam e.2 → ∃ v', Moves H Q N vault now v [(to, n)] v') := by
  intro s
  obtain ⟨_, g', w', ri', e, st⟩ := chained_is_replay nb bc honest faithful keeps sigs z g w ri settled
  have back_ : Backed s := settled_backed b₀ st
  have u : Under H Q v s := ⟨g', w', ri', e.symm, back_, sums⟩
  exact ⟨u, fun e m => account_opens nb u m, clock_opens u, fun f now => ((no_permanent_lock_under_dead_committee nb h now).2 f u).2.2.1⟩

end Entries

#assert_std_axioms running_paired Alone.runs alone_resolves silence_never_freezes l1_silence_never_freezes tooth_a_window_shorter_than_the_keys
  every_posted_entry_progresses the_whole_queue_progresses chained_is_replay solana_alone_opens_the_vault

end PanZk.Zkvm.SolanaSquared.Book
