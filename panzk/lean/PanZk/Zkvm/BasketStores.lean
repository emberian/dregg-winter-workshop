-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.BasketMarket

/-!
# A market of many goods in a ledger whose accounts hold one, and a market that nobody lists the orders of

In a step ledger an account holds lamports and one other asset. So the port of `BasketMarket` is spread over the market's own account and a store for
each good (`solana_squared::basket_market::Store`). A store's leg states an amount and nothing else, and the receiver adds up, for each asset, what the
legs of the market's accounts in one transaction move (`fission::Book::settle`). `Takes` is that rule.

* `stores_are_the_port`: along any run the accounts together hold of every asset exactly the port, and so what the deposits may take out
  (`stores_hold_the_claims`), however the legs split it among them.
* `tooth_store_alone`: a store's leg without one of the market is no transaction of the rule, whatever it moves.

An **open market** has no committee. Its orders are opened when they are paid for, and a batch is resolved with all that wait for it (`FillsAll` is
`Fills` without its case `pass`). A batch takes `mostWaiting` deposits that buy and as many that sell, since all of them are read by whoever pays one in. When they are there, one
that brings more takes the place of one that brings less in one step (`OpenStep.makeRoom`). The run records the slot and both states of every step.

* `OpenStep.step`: whatever an open market does, a market does. So all that is proved of a market holds of it.
* `passed_over_for_more_alone`: along any run every deposit that waits holds what its order may cost, and one that is passed over made room for one of its side and batch that brought more.
* `room_for_more`: so whatever anybody left there, an order comes into a batch that has not closed unless `mostWaiting` others wait on its side, each with as much or more. And everybody who was there
  waits on with a refund from the deadline, or may leave at once.
* `resolved_waits_for_nobody`: once a batch is resolved nobody waits for it.
* `a_cleared_batch_resolves`: whatever is left over, there are sellers to have it back, so a batch that has a certificate has its step. Without a venue
  that step moves nothing (`open_resolve_is_still`).

A transaction of a step ledger moves one asset beside lamports, so a filled order of many goods leaves in as many transactions (`PartStep.part`), and a
bundle for sale is paid in by as many (`PartStep.begin`, `more`). It is a deposit when all of it is there (`enter`); until then what came is its owner's.

* `parts_are_backed`: with deposits half paid in and orders half taken out, the port is still what the others may take out and what is left of these, and
  any part can be paid.
* `bundle_enters_in_parts`: two parts make a deposit of two goods.
* `tooth_part_twice`: the part of an asset that was taken is nothing the second time.
-/

namespace PanZk.Zkvm.SolanaSquared.BasketMarket

open PanZk.Bushel.UnimodularClearing (UnimodularOrder WalrasianCert CertValid)

set_option autoImplicit false

/-! ## Stores -/

/-- A leg of one of the market's accounts: what it moves of one asset. -/
structure Leg where
  acct : Nat
  asset : Nat
  n : Int
  deriving DecidableEq

/-- What `legs` move of `a` in all accounts. -/
def moved (a : Nat) : List Leg → Int
  | [] => 0
  | l :: ls => (if l.asset = a then l.n else 0) + moved a ls

/-- What `legs` move of `a` in the account `k`. -/
def movedAt (k a : Nat) : List Leg → Int
  | [] => 0
  | l :: ls => (if l.acct = k ∧ l.asset = a then l.n else 0) + movedAt k a ls

/-- What each account holds of each asset. -/
abbrev Held := Nat → Nat → Int

def total (h : Held) (a : Nat) : List Nat → Int
  | [] => 0
  | k :: ks => h k a + total h a ks

/-- The receiver's rule for a transaction with a leg of the market: its deposits take one step, every leg is of one of the market's accounts, the
legs together move of every asset what the step does, and no account goes below zero. -/
structure Takes (M : Market) (accts : List Nat) (now : Nat) (legs : List Leg) (s t : State) (h h' : Held) : Prop where
  step : Step M now s t
  ours : ∀ l ∈ legs, l.acct ∈ accts
  settled : ∀ a, moved a legs = t.port a - s.port a
  after : ∀ k a, h' k a = h k a + movedAt k a legs
  funded : ∀ k ∈ accts, ∀ a, 0 ≤ h' k a

inductive Spread (M : Market) (accts : List Nat) : State → Held → Prop
  | empty : Spread M accts .empty fun _ _ => 0
  | next {s t : State} {h h' : Held} (now : Nat) (legs : List Leg) (r : Spread M accts s h) (x : Takes M accts now legs s t h h') : Spread M accts t h'

theorem total_add (h : Held) (d : Nat → Nat → Int) (a : Nat) : ∀ ks : List Nat,
    total (fun k a => h k a + d k a) a ks = total h a ks + total d a ks
  | [] => rfl
  | k :: ks => by simp only [total, total_add h d a ks]; omega

theorem total_one (k a : Nat) (n : Int) (b : Nat) : ∀ {ks : List Nat}, ks.Nodup →
    total (fun j c => if k = j ∧ a = c then n else 0) b ks = if k ∈ ks ∧ a = b then n else 0
  | [], _ => by simp [total]
  | j :: ks, nd => by
    have ⟨out, nd'⟩ := List.nodup_cons.1 nd
    simp only [total, total_one k a n b nd', List.mem_cons]
    by_cases e : k = j
    · subst e; by_cases f : a = b <;> simp [out, f]
    · simp [e]

theorem total_zero (a : Nat) : ∀ ks : List Nat, total (fun _ _ => 0) a ks = 0
  | [] => rfl
  | _ :: ks => by simp only [total, total_zero a ks]; rfl

theorem total_moved {accts : List Nat} (nd : accts.Nodup) (a : Nat) : ∀ {legs : List Leg}, (∀ l ∈ legs, l.acct ∈ accts) →
    total (fun k a => movedAt k a legs) a accts = moved a legs
  | [], _ => total_zero a accts
  | l :: ls, ours => by
    have here := total_one l.acct l.asset l.n a nd
    have rest := total_moved nd a fun x hx => ours x (List.mem_cons_of_mem _ hx)
    have both := total_add (fun k b => if l.acct = k ∧ l.asset = b then l.n else 0) (fun k b => movedAt k b ls) a accts
    simp only [ours l List.mem_cons_self, true_and] at here
    show total (fun k b => (if l.acct = k ∧ l.asset = b then l.n else 0) + movedAt k b ls) a accts = _
    rw [both, here, rest]; rfl

theorem total_congr {h h' : Held} (a : Nat) : ∀ {ks : List Nat}, (∀ k, h k a = h' k a) → total h a ks = total h' a ks
  | [], _ => rfl
  | k :: ks, e => by simp only [total, e k, total_congr (ks := ks) a e]

/-- The run of the deposits under a run of the accounts. -/
theorem Spread.runs {M : Market} {accts : List Nat} {s : State} {h : Held} (r : Spread M accts s h) : Runs M .empty s := by
  have snoc : ∀ {s t u : State} {now : Nat}, Runs M s t → Step M now t u → Runs M s u := fun r x => by
    induction r with
    | refl => exact .step _ x (.refl _)
    | step n y _ ih => exact .step n y (ih x)
  induction r with
  | empty => exact .refl _
  | next now legs _ x ih => exact snoc ih x.step

/-- **The market and its stores together hold the port**, of every asset, after any run. -/
theorem stores_are_the_port {M : Market} {accts : List Nat} (nd : accts.Nodup) {s : State} {h : Held} (r : Spread M accts s h) (a : Nat) :
    total h a accts = s.port a := by
  induction r with
  | empty => exact total_zero a accts
  | @next s t h h' now legs _ x ih =>
    rw [total_congr (h' := fun k a => h k a + movedAt k a legs) a fun k => x.after k a, total_add h (fun k a => movedAt k a legs) a accts, ih, total_moved nd a x.ours, x.settled a]
    omega

/-- So they hold what the deposits may take out, and any one claim is covered by what is there. -/
theorem stores_hold_the_claims {M : Market} {accts : List Nat} (nd : accts.Nodup) {s : State} {h : Held} (r : Spread M accts s h) (a : Nat) :
    total h a accts = claims M s.entries a ∧ ∀ e ∈ s.entries, 0 ≤ e.claim M a ∧ e.claim M a ≤ total h a accts := by
  have port := stores_are_the_port nd r a
  exact ⟨port.trans (port_is_claims r.runs a), fun e he => port ▸ claim_is_paid r.runs he a⟩

/-! ## An open market -/

/-- `Fills` with nobody passed over. -/
inductive FillsAll (M : Market) (b : Nat) (p : Nat → Int) : List Entry → List Entry → List UnimodularOrder → List Nat → (Nat → Nat) → Prop
  | nil : FillsAll M b p [] [] [] [] fun _ => 0
  | keep {l m : List Entry} {os : List UnimodularOrder} {zs : List Nat} {gs : Nat → Nat} (e : Entry) (other : ¬ e.waitsFor b)
      (t : FillsAll M b p l m os zs gs) : FillsAll M b p (e :: l) (e :: m) os zs gs
  | fill {l m : List Entry} {os : List UnimodularOrder} {zs : List Nat} {gs : Nat → Nat} (d : Deposit) (x : Nat) (g : Nat → Nat) (batch : d.batch = b)
      (backed : M.collateral d.order = some d.held) (back : ∀ k, (g k : Int) ≤ d.order.sold M.K x k) (t : FillsAll M b p l m os zs gs) :
      FillsAll M b p (.waiting d :: l) (.filled d x p g :: m) (d.order.book :: os) (x :: zs) fun k => g k + gs k

/-- Whether an entry waits on the side and for the batch of `d`. -/
def Entry.beside (d : Deposit) : Entry → Bool
  | .waiting e => decide (e.batch = d.batch ∧ e.order.sell = d.order.sell)
  | _ => false

/-- How many do. -/
def besideOf (d : Deposit) (l : List Entry) : Nat := l.countP (Entry.beside d)

/-- Deposits of one side that wait for a batch at once. -/
def mostWaiting : Nat := 256

/-- What a leg of an open market does. Its deposits come with their orders. A venue keeps of what is left over the sets it minted, and sellers have the
rest back. -/
inductive OpenStep (M : Market) (now : Nat) : State → State → Prop
  | payIn (s : State) (d : Deposit) (early : now < M.closes d.batch) (backed : M.collateral d.order = some d.held) (room : besideOf d s.entries < mostWaiting) :
      OpenStep M now s ⟨s.entries ++ [.waiting d], fun a => s.port a + own d a⟩
  /-- For `d`, which comes with more than `o` has. -/
  | makeRoom (s : State) (l r : List Entry) (o d : Deposit) (there : s.entries = l ++ .waiting o :: r) (early : now < M.closes d.batch)
      (backed : M.collateral d.order = some d.held) (same : o.batch = d.batch ∧ o.order.sell = d.order.sell) (more : o.each < d.each) :
      OpenStep M now s ⟨(l ++ .passed o :: r) ++ [.waiting d], fun a => s.port a + own d a⟩
  | resolve (s : State) (b : Nat) (c : WalrasianCert) (after : List Entry) (os : List UnimodularOrder) (spare : Nat → Nat)
      (closed : M.closes b ≤ now) (intime : now < M.deadline b) (fills : FillsAll M b c.prices s.entries after os c.alloc spare)
      (valid : CertValid M.K os (fun _ => 0) M.facility c) (left : ∀ k < M.K, spare k = c.disposal k - c.venueSets.toNat) :
      OpenStep M now s ⟨after, fun a => s.port a + cross M c spare a⟩
  | settle (s : State) (l r : List Entry) (d : Deposit) (x : Nat) (p : Nat → Int) (g : Nat → Nat) (there : s.entries = l ++ .filled d x p g :: r) :
      OpenStep M now s ⟨l ++ r, fun a => s.port a - owed M d.order x p g a⟩
  | refund (s : State) (l r : List Entry) (d : Deposit) (there : s.entries = l ++ .waiting d :: r) (over : M.deadline d.batch ≤ now) :
      OpenStep M now s ⟨l ++ r, fun a => s.port a - own d a⟩
  /-- A deposit that made room can leave even before the batch closes. -/
  | refundPassed (s : State) (l r : List Entry) (d : Deposit) (there : s.entries = l ++ .passed d :: r) :
      OpenStep M now s ⟨l ++ r, fun a => s.port a - own d a⟩

/-- Newest first. Both states are recorded so the history identifies the actual incoming payment. -/
abbrev OpenHistory := List (Nat × State × State)

inductive OpenRuns (M : Market) : State → OpenHistory → Prop
  | empty : OpenRuns M .empty []
  | next {s t : State} {log : OpenHistory} (now : Nat) (r : OpenRuns M s log) (x : OpenStep M now s t) :
      OpenRuns M t ((now, s, t) :: log)

theorem FillsAll.fills {M : Market} {b : Nat} {p : Nat → Int} {l m : List Entry} {os : List UnimodularOrder} {zs : List Nat} {gs : Nat → Nat}
    (h : FillsAll M b p l m os zs gs) : Fills M b p l m os zs gs := by
  induction h with
  | nil => exact .nil
  | keep e o _ ih => exact .keep e o ih
  | fill d x g e k back _ ih => exact .fill d x g e k back ih

/-- An open market is a market. -/
theorem OpenStep.step {M : Market} {now : Nat} {s t : State} (h : OpenStep M now s t) : Step M now s t := by
  cases h with
  | payIn d early _ _ => exact .payIn s d early
  | makeRoom l r o d there early backed same more => exact .replace s l r o d there early backed same more
  | resolve b c after os spare closed intime fills valid left =>
    exact .resolve s b c after os spare closed intime fills.fills valid fun k hk => by rw [left k hk]; exact Nat.sub_le _ _
  | settle l r d x p g there => exact .settle s l r d x p g there
  | refund l r d there over => exact .refund s l r _ d there (.inr ⟨rfl, over⟩)
  | refundPassed l r d there => exact .refund s l r _ d there (.inl rfl)

/-- A replacement also refines the two ordinary acts at this same slot. -/
theorem replacement_steps {M : Market} {now : Nat} {s : State} {l r : List Entry} {o d : Deposit}
    (there : s.entries = l ++ .waiting o :: r) (early : now < M.closes d.batch) :
    Step M now s ⟨l ++ .passed o :: r, s.port⟩ ∧
    Step M now ⟨l ++ .passed o :: r, s.port⟩ ⟨(l ++ .passed o :: r) ++ [.waiting d], fun a => s.port a + own d a⟩ :=
  ⟨.makeRoom s l r o there, .payIn _ d early⟩

/-- The historical transition that displaced `o` both admitted the larger order and credited its assets.
The replacement may itself have been displaced, filled or refunded since. -/
def Entry.Open (M : Market) (log : OpenHistory) : Entry → Prop
  | .waiting d | .filled d _ _ _ => M.collateral d.order = some d.held
  | .passed o => ∃ (now : Nat) (s : State) (l r : List Entry) (d : Deposit),
      (now, s, ⟨(l ++ .passed o :: r) ++ [.waiting d], fun a => s.port a + own d a⟩) ∈ log ∧
      s.entries = l ++ .waiting o :: r ∧ now < M.closes d.batch ∧ M.collateral d.order = some d.held ∧
      o.batch = d.batch ∧ o.order.sell = d.order.sell ∧ o.each < d.each

theorem Entry.Open.cons {M : Market} {log : OpenHistory} {e : Entry} (h : e.Open M log) (x : Nat × State × State) :
    e.Open M (x :: log) := by
  cases e with
  | waiting | filled => exact h
  | passed o =>
    obtain ⟨now, s, l, r, d, mem, rest⟩ := h
    exact ⟨now, s, l, r, d, List.mem_cons_of_mem _ mem, rest⟩

theorem FillsAll.isOpen {M : Market} {b : Nat} {p : Nat → Int} {l m : List Entry} {os : List UnimodularOrder} {zs : List Nat} {gs : Nat → Nat}
    {log : OpenHistory} (h : FillsAll M b p l m os zs gs) : (∀ e ∈ l, e.Open M log) → ∀ e ∈ m, e.Open M log ∧ ¬ e.waitsFor b := by
  induction h with
  | nil => intro _ e he; exact nomatch he
  | keep e o _ ih =>
    intro g x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨g _ List.mem_cons_self, o⟩
    · exact ih (fun y hy => g y (List.mem_cons_of_mem _ hy)) x hx
  | fill d n _ _ backed _ _ ih =>
    intro g x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨backed, id⟩
    · exact ih (fun y hy => g y (List.mem_cons_of_mem _ hy)) x hx

/-- **Nobody is passed over but for one who brings more** in the very same step of this run. -/
theorem passed_over_for_more_alone {M : Market} {s : State} {log : OpenHistory} (r : OpenRuns M s log) : ∀ e ∈ s.entries, e.Open M log := by
  have cut : ∀ {log : OpenHistory} {l r : List Entry} {e : Entry}, (∀ x ∈ l ++ e :: r, x.Open M log) → ∀ x ∈ l ++ r, x.Open M log := fun g x hx =>
    g x ((List.mem_append.1 hx).elim (List.mem_append_left _) fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h))
  induction r with
  | empty => intro e he; exact nomatch he
  | @next s t log now _ x ih =>
    have prev : ∀ e ∈ s.entries, e.Open M ((now, s, t) :: log) := fun e he => (ih e he).cons _
    cases x with
    | payIn d _ backed _ =>
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact prev e he
      · rw [List.mem_singleton.1 he]; exact backed
    | makeRoom l r o d there early backed same more =>
      intro e he
      rcases List.mem_append.1 he with he | he
      · rcases List.mem_append.1 he with he | he
        · exact prev e (there ▸ List.mem_append_left _ he)
        · rcases List.mem_cons.1 he with rfl | he
          · exact ⟨now, s, l, r, d, List.mem_cons_self, there, early, backed, same.1, same.2, more⟩
          · exact prev e (there ▸ List.mem_append_right _ (List.mem_cons_of_mem _ he))
      · rw [List.mem_singleton.1 he]; exact backed
    | resolve b c after os _ _ _ fills _ _ => exact fun e he => (fills.isOpen prev e he).1
    | settle l r d x p _ there => exact cut (there ▸ prev)
    | refund l r d there _ => exact cut (there ▸ prev)
    | refundPassed l r d there => exact cut (there ▸ prev)

/-- Even an eligible alternative cannot justify a displacement missing from the run. -/
#tooth tooth_unrecorded_replacement : noVenue.collateral pair.order = some pair.held ∧ first.each < pair.each ∧
    first.batch = pair.batch ∧ first.order.sell = pair.order.sell ∧ ¬ Entry.Open noVenue [] (.passed first) := by
  refine ⟨by decide, by decide, rfl, rfl, ?_⟩
  rintro ⟨_, _, _, _, _, mem, _⟩
  exact nomatch mem

/-- The first seller is replaced by the pair and recovers all five units before the batch closes.
Both parts of the pair remain in the market. -/
#tooth tooth_replacement_refund : ∃ (s t u : State) (log : OpenHistory),
    OpenRuns noVenue s log ∧ OpenStep noVenue 2 s t ∧ OpenStep noVenue 2 t u ∧
    OpenRuns noVenue u ((2, t, u) :: (2, s, t) :: log) ∧
    t.entries = [.passed first, .waiting pair] ∧ (t.port 20, t.port 21) = (15, 10) ∧
    u.entries = [.waiting pair] ∧ (u.port 20, u.port 21) = (10, 10) ∧ 2 < noVenue.closes first.batch := by
  let s : State := ⟨[.waiting first], fun a => 0 + own first a⟩
  let t : State := ⟨[.passed first, .waiting pair], fun a => s.port a + own pair a⟩
  have r : OpenRuns noVenue s [(1, .empty, s)] :=
    .next 1 .empty (.payIn _ first (by decide) (by decide) (by decide))
  have x : OpenStep noVenue 2 s t := .makeRoom s [] [] first pair rfl (by decide) (by decide) ⟨rfl, rfl⟩ (by decide)
  have y := OpenStep.refundPassed (M := noVenue) (now := 2) t [] [.waiting pair] first rfl
  exact ⟨s, t, _, _, r, x, y, .next 2 (.next 2 r x) y, rfl, by rfl, rfl, by rfl, by decide⟩

theorem FillsAll.fewer {M : Market} {b : Nat} {p : Nat → Int} {l m : List Entry} {os : List UnimodularOrder} {zs : List Nat} {gs : Nat → Nat}
    (h : FillsAll M b p l m os zs gs) (d : Deposit) : besideOf d m ≤ besideOf d l := by
  induction h with
  | nil => exact Nat.le_refl _
  | keep e _ _ ih => simp only [besideOf, List.countP_cons] at *; omega
  | fill _ _ _ _ _ _ _ ih => simp only [besideOf, List.countP_cons, Entry.beside] at *; simp only [Bool.false_eq_true, ite_false]; omega

/-- No batch has more on a side than it takes, whoever came. -/
theorem never_more_than_most {M : Market} {s : State} {log : OpenHistory} (r : OpenRuns M s log) (d : Deposit) : besideOf d s.entries ≤ mostWaiting := by
  have cut : ∀ (l r : List Entry) (e : Entry), besideOf d (l ++ r) ≤ besideOf d (l ++ e :: r) := fun l r e => by
    simp only [besideOf, List.countP_append, List.countP_cons]; omega
  induction r with
  | empty => exact Nat.zero_le _
  | next now _ x ih =>
    cases x with
    | payIn n _ _ room =>
      by_cases h : Entry.beside d (.waiting n) = true
      · have e : Entry.beside n = Entry.beside d := by
          simp only [Entry.beside, decide_eq_true_eq] at h
          funext x; cases x <;> simp only [Entry.beside, h.1, h.2]
        have room := (show besideOf n = besideOf d from funext fun l => by rw [besideOf, besideOf, e]) ▸ room
        unfold besideOf at room ⊢
        rw [List.countP_append, List.countP_cons_of_pos h, List.countP_nil]; omega
      · unfold besideOf at ih ⊢
        rw [List.countP_append, List.countP_cons_of_neg h, List.countP_nil]; exact ih
    | makeRoom l r o n there _ _ same _ =>
      rw [there] at ih
      by_cases h : n.batch = d.batch ∧ n.order.sell = d.order.sell <;>
        simp only [besideOf, List.countP_append, List.countP_cons, List.countP_nil, Entry.beside, same.1, same.2, decide_eq_true_eq, h, Bool.false_eq_true, ite_true, ite_false] at ih ⊢ <;> omega
    | resolve b c after os _ _ _ fills _ _ => exact Nat.le_trans (fills.fewer d) ih
    | settle l r _ _ _ _ there => exact Nat.le_trans (cut l r _) (there ▸ ih)
    | refund l r _ there _ => exact Nat.le_trans (cut l r _) (there ▸ ih)
    | refundPassed l r _ there => exact Nat.le_trans (cut l r _) (there ▸ ih)

/-- **There is room for whoever brings more.** Whatever strangers did in an open market, and however much they left there: until its batch closes a deposit that holds what its order may cost comes in, unless
as many as a batch takes wait on its side, each with as much or more. Whoever made room may leave at once. Every deposit still
waiting, including the new one, has an open refund step from its deadline. -/
theorem room_for_more {M : Market} {now : Nat} {s : State} {log : OpenHistory} (r : OpenRuns M s log) {d : Deposit} (early : now < M.closes d.batch) (backed : M.collateral d.order = some d.held)
    (brings : besideOf d s.entries < mostWaiting ∨ ∃ o, .waiting o ∈ s.entries ∧ Entry.beside d (.waiting o) = true ∧ o.each < d.each) :
    ∃ u, OpenStep M now s u ∧ OpenRuns M u ((now, s, u) :: log) ∧ .waiting d ∈ u.entries ∧
      (∀ a, u.port a = s.port a + own d a) ∧
      (∀ o, .waiting o ∈ u.entries → ∀ later, M.deadline o.batch ≤ later →
        ∃ l r, u.entries = l ++ .waiting o :: r ∧ OpenStep M later u ⟨l ++ r, fun a => u.port a - own o a⟩) ∧
      ∀ e ∈ s.entries, e ∈ u.entries ∨ ∃ o l r, e = .waiting o ∧ u.entries = l ++ .passed o :: r ∧
        OpenStep M now u ⟨l ++ r, fun a => u.port a - own o a⟩ := by
  have refund : ∀ (u : State) o, .waiting o ∈ u.entries → ∀ later, M.deadline o.batch ≤ later →
      ∃ l r, u.entries = l ++ .waiting o :: r ∧ OpenStep M later u ⟨l ++ r, fun a => u.port a - own o a⟩ := by
    intro u o waiting later over
    obtain ⟨l, r, there⟩ := List.append_of_mem waiting
    exact ⟨l, r, there, .refund u l r o there over⟩
  by_cases room : besideOf d s.entries < mostWaiting
  · have x := OpenStep.payIn s d early backed room
    exact ⟨_, x, .next now r x, List.mem_append_right _ List.mem_cons_self, fun _ => rfl, refund _, fun e he => .inl (List.mem_append_left _ he)⟩
  · obtain ⟨o, mem, same, more⟩ := brings.resolve_left room
    obtain ⟨l, r', there⟩ := List.append_of_mem mem
    have x := OpenStep.makeRoom s l r' o d there early backed (by simpa only [Entry.beside, decide_eq_true_eq] using same) more
    refine ⟨_, x, .next now r x, List.mem_append_right _ List.mem_cons_self, fun _ => rfl, refund _, fun e he => ?_⟩
    rw [there] at he
    rcases List.mem_append.1 he with he | he
    · exact .inl (List.mem_append_left _ (List.mem_append_left _ he))
    · rcases List.mem_cons.1 he with rfl | he
      · refine .inr ⟨o, l, r' ++ [.waiting d], rfl, List.append_assoc _ _ _, ?_⟩
        exact .refundPassed ⟨(l ++ .passed o :: r') ++ [.waiting d], _⟩ l (r' ++ [.waiting d]) o (List.append_assoc _ _ _)
      · exact .inl (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ he)))

/-- **A batch is resolved for everybody who waits for it.** -/
theorem resolved_waits_for_nobody {M : Market} {s : State} {log : OpenHistory} (r : OpenRuns M s log) {b : Nat} {p : Nat → Int} {after : List Entry}
    {os : List UnimodularOrder} {zs : List Nat} {gs : Nat → Nat} (fills : FillsAll M b p s.entries after os zs gs) : ∀ e ∈ after, ¬ e.waitsFor b :=
  fun e he => (fills.isOpen (passed_over_for_more_alone r) e he).2

/-- Sellers can have back any lots that they sold together, each some that it sold. -/
theorem FillsAll.give {M : Market} {b : Nat} {p : Nat → Int} {l m : List Entry} {os : List UnimodularOrder} {zs : List Nat} {gs : Nat → Nat}
    (h : FillsAll M b p l m os zs gs) : ∀ {want : Nat → Nat}, (∀ k, (want k : Int) ≤ soldOf M.K os zs k) →
      ∃ after, FillsAll M b p l after os zs want := by
  induction h with
  | nil =>
    intro want le
    have : want = fun _ => 0 := funext fun k => by have := le k; simp only [soldOf] at this; omega
    subst this; exact ⟨_, .nil⟩
  | keep e o _ ih => intro want le; obtain ⟨m, h⟩ := ih le; exact ⟨_, .keep e o h⟩
  | @fill l m os zs _ d x _ e k _ _ ih =>
    intro want le
    -- The first seller has what it can.
    let first : Nat → Nat := fun k => min (want k) (d.order.sold M.K x k).toNat
    have rest : ∀ k, ((want k - first k : Nat) : Int) ≤ soldOf M.K os zs k := fun k => by
      have h₁ := le k
      have h₂ := sold_nonneg d.order M.K x k
      have h₃ := (fills_sold ‹FillsAll M b p l m os zs _›.fills k).1
      simp only [soldOf, book_sold] at h₁
      simp only [first]; omega
    obtain ⟨m', h⟩ := ih rest
    have whole : (fun k => first k + (want k - first k)) = want := funext fun k => by simp only [first]; omega
    have all : FillsAll M b p _ _ _ _ (fun k => first k + (want k - first k)) :=
      .fill d x first e k (fun k => by have := sold_nonneg d.order M.K x k; simp only [first]; omega) h
    rw [whole] at all
    exact ⟨_, all⟩

theorem FillsAll.no_waiting {M : Market} {b : Nat} {p : Nat → Int} {l m : List Entry} {os : List UnimodularOrder} {zs : List Nat} {gs : Nat → Nat}
    (h : FillsAll M b p l m os zs gs) : ∀ e ∈ m, ¬ e.waitsFor b := by
  induction h with
  | nil => exact nofun
  | keep e other _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact other
    · exact ih x hx
  | fill _ _ _ _ _ _ _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact id
    · exact ih x hx

/-- **A batch that clears is resolved**, whatever is left over: with fills of everybody who waits and a certificate for them there is a step. -/
theorem a_cleared_batch_resolves {M : Market} {now : Nat} {s : State} {b : Nat} {c : WalrasianCert} {m : List Entry} {os : List UnimodularOrder}
    {gs : Nat → Nat} (closed : M.closes b ≤ now) (intime : now < M.deadline b) (fills : FillsAll M b c.prices s.entries m os c.alloc gs)
    (valid : CertValid M.K os (fun _ => 0) M.facility c) : ∃ (after : List Entry) (spare : Nat → Nat),
      FillsAll M b c.prices s.entries after os c.alloc spare ∧ (∀ k < M.K, spare k = c.disposal k - c.venueSets.toNat) ∧
      (∀ e ∈ after, ¬ e.waitsFor b) ∧ OpenStep M now s ⟨after, fun a => s.port a + cross M c spare a⟩ := by
  let want : Nat → Nat := fun k => if k < M.K then c.disposal k - c.venueSets.toNat else 0
  obtain ⟨after, h⟩ := fills.give (want := want) fun k => by
    simp only [want]
    split
    · rename_i hk; exact leftovers_find_their_sellers fills.fills valid hk
    · exact (fills_sold fills.fills k).1
  have left : ∀ k < M.K, want k = c.disposal k - c.venueSets.toNat := fun _ hk => ite_eq_left hk
  refine ⟨after, want, h, left, ?_, .resolve s b c after os want closed intime h valid left⟩
  exact h.no_waiting

/-- **Without a venue it moves nothing.** -/
theorem open_resolve_is_still {M : Market} {os : List UnimodularOrder} {c : WalrasianCert} (valid : CertValid M.K os (fun _ => 0) M.facility c)
    (alone : M.facility = none) {spare : Nat → Nat} (left : ∀ k < M.K, spare k = c.disposal k - c.venueSets.toNat) (a : Nat) :
    cross M c spare a = 0 := by
  have none : c.venueSets = 0 := by have := valid.facilityOk; rw [alone] at this; exact this
  exact no_venue_no_cross valid alone (fun k hk => by rw [left k hk, none]; rfl) a

/-- `noVenue` with a batch every hundred slots. -/
def hundreds : Market := { noVenue with closes := fun b => 100 * (b + 1), deadline := fun b => 100 * (b + 2) }

/-- An order for no lots, in the batch after. -/
def idle : Deposit := ⟨1, [(20, 0)], ⟨.singleGood 0, true, 3, 0⟩, 9⟩

/-- **A step that moves what a resolution would is not one.** The pair and its buyer wait for batch `0`, which has a certificate and the fills of both. In the same slot somebody pays in an order for no lots
of batch `1`: a step of the market that leaves the port what the resolution leaves it, with everybody of batch `0` still waiting. So a step and its port alone say nothing of the batch, and what
that step leaves is no fills of it. -/
#tooth tooth_a_step_that_resolves_nobody : ∃ (s x : State) (m : List Entry) (os : List UnimodularOrder) (gs spare : Nat → Nat),
    hundreds.closes 0 ≤ 100 ∧ 100 < hundreds.deadline 0 ∧ FillsAll hundreds 0 pairCert.prices s.entries m os pairCert.alloc gs ∧
    CertValid hundreds.K os (fun _ => 0) hundreds.facility pairCert ∧
    (∀ k < hundreds.K, spare k = pairCert.disposal k - pairCert.venueSets.toNat) ∧
    OpenStep hundreds 100 s ⟨x.entries, fun a => s.port a + cross hundreds pairCert spare a⟩ ∧
    (∃ e ∈ x.entries, e.waitsFor 0) ∧
    ∀ os' zs gs', ¬ FillsAll hundreds 0 pairCert.prices s.entries x.entries os' zs gs' := by
  let s : State := ⟨[.waiting pair, .waiting single], claims hundreds [.waiting pair, .waiting single]⟩
  let g : Nat → Nat := fun k => if k = 1 then 1 else 0
  have back : ∀ k, (g k : Int) ≤ pair.order.sold hundreds.K 1 k := fun k => by
    by_cases h : k = 1
    · subst h; decide
    · simp only [g, h, ite_false]; exact sold_nonneg _ _ _ _
  have fills : FillsAll hundreds 0 pairCert.prices s.entries [.filled pair 1 pairCert.prices g, .filled single 1 pairCert.prices fun _ => 0]
      [pair.order.book, single.order.book] pairCert.alloc fun k => g k + (0 + 0) :=
    .fill _ _ g rfl (by decide) back (.fill _ _ (fun _ => 0) rfl (by decide) (fun k => sold_nonneg _ _ _ k) .nil)
  have valid : CertValid hundreds.K [pair.order.book, single.order.book] (fun _ => 0) hundreds.facility pairCert := by
    refine ⟨by decide, by decide, by decide, rfl, ?_, by decide⟩
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩
  let spare : Nat → Nat := fun k => pairCert.disposal k - pairCert.venueSets.toNat
  have still : (fun a => s.port a + cross hundreds pairCert spare a) = fun a => s.port a + own idle a := funext fun a => by
    rw [open_resolve_is_still valid rfl (fun _ _ => rfl) a]
    simp [own, idle, amount]
  have there : Entry.waiting pair ∈ s.entries ++ [Entry.waiting idle] := List.mem_cons_self
  have waits : (Entry.waiting pair).waitsFor 0 := show pair.batch = 0 from rfl
  refine ⟨s, ⟨s.entries ++ [.waiting idle], s.port⟩, _, _, _, spare, by decide, by decide, fills, valid, fun _ _ => rfl, ?_, ⟨_, there, waits⟩,
    fun _ _ _ f => f.no_waiting _ there waits⟩
  rw [still]
  exact .payIn s idle (by decide) (by decide) (by decide)

/-! ## Deposits that come and orders that leave asset by asset -/

/-- The account while some deposits are half paid in and some filled orders half taken out: what there is of each is in `rest`. -/
structure Parted where
  entries : List Entry
  rest : List (Nat → Int)
  port : Nat → Int

def restOf (a : Nat) : List (Nat → Int) → Int
  | [] => 0
  | c :: l => c a + restOf a l

/-- `n` of `a`. -/
def only (a n : Nat) : Nat → Int := amount [(a, n)]

/-- `c` without its part of `a`. -/
def without (a : Nat) (c : Nat → Int) : Nat → Int := fun b => if b = a then 0 else c b

inductive PartStep (M : Market) (now : Nat) : Parted → Parted → Prop
  /-- A step of the market, which moves what it moves whatever else the port has. -/
  | act (s : Parted) (es : List Entry) (q : Nat → Int) (x : Step M now ⟨s.entries, claims M s.entries⟩ ⟨es, q⟩) :
      PartStep M now s ⟨es, s.rest, fun a => s.port a + (q a - claims M s.entries a)⟩
  /-- The first part of a deposit comes. -/
  | begin (s : Parted) (a n : Nat) : PartStep M now s ⟨s.entries, only a n :: s.rest, fun b => s.port b + only a n b⟩
  /-- Another part of it. -/
  | more (s : Parted) (l r : List (Nat → Int)) (c : Nat → Int) (a n : Nat) (there : s.rest = l ++ c :: r) :
      PartStep M now s ⟨s.entries, l ++ (fun b => c b + only a n b) :: r, fun b => s.port b + only a n b⟩
  /-- All of it is there, in time for its batch. -/
  | enter (s : Parted) (l r : List (Nat → Int)) (d : Deposit) (there : s.rest = l ++ own d :: r) (early : now < M.closes d.batch) :
      PartStep M now s ⟨s.entries ++ [.waiting d], l ++ r, s.port⟩
  /-- The first part of a filled order is asked for. -/
  | start (s : Parted) (l r : List Entry) (d : Deposit) (x : Nat) (p : Nat → Int) (g : Nat → Nat) (there : s.entries = l ++ .filled d x p g :: r) :
      PartStep M now s ⟨l ++ r, owed M d.order x p g :: s.rest, s.port⟩
  /-- The part that is of `a` leaves. -/
  | part (s : Parted) (l r : List (Nat → Int)) (c : Nat → Int) (a : Nat) (there : s.rest = l ++ c :: r) :
      PartStep M now s ⟨s.entries, l ++ without a c :: r, fun b => s.port b - if b = a then c a else 0⟩

inductive PartRuns (M : Market) : Parted → Prop
  | empty : PartRuns M ⟨[], [], fun _ => 0⟩
  | next {s t : Parted} (now : Nat) (r : PartRuns M s) (x : PartStep M now s t) : PartRuns M t

theorem restOf_append (a : Nat) : ∀ l m : List (Nat → Int), restOf a (l ++ m) = restOf a l + restOf a m
  | [], m => by simp [restOf]
  | c :: l, m => by simp only [List.cons_append, restOf, restOf_append a l m]; omega

theorem restOf_nonneg (a : Nat) : ∀ {l : List (Nat → Int)}, (∀ c ∈ l, 0 ≤ c a) → 0 ≤ restOf a l
  | [], _ => Int.le_refl 0
  | c :: l, h => by
    have := h c List.mem_cons_self
    have := restOf_nonneg a fun x hx => h x (List.mem_cons_of_mem c hx)
    simp only [restOf]; omega

structure Parted.Sound (M : Market) (s : Parted) : Prop where
  good : ∀ e ∈ s.entries, e.Good M
  pos : ∀ c ∈ s.rest, ∀ a, 0 ≤ c a
  covered : ∀ a, s.port a = claims M s.entries a + restOf a s.rest

theorem PartStep.sound {M : Market} {now : Nat} {s t : Parted} (h : PartStep M now s t) (g : s.Sound M) : t.Sound M := by
  cases h with
  | begin a n =>
    refine ⟨g.good, fun c hc => ?_, fun b => ?_⟩
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact fun b => amount_nonneg b _
      · exact g.pos c hc
    · have := g.covered b; simp only [restOf]; omega
  | more l r c a n there =>
    have inside : ∀ x ∈ l ++ r, x ∈ s.rest := fun x hx => there ▸
      (List.mem_append.1 hx).elim (List.mem_append_left _) fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h)
    refine ⟨g.good, fun x hx b => ?_, fun b => ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact g.pos x (inside x (List.mem_append_left _ hx)) b
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact Int.add_nonneg (g.pos c (there ▸ List.mem_append_right _ List.mem_cons_self) b) (amount_nonneg b _)
        · exact g.pos x (inside x (List.mem_append_right _ hx)) b
    · have := g.covered b
      rw [there, restOf_append] at this
      simp only [restOf] at this
      simp only [restOf_append, restOf]; omega
  | enter l r d there _ =>
    refine ⟨fun e he => ?_, fun x hx => g.pos x (there ▸ (List.mem_append.1 hx).elim (List.mem_append_left _) fun h =>
      List.mem_append_right _ (List.mem_cons_of_mem _ h)), fun b => ?_⟩
    · rcases List.mem_append.1 he with he | he
      · exact g.good e he
      · rw [List.mem_singleton.1 he]; trivial
    · have := g.covered b
      rw [there, restOf_append] at this
      simp only [restOf] at this
      simp only [claims_append, claims, Entry.claim, restOf_append]; omega
  | act es q x =>
    have k := x.sound ⟨g.good, fun _ => rfl⟩
    exact ⟨k.good, g.pos, fun a => by have := k.covered a; have := g.covered a; simp only at *; omega⟩
  | start l r d x p y there =>
    have inside : ∀ e ∈ l ++ r, e ∈ s.entries := fun e he => there ▸
      (List.mem_append.1 he).elim (List.mem_append_left _) fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h)
    refine ⟨fun e he => g.good e (inside e he), fun c hc => ?_, fun a => ?_⟩
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact fun a => owed_nonneg (g.good (.filled d x p y) (there ▸ List.mem_append_right _ List.mem_cons_self)) a
      · exact g.pos c hc
    · have := g.covered a
      rw [there, claims_append] at this
      simp only [claims, Entry.claim] at this
      simp only [claims_append, restOf]; omega
  | part l r c a there =>
    have inside : ∀ x ∈ l ++ r, x ∈ s.rest := fun x hx => there ▸
      (List.mem_append.1 hx).elim (List.mem_append_left _) fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h)
    refine ⟨g.good, fun x hx b => ?_, fun b => ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact g.pos x (inside x (List.mem_append_left _ hx)) b
      · rcases List.mem_cons.1 hx with rfl | hx
        · have := g.pos c (there ▸ List.mem_append_right _ List.mem_cons_self) b
          simp only [without]; split <;> omega
        · exact g.pos x (inside x (List.mem_append_right _ hx)) b
    · have := g.covered b
      rw [there, restOf_append] at this
      simp only [restOf] at this
      simp only [restOf_append, restOf, without]
      by_cases e : b = a
      · subst e; simp only [ite_true]; omega
      · simp only [e, ite_false]; omega

/-- **What comes and leaves asset by asset leaves the port whole for everybody else**: it is what the deposits may take out, what has come of those half
paid in and what is left of those half taken out, so any part can be paid, whatever others did before. -/
theorem parts_are_backed {M : Market} {s : Parted} (r : PartRuns M s) (a : Nat) :
    s.port a = claims M s.entries a + restOf a s.rest ∧ ∀ c ∈ s.rest, 0 ≤ c a ∧ c a ≤ s.port a := by
  have g : s.Sound M := by
    induction r with
    | empty => exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ => rfl⟩
    | next now _ x ih => exact x.sound ih
  refine ⟨g.covered a, fun c hc => ?_⟩
  obtain ⟨l, r, there⟩ := List.append_of_mem hc
  have hl := restOf_nonneg a (l := l) fun x hx => g.pos x (there ▸ List.mem_append_left _ hx) a
  have hr := restOf_nonneg a (l := r) fun x hx => g.pos x (there ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx)) a
  have he := claims_nonneg (M := M) a g.good
  have k := g.covered a
  rw [there, restOf_append] at k
  simp only [restOf] at k
  exact ⟨g.pos c hc a, by omega⟩

/-- **A part leaves once**: what is left has none of it. -/
theorem tooth_part_twice (a : Nat) (c : Nat → Int) : without a c a = 0 ∧ (without a (without a c)) = without a c := by
  refine ⟨by simp [without], funext fun b => ?_⟩
  simp only [without]; split <;> rfl

/-! ## Runs -/

/-- **A bundle comes in two parts**, and waits with both. -/
theorem bundle_enters_in_parts : ∃ a b s : Parted,
    PartStep noVenue 1 ⟨[], [], fun _ => 0⟩ a ∧ a.entries = [] ∧ a.rest = [only 20 10] ∧ (a.port 20, a.port 21) = (10, 0) ∧
    PartStep noVenue 2 a b ∧ b.entries = [] ∧ b.rest = [own pair] ∧ (b.port 20, b.port 21) = (10, 10) ∧
    PartStep noVenue 3 b s ∧ s.port = b.port ∧ PartRuns noVenue s ∧ s.entries = [.waiting pair] ∧ s.rest = [] ∧ (s.port 20, s.port 21) = (10, 10) := by
  have whole : (fun b => only 20 10 b + only 21 10 b) = own pair := funext fun b => by simp only [only, own, pair, amount]; omega
  have x := PartStep.begin (M := noVenue) (now := 1) ⟨[], [], fun _ => 0⟩ 20 10
  have y := PartStep.more (M := noVenue) (now := 2) ⟨[], [only 20 10], fun b => 0 + only 20 10 b⟩ [] [] (only 20 10) 21 10 rfl
  have z := PartStep.enter (M := noVenue) (now := 3)
    ⟨[], [fun b => only 20 10 b + only 21 10 b], fun b => 0 + only 20 10 b + only 21 10 b⟩ [] [] pair (by rw [whole]; rfl) (by decide)
  exact ⟨_, _, _, x, rfl, rfl, by decide, y, rfl, congrArg (fun c => [c]) whole, by decide, z, rfl,
    .next 3 (.next 2 (.next 1 .empty x) y) z, rfl, rfl, by decide⟩

/-- The market `0` has money and each good `20 + k` a store `1 + k`: what `both` and `first` pay in, spread so, is the port. -/
theorem two_stores_run : ∃ s h, Spread twoGoods [0, 1, 2] s h ∧ (h 0 10, h 1 20, h 2 21) = (20, 5, 0) := by
  have one : Takes twoGoods [0, 1, 2] 1 [⟨0, 10, 20⟩] .empty _ (fun _ _ => 0) (fun k a => 0 + movedAt k a [⟨0, 10, 20⟩]) :=
    ⟨.payIn .empty both (by decide), by decide, fun a => by simp only [moved, State.empty, own, both, amount]; omega, fun _ _ => rfl,
      fun k _ a => by simp only [movedAt]; split <;> omega⟩
  refine ⟨_, _, .next 1 [⟨1, 20, 5⟩] (.next 1 _ .empty one) ⟨.payIn _ first (by decide), by decide, fun a => ?_, fun _ _ => rfl, fun k _ a => ?_⟩, by decide⟩
  · simp only [moved, own, first, amount]; omega
  · simp only [movedAt]; repeat' split
    all_goals omega

/-- **A store does not pay by itself.** Beside a step that moves nothing of the good, a leg of its store is refused. -/
theorem tooth_store_alone {M : Market} {accts : List Nat} {now : Nat} {s t : State} {h h' : Held} {k a : Nat} {n : Int} (still : t.port a = s.port a)
    (ne : n ≠ 0) : ¬ Takes M accts now [⟨k, a, n⟩] s t h h' := fun x => by
  have := x.settled a
  simp only [moved, ite_true] at this; omega

#assert_std_axioms total_add total_one total_zero total_moved total_congr Spread.runs FillsAll.fills FillsAll.isOpen FillsAll.fewer FillsAll.give
  restOf_append restOf_nonneg PartStep.sound
#assert_std_axioms stores_are_the_port stores_hold_the_claims OpenStep.step passed_over_for_more_alone never_more_than_most room_for_more resolved_waits_for_nobody two_stores_run
  replacement_steps Entry.Open.cons tooth_unrecorded_replacement tooth_replacement_refund FillsAll.no_waiting tooth_a_step_that_resolves_nobody tooth_store_alone a_cleared_batch_resolves open_resolve_is_still parts_are_backed bundle_enters_in_parts tooth_part_twice

end PanZk.Zkvm.SolanaSquared.BasketMarket
