-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.WindOut
import PanZk.Zkvm.SolanaSquaredBook.Pays

/-!
# The boundary between a ledger and the one above it

What crosses is a `Crossing`, either way: `n` lamports for `to`, of a kind, with the digest of what comes along. A ledger's entries wait in a
queue above it, and its batches take them in order; its exits are claimed above. This file is that queue with a clock (`Port`): an entry has
the slot it was made in, and **no batch settles that leaves behind an entry older than the window** (`Acts.settle`, `bridge.rs`'s `settle`).

* `taken_or_returned`: from `window + lease + wind` slots after it was made, an entry has been taken in by a batch, or was given back, or
  whoever asks has it back at once, by two instructions that ask nobody. The sender can add that slot up when it sends. The rule on batches is one
  comparison: the slots of a queue only grow, so the oldest entry left behind speaks for all.
* `port_solvent`, `port_once`: what the port holds is what waits, what is owed and what the ledger below holds; nothing is paid or
  given back twice, and nothing both.
* `calls_answered` (`Pays.lean`): an entry that is a call, once taken, ran in that batch as the message its sender signed, or went back in it.
* `read_true`, `ran_true`: a path under the settled root says what an account is, and that a message ran.
* `below_is_a_port`: **an instance below a ledger has the same boundary as the ledger below Solana, with nothing left waiting.** There the
  transaction that makes the entries is the one that settles the batch that takes them and pays its exits, so the queue is empty before and
  after, and the window, the claims and the wind-out have nothing to do. The two are not made one mechanism, because the wait is
  what costs: a queue above is needed where the ledger below cannot answer in the same transaction, and is a loss where it can. The entry,
  the exit and their digests are the same at both, so a message may itself carry an entry for an instance further down.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {M : Type} {N : Native M} {vault : Dg}

/-- A vault, the slot each of its entries was made in, and how many slots an entry may wait while batches settle. -/
structure Port where
  v : Vault
  sent : List Nat
  window : Nat

/-- One instruction in slot `now`, with whom it pays. -/
inductive Acts (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (now : Nat) : Port → List (Dg × Nat) → Port → Prop where
  | send (p : Port) (back : Dg) (n : Nat) (live : p.v.frozen = false) :
      Acts H Q N vault now p [] ⟨{ p.v with deposits := p.v.deposits ++ [(back, n)], lamports := p.v.lamports + n }, p.sent ++ [now], p.window⟩
  | settle (p : Port) (inbox' : Nat) (es : List (Dg × Nat)) (root' : Dg) (live : p.v.frozen = false) (on : p.v.inbox ≤ inbox')
      (recorded : inbox' ≤ p.v.deposits.length) (covered : amt (p.v.exits ++ es) ≤ amt (p.v.deposits.take inbox'))
      (timely : ∀ t, p.sent[inbox']? = some t → now ≤ t + p.window) :
      Acts H Q N vault now p [] ⟨{ p.v with inbox := inbox', exits := p.v.exits ++ es, root := root', settledAt := now }, p.sent, p.window⟩
  /-- A claim, a freeze, a reclaim or an escape. -/
  | rest (p : Port) (ps : List (Dg × Nat)) (v' : Vault) (m : Moves H Q N vault now p.v ps v') (deposits : v'.deposits = p.v.deposits)
      (inbox : v'.inbox = p.v.inbox) (settled : v'.settledAt = p.v.settledAt) : Acts H Q N vault now p ps ⟨v', p.sent, p.window⟩

/-- A port some instructions led to, the last of them in slot `clock`. -/
inductive Since (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) : Nat → Port → Prop where
  | opened (root : Dg) (now lease wind window : Nat) : Since H Q N vault now ⟨⟨[], 0, [], root, now, lease, wind, false, [], [], [], [], 0⟩, [], window⟩
  | then_ {clock : Nat} {p p' : Port} {ps : List (Dg × Nat)} (now : Nat) (on : clock ≤ now) (h : Since H Q N vault clock p)
      (m : Acts H Q N vault now p ps p') : Since H Q N vault now p'

/-- **The vault inside is `WindOut`'s**: what is proved of it there holds of a port. -/
theorem port_reached {clock : Nat} {p : Port} (h : Since H Q N vault clock p) : Reached H Q N vault p.v := by
  induction h with
  | opened root now lease wind => exact .opened root now lease wind
  | then_ now _ _ m ih =>
    cases m with
    | send back n live => exact .then_ now ih (.deposit _ back n live)
    | settle inbox' es root' live on recorded covered => exact .then_ now ih (.settle _ inbox' es root' live on recorded covered)
    | rest ps v' m => exact .then_ now ih m

/-- What every instruction keeps of the slots. -/
structure Timed (clock : Nat) (p : Port) : Prop where
  all : p.sent.length = p.v.deposits.length
  grow : p.sent.Pairwise (· ≤ ·)
  past : ∀ t ∈ p.sent, t ≤ clock
  settled : p.v.settledAt ≤ clock
  /-- The last batch left nothing behind that was over its time then. -/
  waits : ∀ i t, p.v.inbox ≤ i → p.sent[i]? = some t → p.v.settledAt ≤ t + p.window

theorem since_timed {clock : Nat} {p : Port} (h : Since H Q N vault clock p) : Timed clock p := by
  induction h with
  | opened root now lease wind window => exact ⟨rfl, .nil, by simp, Nat.le_refl _, by simp⟩
  | @then_ clock p p' ps now on _ m k =>
    cases m with
    | send back n live =>
      refine ⟨by simp [k.all], ?_, ?_, Nat.le_trans k.settled on, fun i t hi ht => ?_⟩
      · exact List.pairwise_append.2 ⟨k.grow, by simp, fun a ha b hb => by
          rw [List.mem_singleton.1 hb]; exact Nat.le_trans (k.past a ha) on⟩
      · intro t ht
        rcases List.mem_append.1 ht with ht | ht
        · exact Nat.le_trans (k.past t ht) on
        · rw [List.mem_singleton.1 ht]; exact Nat.le_refl _
      · by_cases q : i < p.sent.length
        · rw [List.getElem?_append_left q] at ht; exact k.waits i t hi ht
        · rw [List.getElem?_append_right (by omega)] at ht
          have := List.mem_of_getElem? ht
          rw [List.mem_singleton.1 this]
          have := k.settled
          show p.v.settledAt ≤ now + p.window
          omega
    | settle inbox' es root' live le recorded covered timely =>
      refine ⟨k.all, k.grow, fun t ht => Nat.le_trans (k.past t ht) on, Nat.le_refl _, fun i t hi ht => ?_⟩
      -- The oldest one left behind is no older than this one.
      obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.1 ht
      have lj : inbox' < p.sent.length := Nat.lt_of_le_of_lt hi li
      have first := timely _ (List.getElem?_eq_getElem lj)
      have : p.sent[inbox'] ≤ t := by
        rcases Nat.lt_or_eq_of_le hi with q | q
        · rw [← ei]; exact List.pairwise_iff_getElem.1 k.grow _ _ lj li q
        · subst q; rw [← ei]; exact Nat.le_refl _
      show now ≤ t + p.window
      omega
    | rest ps v' m d i s =>
      refine ⟨by rw [d]; exact k.all, k.grow, fun t ht => Nat.le_trans (k.past t ht) on, by rw [s]; exact Nat.le_trans k.settled on, ?_⟩
      show ∀ i t, v'.inbox ≤ i → p.sent[i]? = some t → v'.settledAt ≤ t + p.window
      rw [i, s]; exact k.waits

/-- **An entry is taken or returned by a slot its sender can compute**, whatever the operator and the committee do. The entry number `i` was made
in slot `t`. Once `window + lease + wind` slots are over, a batch has taken it in; or it was given back; or it can be given back now: the vault is
frozen, or anybody freezes it, and then it pays the entry to whom it names. -/
theorem taken_or_returned {clock : Nat} {p : Port} (h : Since H Q N vault clock p) {i t n now : Nat} {back : Dg} (at_ : p.sent[i]? = some t)
    (is : p.v.deposits[i]? = some (back, n)) (over : t + p.window + p.v.lease + p.v.wind < now) :
    i < p.v.inbox ∨ i ∈ p.v.reclaimed ∨
      ∃ v, (p.v.frozen = true ∧ v = p.v ∨ Moves H Q N vault now p.v [] v) ∧ ∃ v', Moves H Q N vault now v [(back, n)] v' := by
  by_cases taken : i < p.v.inbox
  · exact .inl taken
  by_cases gone_ : i ∈ p.v.reclaimed
  · exact .inr (.inl gone_)
  refine .inr (.inr ?_)
  have k := reached_kept (port_reached h)
  have un : p.v.inbox ≤ i := by omega
  have rich : n ≤ p.v.lamports := by
    have a := still_ge gone_ p.v.untaken p.v.inbox un (by
      rw [Vault.untaken, List.getElem?_drop, show p.v.inbox + (i - p.v.inbox) = i by omega]; exact is)
    have b := gone_still p.v.untaken p.v.inbox p.v.reclaimed
    have c := gone_still p.v.exits 0 p.v.claimed
    have d := amt_take_drop p.v.deposits p.v.inbox
    have s := k.sum
    have e := k.covered
    unfold Vault.untaken Vault.taken at *
    omega
  by_cases f : p.v.frozen = true
  · exact ⟨p.v, .inl ⟨f, rfl⟩, _, .reclaim _ i back n f un is gone_ rich⟩
  · have late := (since_timed h).waits i t un at_
    exact ⟨{ p.v with frozen := true }, .inr (.windOut _ (by simpa using f) (by omega)), _,
      .reclaim { p.v with frozen := true } i back n rfl un is gone_ rich⟩

/-- **Every lamport of a port is accounted for**: it holds what waits in the queue, what settled exits have still to be paid, and what the
ledger below has. -/
theorem port_solvent {clock : Nat} {p : Port} (h : Since H Q N vault clock p) :
    p.v.lamports = still p.v.untaken p.v.inbox p.v.reclaimed + still p.v.exits 0 p.v.claimed + (p.v.taken - amt p.v.exits - p.v.left) ∧
      amt p.v.exits + p.v.left ≤ p.v.taken := by
  have k := reached_kept (port_reached h)
  have b := gone_still p.v.untaken p.v.inbox p.v.reclaimed
  have c := gone_still p.v.exits 0 p.v.claimed
  have d := amt_take_drop p.v.deposits p.v.inbox
  have s := k.sum
  have e := k.covered
  refine ⟨?_, e⟩
  unfold Vault.untaken Vault.taken at *
  omega

/-- **At most once**: no exit is paid, and so no call made, twice; no entry goes back twice, and none that a batch took. -/
theorem port_once {clock : Nat} {p : Port} (h : Since H Q N vault clock p) :
    p.v.claimed.Nodup ∧ p.v.reclaimed.Nodup ∧ ∀ i ∈ p.v.reclaimed, p.v.inbox ≤ i := windout_no_double_claim (port_reached h)

/-! ## The rule on batches is needed -/

/-- A batch that may leave anything behind: `settle` without `timely`. -/
def SettlesAnyway (now : Nat) (p p' : Port) : Prop :=
  ∃ root', p' = ⟨{ p.v with root := root', settledAt := now }, p.sent, p.window⟩

/-- **Without it an operator that goes on settling keeps an entry for ever**: whatever the slot, it is not taken in and the vault cannot be frozen. -/
#tooth tooth_an_entry_left_behind : ∀ (now lease wind window n : Nat) (back root : Dg),
    let p : Port := ⟨⟨[(back, n)], 0, [], root, 0, lease, wind, false, [], [], [], [], n⟩, [0], window⟩
    ∃ p', SettlesAnyway now p p' ∧ p'.v.inbox = 0 ∧ ∀ v', Moves H Q N vault (now + lease + wind) p'.v [] v' → v'.frozen = false := by
  intro now lease wind window n back root p
  refine ⟨⟨{ p.v with root := root, settledAt := now }, p.sent, p.window⟩, ⟨root, rfl⟩, rfl, fun v' m => ?_⟩
  generalize e : ([] : List (Dg × Nat)) = ps at m
  cases m with
  | deposit _ _ live | settle _ _ _ live => exact live
  | windOut live late => simp only [p] at late; exact absurd late (Nat.lt_irrefl _)
  | claim | reclaim | escape | leave => cases e

/-! ## Reading below -/

/-- **A read is true of the settled state it names.** A record shown by a path under the root is the account of the ledger with that root, at the
address it begins with. -/
theorem read_true {root : Dg} {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : root = rootOf H s) (b : Backed s) {i : Nat} {R : List Dg}
    (h : Opens H Q root i R) : Broken H Q ∨ ∃ e ∈ s.accounts, slot e.1 = i ∧ enc e.1 e.2 = R := by
  by_cases nb : Broken H Q
  · exact .inl nb
  -- `opens_account` of a vault that has this root, and as much as the ledger does.
  let n := (net s.vault native).toNat
  have pos : 0 ≤ net s.vault native := by
    rw [← b]
    unfold supply
    have := lamports_held g.ledger.accounts
    simp only [ite_true]; omega
  let v : Vault := ⟨[(Dg.zero, n)], 1, [], root, 0, 0, 0, false, [], [], [], [], n⟩
  exact .inr (opens_account nb (v := v) ⟨g, w, ri, e, b, by simp [v, n, Vault.taken, amt, Int.toNat_of_nonneg pos]⟩ h)
where
  lamports_held {l : Ledger} (g : ∀ e ∈ l, GoodAcc e.2) : 0 ≤ net (SolanaSquared.held l) native := by
    induction l with
    | nil => exact Int.le_refl _
    | cons x l ih =>
      show 0 ≤ net (x.2.holds ++ SolanaSquared.held l) native
      rw [net_append]
      have := lamports_nonneg (g x List.mem_cons_self)
      have := ih fun e m => g e (List.mem_cons_of_mem _ m)
      omega

/-- The transaction `tx` is among those done of the ledger with the root `root`. -/
def DoneUnder (H : Comp) (Q : Asked) (root tx : Dg) : Prop :=
  ∃ acc done reg x y : Dg, (∃ sibs : List Dg, sibs.length = depth ∧ Path H Q sibs (slotOf tx) tx done) ∧
    ChainIn H Q Dg.zero [acc, done, x] ∧ ChainIn H Q Dg.zero [chain H [acc, done, x], reg, y] ∧ root = chain H [chain H [acc, done, x], reg, y]

/-- **The outcome of a call can be read**: a transaction of the message with the salt `m`, shown under the settled root, was done. With
`no_replay` it was done once. -/
theorem ran_true {root m pay tx : Dg} {ks : List Dg} {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : root = rootOf H s)
    (is : tx = chain H (H m pay :: ks)) (hq : ChainIn H Q Dg.zero (H m pay :: ks)) (h : DoneUnder H Q root tx) : Broken H Q ∨ wide tx ∈ s.done := by
  by_cases nb : Broken H Q
  · exact .inl nb
  obtain ⟨acc, done, reg, x, y, ⟨sibs, hl, p⟩, h₁, h₂, er⟩ := h
  have e' : chain H [chain H [acc, done, x], reg, y] = chain H [nar (header (commit H) s).accountTreeRoot, treeRoot H depth (setLeaf s.registry),
      ⟨vaultW s.vault, w64 s.slot, w64 s.bondPool, 0#64⟩] := by
    rw [← er, e]; simp only [rootOf, headerRoot, header, commit, nar_wide]
  have t := (List.cons.inj (chain_eq nb h₂ ri.2 e')).1
  simp only [header, commit, nar_wide] at t
  have a := (List.cons.inj (List.cons.inj (chain_eq nb h₁ ri.1 t)).2).1
  exact .inr (set_mem nb (fun y m => (g.done.all y m).1) w.done a (by rw [is]; exact chain_ne_zero nb hq (by simp)) ⟨sibs, hl, p, p⟩)

/-! ## The instance below -/

/-- Nothing waits: every entry is taken, every exit paid, and nothing was given back or escaped. -/
structure Quiet (p : Port) : Prop where
  live : p.v.frozen = false
  taken : p.v.inbox = p.v.deposits.length
  paid : ∀ i, i ∈ p.v.claimed ↔ i < p.v.exits.length

/-- From one port to another by instructions of one slot, and whom they pay in all. -/
inductive AtOnce (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (now : Nat) : Port → List (Dg × Nat) → Port → Prop where
  | none_ (p : Port) : AtOnce H Q N vault now p [] p
  | one {a b c : Port} {ps qs : List (Dg × Nat)} (m : Acts H Q N vault now a ps b) (h : AtOnce H Q N vault now b qs c) : AtOnce H Q N vault now a (ps ++ qs) c

theorem AtOnce.trans {now : Nat} {a b c : Port} {ps qs : List (Dg × Nat)} (h : AtOnce H Q N vault now a ps b) (h' : AtOnce H Q N vault now b qs c) :
    AtOnce H Q N vault now a (ps ++ qs) c := by
  induction h with
  | none_ => exact h'
  | one m _ ih => rw [List.append_assoc]; exact .one m (ih h')

theorem sends (now : Nat) : ∀ (ds : List (Dg × Nat)) (p : Port), p.v.frozen = false → AtOnce H Q N vault now p []
    ⟨{ p.v with deposits := p.v.deposits ++ ds, lamports := p.v.lamports + amt ds }, p.sent ++ ds.map fun _ => now, p.window⟩
  | [], p, _ => by simpa [amt] using AtOnce.none_ p
  | (back, n) :: ds, p, live => by
    have := AtOnce.one (.send p back n live) (sends now ds ⟨_, p.sent ++ [now], p.window⟩ live)
    simpa [amt, Nat.add_assoc] using this

theorem claims (now : Nat) : ∀ (es pre : List (Dg × Nat)) (p : Port), p.v.exits = pre ++ es → (∀ i, i ∈ p.v.claimed ↔ i < pre.length) →
    amt es ≤ p.v.lamports → ∃ c, (∀ i, i ∈ c ↔ i < p.v.exits.length) ∧
      AtOnce H Q N vault now p es ⟨{ p.v with claimed := c, lamports := p.v.lamports - amt es }, p.sent, p.window⟩
  | [], pre, p, e, c, _ => ⟨p.v.claimed, by simpa [e] using c, by simpa [amt] using AtOnce.none_ p⟩
  | (to, n) :: es, pre, p, e, c, le => by
    have split_ : amt ((to, n) :: es) = n + amt es := by simp [amt]
    rw [split_] at le ⊢
    have is : p.v.exits[pre.length]? = some (to, n) := by rw [e]; simp
    let p₁ : Port := ⟨{ p.v with claimed := pre.length :: p.v.claimed, lamports := p.v.lamports - n }, p.sent, p.window⟩
    have m : Acts H Q N vault now p [(to, n)] p₁ :=
      .rest p _ _ (.claim p.v pre.length to n is (fun q => Nat.lt_irrefl _ ((c _).1 q)) (by omega)) rfl rfl rfl
    obtain ⟨c', hc, h⟩ := claims now es (pre ++ [(to, n)]) p₁ (by simp [p₁, e])
      (fun i => by simp only [p₁, List.mem_cons, c, List.length_append, List.length_singleton]; omega) (by show amt es ≤ p.v.lamports - n; omega)
    refine ⟨c', hc, ?_⟩
    have := AtOnce.one m h
    simp only [p₁, Nat.sub_sub] at this
    exact this

/-- **An instance settled inside a transaction of its parent is a port with nothing waiting.** The parent's transaction gives it the entries `ds`
and the batch it settles there takes them all and pays `es`; the parent's leg moves the difference and is refused when the account would go
below nothing (`leg`, `solvent`). In the port's terms that is some sends, one settlement and the claims, all in one slot, from a quiet port to a
quiet one: there is no time at which an entry can be late, whatever the window. -/
theorem below_is_a_port {clock now : Nat} {p : Port} (h : Since H Q N vault clock p) (q : Quiet p) (ds es : List (Dg × Nat)) (root' : Dg)
    (enough : amt es ≤ p.v.lamports + amt ds) :
    ∃ p', AtOnce H Q N vault now p es p' ∧ Quiet p' ∧ p'.v.lamports = p.v.lamports + amt ds - amt es ∧ p'.v.root = root' := by
  have k := reached_kept (port_reached h)
  obtain ⟨r, x⟩ := k.live q.live
  have all : gone p.v.exits 0 p.v.claimed = amt p.v.exits := by
    have a := gone_still p.v.exits 0 p.v.claimed
    have : ∀ (l : List (Dg × Nat)) (i : Nat), (∀ j, i ≤ j → j < i + l.length → j ∈ p.v.claimed) → still l i p.v.claimed = 0 := by
      intro l
      induction l with
      | nil => intros; rfl
      | cons e l ih =>
        intro i hj
        simp only [still, hj i (Nat.le_refl _) (by simp), ite_true, ih (i + 1) fun j a b => hj j (by omega) (by simp only [List.length_cons]; omega)]
    rw [this p.v.exits 0 fun j _ b => (q.paid j).2 (by omega)] at a; exact a
  have sum := k.sum
  simp only [Vault.untaken, q.taken, List.drop_length, gone, Vault.left, x, List.map_nil, List.sum_nil, all] at sum
  let a : Port := ⟨{ p.v with deposits := p.v.deposits ++ ds, lamports := p.v.lamports + amt ds }, p.sent ++ ds.map fun _ => now, p.window⟩
  have len := (since_timed h).all
  let b : Port := ⟨{ a.v with inbox := a.v.deposits.length, exits := a.v.exits ++ es, root := root', settledAt := now }, a.sent, a.window⟩
  have s : Acts H Q N vault now a [] b := .settle a a.v.deposits.length es root' q.live
    (by show p.v.inbox ≤ (p.v.deposits ++ ds).length; rw [q.taken, List.length_append]; omega) (Nat.le_refl _)
    (by rw [List.take_length]; show amt (p.v.exits ++ es) ≤ amt (p.v.deposits ++ ds); rw [amt_append, amt_append]; omega)
    (fun t ht => by
      have : (p.sent ++ ds.map fun _ => now)[(p.v.deposits ++ ds).length]? = none := by simp [len]
      exact absurd (this.symm.trans ht) (by simp))
  obtain ⟨c, hc, claimed⟩ := claims (H := H) (Q := Q) (N := N) (vault := vault) now es p.v.exits b rfl q.paid enough
  exact ⟨_, (sends now ds p q.live).trans (.one s claimed), ⟨q.live, rfl, hc⟩, rfl, rfl⟩

#assert_std_axioms port_reached since_timed taken_or_returned port_solvent port_once tooth_an_entry_left_behind read_true ran_true below_is_a_port

end PanZk.Zkvm.SolanaSquared.Book
