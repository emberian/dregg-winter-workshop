-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredL2

/-!
# What anybody can do to the ledger, seen from one address

`apply` (`SolanaSquaredL2`) is the kernel: its `Action`s are all that a batch can do, whoever makes it. This file says what a run of them is to those who have accounts: what each step may do to the
balances (`Ideal`). That is an invariant of the steps of `apply`. `Ideal` has no transition function of its own that `apply` would be shown to follow.

* `nobody_else_debits`: an action takes something from an address only when whoever has the address agreed to that action (`Agreed`): a proof under the account's own key that names this
  transaction, or, for a Solana account, the evidence of a run that wrote it.
* `an_address_names_its_key`: the key that an account of a key has now came by consents, one after another, from the key that its address is the hash of (`Homed`). So what is paid to an address is
  for whoever can be shown to have it, whatever anybody did before or after.
* `payments_arrive`: what is sent to an address from above is there afterwards, and nobody else has less or more.
* `every_run_is_ideal`: **any actions, by anybody, in any order**: a run of `Ideal`, in which only who agreed is debited, and of each asset nothing is made or lost but by what crosses.

**`Agreed.program` is not the word of who holds the account.** It says that a run of Solana's programs was shown, and wrote it. `SolanaSquaredTop.settled_batch_is_the_runtimes` has such a write as one that
`Svm.bpfExecute` made. Of a message whose signatures L1 checked, a wallet's debit has its key's signature (`SolanaLift.SolanaSquared.Whole.a_debit_is_signed`). Of a message that an entry of the queue ordered,
the vault asked the signers when it was posted, and no theorem says so yet.
-/

namespace PanZk.Zkvm.SolanaSquared

set_option autoImplicit false

variable {P : Type}

/-! ## Balances -/

/-- What is at the address `k`, of each asset. -/
def L2State.at_ (s : L2State) (k : Key) (a : Asset) : Int := net (heldBy (get k s.accounts)) a

/-- **Who has `k` agreed to the action**, in the state before it. -/
inductive Agreed (cfg : Config) (be : Backend P) (s : L2State) (k : Key) : Action P → Prop where
  /-- A proof under the key that the account has, about this transaction, this account and this slot, and what the transaction takes of it. -/
  | leg (e : Exec P) (v : VkAccount) (g : Leg P) (has : get k s.accounts = some (.vk v)) (mem : g ∈ e.legs) (key : g.key = k)
      (ok : be.leg v.vk (v.states e.tx s.slot g) g.proof = true) : Agreed cfg be s k (.exec e)
  /-- A run of Solana's programs, shown, that wrote the account. It is no account of a key. -/
  | program (e : Exec P) (none_ : ∀ v, get k s.accounts ≠ some (.vk v)) (mem : k ∈ e.writes.map (·.1)) (shown : evidenceOk be (statementOf s e) e.evidence = true)
      (turn : inTurn cfg s e.tx e.evidence = true) : Agreed cfg be s k (.exec e)

theorem updated_leg {be : Backend P} {tx : Digest} {slot : Nat} {k : Key} {v w : VkAccount} (u : Updated be tx slot k v w) : w = v ∨
    ∃ g : Leg P, g.key = k ∧ be.leg v.vk (v.states tx slot g) g.proof = true := by
  cases u with
  | same => exact .inl rfl
  | leg g key ok => exact .inr ⟨g, key, ok⟩

/-- The first leg of the account at `k`, if anything is another after the legs. -/
theorem legAll_first {cfg : Config} {be : Backend P} {tx : Digest} {slot : Nat} {k : Key} : ∀ (gs : List (Leg P)) {l l' : Ledger} {v : VkAccount}, legAllCfg cfg be tx slot l gs = some l' →
    get k l = some (.vk v) → get k l' = get k l ∨ ∃ g ∈ gs, g.key = k ∧ be.leg v.vk (v.states tx slot g) g.proof = true
  | [], l, l', v, h, _ => by simp only [legAllCfg, Option.some.injEq] at h; exact .inl (by rw [h])
  | x :: gs, l, l', v, h, g => by
    simp only [legAllCfg] at h
    split at h
    · cases h
    rename_i l₁ e
    obtain ⟨u, gu, ok, _, rfl⟩ := legCfg_some e
    by_cases q : x.key = k
    · subst q
      obtain rfl := Account.vk.inj (Option.some.inj (gu.symm.trans g))
      exact .inr ⟨x, List.mem_cons_self, rfl, ok⟩
    · have same : get k (put x.key (.vk (u.after x)) l) = get k l := by rw [get_put, ite_eq_right q]
      rcases legAll_first gs h (same.trans g) with r | ⟨y, m, r⟩
      · exact .inl (r.trans same)
      · exact .inr ⟨y, List.mem_cons_of_mem _ m, r⟩

/-- A Solana account that a run did not write is as it was. -/
theorem writeAll_other {cfg : Config} {k : Key} : ∀ (ws : List (Key × Account)) {l l' : Ledger} {x : Balances}, writeAll cfg l ws = some (l', x) → k ∉ ws.map (·.1) → get k l' = get k l
  | [], l, l', x, h, _ => by simp only [writeAll, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1]
  | (j, u) :: ws, l, l', x, h, m => by
    simp only [List.map_cons, List.mem_cons, not_or] at m
    simp only [writeAll] at h
    split at h
    · cases h
    rename_i l₁ y e
    split at h
    · cases h
    rename_i l₂ z e₂
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨_, rfl⟩ := write_held (a := native) e
    rw [writeAll_other ws e₂ m.2, get_put, ite_eq_right (Ne.symm m.1)]

/-- **An account that is another after an action**: who has it agreed; or it was paid from above; or there was none of a key and it was made, with what was there; or its key agreed to the
next. -/
theorem touched {cfg : Config} {be : Backend P} {s s' : L2State} {act : Action P} (h : apply cfg be s act = some s') (k : Key) : get k s'.accounts = get k s.accounts ∨ Agreed cfg be s k act ∨
    (∃ d v, act = .deposit ∧ cfg.deposits[s.inbox]? = some d ∧ d.to = k ∧ credited cfg s.accounts d = some v ∧ get k s'.accounts = some v) ∨
    (∃ vk floor c n p port, act = .create vk floor c n p ∧ k = cfg.home vk floor c n ∧ waiting cfg (get k s.accounts) = some port ∧ get k s'.accounts = some (.vk ⟨vk, floor, c, port, 0⟩)) ∨
    (∃ vk skip auth p v w, act = .upgrade k vk skip auth p ∧ get k s.accounts = some (.vk v) ∧ Upgraded cfg be s k v w vk skip auth p ∧ get k s'.accounts = some (.vk w)) := by
  cases act with
  | exec e =>
    obtain ⟨_, ev, l, written, l', ew, el, _, _, rfl⟩ := clear_some (exec_clears h).2
    by_cases iv : ∃ v, get k s.accounts = some (.vk v)
    · obtain ⟨v, g⟩ := iv
      have gl := writeAll_vk _ ew g
      rcases legAll_first _ el gl with r | ⟨x, m, key, ok⟩
      · exact .inl (r.trans (gl.trans g.symm))
      · exact .inr (.inl (.leg e v x g m key ok))
    · have none_ : ∀ v, get k s.accounts ≠ some (.vk v) := fun v g => iv ⟨v, g⟩
      have legs : get k l' = get k l := by
        refine legAllCfg_other _ el fun m => ?_
        obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m
        exact absurd (legAll_touches _ el mx) (by rintro ⟨v, g⟩; exact none_ v (writeAll_isVk _ ew v g))
      by_cases m : k ∈ e.writes.map (·.1)
      · rcases ev with none' | ev
        · rw [none'] at m; cases m
        · have turn : inTurn cfg s e.tx e.evidence = true := exec_turn (exec_clears h).2 (by intro z; rw [z] at m; cases m)
          exact .inr (.inl (.program e none_ m ev turn))
      · exact .inl (legs.trans (writeAll_other _ ew m))
  | register vk => obtain rfl := (Option.some.inj h).symm; exact .inl rfl
  | draw _ => obtain ⟨_, _, rfl⟩ := draw_some h; exact .inl rfl
  | create vk floor c n p =>
    obtain ⟨port, e, _, _, rfl⟩ := create_some h
    by_cases q : cfg.home vk floor c n = k
    · subst q
      exact .inr (.inr (.inr (.inl ⟨vk, floor, c, n, p, port, rfl, rfl, e, by show get _ (put _ _ _) = _; rw [get_put, ite_eq_left rfl]⟩)))
    · exact .inl (by show get _ (put _ _ _) = _; rw [get_put, ite_eq_right q])
  | upgrade j vk skip auth p =>
    simp only [apply] at h
    split at h
    · rename_i v g
      obtain ⟨fresh, reg, ho, adm, rfl⟩ := rekey_some h
      by_cases q : j = k
      · subst q
        exact .inr (.inr (.inr (.inr ⟨vk, skip, auth, p, v, _, rfl, g, ⟨fresh, reg, ho, adm, rfl⟩, by show get _ (put _ _ _) = _; rw [get_put, ite_eq_left rfl]⟩)))
      · exact .inl (by show get _ (put _ _ _) = _; rw [get_put, ite_eq_right q])
    · cases h
  | deposit =>
    simp only [apply] at h
    split at h
    · cases h
    rename_i d next
    split at h
    · cases h
    rename_i v c
    obtain rfl := (Option.some.inj h).symm
    by_cases q : d.to = k
    · subst q
      exact .inr (.inr (.inl ⟨d, v, rfl, next, rfl, taken_some c, by show get _ (put _ _ _) = _; rw [get_put, ite_eq_left rfl]⟩))
    · exact .inl (by show get _ (put _ _ _) = _; rw [get_put, ite_eq_right q])
  | refund d => obtain ⟨_, _, rfl⟩ := refund_some h; exact .inl rfl
  | tick => obtain rfl := (Option.some.inj h).symm; exact .inl rfl
where
  /-- A leg is of an account of a key, which was there before the legs. -/
  legAll_touches {cfg : Config} {be : Backend P} {tx : Digest} {slot : Nat} : ∀ (gs : List (Leg P)) {l l' : Ledger}, legAllCfg cfg be tx slot l gs = some l' → ∀ {x : Leg P}, x ∈ gs → ∃ v, get x.key l = some (.vk v)
    | [], _, _, _, _, m => by cases m
    | y :: gs, l, l', h, x, m => by
      simp only [legAllCfg] at h
      split at h
      · cases h
      rename_i l₁ e
      obtain ⟨u, gu, _, _, rfl⟩ := legCfg_some e
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨u, gu⟩
      · obtain ⟨v, gv⟩ := legAll_touches gs h m
        rw [get_put] at gv
        split at gv
        · rename_i q; exact ⟨u, q ▸ gu⟩
        · exact ⟨v, gv⟩
  exec_turn {cfg : Config} {be : Backend P} {s s' : L2State} {e : Exec P} (h : clear cfg be s e = some s') (some_ : e.writes ≠ []) : inTurn cfg s e.tx e.evidence = true := by
    unfold clear at h
    split at h
    · cases h
    split at h
    · cases h
    rename_i c
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at c
    exact (c.resolve_left some_).2

/-- **Nobody else debits.** Something is taken from an address only by an action that whoever has it agreed to. -/
theorem nobody_else_debits {cfg : Config} {be : Backend P} {s s' : L2State} {act : Action P} (h : apply cfg be s act = some s') {k : Key} {a : Asset}
    (less : s'.at_ k a < s.at_ k a) : Agreed cfg be s k act := by
  unfold L2State.at_ at less
  rcases touched h k with e | g | ⟨d, v, _, _, rfl, c, e⟩ | ⟨vk, floor, c, n, p, port, _, _, w, e⟩ | ⟨vk, _, auth, p, v, w, _, g, u, e⟩
  · rw [e] at less; omega
  · exact g
  · rw [e, show net (heldBy (some v)) a = net v.holds a from rfl, credited_holds c a] at less
    split at less <;> omega
  · rw [e, show net (heldBy (some (Account.vk ⟨vk, floor, c, port, 0⟩))) a = net port a from rfl, waiting_holds w a] at less; omega
  · rw [e, g, u.after] at less; exact absurd less (Int.lt_irrefl _)

/-- **What is paid from above arrives**, at the address it names, and is all that changes. -/
theorem payments_arrive {cfg : Config} {be : Backend P} {s s' : L2State} (h : apply cfg be s .deposit = some s') : ∃ d, cfg.deposits[s.inbox]? = some d ∧
    ∀ k a, s'.at_ k a = s.at_ k a + if d.to = k ∧ d.asset = a then (d.amount : Int) else 0 := by
  simp only [apply] at h
  split at h
  · cases h
  rename_i d next
  split at h
  · cases h
  rename_i v c
  obtain rfl := (Option.some.inj h).symm
  refine ⟨d, next, fun k a => ?_⟩
  unfold L2State.at_
  show net (heldBy (get k (put d.to v s.accounts))) a = _
  rw [get_put]
  by_cases q : d.to = k
  · subst q
    rw [ite_eq_left rfl, show net (heldBy (some v)) a = net v.holds a from rfl, credited_holds (taken_some c) a]
    simp only [true_and]
  · rw [ite_eq_right q, ite_eq_right fun x => q x.1]; omega

/-! ## Whose key it is -/

/-- From one key to another by consents: each was given under the key before it. -/
inductive Handed (cfg : Config) (be : Backend P) (k : Key) : Digest → Digest → Prop where
  | here (vk : Digest) : Handed cfg be k vk vk
  | next {vk₀ vk vk' : Digest} (h : Handed cfg be k vk₀ vk) (nonce : Nat) (auth : P) (agreed : be.handover vk (cfg.handoverTx k nonce vk') k nonce vk' auth = true) : Handed cfg be k vk₀ vk'

/-- `k` is the address of a key `vk₀`, and that key, by itself or by those it agreed to, put the account's present key there. -/
def Homed (cfg : Config) (be : Backend P) (k : Key) (v : VkAccount) : Prop := ∃ vk₀ c n, k = cfg.home vk₀ v.floor c n ∧ Handed cfg be k vk₀ v.vk

def AllHomed (cfg : Config) (be : Backend P) (s : L2State) : Prop := ∀ k v, get k s.accounts = some (.vk v) → Homed cfg be k v

theorem updated_keys {be : Backend P} {tx : Digest} {slot : Nat} {k : Key} {v w : VkAccount} (u : Updated be tx slot k v w) : w.vk = v.vk ∧ w.floor = v.floor := ⟨u.vk_eq, u.floor_eq⟩

theorem apply_homed {cfg : Config} {be : Backend P} {s s' : L2State} {act : Action P} (h : apply cfg be s act = some s') (all : AllHomed cfg be s) : AllHomed cfg be s' := by
  intro k w gw
  by_cases iv : ∃ v, get k s.accounts = some (.vk v)
  · obtain ⟨v, g⟩ := iv
    obtain ⟨vk₀, c, n, home, by_⟩ := all k v g
    obtain ⟨w', gw', fl, how⟩ := vkAccount_needs_its_key h g
    obtain rfl := Account.vk.inj (Option.some.inj (gw.symm.trans gw'))
    refine ⟨vk₀, c, n, by rw [fl]; exact home, ?_⟩
    rcases how with rfl | ⟨e, _, u⟩ | ⟨vk, skip, auth, p, _, u⟩ | ⟨d, _, _, rfl⟩
    · exact by_
    · rw [(updated_keys u).1]; exact by_
    · rw [u.after]; exact .next by_ (v.nonce + skip) auth u.handover
    · exact by_
  · obtain ⟨n, p, _, home, _⟩ := vk_by_create h (fun v g => iv ⟨v, g⟩) gw
    exact ⟨w.vk, w.commitment, n, home, .here _⟩

/-- **An address names its key.** Begin with a ledger in which every account of a key is at the address of one. Whatever anybody does, each such account later is too, with that key or one that it agreed
to. -/
theorem an_address_names_its_key {cfg : Config} {be : Backend P} : ∀ (acts : List (Action P)) {s s' : L2State}, applyAll cfg be s acts = some s' → AllHomed cfg be s → AllHomed cfg be s'
  | [], s, s', h, all => by obtain rfl := Option.some.inj h; exact all
  | a :: as, s, s', h, all => by
    simp only [applyAll] at h
    split at h
    · cases h
    · rename_i m e; exact an_address_names_its_key as h (apply_homed e all)

/-- Two accounts cannot come to be at one address of different keys, unless the hash that makes addresses gives one for both. -/
theorem one_key_an_address {cfg : Config} {be : Backend P} {k : Key} {v w : VkAccount} (hv : Homed cfg be k v) (hw : Homed cfg be k w) :
    (∃ x : Digest × Option Digest × Digest × Nat, ∃ y, x ≠ y ∧ cfg.home x.1 x.2.1 x.2.2.1 x.2.2.2 = k ∧ cfg.home y.1 y.2.1 y.2.2.1 y.2.2.2 = k) ∨
      ∃ vk₀, Handed cfg be k vk₀ v.vk ∧ Handed cfg be k vk₀ w.vk := by
  obtain ⟨a, c, n, ha, h₁⟩ := hv
  obtain ⟨b, c', n', hb, h₂⟩ := hw
  by_cases q : a = b
  · subst q; exact .inr ⟨a, h₁, h₂⟩
  · exact .inl ⟨(a, v.floor, c, n), (b, w.floor, c', n'), fun e => q (congrArg Prod.fst e), ha.symm, hb.symm⟩

/-! ## The ideal ledger -/

/-- Balances, and what the vault above has. -/
structure Ideal where
  has : Key → Asset → Int
  vault : Asset → Int

/-- One step of the ideal ledger, to which those with `agreed` agreed: nobody else has less after it. -/
structure Ideal.Step (agreed : Key → Prop) (i j : Ideal) : Prop where
  only : ∀ k a, j.has k a < i.has k a → agreed k

/-- Steps, one for each action. -/
inductive Ideal.Run (agreed : L2State → Action P → Key → Prop) (of : L2State → Ideal) (cfg : Config) (be : Backend P) : L2State → List (Action P) → L2State → Prop where
  | done (s : L2State) : Ideal.Run agreed of cfg be s [] s
  | step {s m t : L2State} {a : Action P} {as : List (Action P)} (is : apply cfg be s a = some m) (ideal : Ideal.Step (agreed s a) (of s) (of m)) (rest : Ideal.Run agreed of cfg be m as t) :
      Ideal.Run agreed of cfg be s (a :: as) t

/-- What the ledger is to those who have something in it. -/
def L2State.ideal (s : L2State) : Ideal := ⟨s.at_, net s.vault⟩

/-- **Any run is one of the ideal ledger**, whoever made the actions. Each step takes from those alone who agreed to it; all accounts of keys are at their own addresses throughout; and of each asset that
the vault counts the ledger has as much more as the vault above. -/
theorem every_run_is_ideal {cfg : Config} {be : Backend P} : ∀ (acts : List (Action P)) {s s' : L2State}, applyAll cfg be s acts = some s' → AllHomed cfg be s →
    Ideal.Run (fun s a k => Agreed cfg be s k a) L2State.ideal cfg be s acts s' ∧ AllHomed cfg be s' ∧
      ∀ a, cfg.counted a = true → supply s' a - supply s a = net s'.vault a - net s.vault a := by
  intro acts s s' h all
  refine ⟨?_, an_address_names_its_key acts h all, fun a k => solanaSquared_zero_inflation a acts h k⟩
  clear all
  induction acts generalizing s with
  | nil => obtain rfl := Option.some.inj h; exact .done _
  | cons x xs ih =>
    simp only [applyAll] at h
    split at h
    · cases h
    · rename_i m e; exact .step e ⟨fun k a less => nobody_else_debits e less⟩ (ih h)

#assert_std_axioms nobody_else_debits payments_arrive an_address_names_its_key one_key_an_address every_run_is_ideal

end PanZk.Zkvm.SolanaSquared
