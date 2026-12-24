-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredTop
import PanZk.Zkvm.SolanaSquaredBook.Boundary
import PanZk.Zkvm.SolanaSquaredBook.ClosedSound

/-!
# A vault whose roots were proved has a ledger under it that agreed actions led to

`Boundary.Since` is a vault's history as its program allows it, and a settlement there may put any root: whether a proof came with it is not the program's model to say. This file says what the
proofs add. `Moved v v'` is a step that changed the root, the inbox or the exits; `Proved` is what is asked of such a step, that there is a run of a step book for just that change and that each claim it
left was shown, if it is of the book that leaves any (`Checked`). `Grounded v`: from an empty ledger, actions that their holders agreed to lead to a ledger under `v`'s root. `grounded_acts`: every instruction keeps it, when what moved was proved.

What an action rests on (`everything`): what L1 read, or a message that L1 ran itself; an execution of the sBPF book; or, in a batch of the closed book, an order that the proof itself ran and a key that it
read. `SolanaSquaredTop.l1WithRuns` has the first two without L1's own runs. `written` says for each of them where what a program wrote comes from.
-/

namespace SolanaLift.SolanaSquared.Whole
open Svm SolanaLift.SbpfZkExec PanZk.Zkvm SolanaLift.SolanaSquared
open PanZk.Zkvm.SolanaSquared (Backend Config L2State Exec Action applyAll native supply net AllHomed Agreed Ideal)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked Dg Word Left BookStep BookCfg TakesSigs Discharge Good StateIn RootIn NextDeposits Crossing rootOf chain ChainIn inBlocks outBlocks zeroAc exitsOf amt
  Native Seen l1Backend l1Backend_sigs Backed backed_stays Vault Under Reached Moves Port Acts amt_append Broken
  Permutation Seal ClosedStep closedBackend closedBackend_keys closedBackend_orders TakesKeys TakesOrders RunsHere Order stOf feeW dg_of_words Ac)

set_option autoImplicit false

variable {M : Type} {K : SbpfWordSem.Dig → SbpfWordSem.Dig → SbpfWordSem.Dig} {H : Comp} {Q : Asked}

/-! ## What shows a claim -/

/-- Verifiers that take what either takes. -/
def both {P P' : Type} (a : Backend P) (b : Backend P') : Backend (P ⊕ P') where
  builtin st p := p.elim (a.builtin st) (b.builtin st)
  bytecode st p := p.elim (a.bytecode st) (b.bytecode st)
  ordered st p := p.elim (a.ordered st) (b.ordered st)
  leg vk st p := p.elim (a.leg vk st) (b.leg vk st)
  handover vk tx k n next p := p.elim (a.handover vk tx k n next) (b.handover vk tx k n next)
  floor f vk p := p.elim (a.floor f vk) (b.floor f vk)
  stuck r d p := p.elim (a.stuck r d) (b.stuck r d)

/-- `l1WithRuns`, and what L1 carried out itself. -/
noncomputable def l1Whole (K : SbpfWordSem.Dig → SbpfWordSem.Dig → SbpfWordSem.Dig) (env : ExecEnv) (r : Reading) (H : Comp) (Q : Asked) (N : Native M) (inst : Dg) : Backend (Seen M ⊕ List (BookRun K)) :=
  { l1WithRuns K env r H Q N inst with
    bytecode := fun st p => p.elim ((l1Backend H Q N inst).bytecode st) fun _ => (l1WithRuns K env r H Q N inst).bytecode st p
    ordered := fun st p => p.elim ((l1Backend H Q N inst).ordered st) fun _ => (l1WithRuns K env r H Q N inst).ordered st p }

/-- Evidence: what L1 saw, executions of the sBPF book, or what a proof of the closed book ran and read. -/
abbrev Evident (M : Type) (K : SbpfWordSem.Dig → SbpfWordSem.Dig → SbpfWordSem.Dig) := (Seen M ⊕ List (BookRun K)) ⊕ Seal

/-- **All that an action of a settled batch may rest on.** -/
noncomputable def everything (K : SbpfWordSem.Dig → SbpfWordSem.Dig → SbpfWordSem.Dig) (env : ExecEnv) (r : Reading) (H : Comp) (Q : Asked) (π : Permutation) (N : Native M) (inst : Dg) : Backend (Evident M K) :=
  both (l1Whole K env r H Q N inst) (closedBackend H Q π inst)

/-- What verifiers have to take for the two books: one-time signatures; and what the closed book reads of keys and runs of orders. -/
structure Takes (H : Comp) (Q : Asked) (π : Permutation) {P : Type} (be : Backend P) (inst : Dg) : Prop where
  sigs : TakesSigs H Q be inst
  keys : TakesKeys H Q be inst
  orders : TakesOrders H Q π be inst

theorem everything_takes (env : ExecEnv) (r : Reading) (π : Permutation) (N : Native M) (inst : Dg) : Takes H Q π (everything K env r H Q π N inst) inst where
  sigs tx key com d0 a d1 before vk nonce slot ps path ok :=
    let ⟨p, hp⟩ := withRuns_sigs (K := K) (env := env) (r := r) (l1Backend_sigs N inst) tx key com d0 a d1 before vk nonce slot ps path ok
    ⟨.inl p, hp⟩
  keys :=
    { leg := fun tx key com d0 a d1 before vk nonce slot says =>
        let ⟨p, hp⟩ := (closedBackend_keys (P := π) inst).leg tx key com d0 a d1 before vk nonce slot says
        ⟨.inr p, hp⟩
      consent := fun vk key next n hu says =>
        let ⟨p, hp⟩ := (closedBackend_keys (P := π) inst).consent vk key next n hu says
        ⟨.inr p, hp⟩
      floor := fun root vk i sibs len listed =>
        let ⟨p, hp⟩ := (closedBackend_keys (P := π) inst).floor root vk i sibs len listed
        ⟨.inr p, hp⟩ }
  orders o runs names hashed :=
    let ⟨p, hp⟩ := closedBackend_orders (P := π) inst o runs names hashed
    ⟨.inr p, hp⟩

/-! ## One batch -/

section
variable {P : Type} {π : Permutation} {cfg : Config} {be : Backend P} {inst pre post : Dg} {ds es : List Crossing}

/-- **What is so of a batch that was checked**, which takes the ledger from the root `pre` to `post`, takes in `ds` and pays `es`. There is a run of the step book whose outputs name the deposits, the exits and
the claims, and each claim was shown to `be`; or there is one of the closed step book, which leaves no claim. No signer is asked. -/
inductive Checked (H : Comp) (Q : Asked) (π : Permutation) (be : Backend P) (inst pre post : Dg) (ds es : List Crossing) : Prop where
  | mk {x : Left} {n : Word} {bundle : List (Discharge P)} (proof : BookStep H Q pre inst post x) (hin : zeroAc.In H Q x)
      (shown : bundle.all (Discharge.ok (H := H) be) = true) (hb : ∀ d ∈ bundle, d.Hashed H Q inst) (hc : ChainIn H Q Dg.zero (bundle.map (Discharge.claim H inst)))
      (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
      (outs : (zeroAc.after H x).words = n :: ((chain H (bundle.map (Discharge.claim H inst))).words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words)))
  | closed {n : Word} (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
      (proof : ClosedStep H Q π pre inst post (n :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))))

/-- A run of the ledger, each action of which takes only from who agreed to it. -/
abbrev Run (cfg : Config) (be : Backend P) : L2State → List (Action P) → L2State → Prop :=
  Ideal.Run (fun s a k => Agreed cfg be s k a) L2State.ideal cfg be

theorem Run.append : ∀ {as bs : List (Action P)} {s m t : L2State}, Run cfg be s as m → Run cfg be m bs t → Run cfg be s (as ++ bs) t
  | [], _, _, _, _, h, k => by cases h; exact k
  | _ :: _, _, _, _, _, h, k => by cases h with | step is ideal rest => exact .step is ideal (Run.append rest k)

/-- **A checked batch is a run of the ledger**, from any ledger under the root that it began at. -/
theorem checked_runs [Nonempty P] (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) (takes : Takes H Q π be inst) (c : Checked H Q π be inst pre post ds es) {s : L2State} (g : Good s) (w : StateIn H Q s)
    (ri : RootIn H Q s) (e : rootOf H s = pre) (nd : NextDeposits H Q cfg s.inbox ds) (homed : AllHomed cfg be s) :
    ∃ (acts : List (Action P)) (s' : L2State), applyAll cfg be s acts = some s' ∧ Run cfg be s acts s' ∧ Good s' ∧ StateIn H Q s' ∧ RootIn H Q s' ∧ rootOf H s' = post ∧
      s'.inbox = s.inbox + ds.length ∧ acts.flatMap exitsOf = es.map (fun e => (native, e.n.toNat)) ∧ AllHomed cfg be s' := by
  cases c with
  | mk proof hin shown hb hc hd he outs =>
    obtain ⟨_, acts, s', run, g', w', ri', e', _, ex⟩ := (PanZk.Zkvm.SolanaSquared.Book.settles_with_claims bc takes.sigs proof hin shown hb hc hd he outs g w ri e nd).resolve_left nb
    obtain ⟨ideal, homed', -⟩ := PanZk.Zkvm.SolanaSquared.every_run_is_ideal acts run homed
    refine ⟨acts, s', run, ideal, g', w', ri', e', ?_, ex, homed'⟩
    obtain ⟨_, _, o₂, _⟩ := PanZk.Zkvm.SolanaSquared.Book.outs_eq outs
    rw [proof.inbox nb g w ri e g' w' ri' e', PanZk.Zkvm.SolanaSquared.Book.inBlocks_inj (PanZk.Zkvm.SolanaSquared.Book.chain_eq nb hin.deposits hd o₂)]
  | closed hd he proof =>
    obtain ⟨acts, s', run, g', w', ri', e', _, ex⟩ := (PanZk.Zkvm.SolanaSquared.Book.closed_settles bc takes.keys takes.orders hd he proof g w ri e nd).resolve_left nb
    obtain ⟨ideal, homed', -⟩ := PanZk.Zkvm.SolanaSquared.every_run_is_ideal acts run homed
    refine ⟨acts, s', run, ideal, g', w', ri', e', ?_, ex, homed'⟩
    obtain ⟨x, step, hin, -, outs⟩ := proof
    have o := outs.symm
    simp only [Ac.words, List.cons.injEq] at o
    obtain ⟨-, o⟩ := o
    obtain ⟨-, o⟩ := List.append_inj o rfl
    obtain ⟨o₂, -⟩ := List.append_inj o rfl
    rw [step.inbox nb g w ri e g' w' ri' e', PanZk.Zkvm.SolanaSquared.Book.inBlocks_inj (PanZk.Zkvm.SolanaSquared.Book.chain_eq nb hin.deposits hd (dg_of_words o₂))]

/-! ## A vault's life -/

/-- What a batch changes of a vault. -/
def Moved (v v' : Vault) : Prop := ¬ (v'.root = v.root ∧ v'.inbox = v.inbox ∧ v'.exits = v.exits)

/-- **A step from `v` to `v'` was proved**: a proof was checked of a batch from the one root to the other, which takes in the next entries of the queue and pays just the exits that are new. -/
def Proved (H : Comp) (Q : Asked) (π : Permutation) (cfg : Config) (be : Backend P) (inst : Dg) (v v' : Vault) : Prop :=
  ∃ ds es, Checked H Q π be inst v.root v'.root ds es ∧ NextDeposits H Q cfg v.inbox ds ∧ v'.inbox = v.inbox + ds.length ∧ v'.exits = v.exits ++ es.map fun e => (e.to, e.n.toNat)

/-- The ledger that a vault is opened over: nobody has anything in it, and it has taken nothing in. -/
structure Genesis (H : Comp) (Q : Asked) (cfg : Config) (be : Backend P) (s : L2State) : Prop where
  good : Good s
  within : StateIn H Q s
  asked : RootIn H Q s
  first : s.inbox = 0
  backed : Backed s
  empty : net s.vault native = 0
  homed : AllHomed cfg be s

/-- **There is a ledger under the vault's root, and actions that their holders agreed to led to it** from the ledger the vault was opened over. -/
def Grounded (H : Comp) (Q : Asked) (cfg : Config) (be : Backend P) (v : Vault) : Prop :=
  ∃ s₀ acts s, Genesis H Q cfg be s₀ ∧ Run cfg be s₀ acts s ∧ Under H Q v s ∧ s.inbox = v.inbox ∧ AllHomed cfg be s

theorem grounded_opened {s : L2State} (g : Genesis H Q cfg be s) (start lease wind : Nat) : Grounded H Q cfg be ⟨[], 0, [], rootOf H s, start, lease, wind, false, [], [], [], [], 0, []⟩ :=
  ⟨s, [], s, g, .done s, ⟨g.good, g.within, g.asked, rfl, g.backed, by rw [g.empty]; rfl⟩, g.first, g.homed⟩

variable {N : Native M} {vault : Dg}

theorem acts_deposits {now : Nat} {p p' : Port} {ps : List (Dg × Nat)} (h : Acts H Q N vault now p ps p') :
    (∃ l, p'.v.deposits = p.v.deposits ++ l) ∧ (Moved p.v p'.v → p'.v.deposits = p.v.deposits) := by
  cases h with
  | send back n live => exact ⟨⟨_, rfl⟩, fun m => absurd ⟨rfl, rfl, rfl⟩ m⟩
  | settle => exact ⟨⟨[], (List.append_nil _).symm⟩, fun _ => rfl⟩
  | rest ps v' m d => exact ⟨⟨[], by rw [d, List.append_nil]⟩, fun _ => d⟩

/-- An instruction leaves the queue, or puts one entry at its end. -/
theorem acts_queue {now : Nat} {p p' : Port} {ps : List (Dg × Nat)} (h : Acts H Q N vault now p ps p') : p'.v.deposits = p.v.deposits ∨ ∃ e, p'.v.deposits = p.v.deposits ++ [e] := by
  cases h with
  | send back n live => exact .inr ⟨_, rfl⟩
  | settle => exact .inl rfl
  | rest ps v' m d => exact .inl d

/-- The ledger's queue has the lamports of one entry more, where it has those of that entry. -/
theorem recorded_next {v v' : Vault} (r : Recorded cfg v) (h : v'.deposits = v.deposits ∨ ∃ e, v'.deposits = v.deposits ++ [e])
    (new : ∀ e, v'.deposits = v.deposits ++ [e] → ∃ d : PanZk.Zkvm.SolanaSquared.Deposit, cfg.deposits[v.deposits.length]? = some d ∧ d.asset = native ∧ d.amount = e.2) : Recorded cfg v' := by
  rcases h with h | ⟨e, h⟩
  · intro i to n; rw [h]; exact r i to n
  · intro i to n at_
    rw [h] at at_
    rcases Nat.lt_or_ge i v.deposits.length with lt | ge
    · rw [List.getElem?_append_left lt] at at_; exact r i to n at_
    · rw [List.getElem?_append_right ge] at at_
      obtain ⟨z, w⟩ : i - v.deposits.length = 0 ∧ e = (to, n) := by
        cases k : i - v.deposits.length with
        | zero => rw [k] at at_; exact ⟨rfl, Option.some.inj at_⟩
        | succ j => rw [k] at at_; cases at_
      obtain rfl : i = v.deposits.length := by omega
      obtain ⟨d, a, b, c⟩ := new e h
      exact ⟨d, a, b, by rw [c, w]⟩

theorem acts_reached {now : Nat} {p p' : Port} {ps : List (Dg × Nat)} (h : Acts H Q N vault now p ps p') (r : Reached H Q N vault p.v) : Reached H Q N vault p'.v := by
  cases h with
  | send back n live => exact .then_ now r (.deposit _ back n live)
  | settle inbox' es root' live on recorded covered => exact .then_ now r (.settle _ inbox' es root' live on recorded covered)
  | rest ps v' m => exact .then_ now r m

/-- **How late the lease of a vault can count from**, for a vault whose lease counted from the slot `first` when it was opened: for an entry that no batch took, no later than the end of its window or `first`.
Its sender knows both when it sends. -/
structure Waits (first at_ : Nat) (p : Port) : Prop where
  settled : p.v.settledAt ≤ max at_ first
  untaken : ∀ i t, p.v.inbox ≤ i → p.sent[i]? = some t → p.v.settledAt ≤ max (t + p.window) first

theorem Waits.acts {first clock now : Nat} {p p' : Port} {ps : List (Dg × Nat)} (w : Waits first clock p) (since : PanZk.Zkvm.SolanaSquared.Book.Since H Q N vault clock p) (on : clock ≤ now)
    (m : Acts H Q N vault now p ps p') : Waits first now p' := by
  have a := w.settled
  cases m with
  | send back n live =>
    refine ⟨by show p.v.settledAt ≤ _; omega, fun i t un ht => ?_⟩
    show p.v.settledAt ≤ max (t + p.window) first
    rcases Nat.lt_or_ge i p.sent.length with lt | ge
    · exact w.untaken i t un ((List.getElem?_append_left lt).symm.trans ht)
    · have ht : (p.sent ++ [p.counts now])[i]? = some t := ht
      rw [List.getElem?_append_right ge] at ht
      have e := List.mem_singleton.1 (List.mem_of_getElem? ht)
      have := p.counts_from now
      omega
  | settle inbox' es root' live le recorded covered timely =>
    refine ⟨Nat.le_max_left _ _, fun i t un ht => ?_⟩
    have b := (PanZk.Zkvm.SolanaSquared.Book.lease_counts_from since on (.settle p inbox' es root' live le recorded covered timely) ht un).2.2
    have c := w.untaken i t (Nat.le_trans le un) ht
    have b : max (t + p.window) now ≤ max (t + p.window) p.v.settledAt := b
    show now ≤ max (t + p.window) first
    omega
  | rest ps v' m d i s =>
    refine ⟨by show v'.settledAt ≤ _; rw [s]; omega, fun j t un ht => ?_⟩
    show v'.settledAt ≤ _
    rw [s]
    exact w.untaken j t (by rw [← i]; exact un) ht

/-- **Every instruction keeps the ledger under the root**, whoever sent it, when what it changed of the root, the inbox or the exits was proved. -/
theorem grounded_acts [Nonempty P] (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) (takes : Takes H Q π be inst) {now : Nat} {p p' : Port} {ps : List (Dg × Nat)} (h : Acts H Q N vault now p ps p')
    (reached : Reached H Q N vault p.v) (queue : Recorded cfg p.v) (proved : Moved p.v p'.v → Proved H Q π cfg be inst p.v p'.v) (g : Grounded H Q cfg be p.v) : Grounded H Q cfg be p'.v := by
  obtain ⟨s₀, before, s, gen, run, u, i, homed⟩ := g
  obtain ⟨⟨l, el⟩, same⟩ := acts_deposits h
  have k := PanZk.Zkvm.SolanaSquared.Book.reached_kept reached
  have k' := PanZk.Zkvm.SolanaSquared.Book.reached_kept (acts_reached h reached)
  by_cases q : p'.v.root = p.v.root ∧ p'.v.inbox = p.v.inbox ∧ p'.v.exits = p.v.exits
  · obtain ⟨er, ei, ex⟩ := q
    have taken : p'.v.taken = p.v.taken := by
      unfold Vault.taken
      rw [ei, el, List.take_append_of_le_length k.inbox]
    exact ⟨s₀, before, s, gen, run, ⟨u.good, u.within, u.asked, by rw [er]; exact u.root, u.backed, by rw [taken, ex]; exact u.vault⟩, by rw [ei]; exact i, homed⟩
  · obtain ⟨ds, es, c, nd, ei, ex⟩ := proved q
    have ed := same q
    have recorded : p.v.inbox + ds.length ≤ p.v.deposits.length := by rw [← ei, ← ed]; exact k'.inbox
    obtain ⟨acts, s', all, run', g', w', ri', e', i', exits, homed'⟩ := checked_runs nb bc takes c u.good u.within u.asked u.root.symm (by rw [i]; exact nd) homed
    obtain ⟨_, gains⟩ := PanZk.Zkvm.PrivateL3.vault_gains native acts all
    rw [i', i, exits, exits_amt, paidIn_recorded queue _ _ recorded, u.vault] at gains
    refine ⟨s₀, before ++ acts, s', gen, run.append run', ⟨g', w', ri', e'.symm, backed_stays all u.backed, ?_⟩, by rw [i', i, ei], homed'⟩
    rw [gains]
    simp only [Vault.taken, ed, ei, ex, amt_append]
    omega

/-- **Where what a program wrote on the ledger comes from.** It is what the runtime left, by an execution of the sBPF book; or the closed book ran an order that says so; or L1 ran the message itself. -/
theorem written {env : ExecEnv} {r : Reading} {N : Native M} {s s' : L2State} {e : Exec (Evident M K)}
    (h : PanZk.Zkvm.SolanaSquared.apply cfg (everything K env r H Q π N inst) s (.exec e) = some s') (some_ : e.writes ≠ []) :
    (∃ runs, (e.evidence = .bytecode (.inl (.inr runs)) ∨ e.evidence = .ordered (.inl (.inr runs))) ∧
      ((∃ name ws t₀ o, Received K env r (PanZk.Zkvm.SolanaSquared.statementOf s e) runs name ws t₀ o ∧ o.result = .ok () ∧ e.writes = writesOf r (changes name t₀ o.txn ws) ∧
        ∀ i ∈ ws, PanZk.Zkvm.SolanaSquared.get (name i) s.accounts = some (r.account (acct t₀ i))) ∨ SomeBroken runs)) ∨
    (∃ o : Order, o.Runs H ∧ RunsHere π inst o.here ∧ PanZk.Zkvm.SolanaSquared.statementOf s e = stOf (o.tx H π) o.slot feeW (o.items H π)) ∨
      ∃ m tx fee items slot, (N.carries m = some (tx, fee, items) ∨ N.ordered m = some (tx, fee, items)) ∧ PanZk.Zkvm.SolanaSquared.statementOf s e = stOf tx slot fee items := by
  classical
  obtain ⟨_, evid, _⟩ := PanZk.Zkvm.SolanaSquared.clear_some (PanZk.Zkvm.SolanaSquared.exec_clears h).2
  have acc := evid.resolve_left some_
  have seen : ∀ {p : Seen M}, ((l1Backend H Q N inst).bytecode (PanZk.Zkvm.SolanaSquared.statementOf s e) p = true ∨ (l1Backend H Q N inst).ordered (PanZk.Zkvm.SolanaSquared.statementOf s e) p = true) →
      ∃ m tx fee items slot, (N.carries m = some (tx, fee, items) ∨ N.ordered m = some (tx, fee, items)) ∧ PanZk.Zkvm.SolanaSquared.statementOf s e = stOf tx slot fee items := fun {p} h => by
    cases p with
    | tx m =>
      rcases h with h | h
      · obtain ⟨tx, fee, items, slot, a, b⟩ := of_decide_eq_true h; exact ⟨m, tx, fee, items, slot, .inl a, b⟩
      · obtain ⟨tx, fee, items, slot, a, b⟩ := of_decide_eq_true h; exact ⟨m, tx, fee, items, slot, .inr a, b⟩
    | _ => rcases h with h | h <;> cases h
  have byRuns : ∀ {runs : List (BookRun K)}, (e.evidence = .bytecode (.inl (.inr runs)) ∨ e.evidence = .ordered (.inl (.inr runs))) → _ := fun {runs} ev =>
    applied_bytecode_is_run (H := K) (env := env) (r := r) (fun p : Evident M K => p.elim (fun p => p.elim (fun _ => []) id) fun _ => [])
      (fun sv hp => by rcases hp with hp | hp <;> exact of_decide_eq_true hp) ev some_ h
  cases ev : e.evidence with
  | bytecode p =>
    rw [ev] at acc
    rcases p with (p | runs) | p
    · exact .inr (.inr (seen (.inl acc)))
    · exact .inl ⟨runs, .inl rfl, byRuns (.inl ev)⟩
    · cases acc
  | ordered p =>
    rw [ev] at acc
    rcases p with (p | runs) | p
    · exact .inr (.inr (seen (.inr acc)))
    · exact .inl ⟨runs, .inr rfl, byRuns (.inr ev)⟩
    · cases p with
      | none => cases acc
      | some o =>
        obtain ⟨runs, names, -, st⟩ := of_decide_eq_true acc
        exact .inr (.inl ⟨o, runs, names, st⟩)
  | builtin p => rw [ev] at acc; rcases p with (p | runs) | p <;> cases acc
end

end SolanaLift.SolanaSquared.Whole

#assert_std_axioms SolanaLift.SolanaSquared.Whole.everything_takes SolanaLift.SolanaSquared.Whole.checked_runs SolanaLift.SolanaSquared.Whole.grounded_opened SolanaLift.SolanaSquared.Whole.grounded_acts
  SolanaLift.SolanaSquared.Whole.written SolanaLift.SolanaSquared.Whole.Waits.acts
