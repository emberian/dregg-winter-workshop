-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredTop
import Svm.Spec.Block
import PanZk.Zkvm.SolanaSquaredBook.Boundary
import PanZk.Zkvm.SolanaSquaredBook.ClosedSound

/-!
# A vault whose roots were proved has a ledger under it that agreed actions led to

`Boundary.Since` is a vault's history as its program allows it, and a settlement there may put any root: whether a proof came with it is not the program's model to say. This file says what the
proofs add. `Moved v v'` is a step that changed the root, the inbox or the exits; `Proved` is what is asked of such a step, that there is a run of a step book for just that change and that each claim it
left was shown, if it is of the book that leaves any (`Checked`). `Grounded g v`: from the ledger `g`, actions that their holders agreed to lead to a ledger under `v`'s root. `grounded_acts`: every instruction keeps it, when what moved was proved.

What an action rests on is what L1 reads (`everything`): what its own calls found, or, in a batch of the closed book, an order that the proof ran and a key that it read. An execution of the sBPF book is
no evidence here, though a light client may take it (`SolanaSquaredTop.l1WithRuns`): L1 does not, and such an execution does not say who signed. `written` says for each where what a program wrote comes from.
-/

namespace SolanaLift.SolanaSquared.Whole
open PanZk.Zkvm SolanaLift.SolanaSquared
open PanZk.Zkvm.SolanaSquared (Backend Config L2State Exec Action applyAll native supply net AllHomed Agreed Ideal)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked Dg Word Left BookStep BookCfg TakesSigs Discharge Good StateIn RootIn NextDeposits Crossing rootOf chain ChainIn inBlocks outBlocks zeroAc exitsOf amt
  Native Seen EvItem wide l1Backend l1Backend_sigs Backed backed_stays Vault Under Reached Moves Port Acts amt_append Broken
  Permutation Seal ClosedStep closedBackend closedBackend_keys closedBackend_orders TakesKeys TakesOrders RunsHere Order stOf feeW dg_of_words Ac)

set_option autoImplicit false

variable {M : Type} {H : Comp} {Q : Asked}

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

/-- Evidence: what L1 saw, or what a proof of the closed book ran and read. -/
abbrev Evident (M : Type) := Seen M ⊕ Seal

/-- **All that an action of a settled batch may rest on.** -/
noncomputable def everything (H : Comp) (Q : Asked) (π : Permutation) (N : Native M) (inst : Dg) : Backend (Evident M) :=
  both (l1Backend H Q N inst) (closedBackend H Q π inst)

/-- What verifiers have to take for the two books: one-time signatures; and what the closed book reads of keys and runs of orders. -/
structure Takes (H : Comp) (Q : Asked) (π : Permutation) {P : Type} (be : Backend P) (inst : Dg) : Prop where
  sigs : TakesSigs H Q be inst
  keys : TakesKeys H Q be inst
  orders : TakesOrders H Q π be inst

theorem everything_takes (π : Permutation) (N : Native M) (inst : Dg) : Takes H Q π (everything H Q π N inst) inst where
  sigs :=
    { leg := fun tx key com d0 a d1 before vk nonce slot u ps path few still ok =>
        let ⟨p, hp⟩ := (l1Backend_sigs N inst).leg tx key com d0 a d1 before vk nonce slot u ps path few still ok
        ⟨.inl p, hp⟩
      change := fun vk key next n ps path few hu ok =>
        let ⟨p, hp⟩ := (l1Backend_sigs N inst).change vk key next n ps path few hu ok
        ⟨.inl p, hp⟩ }
  keys :=
    { leg := fun tx key com d0 a d1 before vk nonce slot u still says =>
        let ⟨p, hp⟩ := (closedBackend_keys (P := π) inst).leg tx key com d0 a d1 before vk nonce slot u still says
        ⟨.inr p, hp⟩
      ran := fun tx key com d0 a d1 before vk nonce slot took =>
        let ⟨p, hp⟩ := (closedBackend_keys (P := π) inst).ran tx key com d0 a d1 before vk nonce slot took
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
      s'.inbox = s.inbox + ds.length ∧ acts.flatMap exitsOf = es.map (fun e => e.pays H) ∧ AllHomed cfg be s' := by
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

/-- The lamports that the entries `ds` bring, by whom each is for: none, where it is tokens. -/
def flows_ (ds : List Crossing) : List (Dg × Nat) := ds.map fun e => (e.to, e.lamports)

/-- **A step from `v` to `v'` was proved**: a proof was checked of a batch from the one root to the other, which takes in the next entries of the ledger's queue, as many and with as many lamports as the vault
counts, and pays just the exits that are new. -/
def Proved (H : Comp) (Q : Asked) (π : Permutation) (cfg : Config) (be : Backend P) (inst : Dg) (v v' : Vault) : Prop :=
  ∃ ds es, Checked H Q π be inst v.root v'.root ds es ∧ NextDeposits H Q cfg v.inbox ds ∧ v'.inbox = v.inbox + ds.length ∧ v'.taken = v.taken + amt (flows_ ds) ∧
    v'.exits = v.exits ++ flows_ es

/-- The ledger that a vault is opened over: nobody has anything in it, and it has taken nothing in. -/
structure Genesis (H : Comp) (Q : Asked) (cfg : Config) (be : Backend P) (s : L2State) : Prop where
  good : Good s
  within : StateIn H Q s
  asked : RootIn H Q s
  first : s.inbox = 0
  backed : Backed s
  empty : net s.vault native = 0
  homed : AllHomed cfg be s

/-- **There is a ledger under the vault's root, and actions that their holders agreed to led to it** from the ledger `g`, which the vault was opened over. -/
def Grounded (H : Comp) (Q : Asked) (cfg : Config) (be : Backend P) (g : L2State) (v : Vault) : Prop :=
  ∃ acts s, Run cfg be g acts s ∧ Under H Q v s ∧ s.inbox = v.inbox ∧ AllHomed cfg be s

theorem grounded_opened {s : L2State} (g : Genesis H Q cfg be s) (start lease wind : Nat) : Grounded H Q cfg be s ⟨[], 0, [], rootOf H s, start, lease, wind, false, [], [], [], [], 0, []⟩ :=
  ⟨[], s, .done s, ⟨g.good, g.within, g.asked, rfl, g.backed, by rw [g.empty]; rfl⟩, g.first, g.homed⟩

variable {N : Native M} {vault : Dg}

theorem acts_deposits {now : Nat} {p p' : Port} {ps : List (Dg × Nat)} (h : Acts H Q N vault now p ps p') :
    ∃ l, p'.v.deposits = p.v.deposits ++ l := by
  cases h with
  | send back n live => exact ⟨_, rfl⟩
  | settle => exact ⟨[], (List.append_nil _).symm⟩
  | rest ps v' m d => exact ⟨[], by rw [d, List.append_nil]⟩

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

/-- The next entries of the ledger's queue have the lamports that they are told to have. -/
theorem brought : ∀ {ds : List Crossing} {n : Nat}, NextDeposits H Q cfg n ds → PanZk.Zkvm.PrivateL3.paidIn cfg n (n + ds.length) native = amt (flows_ ds)
  | [], n, _ => PanZk.Zkvm.PrivateL3.paidIn_self cfg n native
  | d :: ds, n, h => by
    obtain ⟨⟨e, at_, is⟩, rest⟩ := h.tail
    have ih := brought rest
    have both : (if e.asset = native then (e.amount : Int) else 0) = d.lamports := by
      rcases is with ⟨k, e⟩ | ⟨k, _, _, _, _, e⟩ | ⟨k, _, _, _, _, e⟩ | ⟨k, _, mint, _, _, e⟩
      · subst e; rw [PanZk.Zkvm.SolanaSquared.Book.Crossing.lamports_of (by rw [k]; decide)]; simp
      · subst e; rw [PanZk.Zkvm.SolanaSquared.Book.Crossing.lamports_of (by rw [k]; decide)]; simp
      · subst e; rw [PanZk.Zkvm.SolanaSquared.Book.Crossing.lamports_of (by rw [k]; decide)]; simp
      · subst e; rw [PanZk.Zkvm.SolanaSquared.Book.Crossing.lamports_token k]; simp [PanZk.Zkvm.SolanaSquared.Book.mintAsset_ne_native H d.kind mint]
    rw [List.length_cons, show n + (ds.length + 1) = n + 1 + ds.length by omega, PanZk.Zkvm.PrivateL3.paidIn_next at_ (by omega), ih, both]
    simp only [flows_, amt, List.map_cons, List.sum_cons]
    omega

/-- **Every instruction keeps the ledger under the root**, whoever sent it, when what it changed of the root, the inbox or the exits was proved. -/
theorem grounded_acts [Nonempty P] (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) (takes : Takes H Q π be inst) {now : Nat} {p p' : Port} {ps : List (Dg × Nat)} (h : Acts H Q N vault now p ps p')
    (reached : Reached H Q N vault p.v) (proved : Moved p.v p'.v → Proved H Q π cfg be inst p.v p'.v) {s₀ : L2State} (g : Grounded H Q cfg be s₀ p.v) : Grounded H Q cfg be s₀ p'.v := by
  obtain ⟨before, s, run, u, i, homed⟩ := g
  obtain ⟨l, el⟩ := acts_deposits h
  have k := PanZk.Zkvm.SolanaSquared.Book.reached_kept reached
  by_cases q : p'.v.root = p.v.root ∧ p'.v.inbox = p.v.inbox ∧ p'.v.exits = p.v.exits
  · obtain ⟨er, ei, ex⟩ := q
    have taken : p'.v.taken = p.v.taken := by
      unfold Vault.taken
      rw [ei, el, List.take_append_of_le_length k.inbox]
    exact ⟨before, s, run, ⟨u.good, u.within, u.asked, by rw [er]; exact u.root, u.backed, by rw [taken, ex]; exact u.vault⟩, by rw [ei]; exact i, homed⟩
  · obtain ⟨ds, es, c, nd, ei, et, ex⟩ := proved q
    obtain ⟨acts, s', all, run', g', w', ri', e', i', exits, homed'⟩ := checked_runs nb bc takes c u.good u.within u.asked u.root.symm (by rw [i]; exact nd) homed
    obtain ⟨_, gains⟩ := PanZk.Zkvm.PrivateL3.vault_gains native acts all
    rw [i', i, exits, exits_amt, brought nd, u.vault] at gains
    refine ⟨before ++ acts, s', run.append run', ⟨g', w', ri', e'.symm, backed_stays all u.backed, ?_⟩, by rw [i', i, ei], homed'⟩
    rw [gains]
    rw [et, ex, amt_append]
    simp only [flows_]
    omega

/-- A decoded transaction committed at this slot. The fee, the keys that the bank
admitted as writable, and their before and after images belong to this one run. -/
def NativeRun (r : Reading) (name : Svm.Pubkey → PanZk.Zkvm.SolanaSquared.Key)
    (decode : M → Option (Dg × Svm.Txn)) (b : Svm.SlotBank) (slot : Nat) (m : M) (tx : Dg) (fee : Word) (items : List EvItem) : Prop :=
  ∃ (t : Svm.Txn) (next : Svm.SlotBank) (o : Svm.ExecutedTxn),
    decode m = some (tx, t) ∧ b.slot = slot ∧
    Svm.executeTxn b.toBank t = .ok (.executed o none) ∧ b.commit t (.executed o none) = .ok next ∧
    fee.toNat = o.signatureFee + o.admitted.budget.priorityFee ∧
    ∀ k old new, EvItem.write k old new ∈ items →
      ∃ (i : Nat) (p : Svm.Pubkey), o.admitted.keys[i]? = some p ∧ o.admitted.writable[i]? = some true ∧ name p = wide k ∧
        old = (b.account p).map r.account ∧ new = r.account (next.get p)

/-- The native transaction selected by this action, with the result from the
entry point it actually used. -/
def NativeUse (N : Native M) (e : Exec (Evident M)) (m : M) (tx : Dg) (fee : Word) (items : List EvItem) : Prop :=
  (e.evidence = .bytecode (.inl (.tx m)) ∧ N.carries m = some (tx, fee, items)) ∨
  (e.evidence = .ordered (.inl (.tx m)) ∧ N.ordered m = some (tx, fee, items))

/-- Check the bank's clock only for the message selected by the step. Other
messages in the same interpreter can have banks from earlier or later slots. -/
def AtBankSlot (bank : M → Svm.SlotBank) (s : L2State) (e : Exec (Evident M)) : Prop :=
  ∀ m, e.evidence = .bytecode (.inl (.tx m)) ∨ e.evidence = .ordered (.inl (.tx m)) →
    (bank m).slot = s.slot

/-- The selected transaction ran on its designated bank at the actual
pre-state slot. The other transactions of the ledger have their own slots. -/
def NativeRuns (r : Reading) (name : Svm.Pubkey → PanZk.Zkvm.SolanaSquared.Key)
    (decode : M → Option (Dg × Svm.Txn)) (bank : M → Svm.SlotBank)
    (N : Native M) (s : L2State) (e : Exec (Evident M)) : Prop :=
  ∀ m tx fee items, NativeUse N e m tx fee items →
    NativeRun r name decode (bank m) s.slot m tx fee items

/-- Derive effects directly from the bank's writable account indices. -/
def nativeEffect (r : Reading) (key : Svm.Pubkey → Dg) (b next : Svm.SlotBank) (o : Svm.ExecutedTxn)
    (i : Nat) : Option EvItem :=
  match o.admitted.keys[i]? with
  | some p => if o.admitted.writable[i]? = some true then
      some (.write (key p) ((b.account p).map r.account) (r.account (next.get p))) else none
  | none => none

/-- A concrete producer for either entry point. An ordered run starts with the queue marker. -/
noncomputable def runNative (r : Reading) (key : Svm.Pubkey → Dg) (decode : M → Option (Dg × Svm.Txn))
    (bank : M → Svm.SlotBank) (ordered : Bool) (m : M) : Option (Dg × Word × List EvItem) :=
  match decode m with
  | some (tx, t) =>
    let b := bank m
    match Svm.executeTxn b.toBank t with
    | .ok (.executed o none) =>
      match b.commit t (.executed o none) with
      | .ok next =>
        let charge := o.signatureFee + o.admitted.budget.priorityFee
        if charge < 2 ^ 64 then
          let es := (List.range o.admitted.keys.size).filterMap (nativeEffect r key b next o)
          some (tx, BitVec.ofNat 64 charge, if ordered then .posted :: es else es)
        else none
      | _ => none
    | _ => none
  | _ => none

theorem runNative_ok {r : Reading} {key : Svm.Pubkey → Dg} {decode : M → Option (Dg × Svm.Txn)}
    {bank : M → Svm.SlotBank} {ordered : Bool} {m : M} {tx : Dg} {fee : Word} {items : List EvItem}
    (h : runNative r key decode bank ordered m = some (tx, fee, items)) :
    NativeRun r (fun p => wide (key p)) decode (bank m) (bank m).slot m tx fee items := by
  unfold runNative at h
  split at h <;> try contradiction
  rename_i tx' t dec
  dsimp only at h
  split at h <;> try contradiction
  rename_i o ran
  split at h <;> try contradiction
  rename_i next committed
  split at h <;> try contradiction
  rename_i fits
  cases h
  refine ⟨t, next, o, dec, rfl, ran, committed, ?_, ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  · intro k old new mem
    have inside : EvItem.write k old new ∈
        (List.range o.admitted.keys.size).filterMap (nativeEffect r key (bank m) next o) := by
      split at mem
      · exact (List.mem_cons.mp mem).resolve_left (by intro e; cases e)
      · exact mem
    obtain ⟨i, _, effect⟩ := List.mem_filterMap.mp inside
    unfold nativeEffect at effect
    split at effect <;> try contradiction
    rename_i p kp
    split at effect <;> try contradiction
    rename_i writable
    cases effect
    exact ⟨i, p, kp, writable, rfl, rfl, rfl⟩

/-- A single interpreter for the whole run. Both entry points use each
message's own bank, independently of the slot of any other action. -/
noncomputable def bankNative (N : Native M) (r : Reading) (key : Svm.Pubkey → Dg)
    (decode : M → Option (Dg × Svm.Txn)) (bank : M → Svm.SlotBank) : Native M :=
  { N with carries := runNative r key decode bank false, ordered := runNative r key decode bank true }

theorem bank_native_runs (N : Native M) (r : Reading) (key : Svm.Pubkey → Dg)
    (decode : M → Option (Dg × Svm.Txn)) (bank : M → Svm.SlotBank)
    {s : L2State} {e : Exec (Evident M)} (at_ : AtBankSlot bank s e) :
    NativeRuns r (fun p => wide (key p)) decode bank (bankNative N r key decode bank) s e := by
  rintro m tx fee items (⟨ev, got⟩ | ⟨ev, got⟩)
  · rw [← at_ m (.inl ev)]
    exact runNative_ok (ordered := false) got
  · rw [← at_ m (.inr ev)]
    exact runNative_ok (ordered := true) got

/-- A tuple for a message that fails decoding cannot justify the native
branch selected by this action. -/
#tooth tooth_native_undecodable : ∀ {r : Reading} {name : Svm.Pubkey → PanZk.Zkvm.SolanaSquared.Key}
    {decode : M → Option (Dg × Svm.Txn)} {bank : M → Svm.SlotBank} {N : Native M} {s e m tx fee items},
    NativeRuns r name decode bank N s e → decode m = none → ¬ NativeUse N e m tx fee items := by
  intro r name decode bank N s e m tx fee items runs bad use
  obtain ⟨_, _, _, dec, -⟩ := runs m tx fee items use
  rw [bad] at dec
  cases dec

/-- A nonempty write has the execution of the very message in the evidence.
The native cases require the interpreter agreement for both entry points.
The closed book supplies its own run of the indicated order. -/
theorem written {N : Native M} {s s' : L2State} {e : Exec (Evident M)} {r : Reading}
    {name : Svm.Pubkey → PanZk.Zkvm.SolanaSquared.Key} {decode : M → Option (Dg × Svm.Txn)}
    {bank : M → Svm.SlotBank} (runs : NativeRuns r name decode bank N s e)
    (h : PanZk.Zkvm.SolanaSquared.apply cfg (everything H Q π N inst) s (.exec e) = some s') (some_ : e.writes ≠ []) :
    (∃ m tx fee items slot,
      NativeUse N e m tx fee items ∧ PanZk.Zkvm.SolanaSquared.statementOf s e = stOf tx slot fee items ∧
      s.slot = slot.toNat ∧ NativeRun r name decode (bank m) s.slot m tx fee items) ∨
    ∃ o : Order, e.evidence = .ordered (.inr (.some o)) ∧ o.Runs H ∧ RunsHere π inst o.here ∧
      PanZk.Zkvm.SolanaSquared.statementOf s e = stOf (o.tx H π) o.slot feeW (o.items H π) := by
  classical
  obtain ⟨_, evid, _⟩ := PanZk.Zkvm.SolanaSquared.clear_some (PanZk.Zkvm.SolanaSquared.exec_clears h).2
  have acc := evid.resolve_left some_
  cases ev : e.evidence with
  | bytecode p =>
    rw [ev] at acc
    rcases p with p | p
    · cases p with
      | tx m =>
        obtain ⟨tx, fee, items, slot, a, b⟩ := of_decide_eq_true acc
        have atSlot : s.slot = slot.toNat := congrArg PanZk.Zkvm.SolanaSquared.SvmStatement.slot b
        have used : NativeUse N e m tx fee items := .inl ⟨ev, a⟩
        exact .inl ⟨m, tx, fee, items, slot, used, b, atSlot, runs m tx fee items used⟩
      | _ => cases acc
    · cases acc
  | ordered p =>
    rw [ev] at acc
    rcases p with p | p
    · cases p with
      | tx m =>
        obtain ⟨tx, fee, items, slot, a, b⟩ := of_decide_eq_true acc
        have atSlot : s.slot = slot.toNat := congrArg PanZk.Zkvm.SolanaSquared.SvmStatement.slot b
        have used : NativeUse N e m tx fee items := .inr ⟨ev, a⟩
        exact .inl ⟨m, tx, fee, items, slot, used, b, atSlot, runs m tx fee items used⟩
      | _ => cases acc
    · cases p with
      | none => cases acc
      | some o =>
        obtain ⟨runs, names, -, st⟩ := of_decide_eq_true acc
        exact .inr ⟨o, rfl, runs, names, st⟩
  | builtin p => rw [ev] at acc; rcases p with p | p <;> cases acc

/-- Executing a native step again at a different ledger slot cannot reuse
its original bank, even with the same message and visible effects. -/
#tooth tooth_native_wrong_slot : ∀ {r : Reading} {name : Svm.Pubkey → PanZk.Zkvm.SolanaSquared.Key}
    {decode : M → Option (Dg × Svm.Txn)} {bank : M → Svm.SlotBank} {N : Native M}
    {s s' : L2State} {e : Exec (Evident M)} {m : M},
    (e.evidence = .bytecode (.inl (.tx m)) ∨ e.evidence = .ordered (.inl (.tx m))) →
    (bank m).slot ≠ s.slot → e.writes ≠ [] →
    PanZk.Zkvm.SolanaSquared.apply cfg (everything H Q π N inst) s (.exec e) = some s' →
    ¬ NativeRuns r name decode bank N s e := by
  intro r name decode bank N s s' e m ev wrong writes h runs
  rcases written runs h writes with ⟨m', _, _, _, _, used, _, _, _, _, _, _, slot, -⟩ | ⟨o, closed, -⟩
  · rcases used with ⟨which, -⟩ | ⟨which, -⟩ <;> rcases ev with ev | ev <;>
      rw [ev] at which <;> cases which <;> exact wrong slot
  · rcases ev with ev | ev <;> rw [ev] at closed <;> cases closed
end

end SolanaLift.SolanaSquared.Whole

#assert_std_axioms SolanaLift.SolanaSquared.Whole.everything_takes SolanaLift.SolanaSquared.Whole.checked_runs SolanaLift.SolanaSquared.Whole.grounded_opened SolanaLift.SolanaSquared.Whole.grounded_acts
  SolanaLift.SolanaSquared.Whole.runNative_ok SolanaLift.SolanaSquared.Whole.bank_native_runs
  SolanaLift.SolanaSquared.Whole.written SolanaLift.SolanaSquared.Whole.tooth_native_wrong_slot
  SolanaLift.SolanaSquared.Whole.tooth_native_undecodable SolanaLift.SolanaSquared.Whole.Waits.acts
