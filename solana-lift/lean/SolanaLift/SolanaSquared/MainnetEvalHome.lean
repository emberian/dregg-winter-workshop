-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalSettledLedger
import PanZk.Zkvm.SolanaSquaredHomeDirectory
import PanZk.Zkvm.SolanaSquaredBook.Rotation

/-!
# Which key controls an account after settlement?

`settled_home` starts with the first ledger and a sequence of receipts of
one vault, newest first as in the runtime history. The caller supplies
the settlement inputs, their order, the joins of roots and cursors, and
the initial hash queries. No intermediate ledger or actions are inputs.

`InstOf` gives an instance for each batch. Its chain and book are existential.
An old handover signed for one instance need not verify for another. Every
step gives an ideal run under its actual instance and either key origins
under that instance or an earlier upgrade under another one. The latter is
a statement about the selected actions, independent of the five exceptional
outcomes of `settled_ledger`. Batches without upgrades impose no such pin.
-/

namespace SolanaLift.SolanaSquared.Whole

open SolanaLift.Asm SolanaLift.Vault SolanaLift.LastProof Dsig.LastProof.Ext Dsig.Piop
open SolanaLift.Vault.Clean (SettleInput wordsAt v3StateRoot)
open PanZk.Zkvm.SolanaSquared (Action Agreed Backend Config Deposit Digest Ideal Key L2State
  VkAccount applyAll firstOfNext get)
open PanZk.Zkvm.SolanaSquared.Home (Origins Covers)
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {ι M : Type} {d : Deployment Ext ι M} {vault : Dg} {H : Comp} {Q : Asked}
  {π : Permutation} {deposits : List Deposit} {g st : L2State}

/-- Settlement inputs independent of the ledger that will be recovered. -/
structure HomeInput (vault : Dg) (H : Comp) (deposits : List Deposit) where
  r : Past_
  receipt : Dg
  request : SettleInput r vault receipt
  P : Type
  R : Room Ext
  c : Check Ext P
  plan : Plan
  input : Bytes
  state : Bytes
  base : UInt64
  evidence : MultiEvidence R c plan input state base
  room : CustodyRoom R custodyBookWords
  same : ReceiptAt (r.before receipt) state base
  start : Nat
  own : List Record
  before : Dg
  few : own.length < 2 ^ 64
  chained : (frameOf c.stmt).inbox = if own = [] then Dg.zero else linked keccakF24 before own
  consumed : (frameOf c.stmt).consumedTo = w64 start + w64 own.length
  queue : ∀ j (hj : j < own.length), deposits[start + j]? = some (depositOf H own[j])

/-- This receipt has one of the original five exceptional outcomes. -/
def HomeInput.Exception (Q : Asked) (π : Permutation) (b : HomeInput vault H deposits) : Prop :=
  b.c.Unlucky b.R ∨ b.evidence.view.Broke ∨ b.c.Groundless H Q π b.R ∨ Broken H Q ∨
    PrefixConflict H (frameOf b.c.stmt) b.start b.before b.own

/-- The selected settlements connect at the observed vault roots and natural
inbox positions. Intervening calls are allowed. Completeness of the selection
and persistence of account data between calls are separate questions. -/
inductive HomeChain (g : L2State) : List (HomeInput vault H deposits) → List UInt64 → Nat → Prop where
  | start {root : List UInt64} (under : rootIs (rootOf H g) root) : HomeChain g [] root g.inbox
  | next {bs : List (HomeInput vault H deposits)} (b : HomeInput vault H deposits)
      (past : HomeChain g bs (wordsAt (b.r.before vault) v3StateRoot) b.start) :
      HomeChain g (b :: bs) (wordsAt (b.r.after vault) v3StateRoot) (b.start + b.own.length)

/-- The instances and actions are those extracted for the earlier receipts. -/
def OtherUpgrade (log : List (Dg × List (Action Seal))) (inst : Dg) : Prop :=
  ∃ entry ∈ log, entry.1 ≠ inst ∧ ∃ k vk skip auth p, Action.upgrade k vk skip auth p ∈ entry.2

/-- Each settlement retains its full ledger witness and the ideal result on
the very same actions. Only key history requires agreement across instances. -/
inductive HomeRun (Q : Asked) (π : Permutation) (g : L2State) :
    List (HomeInput vault H deposits) → List (Dg × List (Action Seal)) → L2State → Prop where
  | start : HomeRun Q π g [] [] g
  | next {bs log st st' inst here ds es acts} {b : HomeInput vault H deposits}
      (past : HomeRun Q π g bs log st)
      (batch : SettledActions H Q π (bookCfg H Q deposits) b.c.stmt (wordsAt (b.r.after vault) v3StateRoot)
        st b.own inst here ds es acts st')
      (account : let cfg := bookCfg H Q deposits
                 let be := closedBackend H Q π inst
                 Ideal.Run (fun s a k => Agreed cfg be s k a) L2State.ideal cfg be st acts st' ∧
                   (OtherUpgrade log inst ∨ Origins cfg be g st ∧ Origins cfg be g st')) :
      HomeRun Q π g (b :: bs) ((inst, acts) :: log) st'

variable {bs : List (HomeInput vault H deposits)} {log : List (Dg × List (Action Seal))}
  {number : Key → Word}

/-- The step selected in this receipt really replaces the key at the same
address. The previous key authorized the new one for this batch's instance
and the nonce used, which includes any skipped positions. -/
theorem SettledActions.upgrade_says {cfg : Config} {stmt : List Nat} {root : List UInt64}
    {own : List Record} {inst : Dg} {here : Word × Word × Word} {ds es : List Crossing}
    {acts front back : List (Action Seal)} {st' : L2State} {k : Key} {next : Digest}
    {skip : Nat} {auth p : Seal}
    (b : SettledActions H Q π cfg stmt root st own inst here ds es acts st')
    (atStep : acts = front ++ .upgrade k next skip auth p :: back) :
    ∃ (s t : L2State) (v : VkAccount) (old key newKey : Dg) (n : Word),
      applyAll cfg (closedBackend H Q π inst) st front = some s ∧
      PanZk.Zkvm.SolanaSquared.apply cfg (closedBackend H Q π inst) s (.upgrade k next skip auth p) = some t ∧
      get k s.accounts = some (.vk v) ∧
      get k t.accounts = some (.vk { v with vk := next, nonce := firstOfNext (v.nonce + skip) }) ∧
      v.vk = wide old ∧ k = wide key ∧ next = wide newKey ∧ v.nonce + skip = n.toNat ∧
      ChainIn H Q Dg.zero (handoverOf key newKey n) ∧
      Says H Q old n.toNat (chain H (changeOf H old key newKey n inst)) := by
  classical
  obtain ⟨s, t, before, step, _⟩ := b.laws.each front _ back atStep
  obtain ⟨v, was, now, hand, _⟩ := change_keeps_the_account step
  obtain ⟨old, key, newKey, n, hv, hk, hn, count, queried, _, says⟩ := of_decide_eq_true hand
  exact ⟨s, t, v, old, key, newKey, n, before, step, was, now, hv, hk, hn, count, queried, says⟩

/-- Recover all origins under any verifier that recognizes the past handovers. -/
theorem HomeRun.origins (past : HomeRun Q π g bs log st)
    (checked : PanZk.Zkvm.SolanaSquared.Home.check H number g.accounts = true)
    {be : Backend Seal}
    (covers : ∀ entry ∈ log, Covers (bookCfg H Q deposits) (closedBackend H Q π entry.1) be entry.2) :
    Origins (bookCfg H Q deposits) be g st := by
  induction past with
  | start => exact PanZk.Zkvm.SolanaSquared.Home.begin_at checked
  | next _ batch _ ih =>
    exact (ih (fun entry mem => covers entry (List.mem_cons_of_mem _ mem))).advance
      batch.run (covers _ List.mem_cons_self)

/-- A run with no earlier upgrade under a different instance needs no
assumption about any verifier. In particular this holds at the first receipt. -/
theorem HomeRun.at_instance (past : HomeRun Q π g bs log st)
    (checked : PanZk.Zkvm.SolanaSquared.Home.check H number g.accounts = true)
    {inst : Dg} (one : ¬ OtherUpgrade log inst) :
    Origins (bookCfg H Q deposits) (closedBackend H Q π inst) g st := by
  apply past.origins checked
  intro entry mem k vk skip auth p up
  have same : entry.1 = inst := Classical.byContradiction fun ne =>
    one ⟨entry, mem, ne, k, vk, skip, auth, p, up⟩
  rw [same]
  exact fun _ _ h => h

/-- The debit guarantee depends only on the current batch, even if a
handover from a different instance prevents reuse of its key history. -/
private theorem ideal_debits {cfg : Config} {be : Backend Seal} {acts : List (Action Seal)}
    {s t : L2State} (run : applyAll cfg be s acts = some t) :
    Ideal.Run (fun st a k => Agreed cfg be st k a) L2State.ideal cfg be s acts t := by
  induction acts generalizing s with
  | nil => obtain rfl := Option.some.inj run; exact .done _
  | cons act tail ih =>
    simp only [applyAll] at run
    split at run
    · cases run
    · rename_i m step
      exact .step step ⟨fun _ _ less => PanZk.Zkvm.SolanaSquared.nobody_else_debits step less⟩ (ih run)

/-- From the initial records through the custody program. The post-state of
each successful receipt supplies all ledger premises of the next one. -/
theorem settled_home (a : CleanAssumes d)
    (checked : PanZk.Zkvm.SolanaSquared.Home.check H number g.accounts = true)
    (good : Good g) (within : StateIn H Q g) (asked : RootIn H Q g)
    {root : List UInt64} {cursor : Nat} (chain : HomeChain g bs root cursor)
    (ordered : (bs.map HomeInput.r).Sublist d.setup.runs) :
    (∃ b ∈ bs, b.Exception Q π) ∨
    ∃ log st, HomeRun Q π g bs log st ∧ Good st ∧ StateIn H Q st ∧ RootIn H Q st ∧
      rootIs (rootOf H st) root ∧ st.inbox = cursor := by
  induction chain with
  | start under => exact .inr ⟨[], g, .start, good, within, asked, under, rfl⟩
  | @next bs b _ ih =>
    have member : b.r ∈ d.setup.runs := ordered.subset List.mem_cons_self
    have earlier := (List.sublist_cons_self b.r (bs.map HomeInput.r)).trans ordered
    rcases ih earlier with ⟨bad, mem, err⟩ | ⟨log, s, past, gs, ws, rs, pre, pos⟩
    · exact .inl ⟨bad, List.mem_cons_of_mem _ mem, err⟩
    by_cases broken : Broken H Q
    · exact .inl ⟨b, List.mem_cons_self, .inr (.inr (.inr (.inl broken)))⟩
    have settled := settled_ledger (π := π) a member b.request b.evidence b.room b.same
      (bookCfg_ok broken deposits) gs ws rs pre b.own b.before b.few b.chained
      (by rw [pos]; exact b.consumed) (by rw [pos]; exact b.queue)
    rw [pos] at settled
    rcases settled with err | err | err | err | err | ⟨inst, here, ds, es, acts, t, batch⟩
    · exact .inl ⟨b, List.mem_cons_self, .inl err⟩
    · exact .inl ⟨b, List.mem_cons_self, .inr (.inl err)⟩
    · exact .inl ⟨b, List.mem_cons_self, .inr (.inr (.inl err))⟩
    · exact .inl ⟨b, List.mem_cons_self, .inr (.inr (.inr (.inl err)))⟩
    · exact .inl ⟨b, List.mem_cons_self, .inr (.inr (.inr (.inr err)))⟩
    refine .inr ⟨(inst, acts) :: log, t, .next past batch ?_, batch.effects.good,
      batch.effects.stateIn, batch.effects.rootIn, batch.root, by rw [batch.effects.cursor, pos]⟩
    by_cases other : OtherUpgrade log inst
    · exact ⟨ideal_debits batch.run, .inl other⟩
    have start := past.at_instance checked other
    obtain ⟨ideal, finish⟩ := start.ideal batch.run
    exact ⟨ideal, .inr ⟨start, finish⟩⟩

open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.SolanaSquared (AllHomed Homed Handed)
open PanZk.Zkvm.SolanaSquared.Home.Directory (start firstKey address)

/-- The same nonempty ledger also supplies the initial ledger predicate in
`Whole.Batch`. Its native backing, inbox and initial key origins require
only the two query premises already used for the custody theorem. -/
theorem directory_genesis {P : Type} (be : Backend P) (ds : List Deposit)
    (within : StateIn turbo Q start) (asked : RootIn turbo Q start) :
    Genesis turbo Q (bookCfg turbo Q ds) be start where
  good := PanZk.Zkvm.SolanaSquared.Home.Directory.start_good
  within := within
  asked := asked
  first := rfl
  backed := by unfold Backed; decide
  empty := by decide
  homed := (PanZk.Zkvm.SolanaSquared.Home.begin_at
    PanZk.Zkvm.SolanaSquared.Home.Directory.checked).all

/-- The no-pool custody network with just the note-box key registered. For
the newest settlement the statement gives the debit guarantee directly.
Absent a conflicting earlier upgrade, every key account has an origin and
the directory still exists under the authority of its specific first key.
The opening root and the initial state and root queries remain inputs. -/
theorem settled_directory (a : CleanAssumes d)
    (within : StateIn turbo Q start) (asked : RootIn turbo Q start)
    {b : HomeInput vault turbo deposits} {earlier : List (HomeInput vault turbo deposits)}
    {root : List UInt64} {cursor : Nat} (joined : HomeChain start (b :: earlier) root cursor)
    (ordered : ((b :: earlier).map HomeInput.r).Sublist d.setup.runs) :
    (∃ bad ∈ b :: earlier, bad.Exception Q (keccakPerm 12)) ∨
    ∃ log s t inst here ds es acts,
      let cfg := bookCfg turbo Q deposits
      let be := closedBackend turbo Q (keccakPerm 12) inst
      HomeRun Q (keccakPerm 12) start earlier log s ∧
      SettledActions turbo Q (keccakPerm 12) cfg b.c.stmt root s b.own inst here ds es acts t ∧
      t.inbox = cursor ∧
      Ideal.Run (fun st act k => Agreed cfg be st k act) L2State.ideal cfg be s acts t ∧
      (OtherUpgrade log inst ∨ AllHomed cfg be t ∧
        ∃ v, get (wide address) t.accounts = some (.vk v) ∧ v.floor = none ∧
          Homed cfg be (wide address) v ∧ Handed cfg be (wide address) (wide firstKey) v.vk) := by
  rcases settled_home (π := keccakPerm 12) a PanZk.Zkvm.SolanaSquared.Home.Directory.checked
      PanZk.Zkvm.SolanaSquared.Home.Directory.start_good within asked joined ordered with
    err | ⟨_, t, runs, _, _, _, _, cursorEq⟩
  · exact .inl err
  cases joined
  cases runs with
  | next past batch account =>
    refine .inr ⟨_, _, _, _, _, _, _, _, past, batch, cursorEq, account.1, ?_⟩
    rcases account.2 with other | ⟨_, finish⟩
    · exact .inl other
    obtain ⟨v, atKey, floor, byFirst⟩ := finish.first _ _
      (PanZk.Zkvm.SolanaSquared.Home.Directory.present firstKey _)
    exact .inr ⟨finish.all, v, atKey, floor, finish.all _ _ atKey, byFirst⟩

#assert_std_axioms SettledActions.upgrade_says HomeRun.origins HomeRun.at_instance settled_home
  directory_genesis settled_directory

end SolanaLift.SolanaSquared.Whole
