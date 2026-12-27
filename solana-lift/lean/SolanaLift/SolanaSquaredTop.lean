-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredClaims
import SolanaLift.SbpfZkExec.EveryLayer
import PanZk.Zkvm.AccountHomes
import PanZk.Zkvm.PrivateL3Svm
import PanZk.Zkvm.SolanaSquaredIdeal
import PanZk.Zkvm.SolanaSquaredBook.MempoolLive

/-!
# SolanaSquared, from Solana's runtime up

What settles is what the runtime does, and nobody can hold it. This file puts together what the others prove, and says it of `Svm.bpfExecute` and `Svm.executeInstrN`, the
Lean semantics of the Solana runtime.

* `settled_batch_is_the_runtimes` (**safety**): a proof of the step book was checked and its claims were shown (`Checks`). Then the settled root is the one some actions of the kernel lead to.
  Every Solana account they write is what `Svm.bpfExecute` left, from the account the ledger had. Every account of a key moved by its own key. Of each asset, what the
  ledger holds changed by what the vault took in less what it paid. No signer is in the hypotheses.
* `settled_batch_is_ideal` (**safety, seen from an address**): such a batch is a run of a ledger that has nothing but balances (`Ideal`), in which only who agreed is debited; and an address names its key.
* `proved_run_everywhere`, `accounts_have_one_home` (**layers**): `AccountHomes` is about accounts on many layers and any relation `Runs`. Here `Runs` is the runtime's outcome, the same in the
  environment of every layer (`SvmRuns`). A proved run of the book is such, of a program that invokes none, and so is a satisfied conservation step of a System transfer
  (`system_step_everywhere`). So an account is in one place with one content, a program does to it below what it does on Solana, and it can come home.
* `nobody_holds_it` (**liveness**): an entry of the queue is taken or returned by a slot its sender can compute. Key holders who say nothing stop no batch. A vault whose committee is gone is frozen by
  anybody, and then pays every deposit, every exit, and every account whose holder can show what its key asks, a proof under any key among it.
* `solana_squared`: **safety and liveness meet.** A vault that was opened over an empty ledger and moved by checked batches, and by whatever else it does, has a ledger under its root
  whose accounts it can pay (`WindOut` takes that as given of its last settlement). So when it is frozen everybody is paid.
* `ledgers_in_ledgers`: a ledger settled in this one makes nothing here. Of the kernel at any depth that is `PanZk.Zkvm.LedgersAtAnyDepth.ledgers_at_any_depth`; the last clause here is of a tree of
  balances (`FractalSolanaSquared.Inst`), in which a child may also report what it likes.

**What is assumed**, as hypotheses and by name: the book's hash has no collision among the blocks it was asked (`Broken`, or `RequiredClash` in every sufficient subset of a transaction's evidence), and that a finished check is of a proof whose run exists
(`BookStep`, `BookRun`), which is the soundness of the proof system. What L1 reads itself is a function in `Native`, and that the program computes it is not proved here.

**Who has `Checks`.** A receiver of a batch that comes with its bundle: a committee's member, a light client, or whoever checks one proof folded over the bundle. The L1 program as it is
takes a proof that leaves no claim, or carries a claimed message out itself (`Native.carries`). That this is the runtime's execution is compared in tests and not proved, so for a batch settled that way
`L1Claims.l1_claims_chain_settles` is what holds, and not the clause here about `Svm.bpfExecute`. The rest, and all of the liveness, does not depend on which of the two it was.
-/

namespace SolanaLift.SolanaSquared
open Svm SolanaLift.SbpfZkExec SolanaLift.Refine SolanaLift.PartialConservation PanZk.Zkvm
open PanZk.Zkvm.SolanaSquared (Backend Config L2State Exec Action SvmStatement Evidence applyAll statementOf get native supply net VkAccount Updated Upgraded)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked Dg Word Left BookStep BookCfg TakesSigs Discharge Good StateIn RootIn NextDeposits Crossing rootOf chain
  ChainIn inBlocks outBlocks zeroAc exitsOf w64 amt Native Seen l1Backend l1Backend_sigs Backed backed_stays Vault Under Reached Takes lam out slot enc nar
  stand legs exitLeg proofAge Mail Running Alone Goes)

set_option autoImplicit false

/-! ## Safety -/

section Safety

variable {M : Type} {K : SbpfWordSem.Dig → SbpfWordSem.Dig → SbpfWordSem.Dig} {H : Comp} {Q : Asked}

/-- What a batch is checked with: L1's reading of keys (`l1Backend`), and executions of the sBPF book for what programs wrote. -/
noncomputable abbrev l1WithRuns (K : SbpfWordSem.Dig → SbpfWordSem.Dig → SbpfWordSem.Dig) (env : ExecEnv) (r : Reading) (H : Comp) (Q : Asked) (N : Native M) (inst : Dg) :
    Backend (Seen M ⊕ List (BookRun K)) := withRuns K env r (l1Backend H Q N inst)

/-- **What is checked of a batch** that takes the ledger from the root `pre` to `post`, takes in `ds` and pays `es`: a proof of the step book, whose outputs name the deposits, the exits and
the claims; and each claim shown, those of keys by what L1 reads, those of writes by executions of the sBPF book. No signer is asked. -/
inductive Checks (K : SbpfWordSem.Dig → SbpfWordSem.Dig → SbpfWordSem.Dig) (env : ExecEnv) (r : Reading) (H : Comp) (Q : Asked) (N : Native M) (inst pre post : Dg)
    (ds es : List Crossing) : Prop where
  | mk {x : Left} {n : Word} {bundle : List (Discharge (Seen M ⊕ List (BookRun K)))} (proof : BookStep H Q pre inst post x) (hin : zeroAc.In H Q x)
      (shown : bundle.all (Discharge.ok (H := H) (l1WithRuns K env r H Q N inst)) = true) (hb : ∀ d ∈ bundle, d.Hashed H Q inst)
      (hc : ChainIn H Q Dg.zero (bundle.map (Discharge.claim H inst)))
      (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
      (outs : (zeroAc.after H x).words = n :: ((chain H (bundle.map (Discharge.claim H inst))).words ++
        ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words)))

/-- **A settled batch is the runtime's.** It was checked (`Checks`), and `s` is the ledger under the vault's root. Then, unless blocks that were hashed collide, some actions of the kernel lead from `s` to a
state under the new root, and:

* they take in the deposits `ds` and pay exactly the exits `es`;
* of every asset, what the ledger holds changes by what the vault gains, so a backed ledger stays backed;
* **every write of a Solana account is one `Svm.bpfExecute` made**, with a successful outcome, starting from the accounts the ledger held there (`Ran`);
* an account of a key changes only by a leg its own key accepts, a change of key it agreed to, or a deposit to it, and keeps its floor. -/
theorem settled_batch_is_the_runtimes {cfg : Config} {env : ExecEnv} {r : Reading} {N : Native M} (bc : BookCfg H Q cfg) {pre inst post : Dg}
    {ds es : List Crossing} (checks : Checks K env r H Q N inst pre post ds es)
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = pre) (nd : NextDeposits H Q cfg s.inbox ds) :
    PanZk.Zkvm.SolanaSquared.Book.Broken H Q ∨
      ∃ (acts : List (Action (Seen M ⊕ List (BookRun K)))) (s' : L2State), applyAll cfg (l1WithRuns K env r H Q N inst) s acts = some s' ∧
        Good s' ∧ StateIn H Q s' ∧ RootIn H Q s' ∧ rootOf H s' = post ∧ s'.inbox = s.inbox + ds.length ∧
        acts.flatMap exitsOf = es.map (fun e => e.pays H) ∧
        (∀ a, cfg.counted a = true → supply s' a - supply s a = net s'.vault a - net s.vault a) ∧ (Backed s → Backed s') ∧
        (∀ before e after, acts = before ++ .exec e :: after → e.writes ≠ [] →
          (∃ m, applyAll cfg (l1WithRuns K env r H Q N inst) s before = some m) ∧
            (∃ runs, (e.evidence = .bytecode (.inr runs) ∨ e.evidence = .ordered (.inr runs)) ∧ runs ≠ []) ∧
            ∀ m, applyAll cfg (l1WithRuns K env r H Q N inst) s before = some m →
              ∀ runs, e.evidence = .bytecode (.inr runs) ∨ e.evidence = .ordered (.inr runs) →
                Ran env r m e runs ∨ RequiredClash env r (statementOf m e) runs) ∧
        ∀ before a after m m', acts = before ++ a :: after → applyAll cfg (l1WithRuns K env r H Q N inst) s before = some m →
          PanZk.Zkvm.SolanaSquared.apply cfg (l1WithRuns K env r H Q N inst) m a = some m' → ∀ k v, get k m.accounts = some (.vk v) →
          ∃ v', get k m'.accounts = some (.vk v') ∧ v'.floor = v.floor ∧
            (v' = v ∨ (∃ e, a = .exec e ∧ Updated (l1WithRuns K env r H Q N inst) e.tx m.slot k v v') ∨
              (∃ vk skip auth p, a = .upgrade k vk skip auth p ∧ Upgraded cfg (l1WithRuns K env r H Q N inst) m k v v' vk skip auth p) ∨
              ∃ d, cfg.deposits[m.inbox]? = some d ∧ d.to = k ∧ v' = { v with port := PanZk.Zkvm.SolanaSquared.bump d.asset d.amount v.port }) := by
  haveI : Nonempty (Seen M ⊕ List (BookRun K)) := ⟨.inr []⟩
  obtain ⟨proof, hin, shown, hb, hc, hd, he, outs⟩ := checks
  by_cases nb : PanZk.Zkvm.SolanaSquared.Book.Broken H Q
  · exact .inl nb
  refine (PanZk.Zkvm.SolanaSquared.Book.settles_with_claims bc (withRuns_sigs (l1Backend_sigs N inst)) proof hin shown hb hc hd he outs g w ri e nd).imp id ?_
  rintro ⟨_, acts, s', run, g', w', ri', e', _, ex⟩
  refine ⟨acts, s', run, g', w', ri', e', ?_, ex, fun a k => PanZk.Zkvm.SolanaSquared.solanaSquared_zero_inflation a acts run k, backed_stays run,
    fun before x after q some_ => ?_, fun _ a _ m m' _ _ step k v at_ => PanZk.Zkvm.SolanaSquared.vkAccount_needs_its_key step at_⟩
  · obtain ⟨_, _, o₂, _⟩ := PanZk.Zkvm.SolanaSquared.Book.outs_eq outs
    rw [proof.inbox nb g w ri e g' w' ri' e', PanZk.Zkvm.SolanaSquared.Book.inBlocks_inj (PanZk.Zkvm.SolanaSquared.Book.chain_eq nb hin.deposits hd o₂)]
  -- What the program reads itself has no conservation steps by themselves: a write is by a run.
  have kind : ∃ p, x.evidence = .bytecode p ∨ x.evidence = .ordered p := by
    subst q
    have : ∀ {before : List (Action (Seen M ⊕ List (BookRun K)))} {s s' : L2State}, applyAll cfg (l1WithRuns K env r H Q N inst) s (before ++ .exec x :: after) = some s' →
        ∃ m m', PanZk.Zkvm.SolanaSquared.apply cfg (l1WithRuns K env r H Q N inst) m (.exec x) = some m' := by
      intro before
      induction before with
      | nil =>
        intro s s' h
        simp only [List.nil_append, applyAll] at h
        split at h
        · cases h
        · rename_i m a; exact ⟨s, m, a⟩
      | cons b before ih =>
        intro s s' h
        simp only [List.cons_append, applyAll] at h
        split at h
        · cases h
        · exact ih h
    obtain ⟨m, m', h⟩ := this run
    obtain ⟨_, evid, _⟩ := PanZk.Zkvm.SolanaSquared.clear_some (PanZk.Zkvm.SolanaSquared.exec_clears h).2
    have acc := evid.resolve_left some_
    cases ev : x.evidence with
    | bytecode p => exact ⟨p, .inl rfl⟩
    | ordered p => exact ⟨p, .inr rfl⟩
    | builtin p =>
      rw [ev] at acc
      cases p <;> simp [PanZk.Zkvm.SolanaSquared.evidenceOk, withRuns, l1Backend] at acc
  obtain ⟨p, ev⟩ := kind
  obtain ⟨preRan, ⟨runs, rfl, nonempty⟩, ran⟩ := applyAll_ran run before x after p q ev some_
  refine ⟨preRan, ⟨runs, ev, nonempty⟩, fun m at_ rs signed => ran m at_ rs ?_⟩
  exact congrArg Sum.inr (Classical.byContradiction fun different =>
    cannot_substitute_runs ev (Ne.symm different) signed)

/-- **A settled batch is a run of the ideal ledger**, whoever made it, proved it and brought it. Take a ledger in which every account of a key is at the address of one. Then, unless blocks that were hashed
collide, some actions lead to the state under the new root; each takes from those alone who agreed to it (`Agreed`), and in every state on the way an address names its key (`Homed`). No signer is in the
hypotheses, and nothing is said of who anybody is. -/
theorem settled_batch_is_ideal {cfg : Config} {env : ExecEnv} {r : Reading} {N : Native M} (bc : BookCfg H Q cfg) {pre inst post : Dg}
    {ds es : List Crossing} (checks : Checks K env r H Q N inst pre post ds es)
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = pre) (nd : NextDeposits H Q cfg s.inbox ds)
    (homed : PanZk.Zkvm.SolanaSquared.AllHomed cfg (l1WithRuns K env r H Q N inst) s) :
    PanZk.Zkvm.SolanaSquared.Book.Broken H Q ∨ ∃ (acts : List (Action (Seen M ⊕ List (BookRun K)))) (s' : L2State), rootOf H s' = post ∧ Good s' ∧
      PanZk.Zkvm.SolanaSquared.Ideal.Run (fun s a k => PanZk.Zkvm.SolanaSquared.Agreed cfg (l1WithRuns K env r H Q N inst) s k a) L2State.ideal cfg (l1WithRuns K env r H Q N inst) s acts s' ∧
      PanZk.Zkvm.SolanaSquared.AllHomed cfg (l1WithRuns K env r H Q N inst) s' ∧ acts.flatMap exitsOf = es.map (fun e => e.pays H) ∧
      ∀ a, cfg.counted a = true → supply s' a - supply s a = net s'.vault a - net s.vault a := by
  refine (settled_batch_is_the_runtimes bc checks g w ri e nd).imp id ?_
  rintro ⟨acts, s', run, g', _, _, e', _, ex, _⟩
  obtain ⟨ideal, homed', sums⟩ := PanZk.Zkvm.SolanaSquared.every_run_is_ideal acts run homed
  exact ⟨acts, s', e', g', ideal, homed', ex, sums⟩

end Safety

/-! ## One run on every layer -/

section Layers

/-- One instruction, as the runtime's own functions of the environment it runs in: a program's bytecode, or an instruction of any program from the top. -/
inductive Instruction : TxnCtx → (ExecEnv → InstrOutcome) → Prop where
  | bytecode (free : Nat) (t : TxnCtx) (instr : InstrInfo) (cu : Nat) (elf : Svm.Elf.Loaded) :
      Instruction t fun env => bpfExecute (executeInstrN (free + 1) env) env t instr cu ⟨elf, elf.toProgram env.features⟩ false
  | any (free : Nat) (t : TxnCtx) (instr : InstrInfo) (cu : Nat) : Instruction t fun env => executeInstrN (free + 1) env t instr cu

/-- The address of a position of the transaction's table. -/
def addr (t : TxnCtx) (i : Nat) : Pubkey := (t.keys[i]?).getD default

/-- The accounts at the positions `ws`, before and after. -/
def movesOf (t t' : TxnCtx) (ws : List Nat) : List (AccountHomes.Change Pubkey Account) := ws.map fun i => (addr t i, acct t i, acct t' i)

/-- **What a program does to accounts, as the runtime says it, on every layer**: `AccountHomes`'s `Runs`. In the environment of each layer the runtime runs one instruction, successfully,
which leaves the accounts `rs` names as `rs` says and every other as it was. -/
def SvmRuns {L : Type} (envs : L → ExecEnv) (rs : List (AccountHomes.Change Pubkey Account)) : Prop :=
  ∃ (t : TxnCtx) (go : ExecEnv → InstrOutcome) (ws : List Nat), Instruction t go ∧
    ∀ l, (go (envs l)).result = .ok () ∧ rs = movesOf t (go (envs l)).txn ws ∧ ∀ i, i ∉ ws → (go (envs l)).txn.accounts[i]? = t.accounts[i]?

/-- What the layers may differ in: all that a runtime knows beside its features and the size of a heap. -/
structure Elsewhere where
  sysvars : SysvarCache
  stakes : EpochStakes
  slot : Nat
  programs : Array (Pubkey × Account)
  blockhash : ByteArray × Nat
  migration : Option Nat

/-- The environment of a layer that knows `o`. -/
def Elsewhere.env (o : Elsewhere) (env : ExecEnv) : ExecEnv := elsewhere env o.sysvars o.stakes o.slot o.programs o.blockhash o.migration

/-- **A proved run is a run of every layer.** One execution of the sBPF book, of a program that invoked none, is what the runtime does wherever the accounts are. -/
theorem proved_run_everywhere {L : Type} {env : ExecEnv} (others : L → Elsewhere) {free : Nat} {elf : ByteArray} {rc : RuntimeCertificate env.features elf} {t : TxnCtx}
    {instr : InstrInfo} {cu : Nat} {sr : Serialized} {st : SbpfChipletSound.Stmt} {budget : Word} {last : InvokeCtx}
    (run : StatesRun env free rc t instr cu sr st budget [] last) (proved : st.Proves) (small : st.inputLen.toNat < 2 ^ 32) {ws : List Nat}
    (ok : (bpfExecute (executeInstrN (free + 1) env) env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false).result = .ok ())
    (rest : ∀ i, i ∉ ws → (bpfExecute (executeInstrN (free + 1) env) env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false).txn.accounts[i]? = t.accounts[i]?) :
    SvmRuns (fun l => (others l).env env)
      (movesOf t (bpfExecute (executeInstrN (free + 1) env) env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false).txn ws) := by
  refine ⟨t, _, ws, .bytecode free t instr cu rc.loaded, fun l => ?_⟩
  have same := same_on_every_layer run proved small (others l).sysvars (others l).stakes (others l).slot (others l).programs (others l).blockhash (others l).migration
  have same : bpfExecute (executeInstrN (free + 1) ((others l).env env)) ((others l).env env) t instr cu
      ⟨rc.loaded, rc.loaded.toProgram ((others l).env env).features⟩ false = _ := same
  dsimp only
  rw [same]
  exact ⟨ok, rfl, rest⟩

/-- **So is a satisfied conservation step of a System transfer**, with nothing run at all, whatever the layers' environments are. -/
theorem system_step_everywhere {L : Type} (envs : L → ExecEnv) {w : Nat → BitVec 64} (sat : partialConservationStep.Sat w) {t t₁ : TxnCtx} {instr : InstrInfo} {cu : Nat}
    {k₀ k₁ : Pubkey} {a₀ a₁ : Account} (ports : Cpi.SystemPorts t instr w k₀ k₁ a₀ a₁) (units : System.computeUnits ≤ cu) (free : Nat) (push : t.push instr = .ok t₁)
    (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none) :
    SvmRuns envs (movesOf t (Cpi.moved t instr a₀ a₁ (w srcLampPostW).toNat (w dstLampPostW).toNat) [idxOf instr 0, idxOf instr 1]) := by
  refine ⟨t, _, [idxOf instr 0, idxOf instr 1], .any free t instr cu, fun l => ?_⟩
  have settles := step_is_execution sat (.system (env := envs l) ports units) free push noSysvar
  have run := (Cpi.systemStep_discharged ports sat (envs l) free units push noSysvar).runs
  simp only at run
  refine ⟨settles.ok, by rw [run], fun i out => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
  exact settles.others i out.1 out.2

variable {L : Type} [DecidableEq L] {envs : L → ExecEnv} {depth : L → Nat} {may : L → Option Account → Account → Prop}

theorem steps_inv {w w' : AccountHomes.World L Pubkey Account} (h : AccountHomes.Steps (SvmRuns envs) depth may w w') (i : AccountHomes.Inv depth w) :
    AccountHomes.Inv depth w' := by
  induction h with
  | nil => exact i
  | cons s _ ih => exact ih (i.step s)

/-- **Accounts of Solana's own programs across layers.** From a world with nothing on its way, by runs of the runtime, births, departures, returns and deaths of instances:

* an account is in one place, with one content;
* what a run on a layer did is what the runtime does there, and it is that same run of the accounts by their names, wherever each was born;
* when the instances below a layer are dead, each account that left the layer comes back as it last was, on nobody's word. -/
theorem accounts_have_one_home {w₀ w : AccountHomes.World L Pubkey Account} (start : AccountHomes.Inv depth w₀) (steps : AccountHomes.Steps (SvmRuns envs) depth may w₀ w)
    {top : Nat} (deep : ∀ l, depth l < top) :
    (∀ l k s, w.slot l k = some s → ∃ p c, AccountHomes.At w l k p c ∧ ∀ p' c', AccountHomes.At w l k p' c' → p' = p ∧ c' = c) ∧
    (∀ l rs, SvmRuns envs rs → (rs.map (·.1)).Nodup → (∀ r ∈ rs, ∃ m, w.slot l r.1 = some ⟨m, .here r.2.1⟩) →
      (∃ t go ws, Instruction t go ∧ (go (envs l)).result = .ok () ∧ rs = movesOf t (go (envs l)).txn ws) ∧
      ∃ rs' : List (AccountHomes.Change (L × Pubkey) Account), rs'.map (fun x => (x.1.2, x.2)) = rs ∧ (rs'.map (·.1)).Nodup ∧
        (∀ x ∈ rs', AccountHomes.Is w x.1 x.2.1 ∧ AccountHomes.Is { w with slot := AccountHomes.ran w.slot l rs } x.1 x.2.2) ∧
        ∀ r c, r ∉ rs'.map (·.1) → (AccountHomes.Is w r c ↔ AccountHomes.Is { w with slot := AccountHomes.ran w.slot l rs } r c)) ∧
    ∀ l, (∀ d, depth l < depth d → w.dead d = true) → ∀ k m st, w.slot l k = some ⟨m, st⟩ → ∀ p c, AccountHomes.At w l k p c →
      ∃ w', AccountHomes.Steps (fun _ => False) depth (fun _ _ _ => False) w w' ∧ w'.slot l k = some ⟨m, .here c⟩ := by
  have inv := steps_inv steps start
  refine ⟨fun l k s there => AccountHomes.one_place inv deep there, fun l rs run once there => ⟨?_, ?_⟩,
    fun l dead k m st there p c a => AccountHomes.can_come_home inv deep dead there a⟩
  · obtain ⟨t, go, ws, i, all⟩ := run
    exact ⟨t, go, ws, i, (all l).1, (all l).2.1⟩
  · obtain ⟨rs', names, once', given, others⟩ := AccountHomes.a_run_is_a_run inv deep once there
    exact ⟨rs', names, once', fun x m => (given x m).2, others⟩

end Layers

/-! ## Liveness -/

section Liveness

variable {M : Type} {H : Comp} {Q : Asked} {N : Native M} {vault : Dg} {A X C E : Type} {S : PanZk.Zkvm.SolanaSquared.Mempool.Sealing A X C E} {n t keys : Nat}
  {says : Nat → PanZk.Zkvm.SolanaSquared.Mempool.Word_ A X → Prop} [∀ i w, Decidable (says i w)]

/-- **Nobody can hold it.** Of the vault and its queue after any instructions, `clock` the slot of the last:

* *entries*: number `i`, posted in slot `t₀`, is taken in, was given back, or whoever asks has it back at once, from `window + lease + wind` slots after (in a vault whose first slot is still to come: after that slot; `lease_counts_from`);
* *silence*: where the window is the keys' slots and a margin, then in any slot anybody's calls bring the queue to where a batch settles in every slot of the margin, and the vault cannot be frozen for
  the lease and the slots past it from then;
* *the end*: when those are over anybody freezes the vault. In a frozen vault, over the ledger `s`, each deposit no batch took goes back, each exit is paid, whoever has what an account's key asks is paid, and
  the holder of any account of a key, by a proof under it, has what the leg proved releases and goes on from there. -/
theorem nobody_holds_it (nb : ¬ PanZk.Zkvm.SolanaSquared.Book.Broken H Q) {clock : Nat} {m : Mail C E} (h : Running S n t keys says H Q N vault clock m) {now : Nat} (on : clock ≤ now) :
    (∀ {i t₀ l : Nat} {back : Dg}, m.p.sent[i]? = some t₀ → m.p.v.deposits[i]? = some (back, l) → max (t₀ + m.p.window) m.p.v.settledAt + m.p.v.lease + m.p.v.wind < now →
      i < m.p.v.inbox ∨ i ∈ m.p.v.reclaimed ∨ ∃ v, (m.p.v.frozen = true ∧ v = m.p.v ∨ PanZk.Zkvm.SolanaSquared.Book.Moves H Q N vault now m.p.v [] v) ∧
        ∃ v', PanZk.Zkvm.SolanaSquared.Book.Moves H Q N vault now v [(back, l)] v') ∧
    (m.p.v.frozen = false → ∀ margin, keys + margin ≤ m.p.window → ∃ q', Alone S keys now m.q q' ∧ ∀ later root', now ≤ later → later ≤ now + margin →
      ∃ p', Goes S n t keys says H Q N vault later ⟨m.p, q'⟩ [] ⟨p', q'⟩ ∧ p'.v.root = root' ∧ p'.v.inbox = q'.outs.length ∧
        ∀ {last ps v'}, last ≤ later + m.p.v.lease + m.p.v.wind → PanZk.Zkvm.SolanaSquared.Book.Moves H Q N vault last p'.v ps v' → v'.frozen = false) ∧
    (m.p.v.frozen = false → m.p.v.settledAt + m.p.v.lease + m.p.v.wind < now →
      PanZk.Zkvm.SolanaSquared.Book.Moves H Q N vault now m.p.v [] { m.p.v with frozen := true }) ∧
    (m.p.v.frozen = true → ∀ {s : L2State}, Under H Q m.p.v s →
      (∀ i to l, m.p.v.inbox ≤ i → m.p.v.deposits[i]? = some (to, l) → i ∉ m.p.v.reclaimed → ∃ v', PanZk.Zkvm.SolanaSquared.Book.Moves H Q N vault now m.p.v [(to, l)] v') ∧
      (∀ i to l, m.p.v.exits[i]? = some (to, l) → i ∉ m.p.v.claimed → ∃ v', PanZk.Zkvm.SolanaSquared.Book.Moves H Q N vault now m.p.v [(to, l)] v') ∧
      (∀ e ∈ s.accounts, ∀ p to l, Takes H Q N vault (enc e.1 e.2) (out m.p.v.escaped (slot e.1)) p to l → 0 < l → out m.p.v.escaped (slot e.1) + l ≤ lam e.2 →
        ∃ v', PanZk.Zkvm.SolanaSquared.Book.Moves H Q N vault now m.p.v [(to, l)] v') ∧
      (∀ k l ds, PanZk.Zkvm.SolanaSquared.Book.Lies H Q k m.p.v.went m.p.v.root l ds → PanZk.Zkvm.SolanaSquared.Book.slotOf k ∉ m.p.v.escaped.map (·.1) → (∀ d ∈ ds.tail, (d.1, PanZk.Zkvm.SolanaSquared.Book.placeBelow (PanZk.Zkvm.SolanaSquared.Book.slotOf k)) ∉ m.p.v.shown) → (∀ d ∈ ds, out m.p.v.escaped d.1 + d.2.1 ≤ d.2.2) →
        ∃ v', PanZk.Zkvm.SolanaSquared.Book.Moves H Q N vault now m.p.v [(k, l)] v') ∧
      ∀ (k : PanZk.Zkvm.SolanaSquared.Key) (w : VkAccount), (k, .vk w) ∈ s.accounts → (∀ e ∈ m.p.v.shown, e.1 ≠ slot k) → ∀ (t₀ l : Nat) (to com : Dg) (d0 slot' : Word),
        m.p.v.settledAt ≤ t₀ ∧ t₀ ≤ now ∧ now ≤ t₀ + proofAge → slot'.toNat = s.slot + (t₀ - m.p.v.settledAt) → d0.toInt = -(l : Int) →
        N.proves (nar w.vk) (exitLeg H vault (nar k) (nar w.vk) to (stand m.p.v.went (slot k) (nar w.commitment)) com d0 (w64 w.nonce + w64 (legs m.p.v.went (slot k))) slot') = true →
        out m.p.v.escaped (slot k) + l ≤ lam (.vk w) →
        ∃ v', PanZk.Zkvm.SolanaSquared.Book.Moves H Q N vault now m.p.v [(to, l)] v' ∧ v'.frozen = true ∧ Under H Q v' s ∧
          out v'.escaped (slot k) = out m.p.v.escaped (slot k) + l ∧ stand v'.went (slot k) (nar w.commitment) = com ∧ legs v'.went (slot k) = legs m.p.v.went (slot k) + 1) := by
  obtain ⟨_, _, port⟩ := (PanZk.Zkvm.SolanaSquared.Book.running_paired h).port
  have reached := PanZk.Zkvm.SolanaSquared.Book.port_reached port
  have locked := PanZk.Zkvm.SolanaSquared.Book.no_permanent_lock_under_dead_committee nb reached now
  refine ⟨fun at_ is over => PanZk.Zkvm.SolanaSquared.Book.taken_or_returned port is ?_, fun live margin regime => ?_, locked.1, fun f s u => ?_⟩
  · obtain ⟨_, ht⟩ := List.getElem?_eq_some_iff.1 at_
    rw [ht]
    exact over
  · obtain ⟨q', a, _, _, cov, all⟩ := PanZk.Zkvm.SolanaSquared.Book.silence_never_freezes h on live regime
    refine ⟨q', a, fun later root' from_ to_ => ?_⟩
    obtain ⟨go, stays⟩ := all later [] root' from_ to_ (by rw [List.append_nil]; exact cov)
    exact ⟨_, go, rfl, rfl, stays⟩
  · obtain ⟨a, b, c⟩ := locked.2 f u
    exact ⟨a, b, c.1, c.2, fun k w here un t₀ l to com d0 slot' when at_ moves shown fits =>
      PanZk.Zkvm.SolanaSquared.Book.every_vk_account_can_escape_frozen_vault nb reached f u here un when at_ moves shown fits⟩

end Liveness

/-! ## The two together -/

section Together

variable {M : Type} {K : SbpfWordSem.Dig → SbpfWordSem.Dig → SbpfWordSem.Dig} {H : Comp} {Q : Asked} {N : Native M} {vault inst : Dg} {cfg : Config} {env : ExecEnv} {r : Reading}

open PanZk.Zkvm.SolanaSquared.Book (Moves still windout_solvent every_vk_account_can_escape_frozen_vault no_permanent_lock_under_dead_committee amt_append)

/-- The first entries of the queue `cfg` has are the deposits the vault recorded, each of as many lamports: none, where it brings tokens. -/
def Recorded (cfg : Config) (v : Vault) : Prop :=
  ∀ (i : Nat) (to : Dg) (n : Nat), v.deposits[i]? = some (to, n) → ∃ d : PanZk.Zkvm.SolanaSquared.Deposit, cfg.deposits[i]? = some d ∧ (if d.asset = native then d.amount else 0) = n

/-- A vault opened over an empty ledger, and moved by checked batches and by the other instructions. -/
inductive Settled (K : SbpfWordSem.Dig → SbpfWordSem.Dig → SbpfWordSem.Dig) (env : ExecEnv) (r : Reading) (H : Comp) (Q : Asked) (N : Native M) (vault inst : Dg) (cfg : Config) :
    Vault → Prop where
  | opened {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (z : s.inbox = 0) (b : Backed s) (none_ : net s.vault native = 0) (now lease wind : Nat) :
      Settled K env r H Q N vault inst cfg ⟨[], 0, [], rootOf H s, now, lease, wind, false, [], [], [], [], 0, []⟩
  | batch {v : Vault} {post : Dg} {ds es : List Crossing} (now : Nat) (h : Settled K env r H Q N vault inst cfg v) (live : v.frozen = false)
      (checks : Checks K env r H Q N inst v.root post ds es) (nd : NextDeposits H Q cfg v.inbox ds) (queue : Recorded cfg v) (recorded : v.inbox + ds.length ≤ v.deposits.length)
      (covered : amt (v.exits ++ es.map fun e => (e.to, e.lamports)) ≤ amt (v.deposits.take (v.inbox + ds.length))) :
      Settled K env r H Q N vault inst cfg
        { v with inbox := v.inbox + ds.length, exits := v.exits ++ es.map fun e => (e.to, e.lamports), root := post, settledAt := now }
  | other {v v' : Vault} {ps : List (Dg × Nat)} (now : Nat) (h : Settled K env r H Q N vault inst cfg v) (m : Moves H Q N vault now v ps v')
      (no_batch : v'.root = v.root ∧ v'.inbox = v.inbox ∧ v'.exits = v.exits) : Settled K env r H Q N vault inst cfg v'

theorem settled_reached {v : Vault} (h : Settled K env r H Q N vault inst cfg v) : Reached H Q N vault v := by
  induction h with
  | opened _ _ _ _ _ _ now lease wind => exact .opened _ now lease wind
  | batch now _ live _ _ _ recorded covered ih => exact .then_ now ih (.settle _ _ _ _ live (Nat.le_add_right _ _) recorded covered)
  | other now _ m _ ih => exact .then_ now ih m

/-- What a batch takes in is what the vault recorded for the entries it took. -/
theorem paidIn_recorded {v : Vault} (q : Recorded cfg v) : ∀ (j i : Nat), i + j ≤ v.deposits.length →
    PanZk.Zkvm.PrivateL3.paidIn cfg i (i + j) native = (amt (v.deposits.take (i + j)) : Int) - amt (v.deposits.take i)
  | 0, i, _ => by rw [Nat.add_zero, PanZk.Zkvm.PrivateL3.paidIn_self]; omega
  | j + 1, i, le => by
    have is : v.deposits[i]? = some v.deposits[i] := List.getElem?_eq_getElem (by omega)
    obtain ⟨d, at_, amount⟩ := q i v.deposits[i].1 v.deposits[i].2 is
    have ih := paidIn_recorded q j (i + 1) (by omega)
    have brings : (if d.asset = native then (d.amount : Int) else 0) = v.deposits[i].2 := by rw [← amount]; split <;> rfl
    rw [show i + (j + 1) = i + 1 + j by omega, PanZk.Zkvm.PrivateL3.paidIn_next at_ (by omega), ih, brings]
    have : amt (v.deposits.take (i + 1)) = amt (v.deposits.take i) + v.deposits[i].2 := by
      rw [List.take_add_one, is, amt_append]; simp [amt]
    omega

theorem exits_amt : ∀ es : List Crossing,
    net (PanZk.Zkvm.SolanaSquared.amounts (es.map fun e => e.pays H)) native = (amt (es.map fun e => (e.to, e.lamports)) : Int)
  | [] => rfl
  | e :: es => by
    have ih := exits_amt es
    by_cases t : e.kind &&& 0xff#64 = PanZk.Zkvm.SolanaSquared.Book.kToken
    · simp only [PanZk.Zkvm.SolanaSquared.amounts, amt, List.map_cons, List.sum_cons, PanZk.Zkvm.SolanaSquared.Book.Crossing.pays_token t,
        PanZk.Zkvm.SolanaSquared.Book.Crossing.lamports_token t, net, ite_eq_right (PanZk.Zkvm.SolanaSquared.Book.mintAsset_ne_native H e.kind e.data)] at ih ⊢
      omega
    · simp only [PanZk.Zkvm.SolanaSquared.amounts, amt, List.map_cons, List.sum_cons, PanZk.Zkvm.SolanaSquared.Book.Crossing.pays_of t,
        PanZk.Zkvm.SolanaSquared.Book.Crossing.lamports_of t, net, ite_true] at ih ⊢
      omega

/-- **There is a ledger under the root of every such vault**, with the entries it took, whose own vault is what they brought less what was paid, and which holds no more. -/
theorem settled_under (nb : ¬ PanZk.Zkvm.SolanaSquared.Book.Broken H Q) (bc : BookCfg H Q cfg) {v : Vault} (h : Settled K env r H Q N vault inst cfg v) :
    ∃ s, Under H Q v s ∧ s.inbox = v.inbox := by
  induction h with
  | @opened s g w ri z b none_ now lease wind => exact ⟨s, ⟨g, w, ri, rfl, b, by rw [none_]; rfl⟩, z⟩
  | @batch v post ds es now _ live checks nd queue recorded covered ih =>
    obtain ⟨s, u, i⟩ := ih
    obtain ⟨acts, s', run, g', w', ri', e', i', ex, _, b', _⟩ :=
      (settled_batch_is_the_runtimes bc checks u.good u.within u.asked u.root.symm (by rw [i]; exact nd)).resolve_left nb
    obtain ⟨_, gains⟩ := PanZk.Zkvm.PrivateL3.vault_gains native acts run
    rw [i', i, ex, exits_amt, paidIn_recorded queue _ _ recorded, u.vault] at gains
    refine ⟨s', ⟨g', w', ri', e'.symm, b' u.backed, ?_⟩, by rw [i', i]⟩
    rw [gains]
    simp only [Vault.taken, amt_append]
    omega
  | @other v v' ps now h m same ih =>
    obtain ⟨s, u, i⟩ := ih
    obtain ⟨er, ei, ex⟩ := same
    have k := PanZk.Zkvm.SolanaSquared.Book.reached_kept (settled_reached h)
    have taken : v'.taken = v.taken := by
      have : ∃ l, v'.deposits = v.deposits ++ l := by
        cases m with
        | deposit back n => exact ⟨_, rfl⟩
        | _ => exact ⟨[], (List.append_nil _).symm⟩
      obtain ⟨l, el⟩ := this
      unfold Vault.taken
      rw [ei, el, List.take_append_of_le_length k.inbox]
    exact ⟨s, ⟨u.good, u.within, u.asked, by rw [er]; exact u.root, u.backed, by rw [taken, ex]; exact u.vault⟩, by rw [ei]; exact i⟩

/-- **SolanaSquared, safe and live.** Take any vault opened over an empty ledger and moved by checked batches, and by whatever else moves it, whoever signed and whoever proved. Unless blocks that were
hashed collide, there is a ledger `s` under its root, and

* the vault's lamports are at least what it owes, all together: the deposits no batch took, the settled exits, and what every account of `s` still has;
* the next batch it settles is what `Svm.bpfExecute` does to `s` (`settled_batch_is_the_runtimes`, of `Checks`);
* once no batch has settled for the lease and the slots past it, anybody freezes it; and a frozen vault pays each deposit that no batch took, each exit, each account whose holder has what L1 reads of
  its key, each account of a program that came down, wherever below the ledger it lies, and each account of a key whose holder has a proof under it, whatever kind of key that is. -/
theorem solana_squared (nb : ¬ PanZk.Zkvm.SolanaSquared.Book.Broken H Q) (bc : BookCfg H Q cfg) {v : Vault} (h : Settled K env r H Q N vault inst cfg v) (now : Nat) :
    ∃ s, Under H Q v s ∧ s.inbox = v.inbox ∧
      still v.untaken v.inbox v.reclaimed + still v.exits 0 v.claimed + PanZk.Zkvm.SolanaSquared.Book.stays s.accounts v.escaped ≤ v.lamports ∧
      (∀ post ds es, Checks K env r H Q N inst v.root post ds es → NextDeposits H Q cfg v.inbox ds →
        ∃ (acts : List (Action (Seen M ⊕ List (BookRun K)))) (s' : L2State), applyAll cfg (l1WithRuns K env r H Q N inst) s acts = some s' ∧ rootOf H s' = post ∧
          ∀ before e after, acts = before ++ .exec e :: after → e.writes ≠ [] →
            (∃ m, applyAll cfg (l1WithRuns K env r H Q N inst) s before = some m) ∧
              (∃ runs, (e.evidence = .bytecode (.inr runs) ∨ e.evidence = .ordered (.inr runs)) ∧ runs ≠ []) ∧
              ∀ m, applyAll cfg (l1WithRuns K env r H Q N inst) s before = some m →
                ∀ runs, e.evidence = .bytecode (.inr runs) ∨ e.evidence = .ordered (.inr runs) →
                  Ran env r m e runs ∨ RequiredClash env r (statementOf m e) runs) ∧
      (v.frozen = false → v.settledAt + v.lease + v.wind < now → Moves H Q N vault now v [] { v with frozen := true }) ∧
      (v.frozen = true →
        (∀ i to n, v.inbox ≤ i → v.deposits[i]? = some (to, n) → i ∉ v.reclaimed → ∃ v', Moves H Q N vault now v [(to, n)] v') ∧
        (∀ i to n, v.exits[i]? = some (to, n) → i ∉ v.claimed → ∃ v', Moves H Q N vault now v [(to, n)] v') ∧
        (∀ e ∈ s.accounts, ∀ p to n, Takes H Q N vault (enc e.1 e.2) (out v.escaped (slot e.1)) p to n → 0 < n → out v.escaped (slot e.1) + n ≤ lam e.2 →
          ∃ v', Moves H Q N vault now v [(to, n)] v') ∧
        (∀ k n ds, PanZk.Zkvm.SolanaSquared.Book.Lies H Q k v.went v.root n ds → PanZk.Zkvm.SolanaSquared.Book.slotOf k ∉ v.escaped.map (·.1) → (∀ d ∈ ds.tail, (d.1, PanZk.Zkvm.SolanaSquared.Book.placeBelow (PanZk.Zkvm.SolanaSquared.Book.slotOf k)) ∉ v.shown) → (∀ d ∈ ds, out v.escaped d.1 + d.2.1 ≤ d.2.2) →
          ∃ v', Moves H Q N vault now v [(k, n)] v') ∧
        ∀ (k : PanZk.Zkvm.SolanaSquared.Key) (w : VkAccount), (k, .vk w) ∈ s.accounts → (∀ e ∈ v.shown, e.1 ≠ slot k) → ∀ (t n : Nat) (to com : Dg) (d0 slot' : Word),
          v.settledAt ≤ t ∧ t ≤ now ∧ now ≤ t + proofAge → slot'.toNat = s.slot + (t - v.settledAt) → d0.toInt = -(n : Int) →
          N.proves (nar w.vk) (exitLeg H vault (nar k) (nar w.vk) to (stand v.went (slot k) (nar w.commitment)) com d0 (w64 w.nonce + w64 (legs v.went (slot k))) slot') = true →
          out v.escaped (slot k) + n ≤ lam (.vk w) → ∃ v', Moves H Q N vault now v [(to, n)] v' ∧ Under H Q v' s) := by
  obtain ⟨s, u, i⟩ := settled_under nb bc h
  have reached := settled_reached h
  have locked := no_permanent_lock_under_dead_committee nb reached now
  refine ⟨s, u, i, (windout_solvent reached u).resolve_left nb, fun post ds es checks nd => ?_, locked.1, fun f => ?_⟩
  · obtain ⟨acts, s', run, _, _, _, e', _, _, _, _, ran, _⟩ :=
      (settled_batch_is_the_runtimes bc checks u.good u.within u.asked u.root.symm (by rw [i]; exact nd)).resolve_left nb
    exact ⟨acts, s', run, e', ran⟩
  · obtain ⟨a, b, c⟩ := locked.2 f u
    exact ⟨a, b, c.1, c.2, fun k w here un t n to com d0 slot' when at_ moves shown fits =>
      let ⟨v', m, _, u', _⟩ := every_vk_account_can_escape_frozen_vault nb reached f u here un when at_ moves shown fits; ⟨v', m, u'⟩⟩

/-- **A ledger settled in this one makes nothing here.** The parent's kernel took a transaction with one leg of the child's account, and that leg moves what the child's vault gained by a run of the child's kernel, under any
verifiers of its own. Then nothing is made in the parent, the child's port stays at or above nothing, and covers what the child holds as it did. The last clause is of a model of balances and not of the kernel: however
many ledgers are settled in ledgers there, no list of deposits, withdrawals and moves makes or loses anything of any asset. For the kernel see `LedgersAtAnyDepth.ledgers_at_any_depth`. -/
theorem ledgers_in_ledgers {P₂ P₃ : Type} {be : Backend P₂} {s s' : L2State} {e : Exec P₂} (parent : PanZk.Zkvm.SolanaSquared.apply cfg be s (.exec e) = some s')
    {g : PanZk.Zkvm.SolanaSquared.Leg P₂} {gs hs : List (PanZk.Zkvm.SolanaSquared.Leg P₂)} (mine : e.legs = gs ++ g :: hs)
    (once : g.key ∉ gs.map (·.key) ∧ g.key ∉ hs.map (·.key)) (plain : e.writes = []) {v : VkAccount} (at_ : get g.key s.accounts = some (.vk v))
    {cfg' : Config} {be' : Backend P₃} {t t' : L2State} {acts : List (Action P₃)} (child : applyAll cfg' be' t acts = some t')
    (counts : ∀ a, cfg'.counted a = true) (moves : ∀ a, net (PanZk.Zkvm.SolanaSquared.ofDeltas g.deltas) a = net t'.vault a - net t.vault a) :
    (∀ a, cfg.counted a = true → supply s' a - supply s a = net s'.vault a - net s.vault a) ∧
    (∃ v', get g.key s'.accounts = some (.vk v') ∧ PanZk.Zkvm.SolanaSquared.portSolvent cfg g.key v'.port = true ∧ ∀ a, net v'.port a - supply t' a = net v.port a - supply t a) ∧
    ∀ (tree : FractalSolanaSquared.Inst), tree.isLive = true → tree.Backed → ∀ events, (∀ a, (tree.run events).total a = tree.total a) ∧ (tree.run events).Backed := by
  obtain ⟨a, b⟩ := PanZk.Zkvm.PrivateL3.private_l3_cannot_inflate_public_l2 parent mine once plain at_ child
    (fun a => by have := (PanZk.Zkvm.PrivateL3.vault_gains a acts child (counts a)).2; rw [moves a, this]; omega)
  exact ⟨a, b, fun tree live backed events =>
    let ⟨x, y, _⟩ := FractalSolanaSquared.fractal_conservation_all_depths tree live backed events; ⟨x, y⟩⟩

end Together

end SolanaLift.SolanaSquared

#assert_std_axioms SolanaLift.SolanaSquared.settled_batch_is_the_runtimes SolanaLift.SolanaSquared.settled_batch_is_ideal SolanaLift.SolanaSquared.proved_run_everywhere SolanaLift.SolanaSquared.system_step_everywhere
  SolanaLift.SolanaSquared.accounts_have_one_home SolanaLift.SolanaSquared.nobody_holds_it
  SolanaLift.SolanaSquared.settled_under SolanaLift.SolanaSquared.solana_squared SolanaLift.SolanaSquared.ledgers_in_ledgers
