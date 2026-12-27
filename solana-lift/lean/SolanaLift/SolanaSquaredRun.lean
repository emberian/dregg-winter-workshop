-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared
import Dsig.Tooth
import SolanaLift.SbpfZkExec.CallBookJoin

/-!
# Runs of deployed bytecode in SolanaSquared's ledger

An execution of the sBPF book with the settled root of an instruction's statement is `Svm.bpfExecute` of the instruction
(`SbpfZkExec.sparseCallBook_invoking_refines`). Here its accounts enter the ledger.

* `Answered`: what answers for an invoked instruction, chosen for each: a satisfied conservation step, with nothing run;
  anything `Discharged`; or its own execution of the book, whose invocations are answered in turn. `Answered.discharged`
  closes the tree.
* `Enters`: the transaction's table beside the ledger. The accounts written, before and after; the accounts of keys, which
  take part by legs of the action; the payer's fee; and that what the run and the legs move balances.
* `bookRun_applies`, `proved_bytecode_applies`: then the runtime's outcome is the one the statement gives, the kernel
  accepts the action whose writes are the accounts it left, and the ledger after it is the runtime's table (`Entered`); or
  a block some execution hashed collides with one of its verifier's.
* `step_call_applies`: a program that invokes one conservation step and writes nothing itself. That the action balances is
  then a consequence of the step's rows.
* `applied_bytecode_is_run`: the converse reading. When accepted evidence is of runs a receiver checked (`Received`), the
  writes of an applied action are the runtime's.

**Which callees.** `StatesRun` is of a runtime whose input is one copied buffer (`virtual_address_space_adjustments` off).
System transfers, SPL Token's `Transfer` and `TransferChecked` have steps there. The certificate of `CloseAccount` is of
mainnet's mapped input alone (`Cpi.CloseRules.mapped`), so no close answers for a callee of this book:
`close_needs_mapped`.
-/

namespace SolanaLift.SolanaSquared
open Svm SolanaLift.Refine SolanaLift.PartialConservation SolanaLift.Cpi SolanaLift.SbpfZkExec
open PanZk.Zkvm PanZk.Zkvm.SbpfChipletSound
open PanZk.Zkvm.SolanaSquared (Asset Digest Leg net net_append native neg get put putAll writable amounts ofDeltas adjust legAll
  legFlow solvent statementOf evidenceOk Evidence Backend Config L2State Exec)

set_option autoImplicit false

/-! ## What answers for an invoked instruction -/

/-- A discharged callee's outcome is the executor's own. -/
theorem discharged_own {env : ExecEnv} {free : Nat} {t : TxnCtx} {instr : InstrInfo} {cu : Nat} {o : InstrOutcome}
    (d : Discharged env free ⟨t, instr, cu, o⟩) :
    Discharged env free ⟨t, instr, cu, executeInstrN (free + 1) env t instr cu⟩ := by
  have e : executeInstrN (free + 1) env t instr cu = o := d.runs
  rw [e]; exact d

/-- **A satisfied conservation step answers for its instruction**, with nothing run: a System transfer, or a transfer or a
close of the deployed token program. -/
theorem step_discharged {env : ExecEnv} {w : Nat → BitVec 64} (sat : partialConservationStep.Sat w) (moves : w kindW ≠ 3#64)
    {t t₁ : TxnCtx} {instr : InstrInfo} {cu src dst : Nat} (sent : SentAs env w t instr cu src dst) (free : Nat)
    (push : t.push instr = .ok t₁) (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none) :
    Discharged env free ⟨t, instr, cu, executeInstrN (free + 1) env t instr cu⟩ := by
  cases sent with
  | system p hcu => exact discharged_own (systemStep_discharged p sat env free hcu push noSysvar)
  | budget p _ => exact absurd p.kind moves
  | transfer hs hx p rc tc prog dep call sw dw rules hcu heap heapMax budget copied =>
    obtain ⟨_, d, _⟩ := tokenStep_discharged hs hx p sat env rc tc prog dep call sw dw rules free cu hcu heap heapMax budget
      copied push noSysvar
    exact discharged_own d
  | transferChecked hs hx p held rc tc prog dep call sw mw dw rules hcu heap heapMax budget layout =>
    obtain ⟨_, d, _⟩ := checkedStep_discharged hs hx p held sat env rc tc prog dep call sw mw dw rules free cu hcu heap heapMax
      budget layout push noSysvar
    exact discharged_own d
  | close p rules => exact discharged_own (closeStep_discharged p sat rules free push noSysvar)

/-- A close's certificate is of mainnet's mapped input, which a statement of the book is not about. -/
theorem close_needs_mapped {env : ExecEnv} {t : TxnCtx} {instr : InstrInfo} {acc : Nat → Account} {elf : ByteArray}
    {rc : RuntimeCertificate env.features elf} {k : Path.CloseKind} {units cu : Nat} (rules : CloseRules env t instr acc elf rc k units cu)
    {free : Nat} {elf' : ByteArray} {rc' : RuntimeCertificate env.features elf'} {t' : TxnCtx} {instr' : InstrInfo} {cu' : Nat}
    {sr : Serialized} {st : Stmt} {budget : Word} {tape : List (SbpfWordSem.CallRecord × Callee)} {last : InvokeCtx} :
    ¬ StatesRun env free rc' t' instr' cu' sr st budget tape last := fun r => by
  have h := rules.mapped.vas
  rw [r.noVas] at h; cases h

/-- **What answers for an invoked instruction** under an executor with `free` stack slots below it, given the statements
`sts` proved beside it. Its outcome is the runtime's own. -/
inductive Answered (env : ExecEnv) (sts : List Stmt) : Nat → Callee → Prop where
  /-- A conservation step. Nothing is run. -/
  | step {free : Nat} {w : Nat → BitVec 64} (sat : partialConservationStep.Sat w) (moves : w kindW ≠ 3#64) {t t₁ : TxnCtx}
      {instr : InstrInfo} {cu src dst : Nat} (sent : SentAs env w t instr cu src dst) (push : t.push instr = .ok t₁)
      (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none) :
      Answered env sts free ⟨t, instr, cu, executeInstrN (free + 1) env t instr cu⟩
  | discharged {free : Nat} {c : Callee} (d : Discharged env free c) : Answered env sts free c
  /-- An execution of the book, whose own invocations are answered. `good`: its outcome is a success that pops. -/
  | run {free : Nat} {elf : ByteArray} {rc : RuntimeCertificate env.features elf} {t t₁ : TxnCtx} {instr : InstrInfo} {pk : Pubkey}
      {cu : Nat} {sr : Serialized} {st : Stmt} {budget : Word} {tape : List (SbpfWordSem.CallRecord × Callee)} {last : InvokeCtx}
      (mem : st ∈ sts) (callees : ∀ x ∈ tape, Answered env sts free x.2)
      (states : (∀ x ∈ tape, Discharged env free x.2) →
        StatesRun env free rc { t₁ with returnData := {} } instr cu sr st budget tape last)
      (push : t.push instr = .ok t₁) (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none)
      (prog : t₁.programKey? instr = some pk) (plain : precompiles.contains pk = false) (dep : Refine.Deployed env t₁ instr elf)
      (good : ∀ s', Ends st (entryBytes env rc sr st budget) s' →
        let o := returned env.features sr.preLens instr (st.cfg budget) last.txn s'
        o.result = .ok () ∧ o.txn.stack = t₁.stack ∧ o.txn.instrLamports instr = t.instrLamports instr) :
      Answered env sts (free + 1) ⟨t, instr, cu, executeInstrN (free + 2) env t instr cu⟩

theorem Answered.discharged' {env : ExecEnv} {sts : List Stmt} (pf : ∀ st ∈ sts, st.Proves) {free : Nat} {c : Callee}
    (a : Answered env sts free c) : Discharged env free c := by
  induction a with
  | step sat moves sent push noSysvar => exact step_discharged sat moves sent _ push noSysvar
  | discharged d => exact d
  | run mem _ states push noSysvar prog plain dep good ih =>
    obtain ⟨_, _, d⟩ := proved_invoking_discharged push noSysvar prog plain dep (states ih) (pf _ mem) good
    exact discharged_own d

/-- Every recursively answered call still has its answer when more proofs are supplied. -/
theorem Answered.mono {env : ExecEnv} {sts more : List Stmt} {free : Nat} {c : Callee}
    (a : Answered env sts free c) (sub : sts ⊆ more) : Answered env more free c := by
  induction a with
  | step sat moves sent push noSysvar => exact .step sat moves sent push noSysvar
  | discharged d => exact .discharged d
  | run mem _ states push noSysvar prog plain dep good ih =>
    exact .run (sub mem) ih states push noSysvar prog plain dep good

/-! ## The transaction's table beside the ledger -/

/-- The account at a position of the table. -/
def acct (t : TxnCtx) (i : Nat) : Account := (t.accounts[i]?).getD default

/-- The table after the fee, and before: the payer's lamports. -/
structure FeeCharged (t₀ t : TxnCtx) (payer fee : Nat) : Prop where
  pays : ∃ a, t₀.accounts[payer]? = some a ∧ fee ≤ a.lamports ∧ t.accounts[payer]? = some { a with lamports := a.lamports - fee }
  rest : ∀ j, j ≠ payer → t.accounts[j]? = t₀.accounts[j]?

/-- The changes at positions `ws`. -/
def changes (name : Nat → PanZk.Zkvm.SolanaSquared.Key) (t t' : TxnCtx) (ws : List Nat) : List Change :=
  ws.map fun i => (name i, acct t i, acct t' i)

variable {P : Type}

/-- **How a transaction's run sits in the ledger.** `name` is the address of a position of the table. `t₀` is the table as
the ledger has it, `t` after the fee was charged, `t'` after the run. The action writes the accounts at `ws`; those at `cs`
are keys' accounts, which it has legs of; those at `away` are not the ledger's (programs, sysvars, the account that stands
for what leaves). All are facts of the two tables, the ledger and the legs. -/
structure Enters (cfg : Config) (r : Reading) (s : L2State) (name : Nat → PanZk.Zkvm.SolanaSquared.Key) (t₀ t t' : TxnCtx)
    (payer : Nat) (ws cs away : List Nat) (legs : List (Leg P)) (exits : List (Asset × Nat)) : Prop where
  pays : payer ∈ ws
  once : ws.Nodup
  /-- Two positions of the table have two addresses. -/
  names : ∀ (i j : Nat) (a b : Account), t₀.accounts[i]? = some a → t₀.accounts[j]? = some b → name i = name j → i = j
  /-- What is written is there before and after, and was the ledger's. -/
  written : ∀ i ∈ ws, ∃ a b, t₀.accounts[i]? = some a ∧ t'.accounts[i]? = some b ∧ InLedger r s.accounts (name i) a ∧
    writable cfg (name i) (r.account b) = true
  /-- A key's account: its port holds the lamports the table has there, and the run moves the lamports its legs do. -/
  called : ∀ i ∈ cs, ∃ a b v, t₀.accounts[i]? = some a ∧ t'.accounts[i]? = some b ∧ get (name i) s.accounts = some (.vk v) ∧
    net v.port native = a.lamports ∧ net (legFlow (name i) legs) native = (b.lamports : Int) - a.lamports
  legged : ∀ g ∈ legs, ∃ i ∈ cs, name i = g.key
  /-- Nothing else of the ledger was changed. -/
  rest : ∀ i, i ∉ ws → i ∉ cs → i ∉ away → t'.accounts[i]? = t.accounts[i]?
  /-- The run, the legs and what leaves come to nothing. The fee is apart: it was charged before the run. -/
  even : ∀ m, gain r (changes name t t' ws) m + net (legs.flatMap fun g => ofDeltas g.deltas) m + net (amounts exits) m = 0

/-- The fee is the difference between the changes from the ledger's table and those from the charged one. -/
theorem gain_charged {r : Reading} {t₀ t t' : TxnCtx} {payer fee : Nat} (c : FeeCharged t₀ t payer fee)
    (name : Nat → PanZk.Zkvm.SolanaSquared.Key) (m : Asset) : ∀ {ws : List Nat}, ws.Nodup →
    gain r (changes name t₀ t' ws) m =
      gain r (changes name t t' ws) m - if payer ∈ ws ∧ native = m then (fee : Int) else 0
  | [], _ => by simp [gain, changes]
  | i :: ws, d => by
    rw [List.nodup_cons] at d
    have ih := gain_charged c name m d.2 (r := r) (t' := t')
    simp only [gain, changes, List.map_cons, List.sum_cons, List.map_map] at ih ⊢
    rw [ih]
    by_cases e : i = payer
    · subst e
      obtain ⟨a, h₀, le, h₁⟩ := c.pays
      have e₀ : acct t₀ i = a := by unfold acct; rw [h₀]; rfl
      have e₁ : acct t i = { a with lamports := a.lamports - fee } := by unfold acct; rw [h₁]; rfl
      rw [e₀, e₁, holds_split r a, holds_split r { a with lamports := a.lamports - fee }, r.tokens_blind a (a.lamports - fee)]
      simp only [d.1, false_and, ite_false, List.mem_cons, true_or, true_and]
      split <;> omega
    · have same : acct t i = acct t₀ i := by unfold acct; rw [c.rest i e]
      rw [same]
      simp only [List.mem_cons, Ne.symm e, false_or]
      omega

/-- **What an accepted action did**: the state after it, whose ledger is the runtime's table: at every account written; at
every key's account, whose port holds the table's lamports; at every other account of the table the ledger had. Off the
table nothing changed. -/
structure Entered (cfg : Config) (be : Backend P) (r : Reading) (s : L2State) (name : Nat → PanZk.Zkvm.SolanaSquared.Key)
    (t₀ t' : TxnCtx) (ws cs away : List Nat) (e : Exec P) (s' : L2State) : Prop where
  applied : PanZk.Zkvm.SolanaSquared.apply cfg be s (.exec e) = some s'
  done : s'.done = e.tx :: s.done
  written : ∀ i ∈ ws, ∀ b, t'.accounts[i]? = some b → get (name i) s'.accounts = some (r.account b)
  called : ∀ i ∈ cs, ∀ b, t'.accounts[i]? = some b → ∃ w, get (name i) s'.accounts = some (.vk w) ∧ net w.port native = b.lamports
  untouched : ∀ i, i ∉ ws → i ∉ cs → i ∉ away → ∀ a, t₀.accounts[i]? = some a → InLedger r s.accounts (name i) a →
    t'.accounts[i]? = some a ∧ InLedger r s'.accounts (name i) a
  others : ∀ k, k ∉ ws.map name → k ∉ cs.map name → get k s'.accounts = get k s.accounts

/-- **A run's accounts are accepted.** -/
theorem enters_applies {cfg : Config} {be : Backend P} {r : Reading} {s : L2State} {name : Nat → PanZk.Zkvm.SolanaSquared.Key}
    {t₀ t t' : TxnCtx} {payer fee : Nat} {ws cs away : List Nat} {legs : List (Leg P)} {exits : List (Asset × Nat)}
    (charged : FeeCharged t₀ t payer fee) (en : Enters cfg r s name t₀ t t' payer ws cs away legs exits) {tx : Digest} {ev : Evidence P}
    (accepted : evidenceOk be (statementOf s ⟨tx, writesOf r (changes name t₀ t' ws), ev, legs, exits, fee⟩) ev = true)
    (turn : PanZk.Zkvm.SolanaSquared.inTurn cfg s tx ev = true)
    (fresh : s.done.contains tx = false) {ks : List PanZk.Zkvm.SolanaSquared.Key} (named : cfg.names tx = some ks)
    (mine : ∀ k ∈ ks, k ∈ ws.map name ∨ k ∈ cs.map name ∧ k ∈ legs.map (·.key))
    {l : PanZk.Zkvm.SolanaSquared.Ledger}
    (proved : legAll be tx s.slot (putAll s.accounts (writesOf r (changes name t₀ t' ws))) legs = some l)
    (backed : solvent (adjust s.vault (neg (amounts (cfg.paid exits)))) = true) :
    ∃ s', Entered cfg be r s name t₀ t' ws cs away ⟨tx, writesOf r (changes name t₀ t' ws), ev, legs, exits, fee⟩ s' := by
  have keys : (changes name t₀ t' ws).map (·.1) = ws.map name := by simp [changes, List.map_map, Function.comp_def]
  have wkeys : (writesOf r (changes name t₀ t' ws)).map (·.1) = ws.map name := by
    simp [writesOf, changes, List.map_map, Function.comp_def]
  have before : ∀ {i a}, t₀.accounts[i]? = some a → acct t₀ i = a := fun h => by unfold acct; rw [h]; rfl
  have after : ∀ {i a}, t'.accounts[i]? = some a → acct t' i = a := fun h => by unfold acct; rw [h]; rfl
  have distinct : (ws.map name).Nodup := by
    refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ en.once)
    intro i j hi hj ne e
    obtain ⟨a, _, ha, _⟩ := en.written i hi
    obtain ⟨b, _, hb, _⟩ := en.written j hj
    exact ne (en.names i j a b ha hb e)
  -- A key's account is not among the writes, and no leg is of another account.
  have apart : ∀ i ∈ cs, name i ∉ ws.map name := by
    intro i hi m
    obtain ⟨j, hj, e⟩ := List.mem_map.1 m
    obtain ⟨_, _, v, _, _, gv, _⟩ := en.called i hi
    obtain ⟨_, _, _, _, il, _⟩ := en.written j hj
    have := il.not_vk
    rw [e, gv] at this; cases this
  have legless : ∀ k, k ∉ cs.map name → k ∉ legs.map (·.key) := by
    intro k hk m
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 m
    obtain ⟨i, hi, e⟩ := en.legged g hg
    exact hk (List.mem_map.2 ⟨i, hi, e⟩)
  have applied := writes_apply (cfg := cfg) (be := be) (s := s) (r := r) (cs := changes name t₀ t' ws)
    (e := ⟨tx, writesOf r (changes name t₀ t' ws), ev, legs, exits, fee⟩) rfl (keys ▸ distinct)
    (fun c hc => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
      obtain ⟨a, _, ha, _, il, _⟩ := en.written i hi
      show InLedger r s.accounts (name i) (acct t₀ i)
      rw [before ha]; exact il)
    (fun c hc => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
      obtain ⟨_, b, _, hb, _, ok⟩ := en.written i hi
      show writable cfg (name i) (r.account (acct t' i)) = true
      rw [after hb]; exact ok)
    (does_of_names (fun z => by
        have h : payer ∈ ([] : List Nat) := by
          have := en.pays
          rwa [show ws = [] from by simpa [writesOf, changes] using z] at this
        cases h) named fun k m => by
      rcases mine k m with h | h
      · exact .inl (wkeys ▸ h)
      · exact .inr h.2)
    fresh accepted turn proved
    (fun m => by
      have g := gain_charged (r := r) (t' := t') charged name m en.once
      have h := en.even m
      rw [g]
      simp only [en.pays, true_and]
      split <;> omega)
    backed
  have there : ∀ k, k ∉ cs.map name → get k l = get k (putAll s.accounts (writesOf r (changes name t₀ t' ws))) := fun k hk =>
    PanZk.Zkvm.SolanaSquared.legAll_other legs proved (legless k hk)
  have off : ∀ k, k ∉ ws.map name → get k (putAll s.accounts (writesOf r (changes name t₀ t' ws))) = get k s.accounts := fun k hk =>
    PanZk.Zkvm.SolanaSquared.get_putAll_other _ _ (wkeys ▸ hk)
  have others : ∀ k, k ∉ ws.map name → k ∉ cs.map name → get k l = get k s.accounts := fun k h₁ h₂ => (there k h₂).trans (off k h₁)
  refine ⟨_, applied, rfl, fun i hi b hb => ?_, fun i hi b hb => ?_, fun i h₁ h₂ h₃ a ha il => ?_, others⟩
  · have notKey : name i ∉ cs.map name := fun m => by
      obtain ⟨j, hj, e⟩ := List.mem_map.1 m
      exact apart j hj (e ▸ List.mem_map_of_mem hi)
    show get (name i) l = _
    rw [there _ notKey]
    refine PanZk.Zkvm.SolanaSquared.get_putAll _ _ (wkeys ▸ distinct) (List.mem_map.2 ⟨(name i, acct t₀ i, acct t' i), List.mem_map_of_mem hi, ?_⟩)
    rw [after hb]
  · obtain ⟨a, b', v, _, hb', gv, held, moved⟩ := en.called i hi
    obtain rfl := Option.some.inj (hb'.symm.trans hb)
    have gv' := (off _ (apart i hi)).trans gv
    obtain ⟨w, gw, _⟩ := PanZk.Zkvm.SolanaSquared.legAll_vk legs proved gv'
    refine ⟨w, gw, ?_⟩
    rw [PanZk.Zkvm.SolanaSquared.legAll_port legs proved gv' gw, held, moved]; omega
  · have notIn : ∀ xs : List Nat, (∀ j ∈ xs, ∃ x, t₀.accounts[j]? = some x) → i ∉ xs → name i ∉ xs.map name := by
      intro xs there h m
      obtain ⟨j, hj, e⟩ := List.mem_map.1 m
      obtain ⟨x, hx⟩ := there j hj
      exact h (en.names j i x a hx ha e ▸ hj)
    have e := others (name i) (notIn ws (fun j hj => by obtain ⟨x, _, hx, _⟩ := en.written j hj; exact ⟨x, hx⟩) h₁)
      (notIn cs (fun j hj => by obtain ⟨x, _, _, hx, _⟩ := en.called j hj; exact ⟨x, hx⟩) h₂)
    refine ⟨((en.rest i h₁ h₂ h₃).trans (charged.rest i fun q => h₁ (q ▸ en.pays))).trans ha, ?_⟩
    unfold InLedger
    show get (name i) l = _ ∨ get (name i) l = none ∧ _
    rw [e]; exact il

/-! ## The weld -/

/-- One execution of the book that runs are proved on, `SbpfSparse.sparseCallBook`: the entry region ran without a trap on less than `2 ^ 31` fuel and returned the settled
root of the statement. This is what a verifier of the book establishes. -/
structure BookRun (H : SbpfWordSem.Dig → SbpfWordSem.Dig → SbpfWordSem.Dig) where
  st : Stmt
  mem : SemBookWP.Heap
  sponge : SemBookWP.SpongeRel
  a0 : Word
  a1 : Word
  fuelIn : Word
  ret : Word
  fuelOut : Word
  salt : SbpfWordSem.Dig
  hash : IsHash H sponge
  sized : st.Sized
  fuel : fuelIn.toNat < 2 ^ 31
  ran : SemVmRefine.BookSem SbpfSparse.sparseCallBook mem sponge ⟨0#64, a0, a1, fuelIn, ret, fuelOut, 0#64, []⟩
  root : rec4 mem ret = SbpfSparseSound.sparseRoot st H salt

variable {H : SbpfWordSem.Dig → SbpfWordSem.Dig → SbpfWordSem.Dig}

/-- A block one of the executions hashed collides with one of its verifier's. -/
def SomeBroken (runs : List (BookRun H)) : Prop := ∃ b ∈ runs, Clash H b.sponge (SbpfSparseSound.sparseBlocks b.st H b.salt)

/-- Every execution's statement is proved, or one is broken. -/
theorem all_proved : ∀ runs : List (BookRun H), (∀ st ∈ runs.map (·.st), st.Proves) ∨ SomeBroken runs
  | [] => .inl fun _ h => by cases h
  | b :: runs => by
    rcases SbpfSparseSound.sparseCallBook_run_sound b.hash b.st b.sized b.fuel b.ran b.root with h | h
    · rcases all_proved runs with hs | ⟨x, hx, br⟩
      · exact .inl fun st m => by
          rcases List.mem_cons.1 m with rfl | m
          · exact h
          · exact hs st m
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx, br⟩
    · exact .inr ⟨b, List.mem_cons_self, h⟩

section
variable {env : ExecEnv} {free : Nat} {elf : ByteArray} {rc : RuntimeCertificate env.features elf} {t : TxnCtx}
  {instr : InstrInfo} {cu : Nat} {sr : Serialized} {st : Stmt} {budget : Word}
  {tape : List (SbpfWordSem.CallRecord × Callee)} {last : InvokeCtx}

/-- **Proved statements enter the ledger.** `st` is the statement of an instruction whose invocations are answered, each
its own way, given the proved statements `sts`. Then `Svm.bpfExecute` of the instruction has the outcome the statement
gives; and when that is a success whose table sits in the ledger (`Enters`), its legs proved and its evidence accepted, the
kernel takes the action, and the ledger after it is the runtime's table. -/
theorem proved_bytecode_applies {sts : List Stmt} (pf : ∀ x ∈ sts, x.Proves) (mem : st ∈ sts)
    (callees : ∀ x ∈ tape, Answered env sts free x.2)
    (states : (∀ x ∈ tape, Discharged env free x.2) → StatesRun env free rc t instr cu sr st budget tape last)
    {cfg : Config} {be : Backend P} {r : Reading} {s : L2State} {name : Nat → PanZk.Zkvm.SolanaSquared.Key} {t₀ : TxnCtx}
    {payer fee : Nat} (charged : FeeCharged t₀ t payer fee) {tx : Digest} {ks : List PanZk.Zkvm.SolanaSquared.Key}
    (fresh : s.done.contains tx = false) (named : cfg.names tx = some ks) :
    ∃ s', Ends st (entryBytes env rc sr st budget) s' ∧
      let o := bpfExecute (executeInstrN (free + 1) env) env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false
      o = returned env.features sr.preLens instr (st.cfg budget) last.txn s' ∧
      ∀ {ws cs away : List Nat} {legs : List (Leg P)} {exits : List (Asset × Nat)} {proof : P} {l : PanZk.Zkvm.SolanaSquared.Ledger},
        o.result = .ok () → Enters cfg r s name t₀ t o.txn payer ws cs away legs exits →
        (∀ k ∈ ks, k ∈ ws.map name ∨ k ∈ cs.map name ∧ k ∈ legs.map (·.key)) →
        let e : Exec P := ⟨tx, writesOf r (changes name t₀ o.txn ws), .bytecode proof, legs, exits, fee⟩
        be.bytecode (statementOf s e) proof = true → legAll be tx s.slot (putAll s.accounts e.writes) legs = some l →
        solvent (adjust s.vault (neg (amounts (cfg.paid exits)))) = true →
        ∃ s'', Entered cfg be r s name t₀ o.txn ws cs away e s'' := by
  have dis := fun x hx => (callees x hx).discharged' pf
  obtain ⟨s', run, ends⟩ := proved_invoking_refines (states dis) (pf st mem)
  refine ⟨s', ends, run, ?_⟩
  intro ws cs away legs exits proof l _ en mine e accepted proved backed
  exact enters_applies charged en accepted rfl fresh named mine proved backed

/-- **Executions of the sBPF book enter the ledger.** `runs` are the executions of the book for a transaction's instruction
(`b`) and for what it invokes, at any depth; the callees that are conservation steps have none. Then the conclusion of
`proved_bytecode_applies` holds, or some execution's blocks are broken. -/
theorem bookRun_applies {runs : List (BookRun H)} {b : BookRun H} (mem : b ∈ runs)
    (callees : ∀ x ∈ tape, Answered env (runs.map (·.st)) free x.2)
    (states : (∀ x ∈ tape, Discharged env free x.2) → StatesRun env free rc t instr cu sr b.st budget tape last)
    {cfg : Config} {be : Backend P} {r : Reading} {s : L2State} {name : Nat → PanZk.Zkvm.SolanaSquared.Key} {t₀ : TxnCtx}
    {payer fee : Nat} (charged : FeeCharged t₀ t payer fee) {tx : Digest} {ks : List PanZk.Zkvm.SolanaSquared.Key}
    (fresh : s.done.contains tx = false) (named : cfg.names tx = some ks) :
    (∃ s', Ends b.st (entryBytes env rc sr b.st budget) s' ∧
      let o := bpfExecute (executeInstrN (free + 1) env) env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false
      o = returned env.features sr.preLens instr (b.st.cfg budget) last.txn s' ∧
      ∀ {ws cs away : List Nat} {legs : List (Leg P)} {exits : List (Asset × Nat)} {proof : P} {l : PanZk.Zkvm.SolanaSquared.Ledger},
        o.result = .ok () → Enters cfg r s name t₀ t o.txn payer ws cs away legs exits →
        (∀ k ∈ ks, k ∈ ws.map name ∨ k ∈ cs.map name ∧ k ∈ legs.map (·.key)) →
        let e : Exec P := ⟨tx, writesOf r (changes name t₀ o.txn ws), .bytecode proof, legs, exits, fee⟩
        be.bytecode (statementOf s e) proof = true → legAll be tx s.slot (putAll s.accounts e.writes) legs = some l →
        solvent (adjust s.vault (neg (amounts (cfg.paid exits)))) = true →
        ∃ s'', Entered cfg be r s name t₀ o.txn ws cs away e s'') ∨ SomeBroken runs :=
  (all_proved runs).imp_left fun pf => proved_bytecode_applies pf (List.mem_map_of_mem mem) callees states charged fresh named

/-! ## A program that invokes one conservation step -/

theorem sum_zero {f : Nat → Int} : ∀ ws : List Nat, (∀ k ∈ ws, f k = 0) → (ws.map f).sum = 0
  | [], _ => rfl
  | k :: ws, h => by
    simp only [List.map_cons, List.sum_cons, h k List.mem_cons_self, sum_zero ws fun x m => h x (List.mem_cons_of_mem _ m)]; rfl

theorem sum_one {f : Nat → Int} {i : Nat} : ∀ {ws : List Nat}, ws.Nodup → i ∈ ws → (∀ k ∈ ws, k ≠ i → f k = 0) → (ws.map f).sum = f i
  | k :: ws, d, m, h => by
    rw [List.nodup_cons] at d
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 m with rfl | m
    · rw [sum_zero ws fun x hx => h x (List.mem_cons_of_mem _ hx) fun e => d.1 (e ▸ hx)]; omega
    · rw [h k List.mem_cons_self fun e => d.1 (e ▸ m), sum_one d.2 m fun x hx => h x (List.mem_cons_of_mem _ hx)]; omega

theorem sum_two {f : Nat → Int} {i j : Nat} (ne : i ≠ j) : ∀ {ws : List Nat}, ws.Nodup → i ∈ ws → j ∈ ws →
    (∀ k ∈ ws, k ≠ i → k ≠ j → f k = 0) → (ws.map f).sum = f i + f j
  | k :: ws, d, mi, mj, h => by
    rw [List.nodup_cons] at d
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 mi with rfl | mi'
    · rw [sum_one d.2 ((List.mem_cons.1 mj).resolve_left (Ne.symm ne)) fun x hx nj =>
        h x (List.mem_cons_of_mem _ hx) (fun e => d.1 (e ▸ hx)) nj]
    · rcases List.mem_cons.1 mj with rfl | mj'
      · rw [sum_one d.2 mi' fun x hx ni => h x (List.mem_cons_of_mem _ hx) ni fun e => d.1 (e ▸ hx)]; omega
      · rw [h k List.mem_cons_self (fun e => d.1 (e ▸ mi')) (fun e => d.1 (e ▸ mj')),
          sum_two ne d.2 mi' mj' fun x hx => h x (List.mem_cons_of_mem _ hx)]; omega

/-- **A program that invokes one conservation step enters the ledger, and nothing is assumed to balance.** The execution
`b` of the book is of a program whose one invocation is the instruction of a satisfied step (a System transfer, an SPL
Token `Transfer` or `TransferChecked`), which has no execution of its own. The program writes no account itself: the table
is `t`'s at the invocation, and at its end the one the step left. Then the two accounts of the step hold what its words
say (`Settles`), the fee is the payer's, and the kernel takes the action: that it balances follows from the step's rows. -/
theorem step_call_applies {runs : List (BookRun H)} {b : BookRun H} (mem : b ∈ runs) {w : Nat → BitVec 64}
    (sat : partialConservationStep.Sat w)
    (kinds : w kindW = 0#64 ∨ (w kindW = 1#64 ∧ w token2022W = 0#64 ∧ w nativeW = 0#64) ∨ w kindW = 2#64) (other : w selfW = 0#64)
    {tc tc₁ : TxnCtx} {ic : InstrInfo} {cuc src dst : Nat} (sent : SentAs env w tc ic cuc src dst) (push : tc.push ic = .ok tc₁)
    (noSysvar : tc.keys.findIdx? (· = Pubkey.sysvarInstructions) = none) {rec : SbpfWordSem.CallRecord}
    (states : Discharged env free ⟨tc, ic, cuc, executeInstrN (free + 1) env tc ic cuc⟩ →
      StatesRun env free rc t instr cu sr b.st budget [(rec, ⟨tc, ic, cuc, executeInstrN (free + 1) env tc ic cuc⟩)] last)
    (same : tc.accounts = t.accounts) (ne : src ≠ dst) {a₀ a₁ : Account} (h₀ : t.accounts[src]? = some a₀)
    (h₁ : t.accounts[dst]? = some a₁)
    {cfg : Config} {be : Backend P} {r : Reading} {s : L2State} {name : Nat → PanZk.Zkvm.SolanaSquared.Key} {t₀ : TxnCtx}
    {payer fee : Nat} (charged : FeeCharged t₀ t payer fee) {tx : Digest} {ks : List PanZk.Zkvm.SolanaSquared.Key}
    (fresh : s.done.contains tx = false) (named : cfg.names tx = some ks) (backed : solvent s.vault = true) :
    (∃ s', Ends b.st (entryBytes env rc sr b.st budget) s' ∧
      let o := bpfExecute (executeInstrN (free + 1) env) env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false
      o = returned env.features sr.preLens instr (b.st.cfg budget) last.txn s' ∧
      Settles w tc src dst (executeInstrN (free + 1) env tc ic cuc) ∧
      ∀ {ws away : List Nat} {proof : P}, o.result = .ok () →
        o.txn.accounts = (executeInstrN (free + 1) env tc ic cuc).txn.accounts →
        ws.Nodup → src ∈ ws → dst ∈ ws → payer ∈ ws →
        (∀ (i j : Nat) (a b : Account), t₀.accounts[i]? = some a → t₀.accounts[j]? = some b → name i = name j → i = j) →
        (∀ i ∈ ws, ∃ a, t₀.accounts[i]? = some a ∧ InLedger r s.accounts (name i) a) →
        (∀ i ∈ ws, writable cfg (name i) (r.account (acct o.txn i)) = true) →
        Reads r w a₀ a₁ (acct o.txn src) (acct o.txn dst) → (∀ k ∈ ks, k ∈ ws.map name) →
        let e : Exec P := ⟨tx, writesOf r (changes name t₀ o.txn ws), .bytecode proof, [], [], fee⟩
        be.bytecode (statementOf s e) proof = true → ∃ s'', Entered cfg be r s name t₀ o.txn ws [] away e s'') ∨ SomeBroken runs := by
  have moves : w kindW ≠ 3#64 := by rcases kinds with k | ⟨k, _⟩ | k <;> rw [k] <;> decide
  have st := step_is_execution sat sent free push noSysvar
  have d := step_discharged sat moves sent free push noSysvar
  refine (bookRun_applies (P := P) (be := be) (r := r) (name := name) mem (fun x hx => ?_) (fun _ => states d) charged fresh named).imp_left ?_
  · obtain rfl := List.mem_singleton.1 hx
    exact .discharged d
  rintro ⟨s', ends, run, enter⟩
  refine ⟨s', ends, run, st, ?_⟩
  intro ws away proof ok forwards once ms md mp names holds writes_ reads mine e accepted
  refine enter (cs := []) (away := away) (legs := []) (exits := []) (l := putAll s.accounts _) ok ?_ (fun k m => .inl (mine k m)) accepted rfl
    (by simpa [amounts, neg, adjust] using backed)
  generalize bpfExecute (executeInstrN (free + 1) env) env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false = o
    at forwards writes_ reads
  generalize executeInstrN (free + 1) env tc ic cuc = oc at st forwards
  have off : ∀ j, j ≠ src → j ≠ dst → o.txn.accounts[j]? = t.accounts[j]? := fun j n₀ n₁ => by
    rw [forwards, st.others j n₀ n₁, same]
  obtain ⟨b₀, e₀, l₀⟩ := Option.map_eq_some_iff.1 st.srcLamports
  obtain ⟨b₁, e₁, l₁⟩ := Option.map_eq_some_iff.1 st.dstLamports
  rw [← forwards] at e₀ e₁
  have c₀ : acct o.txn src = b₀ := by unfold acct; rw [e₀]; rfl
  have c₁ : acct o.txn dst = b₁ := by unfold acct; rw [e₁]; rfl
  have there : ∀ i ∈ ws, ∃ x, o.txn.accounts[i]? = some x := fun i hi => by
    by_cases i₀ : i = src
    · exact ⟨b₀, i₀ ▸ e₀⟩
    by_cases i₁ : i = dst
    · exact ⟨b₁, i₁ ▸ e₁⟩
    rw [off i i₀ i₁]
    by_cases ip : i = payer
    · obtain ⟨_, _, _, h⟩ := charged.pays; exact ⟨_, ip ▸ h⟩
    · obtain ⟨a, ha, _⟩ := holds i hi; exact ⟨a, (charged.rest i ip).trans ha⟩
  refine { pays := mp, once, names, written := fun i hi => ?_, called := (fun _ h => by cases h), legged := (fun _ h => by cases h),
           rest := fun i h _ _ => off i (fun q => h (q ▸ ms)) (fun q => h (q ▸ md)), even := fun m => ?_ }
  · obtain ⟨a, ha, il⟩ := holds i hi
    obtain ⟨x, hx⟩ := there i hi
    refine ⟨a, x, ha, hx, il, ?_⟩
    have := writes_ i hi
    rwa [show acct o.txn i = x from by unfold acct; rw [hx]; rfl] at this
  · have sum := step_balances sat kinds other (starts_of_sent sent (same ▸ h₀) (same ▸ h₁)) (c₀ ▸ c₁ ▸ reads) l₀ l₁
      (fun k => by have := st.srcBalance k; rw [← forwards, e₀] at this; exact Option.some.inj this)
      (fun k => by have := st.dstBalance k; rw [← forwards, e₁] at this; exact Option.some.inj this) m
    let f : Nat → Int := fun i => net (r.account (acct o.txn i)).holds m - net (r.account (acct t i)).holds m
    have g : gain r (changes name t o.txn ws) m = f src + f dst := by
      unfold gain changes
      rw [List.map_map]
      refine sum_two (f := f) ne once ms md fun k _ n₀ n₁ => ?_
      show net (r.account (acct o.txn k)).holds m - net (r.account (acct t k)).holds m = 0
      rw [show acct o.txn k = acct t k from by unfold acct; rw [off k n₀ n₁]]; omega
    rw [g]
    show net (r.account (acct o.txn src)).holds m - net (r.account (acct t src)).holds m +
      (net (r.account (acct o.txn dst)).holds m - net (r.account (acct t dst)).holds m) + 0 + 0 = 0
    rw [c₀, c₁, show acct t src = a₀ from by unfold acct; rw [h₀]; rfl, show acct t dst = a₁ from by unfold acct; rw [h₁]; rfl]
    omega

end

/-! ## What accepted evidence says -/

/-- **What the receiver of evidence of runs checks** of a statement `st`: the executions `runs`, one of them of the
transaction's instruction; what answers for its invocations; the fee; and that whatever end the statement of the run gives,
it is a success, the statement's accounts after are those it left at `ws`, those before the ones the run started from. -/
inductive Received (H : SbpfWordSem.Dig → SbpfWordSem.Dig → SbpfWordSem.Dig) (env : ExecEnv) (r : Reading)
    (sv : PanZk.Zkvm.SolanaSquared.SvmStatement) (runs : List (BookRun H)) (name : Nat → PanZk.Zkvm.SolanaSquared.Key) (ws : List Nat)
    (t₀ : TxnCtx) : InstrOutcome → Prop where
  | mk {free : Nat} {elf : ByteArray} {rc : RuntimeCertificate env.features elf} {t : TxnCtx} {instr : InstrInfo} {cu : Nat}
      {sr : Serialized} {b : BookRun H} {budget : Word} {tape : List (SbpfWordSem.CallRecord × Callee)} {last : InvokeCtx} {payer : Nat}
      (mem : b ∈ runs) (callees : ∀ x ∈ tape, Answered env (runs.map (·.st)) free x.2)
      (states : (∀ x ∈ tape, Discharged env free x.2) → StatesRun env free rc t instr cu sr b.st budget tape last)
      (charged : FeeCharged t₀ t payer sv.fee)
      (before : sv.before = ws.map fun i => (name i, some (r.account (acct t₀ i))))
      (after : ∀ s', Ends b.st (entryBytes env rc sr b.st budget) s' →
        let o := returned env.features sr.preLens instr (b.st.cfg budget) last.txn s'
        o.result = .ok () ∧ sv.after = writesOf r (changes name t₀ o.txn ws)) :
      Received H env r sv runs name ws t₀
        (bpfExecute (executeInstrN (free + 1) env) env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false)

/-- Retain the chosen instruction and its answers in the larger bundle. -/
theorem Received.mono {env : ExecEnv} {r : Reading} {sv : PanZk.Zkvm.SolanaSquared.SvmStatement}
    {runs more : List (BookRun H)} {name ws t₀ o} (rec : Received H env r sv runs name ws t₀ o)
    (sub : runs ⊆ more) : Received H env r sv more name ws t₀ o := by
  cases rec with
  | mk mem callees states charged before after =>
    refine .mk (sub mem) (fun x hx => (callees x hx).mono ?_) states charged before after
    intro st h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    exact List.mem_map_of_mem (sub hb)

/-- The receiver checked this statement. Every subset still supplying the instruction
and its recursively answered calls contains a clash, even after dropping unused proofs. -/
structure RequiredClash (env : ExecEnv) (r : Reading) (sv : PanZk.Zkvm.SolanaSquared.SvmStatement)
    (runs : List (BookRun H)) : Prop where
  received : ∃ name ws t₀ o, Received H env r sv runs name ws t₀ o
  unavoidable : ∀ used : List (BookRun H), used ⊆ runs → ∀ name ws t₀ o,
    Received H env r sv used name ws t₀ o → SomeBroken used

theorem RequiredClash.broken {env : ExecEnv} {r : Reading} {sv} {runs : List (BookRun H)}
    (h : RequiredClash env r sv runs) : SomeBroken runs := by
  obtain ⟨name, ws, t₀, o, rec⟩ := h.received
  exact h.unavoidable runs (fun _ hx => hx) name ws t₀ o rec

/-- If the instruction stands on its own, a clash in a different run cannot excuse a bad write. -/
#tooth no_blame_from_padding : ∀ {env : ExecEnv} {r : Reading} {sv} {runs : List (BookRun H)} {b : BookRun H}
    {name ws t₀ o}, b ∈ runs → Received H env r sv [b] name ws t₀ o →
    ¬ Clash H b.sponge (SbpfSparseSound.sparseBlocks b.st H b.salt) → ¬ RequiredClash env r sv runs := by
  intro env r sv runs b name ws t₀ o mem checked clean blamed
  obtain ⟨a, ha, clash⟩ := blamed.unavoidable [b] (by simpa using mem) name ws t₀ o checked
  cases List.mem_singleton.1 ha
  exact clean clash

/-- If the runtime and the accepted writes disagree, every sub-bundle that
supplies this instruction and its callees contains a colliding execution. -/
theorem requiredClash_of_mismatch {env : ExecEnv} {r : Reading} {s : L2State} {e : Exec P}
    {runs : List (BookRun H)}
    (checked : ∃ name ws t₀ o, Received H env r (statementOf s e) runs name ws t₀ o)
    (never : ¬ ∃ name ws t₀ o, Received H env r (statementOf s e) runs name ws t₀ o ∧ o.result = .ok () ∧
      e.writes = writesOf r (changes name t₀ o.txn ws) ∧ ∀ i ∈ ws, get (name i) s.accounts = some (r.account (acct t₀ i))) :
    RequiredClash env r (statementOf s e) runs := by
  refine ⟨checked, ?_⟩
  intro used sub name ws t₀ o rec
  rcases all_proved used with pf | broken
  · exfalso
    apply never
    refine ⟨name, ws, t₀, o, rec.mono sub, ?_⟩
    cases rec with
    | mk mem callees states charged before after =>
      obtain ⟨s₁, run, ends⟩ := proved_invoking_refines (states fun x hx => (callees x hx).discharged' pf) (pf _ (List.mem_map_of_mem mem))
      obtain ⟨ok, w⟩ := after s₁ ends
      rw [← run] at ok w
      refine ⟨ok, w, fun i hi => ?_⟩
      have at_ : ∀ x ∈ (statementOf s e).before, x.2 = get x.1 s.accounts := fun x hx => by
        obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; rfl
      rw [before] at at_
      exact (at_ _ (List.mem_map_of_mem hi)).symm
  · exact broken

/-- **The writes of an applied action are the runtime's.** `runsOf` are the executions a proof consists of, and `receives`
what the receiver of this one checks. Then for any action the kernel took on it as evidence of runs, of a message signed here or of one that an entry of the
queue ordered, there is a table `t₀` whose accounts at
the written positions the ledger held, and an outcome of `Svm.bpfExecute` started from it once the fee was charged, a
success, whose accounts there are the ones written, or every sufficient subset of the evidence contains a clash. -/
theorem applied_bytecode_is_run {cfg : Config} {be : Backend P} {env : ExecEnv} {r : Reading} (runsOf : P → List (BookRun H))
    {s s' : L2State} {e : Exec P} {proof : P}
    (receives : ∀ sv, be.bytecode sv proof = true ∨ be.ordered sv proof = true → ∃ name ws t₀ o, Received H env r sv (runsOf proof) name ws t₀ o)
    (ev : e.evidence = .bytecode proof ∨ e.evidence = .ordered proof) (some_ : e.writes ≠ [])
    (h : PanZk.Zkvm.SolanaSquared.apply cfg be s (.exec e) = some s') :
    (∃ name ws t₀ o, Received H env r (statementOf s e) (runsOf proof) name ws t₀ o ∧ o.result = .ok () ∧
      e.writes = writesOf r (changes name t₀ o.txn ws) ∧ ∀ i ∈ ws, get (name i) s.accounts = some (r.account (acct t₀ i))) ∨
      RequiredClash env r (statementOf s e) (runsOf proof) := by
  obtain ⟨_, evid, _⟩ := PanZk.Zkvm.SolanaSquared.clear_some (PanZk.Zkvm.SolanaSquared.exec_clears h).2
  have acc := evid.resolve_left some_
  have checked := receives _ (ev.imp (fun q => by rw [q] at acc; exact acc) fun q => by rw [q] at acc; exact acc)
  exact Classical.or_iff_not_imp_left.mpr (requiredClash_of_mismatch checked)

end SolanaLift.SolanaSquared

#assert_std_axioms SolanaLift.SolanaSquared.step_discharged SolanaLift.SolanaSquared.close_needs_mapped
  SolanaLift.SolanaSquared.Answered.mono SolanaLift.SolanaSquared.Received.mono
  SolanaLift.SolanaSquared.RequiredClash.broken SolanaLift.SolanaSquared.no_blame_from_padding
  SolanaLift.SolanaSquared.requiredClash_of_mismatch
  SolanaLift.SolanaSquared.Answered.discharged' SolanaLift.SolanaSquared.enters_applies
  SolanaLift.SolanaSquared.proved_bytecode_applies SolanaLift.SolanaSquared.bookRun_applies
  SolanaLift.SolanaSquared.step_call_applies SolanaLift.SolanaSquared.applied_bytecode_is_run
