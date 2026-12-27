-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredRun
import PanZk.Zkvm.SolanaSquaredBook.Sound

/-!
# A batch settled with runs of the sBPF book

A proof of the step book leaves the Solana accounts a transaction writes as a claim. Here the claim is discharged by
executions of the sBPF book: `withRuns be` takes `be`'s verifiers and, as evidence of runs, executions whose statements
meet `Received`. `settles_with_callbook`: a proof of the step book with such a bundle is a batch of the kernel under those
verifiers, in which the accounts every transaction with evidence of runs wrote are the ones `Svm.bpfExecute` left, started
from the accounts the ledger held there.

Two hashes are in play, the step book's `H` and the sBPF book's `K`; the conclusion holds unless blocks one of the proofs
hashed collide.
-/

namespace SolanaLift.SolanaSquared
open Svm SolanaLift.SbpfZkExec PanZk.Zkvm
open PanZk.Zkvm.SolanaSquared (Backend Config L2State Exec Action SvmStatement Evidence applyAll statementOf get native)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked Dg Word Left BookStep BookCfg TakesSigs Discharge Good StateIn RootIn NextDeposits Crossing rootOf chain
  ChainIn inBlocks outBlocks zeroAc exitsOf w64)

set_option autoImplicit false

variable {P : Type} {K : SbpfWordSem.Dig → SbpfWordSem.Dig → SbpfWordSem.Dig}

open Classical in
/-- `be`, with executions of the sBPF book as evidence of runs. -/
noncomputable def withRuns (K : SbpfWordSem.Dig → SbpfWordSem.Dig → SbpfWordSem.Dig) (env : ExecEnv) (r : Reading) (be : Backend P) :
    Backend (P ⊕ List (BookRun K)) where
  builtin st p := p.elim (be.builtin st) fun _ => false
  bytecode st p := p.elim (fun _ => false) fun runs => decide (∃ name ws t₀ o, Received K env r st runs name ws t₀ o)
  ordered st p := p.elim (fun _ => false) fun runs => decide (∃ name ws t₀ o, Received K env r st runs name ws t₀ o)
  leg vk st p := p.elim (be.leg vk st) fun _ => false
  handover vk tx k n next p := p.elim (be.handover vk tx k n next) fun _ => false
  floor f vk p := p.elim (be.floor f vk) fun _ => false
  stuck r d p := p.elim (be.stuck r d) fun _ => false

theorem withRuns_sigs {H : Comp} {Q : Asked} {env : ExecEnv} {r : Reading} {be : Backend P} {inst : Dg} (h : TakesSigs H Q be inst) :
    TakesSigs H Q (withRuns K env r be) inst where
  leg tx key com d0 a d1 before vk nonce slot u ps path few still ok :=
    let ⟨p, hp⟩ := h.leg tx key com d0 a d1 before vk nonce slot u ps path few still ok
    ⟨.inl p, hp⟩
  change vk key next n ps path few hu ok :=
    let ⟨p, hp⟩ := h.change vk key next n ps path few hu ok
    ⟨.inl p, hp⟩

/-- **What the evidence `runs` for the writes of `e` at the state `m` says**: from a table whose accounts at the written
positions the ledger held, the runtime's execution succeeded, and the accounts it left there are the ones written. -/
def Ran (env : ExecEnv) (r : Reading) (m : L2State) (e : Exec (P ⊕ List (BookRun K))) (runs : List (BookRun K)) : Prop :=
  ∃ name ws t₀ o, Received K env r (statementOf m e) runs name ws t₀ o ∧ o.result = .ok () ∧
    e.writes = writesOf r (changes name t₀ o.txn ws) ∧ ∀ i ∈ ws, get (name i) m.accounts = some (r.account (acct t₀ i))

/-- Neither evidence tag can be used to substitute a different list of runs. -/
#tooth cannot_substitute_runs : ∀ {ev : Evidence (P ⊕ List (BookRun K))} {rs rs'},
    (ev = .bytecode (.inr rs) ∨ ev = .ordered (.inr rs)) → rs' ≠ rs →
    ¬ (ev = .bytecode (.inr rs') ∨ ev = .ordered (.inr rs')) := by
  rintro ev rs rs' (rfl | rfl) ne (eq | eq) <;> cases eq <;> exact ne rfl

/-- Every transaction of an accepted batch with writes by bytecode has a nonempty
list of runs and a unique prefix state. A clash must persist in every subset of
the transaction's own runs that suffices to check its writes at that state. -/
theorem applyAll_ran {cfg : Config} {env : ExecEnv} {r : Reading} {be : Backend P} : ∀ {acts : List (Action (P ⊕ List (BookRun K)))}
    {s s' : L2State}, applyAll cfg (withRuns K env r be) s acts = some s' →
    ∀ pre e post p, acts = pre ++ .exec e :: post → e.evidence = .bytecode p ∨ e.evidence = .ordered p → e.writes ≠ [] →
      (∃ m, applyAll cfg (withRuns K env r be) s pre = some m) ∧ (∃ runs, p = .inr runs ∧ runs ≠ []) ∧
        ∀ m, applyAll cfg (withRuns K env r be) s pre = some m → ∀ runs, p = .inr runs →
          Ran env r m e runs ∨ RequiredClash env r (statementOf m e) runs
  | [], _, _, _, pre, _, _, _, q, _, _ => by simp at q
  | a :: acts, s, s', h, pre, e, post, p, q, ev, some_ => by
    simp only [applyAll] at h
    split at h
    · cases h
    rename_i s₁ e₁
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at q
      obtain ⟨rfl, _⟩ := q
      cases p with
      | inl p =>
        -- Evidence of runs that is not executions of the book is not accepted.
        obtain ⟨_, evid, _⟩ := PanZk.Zkvm.SolanaSquared.clear_some (PanZk.Zkvm.SolanaSquared.exec_clears e₁).2
        have acc := evid.resolve_left some_
        rcases ev with ev | ev <;> (rw [ev] at acc; cases acc)
      | inr runs =>
        have ran : Ran env r s e runs ∨ RequiredClash env r (statementOf s e) runs :=
          applied_bytecode_is_run (H := K) (env := env) (r := r)
            (fun p : P ⊕ List (BookRun K) => p.elim (fun _ => []) id)
            (fun sv hp => by classical rcases hp with hp | hp <;> exact of_decide_eq_true hp) ev some_ e₁
        refine ⟨⟨s, rfl⟩, ⟨runs, rfl, ?_⟩, fun m at_ _ eq => ?_⟩
        · rintro rfl
          rcases ran with ⟨_, _, _, _, rec, _⟩ | clash
          · cases rec with | mk mem => cases mem
          · obtain ⟨_, mem, _⟩ := clash.broken
            cases mem
        · cases Option.some.inj (show some s = some m from at_)
          cases eq
          exact ran
    | cons b pre =>
      simp only [List.cons_append, List.cons.injEq] at q
      obtain ⟨rfl, q⟩ := q
      obtain ⟨⟨m, run⟩, ep, ran⟩ := applyAll_ran h pre e post p q ev some_
      refine ⟨⟨m, by simpa only [applyAll, e₁] using run⟩, ep, fun m' at_ => ran m' ?_⟩
      simpa only [applyAll, e₁] using at_

/-- **A batch whose claims are discharged, those of writes by executions of the sBPF book.** What `settles_with_claims` says, and
of the batch it gives: in every transaction with evidence of runs, the accounts written are the runtime's, from the accounts
the ledger held when the transaction came, or every sufficient subset of those executions contains a clash. -/
theorem settles_with_callbook [Nonempty P] {H : Comp} {Q : Asked} {cfg : Config} {env : ExecEnv} {r : Reading} {be : Backend P}
    (bc : BookCfg H Q cfg) {pre inst post : Dg} {x : Left} (sigs : TakesSigs H Q be inst) (h : BookStep H Q pre inst post x)
    (hin : zeroAc.In H Q x) {n : Word} {bundle : List (Discharge (P ⊕ List (BookRun K)))} {ds es : List Crossing}
    (ok : bundle.all (Discharge.ok (H := H) (withRuns K env r be)) = true) (hb : ∀ d ∈ bundle, d.Hashed H Q inst)
    (hc : ChainIn H Q Dg.zero (bundle.map (Discharge.claim H inst)))
    (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
    (outs : (zeroAc.after H x).words = n :: ((chain H (bundle.map (Discharge.claim H inst))).words ++
      ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words)))
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = pre) (nd : NextDeposits H Q cfg s.inbox ds) :
    PanZk.Zkvm.SolanaSquared.Book.Broken H Q ∨
      ∃ (acts : List (Action (P ⊕ List (BookRun K)))) (s' : L2State), applyAll cfg (withRuns K env r be) s acts = some s' ∧
        rootOf H s' = post ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map (fun e => e.pays H) ∧
        ∀ before e after p, acts = before ++ .exec e :: after → e.evidence = .bytecode p ∨ e.evidence = .ordered p → e.writes ≠ [] →
          (∃ m, applyAll cfg (withRuns K env r be) s before = some m) ∧ (∃ runs, p = .inr runs ∧ runs ≠ []) ∧
            ∀ m, applyAll cfg (withRuns K env r be) s before = some m → ∀ runs, p = .inr runs →
              Ran env r m e runs ∨ RequiredClash env r (statementOf m e) runs := by
  haveI : Nonempty (P ⊕ List (BookRun K)) := ⟨.inr []⟩
  refine (PanZk.Zkvm.SolanaSquared.Book.settles_with_claims bc (withRuns_sigs sigs) h hin ok hb hc hd he outs g w ri e nd).imp id ?_
  rintro ⟨_, acts, s', run, _, _, _, e', len, ex⟩
  exact ⟨acts, s', run, e', len, ex, fun before e after p q ev some_ => applyAll_ran run before e after p q ev some_⟩

/-- **A claim of writes with no execution behind it is not discharged**: with evidence of runs that names none of a transaction's
instruction, the receiver refuses whatever accounts are claimed, whether the message was signed or ordered by an entry of the queue. -/
#tooth tooth_writes_without_a_run : ∀ {H : Comp} {env : ExecEnv} {r : Reading} {be : Backend P} (tx : Dg) (slot fee : Word)
    (items : List PanZk.Zkvm.SolanaSquared.Book.EvItem),
    Discharge.ok (H := H) (withRuns K env r be) (.evidence tx slot fee items (.bytecode (.inr []))) = false ∧
      Discharge.ok (H := H) (withRuns K env r be) (.evidence tx slot fee items (.ordered (.inr []))) = false := by
  intro H env r be tx slot fee items
  constructor <;> refine Bool.eq_false_iff.2 fun h => ?_
  all_goals
    simp only [Discharge.ok, Bool.and_eq_true] at h
    obtain ⟨_, _, _, _, rec⟩ : ∃ name ws t₀ o, Received K env r (PanZk.Zkvm.SolanaSquared.Book.stOf tx slot fee items) [] name ws t₀ o := by
      classical exact of_decide_eq_true h.2
    cases rec with
    | mk mem => cases mem

end SolanaLift.SolanaSquared

#assert_std_axioms SolanaLift.SolanaSquared.withRuns_sigs SolanaLift.SolanaSquared.cannot_substitute_runs SolanaLift.SolanaSquared.applyAll_ran
  SolanaLift.SolanaSquared.settles_with_callbook SolanaLift.SolanaSquared.tooth_writes_without_a_run
