-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfEvidence
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanSound
import Dsig.Tactics.StdAxioms

/-!
# Runtime write extraction for `custodySpanBook` under a fixed sBPF deployment (`Deployed`)

Connects `PanZk.Zkvm.SolanaSquared.Book.custodySpanBook_settles` directly to the fixed-deployment
sBPF evidence soundness in `SolanaLift.SolanaSquared.SbpfEvidence` (`Deployed H env inst0`,
`¬ ManifestClash d sponge`, `sbpfEvidenceBook_joined`, `withMarkedRuns`, `MarkedRan`,
`MarkedRequiredClash`).

* `applied_bytecode_is_markedRun_of_exec`, `applyAll_markedRan_of_exec`: generalize
  `applyAll_markedRan` to any backend whose `builtin = false` and whose `bytecode`/`ordered`
  fields equal `withMarkedRuns` — matching `Closing.insideBackend` at `inst0` directly.
* `took_applyAll`, `took_exec_ordered`: any force-window `PanZk.Zkvm.SolanaSquared.Mempool.Took` action list `as`
  produced by `Ends` applies under `applyAll` and every `.exec e` in `as` is `.ordered` with
  nonempty writes.
* `custodySpanBook_custody_writes`: from an accepted `BookSem (custodySpanBook fixed)` run,
  a `Closing.Proofs` child tree pinned to `inst0`, `d : Deployed H env inst0`, and
  `¬ ManifestClash d sponge`, settles both:
  1. the kernel action list `acts` (preserving `Good`, `StateIn`, `RootIn`, `acts.flatMap exitsOf`,
     and `st'.inbox`), extracting `MarkedRan ∨ MarkedRequiredClash` for every nonempty write in `acts`; and
  2. under force window (`run.s.committee = Dg.zero`), for every `law : PanZk.Zkvm.SolanaSquared.Mempool.Law`, the
     `Ends` / `PanZk.Zkvm.SolanaSquared.Mempool.Took` action list `as` itself (`applyAll cfg be st as = some st_f`),
     extracting `e.evidence = .ordered (.inr runs)` (`runs ≠ []`) and `MarkedRan ∨ MarkedRequiredClash`
     for every `.exec e` in `as`.
  Note: at `inst0`, `withMarkedRuns` rejects native `.inl` evidence on `bytecode`/`ordered`:
  every nonempty write at `inst0` is shown by runs of `sbpfEvidenceBook`.
-/

namespace SolanaLift.SolanaSquared.CustodySpanSbpf

open Svm SolanaLift.SbpfZkExec SolanaLift.SolanaSquared SolanaLift.SolanaSquared.SbpfEvidence
open PanZk.Zkvm PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared (Backend Action Exec Config L2State SvmStatement Evidence apply applyAll statementOf)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked Permutation IsPerm Dg Word Record Crossing Settled
  BookCfg Good StateIn RootIn rootOf Broken ChainIn chain exitsOf w64 dgAt recAt
  SpanRun SpanChildChecked SpanTaken spanDepositOf spanCalls owes forcedPlan depositOf
  custodySpanBook rSpanSettle spanKeysList spanKidBase spanKidKey spanChildOuts
  custodySpanBook_settles l1Backend Ends Seen)
open PanZk.Zkvm.SolanaSquared.Closing (OrdersSay RightsSay Proofs insideBackend)
open PanZk.Zkvm.SolanaSquared.Fold (dgS nameWords instAt ordersKey rightsKey)
open PanZk.Zkvm.SolanaSquared.SbpfTwoLayouts (headDgOf compToH)

set_option autoImplicit false

theorem applied_bytecode_is_markedRun_of_exec {P : Type} {cfg : Config} {H : Comp} {env : ExecEnv}
    {counterProg : Dg} {base : Backend P} {be : Backend (P ⊕ List (BookRun (compToH H)))}
    (hbc : be.bytecode = (withMarkedRuns H env counterProg base).bytecode)
    (hord : be.ordered = (withMarkedRuns H env counterProg base).ordered)
    {s s' : L2State} {e : Exec (P ⊕ List (BookRun (compToH H)))} {runs : List (BookRun (compToH H))}
    (hev : e.evidence = .bytecode (.inr runs) ∨ e.evidence = .ordered (.inr runs))
    (some_ : e.writes ≠ [])
    (h : apply cfg be s (.exec e) = some s') :
    MarkedRan H env counterProg s e runs ∨
      MarkedRequiredClash H env counterProg (statementOf s e) runs := by
  obtain ⟨_, evid, _⟩ := PanZk.Zkvm.SolanaSquared.clear_some (PanZk.Zkvm.SolanaSquared.exec_clears h).2
  have acc := evid.resolve_left some_
  have hdec : ∃ mark mint name ws t₀ o, MintWritesNamed mint (statementOf s e) ∧
      Received (compToH H) env (readingOf H counterProg mark mint) (statementOf s e) runs name ws t₀ o := by
    classical
    rcases hev with hev | hev
    · rw [hev] at acc
      have acc' : decide (∃ mark mint name ws t₀ o, MintWritesNamed mint (statementOf s e) ∧
          Received (compToH H) env (readingOf H counterProg mark mint) (statementOf s e) runs name ws t₀ o) = true := by
        simpa only [PanZk.Zkvm.SolanaSquared.evidenceOk, hbc, withMarkedRuns, Sum.elim_inr] using acc
      exact of_decide_eq_true acc'
    · rw [hev] at acc
      have acc' : decide (∃ mark mint name ws t₀ o, MintWritesNamed mint (statementOf s e) ∧
          Received (compToH H) env (readingOf H counterProg mark mint) (statementOf s e) runs name ws t₀ o) = true := by
        simpa only [PanZk.Zkvm.SolanaSquared.evidenceOk, hord, withMarkedRuns, Sum.elim_inr] using acc
      exact of_decide_eq_true acc'
  obtain ⟨mark, mint, name, ws, t₀, o, hmn, hrec⟩ := hdec
  by_cases hran : Ran env (readingOf H counterProg mark mint) s e runs
  · exact .inl ⟨mark, mint, hmn, hran⟩
  · exact .inr ⟨mark, mint, hmn, requiredClash_of_mismatch ⟨name, ws, t₀, o, hrec⟩ hran⟩

/-- Write extraction over ANY action list `acts` that applies under any backend `be` whose
`builtin = false` and whose `bytecode`/`ordered` match `withMarkedRuns` (in particular
`Closing.insideBackend` at `inst0`). -/
theorem applyAll_markedRan_of_exec {P : Type} {cfg : Config} {H : Comp} {env : ExecEnv}
    {counterProg : Dg} {base : Backend P} {be : Backend (P ⊕ List (BookRun (compToH H)))}
    (hbuiltin : ∀ st p, be.builtin st p = false)
    (hbc : be.bytecode = (withMarkedRuns H env counterProg base).bytecode)
    (hord : be.ordered = (withMarkedRuns H env counterProg base).ordered) :
    ∀ {acts : List (Action (P ⊕ List (BookRun (compToH H))))} {s s' : L2State},
      applyAll cfg be s acts = some s' →
      ∀ pre e post, acts = pre ++ .exec e :: post → e.writes ≠ [] →
        (∃ m, applyAll cfg be s pre = some m) ∧
        (∃ runs, (e.evidence = .bytecode (.inr runs) ∨ e.evidence = .ordered (.inr runs)) ∧ runs ≠ []) ∧
        ∀ m, applyAll cfg be s pre = some m →
          ∀ runs, e.evidence = .bytecode (.inr runs) ∨ e.evidence = .ordered (.inr runs) →
            MarkedRan H env counterProg m e runs ∨
            MarkedRequiredClash H env counterProg (statementOf m e) runs
  | [], _, _, _, pre, _, _, q, _ => by simp at q
  | a :: acts, s, s', h, pre, e, post, q, some_ => by
    simp only [applyAll] at h
    split at h
    · cases h
    rename_i s₁ e₁
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at q
      obtain ⟨rfl, _⟩ := q
      obtain ⟨_, evid, _⟩ := PanZk.Zkvm.SolanaSquared.clear_some (PanZk.Zkvm.SolanaSquared.exec_clears e₁).2
      have acc := evid.resolve_left some_
      cases hev : e.evidence with
      | builtin p =>
        rw [hev] at acc
        simp [PanZk.Zkvm.SolanaSquared.evidenceOk, hbuiltin] at acc
      | bytecode p =>
        cases p with
        | inl _ =>
          rw [hev] at acc
          simp [PanZk.Zkvm.SolanaSquared.evidenceOk, hbc, withMarkedRuns] at acc
        | inr runs =>
          have ran := applied_bytecode_is_markedRun_of_exec hbc hord (.inl hev) some_ e₁
          refine ⟨⟨s, rfl⟩, ⟨runs, .inl rfl, ?_⟩, fun m at_ runs' hev' => ?_⟩
          · rintro rfl
            rcases ran with ⟨_, _, _, _, _, _, _, rec, _⟩ | ⟨_, _, _, clash⟩
            · cases rec with | mk mem => cases mem
            · obtain ⟨_, mem, _⟩ := clash.broken; cases mem
          · cases Option.some.inj (show some s = some m from at_)
            rcases hev' with h' | h'
            · have hEq : runs = runs' := Sum.inr.inj (Evidence.bytecode.inj h')
              subst hEq; exact ran
            · exact absurd h' (by intro eq; cases eq)
      | ordered p =>
        cases p with
        | inl _ =>
          rw [hev] at acc
          simp [PanZk.Zkvm.SolanaSquared.evidenceOk, hord, withMarkedRuns] at acc
        | inr runs =>
          have ran := applied_bytecode_is_markedRun_of_exec hbc hord (.inr hev) some_ e₁
          refine ⟨⟨s, rfl⟩, ⟨runs, .inr rfl, ?_⟩, fun m at_ runs' hev' => ?_⟩
          · rintro rfl
            rcases ran with ⟨_, _, _, _, _, _, _, rec, _⟩ | ⟨_, _, _, clash⟩
            · cases rec with | mk mem => cases mem
            · obtain ⟨_, mem, _⟩ := clash.broken; cases mem
          · cases Option.some.inj (show some s = some m from at_)
            rcases hev' with h' | h'
            · exact absurd h' (by intro eq; cases eq)
            · have hEq : runs = runs' := Sum.inr.inj (Evidence.ordered.inj h')
              subst hEq; exact ran
    | cons b pre =>
      simp only [List.cons_append, List.cons.injEq] at q
      obtain ⟨rfl, q⟩ := q
      obtain ⟨⟨m, run⟩, ep, ran⟩ := applyAll_markedRan_of_exec hbuiltin hbc hord h pre e post q some_
      refine ⟨⟨m, by simpa only [applyAll, e₁] using run⟩, ep, fun m' at_ => ran m' ?_⟩
      simpa only [applyAll, e₁] using at_

theorem took_applyAll {P : Type} {cfg : Config} {be : Backend P} {law : PanZk.Zkvm.SolanaSquared.Mempool.Law}
    {s s' : L2State} {as : List (Action P)} (h : PanZk.Zkvm.SolanaSquared.Mempool.Took cfg be law s as s') :
    applyAll cfg be s as = some s' := by
  induction h with
  | done _ => rfl
  | value _ _ _ h _ ih => simp only [applyAll, h]; exact ih
  | refund _ _ _ _ h _ ih => simp only [applyAll, h]; exact ih
  | ran _ _ _ _ _ _ h _ _ h' _ ih => simp only [applyAll, h, h']; exact ih
  | returned _ _ _ _ _ h _ ih => simp only [applyAll, h]; exact ih

theorem took_exec_ordered {P : Type} {cfg : Config} {be : Backend P} {law : PanZk.Zkvm.SolanaSquared.Mempool.Law}
    {s s' : L2State} {as : List (Action P)} (h : PanZk.Zkvm.SolanaSquared.Mempool.Took cfg be law s as s') :
    ∀ pre e post, as = pre ++ .exec e :: post → ∃ p, e.evidence = .ordered p ∧ e.writes ≠ [] := by
  induction h with
  | done _ => intro pre _ _ eq; cases pre <;> cases eq
  | value _ _ _ _ _ ih =>
    intro pre e post eq
    cases pre with
    | nil => cases eq
    | cons _ pre' => exact ih pre' e post (List.cons.inj eq).2
  | refund _ _ _ _ _ _ ih =>
    intro pre e post eq
    cases pre with
    | nil => cases eq
    | cons _ pre' => exact ih pre' e post (List.cons.inj eq).2
  | ran _ _ _ p _ _ _ hord hwr _ _ ih =>
    intro pre e post eq
    cases pre with
    | nil => cases eq
    | cons _ pre₁ =>
      cases pre₁ with
      | nil =>
        have h₂ := (List.cons.inj eq).2
        have he := Action.exec.inj (List.cons.inj h₂).1
        subst he
        exact ⟨p, hord, hwr⟩
      | cons _ pre₂ => exact ih pre₂ e post (List.cons.inj (List.cons.inj eq).2).2
  | returned _ _ _ _ _ _ _ ih =>
    intro pre e post eq
    cases pre with
    | nil => cases eq
    | cons _ pre' => exact ih pre' e post (List.cons.inj eq).2

/-- **End-to-end runtime write extraction for `custodySpanBook` at a fixed deployment `inst0`**.
From an accepted `BookSem (custodySpanBook fixed)` run, a `Closing.Proofs` child tree pinned to
`inst0`, `d : Deployed H env inst0`, and `¬ ManifestClash d sponge`, settles both:
1. the kernel action list `acts` (`applyAll cfg be st acts = some st'`), with every nonempty write
   discharged into `MarkedRan ∨ MarkedRequiredClash` under `readingOf H (headDgOf d.counterImg) mark mint`; and
2. under force window (`run.s.committee = Dg.zero`), for every `law : PanZk.Zkvm.SolanaSquared.Mempool.Law`, the `Ends` /
   `PanZk.Zkvm.SolanaSquared.Mempool.Took` action list `as` itself (`applyAll cfg be st as = some st_f`), with every `.exec e`
   in `as` carrying `e.evidence = .ordered (.inr runs)` (`runs ≠ []`) and `MarkedRan ∨ MarkedRequiredClash`. -/
theorem custodySpanBook_custody_writes {M : Type} {H : Comp} {Q : Asked} {P : Permutation}
    {sponge : SpongeRel} {cfg : Config} {env : ExecEnv} {inst0 : Dg}
    {N : PanZk.Zkvm.SolanaSquared.Book.Native M} {Says : Dg → (Nat → Word) → Prop}
    (hs : PanZk.Zkvm.SolanaSquared.Book.IsComp H Q sponge)
    (hp : IsPerm P sponge) (hk : MlDsaBook.IsPerm sponge)
    (bc : BookCfg H Q cfg) (henv : LegacyEnv env)
    (d : Deployed H env inst0) (noClash : ¬ ManifestClash d sponge)
    (fixed : Dg) (mem : Heap) (r : SRec)
    (hder : BookSem (custodySpanBook fixed) mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 rSpanSettle) (hst : r.status = 0#64)
    (hinst : dgS (SpanChildChecked.stream mem (spanKidBase mem)) (nameWords + instAt) = inst0)
    (signed : ∀ name, (spanKeysList mem)[ordersKey]? = some name → ∀ S, Says name S → OrdersSay H Q S)
    (righted : ∀ name, (spanKeysList mem)[rightsKey]? = some name → ∀ S, Says name S → RightsSay H Q S)
    (hslots : ∀ (j : Nat) (name : Dg) (S : Nat → Word), 5 < j → j < 8 →
      (spanKeysList mem)[j]? = some name → Says name S → BookSays sponge S)
    (hproof : Proofs H Q Says sponge (spanKeysList mem) inst0
      (dgAt r.carry 0) (recAt mem (mem r.ret).1) (spanChildOuts mem (spanKidBase mem) (spanKidKey mem)))
    {st : L2State} (g : Good st) (w : StateIn H Q st) (ri : RootIn H Q st) (e : rootOf H st = dgAt r.carry 0) :
    let ev := deployedEv H Q sponge env N inst0 (headDgOf d.counterImg)
    let be := insideBackend H Q ev Says inst0
    Broken H Q ∨
      ∃ (run : SpanRun H Q P (fun c => BookSem (custodySpanBook fixed) mem sponge c) mem fixed (dgAt r.carry 0) (dgAt r.carry 4) r.ret),
        run.inst = inst0 ∧
        chain H (spanKeysList mem) = fixed ∧
        run.s.words = (dgAt r.carry 4).words ++ (dgAt r.carry 0).words ++ run.s.post.words ++ run.s.outs ∧
        SpanTaken H run.s.ref (w64 st.inbox) run.rs run.ds ∧
        run.s.consumedTo = w64 st.inbox + w64 run.rs.length ∧
        ((∀ j (hj : j < run.rs.length), cfg.deposits[st.inbox + j]? = some (spanDepositOf H run.rs[j])) →
          ∃ (acts : List (Action (Seen M ⊕ List (BookRun (compToH H))))) (st' : L2State),
            applyAll cfg be st acts = some st' ∧
            Good st' ∧ StateIn H Q st' ∧ RootIn H Q st' ∧ rootOf H st' = run.s.post ∧
            acts.flatMap exitsOf = run.es.map (fun x => x.pays H) ∧
            run.es.length ≤ 2048 ∧ st'.inbox = st.inbox + run.rs.length ∧
            (∀ a ex b, acts = a ++ .exec ex :: b → ex.writes ≠ [] →
              (∃ m, applyAll cfg be st a = some m) ∧
              (∃ runs, (ex.evidence = .bytecode (.inr runs) ∨ ex.evidence = .ordered (.inr runs)) ∧ runs ≠ []) ∧
              ∀ m, applyAll cfg be st a = some m →
                ∀ runs, ex.evidence = .bytecode (.inr runs) ∨ ex.evidence = .ordered (.inr runs) →
                  MarkedRan H env (headDgOf d.counterImg) m ex runs ∨
                  MarkedRequiredClash H env (headDgOf d.counterImg) (statementOf m ex) runs) ∧
            (run.s.committee = Dg.zero →
              acts.length = owes run.es (w64 st.inbox) run.ds ∧
              acts.length = run.rs.length + spanCalls run.es (w64 st.inbox) run.ds ∧
              (∀ (law : PanZk.Zkvm.SolanaSquared.Mempool.Law),
                ∃ (as : List (Action (Seen M ⊕ List (BookRun (compToH H))))) (st_f : L2State),
                  PanZk.Zkvm.SolanaSquared.Mempool.Took cfg be law st as st_f ∧
                  applyAll cfg be st as = some st_f ∧
                  st_f.inbox = st.inbox + run.rs.length ∧
                  Good st_f ∧ StateIn H Q st_f ∧ RootIn H Q st_f ∧ rootOf H st_f = run.s.post ∧
                  ∀ a ex b, as = a ++ .exec ex :: b →
                    (∃ m, applyAll cfg be st a = some m) ∧
                    (∃ runs, ex.evidence = .ordered (.inr runs) ∧ runs ≠ []) ∧
                    ∀ m, applyAll cfg be st a = some m →
                      ∀ runs, ex.evidence = .ordered (.inr runs) →
                        MarkedRan H env (headDgOf d.counterImg) m ex runs ∨
                        MarkedRequiredClash H env (headDgOf d.counterImg) (statementOf m ex) runs) ∧
              (∀ (law : PanZk.Zkvm.SolanaSquared.Mempool.Law), PanZk.Zkvm.SolanaSquared.Mempool.Faithful cfg be law → PanZk.Zkvm.SolanaSquared.Mempool.Keeps law →
                run.s.post = rootOf H (PanZk.Zkvm.SolanaSquared.Mempool.replay cfg law st ((cfg.deposits.drop st.inbox).take run.rs.length)))) ∧
            (run.s.committee = Dg.zero → (∀ rec ∈ run.rs, ¬(rec.mint = Dg.zero ∧ rec.kind = 1#64)) →
              acts.length = run.rs.length ∧ acts = forcedPlan H cfg st run.rs ∧
              st' = PanZk.Zkvm.SolanaSquared.Mempool.replay cfg (fun _ _ => none) st (run.rs.map (depositOf H)))) := by
  intro ev be
  haveI : Nonempty (Seen M ⊕ List (BookRun (compToH H))) := ⟨.inr []⟩
  have hjoined := sbpfEvidenceBook_joined (N := N) hs hk henv d noClash hslots
  have hproof' : Proofs H Q Says sponge (spanKeysList mem)
      (dgS (SpanChildChecked.stream mem (spanKidBase mem)) (nameWords + instAt))
      (dgAt r.carry 0) (recAt mem (mem r.ret).1) (spanChildOuts mem (spanKidBase mem) (spanKidKey mem)) := by
    rw [hinst]; exact hproof
  rcases custodySpanBook_settles hs hp hk bc fixed mem r hder hreg hst signed righted hjoined hproof' g w ri e with
    hb | ⟨run, hchain, hwords, htak, hcons, hset⟩
  · exact .inl hb
  have hrun_inst : run.inst = inst0 := by
    have h1 := run.child.inst
    change dgS (SpanChildChecked.stream mem run.base) (nameWords + instAt) = run.inst at h1
    rw [← h1, run.base_eq, hinst]
  have hbuiltin : ∀ s p, be.builtin s p = false := fun s p => by
    dsimp only [be, insideBackend, ev, deployedEv, successOnly]
    rw [ite_eq_left rfl]
    cases p <;> rfl
  have hbc : be.bytecode = (withMarkedRuns H env (headDgOf d.counterImg) (l1Backend H Q N inst0)).bytecode := by
    dsimp only [be, insideBackend, ev, deployedEv, successOnly]
    rw [ite_eq_left rfl]
  have hord : be.ordered = (withMarkedRuns H env (headDgOf d.counterImg) (l1Backend H Q N inst0)).ordered := by
    dsimp only [be, insideBackend, ev, deployedEv, successOnly]
    rw [ite_eq_left rfl]
  refine .inr ⟨run, hrun_inst, hchain, hwords, htak, hcons, fun queue => ?_⟩
  obtain ⟨acts, st', hap, hg', hw', hri', hroot', hexits, hfew, hinbox, hforced, hnocall⟩ := hset queue
  rw [hrun_inst] at hap hforced
  refine ⟨acts, st', hap, hg', hw', hri', hroot', hexits, hfew, hinbox,
    applyAll_markedRan_of_exec hbuiltin hbc hord hap, ?_, hnocall⟩
  intro hcom
  obtain ⟨howes, hcalls, hends, hrep⟩ := hforced hcom
  have honest : ∀ law, PanZk.Zkvm.SolanaSquared.Book.Honest H Q cfg be law :=
    fun _ _ _ _ _ _ _ _ h => Bool.noConfusion h
  refine ⟨howes, hcalls, fun law => ?_, fun law => hrep law (honest law)⟩
  obtain ⟨as, st_f, htook, hin_f, hg_f, hw_f, hri_f, hroot_f⟩ := hends law (honest law)
  have hap_f := took_applyAll htook
  refine ⟨as, st_f, htook, hap_f, hin_f, hg_f, hw_f, hri_f, hroot_f, fun a ex b pos => ?_⟩
  obtain ⟨p, hpOrd, hwr⟩ := took_exec_ordered htook a ex b pos
  obtain ⟨hm, ⟨runs, hevR, hne⟩, hran⟩ := applyAll_markedRan_of_exec hbuiltin hbc hord hap_f a ex b pos hwr
  have hOrdInr : ex.evidence = .ordered (.inr runs) := by
    rcases hevR with hbcEq | hordEq
    · exact absurd (hpOrd.symm.trans hbcEq) (by intro eq; cases eq)
    · exact hordEq
  exact ⟨hm, ⟨runs, hOrdInr, hne⟩, fun m hma runs' hord' => hran m hma runs' (.inr hord')⟩

#assert_std_axioms
  applied_bytecode_is_markedRun_of_exec applyAll_markedRan_of_exec
  took_applyAll took_exec_ordered custodySpanBook_custody_writes

end SolanaLift.SolanaSquared.CustodySpanSbpf
