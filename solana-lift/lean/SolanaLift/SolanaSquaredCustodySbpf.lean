-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredTop
import PanZk.Zkvm.SolanaSquaredClosingTree
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Sound

/-!
# From a closing's execution stretches to runtime writes

The hypothesis on a registered execution descriptor is per *child*, before
composing stretches. It must extract the joined evidence, including signatures
or the ordered tag, instance, fee and account images. A raw VM exit does not
establish this contract. A disjoint contract handles any non-execution lanes.
The closing run itself supplies the order, chain equality and absence of gaps.
-/

namespace SolanaLift.SolanaSquared.CustodySbpf

open Svm SolanaLift.SbpfZkExec PanZk.Zkvm
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared (Backend Action Config L2State applyAll statementOf)
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Closing
open PanZk.Zkvm.SolanaSquared.Fold

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {E : Type} {be : Backend E} {inst : Dg}
  {C : SRec → Prop} {mem : Heap} {ns : List Dg}

def Answer (H : Comp) (Q : Asked) (be : Backend E) (inst y : Dg) : Prop :=
  ∃ d : Discharge E, Discharge.ok (H := H) be d = true ∧ d.Hashed H Q inst ∧ d.claim H inst = y

/-- Register the meaning of each *joined* descriptor in the pinned list.
The instance and both accumulators are read directly from the verifier's output. -/
def Joined (H : Comp) (Q : Asked) (be : Backend E) (C : SRec → Prop) (mem : Heap) (ns : List Dg) : Prop :=
  ∀ (j : Nat) (name : Dg) (base : Word), 5 < j → j < 8 → ns[j]? = some name → Checked C mem base name →
    ∃ ds : List (Discharge E), ExecutionBatch H Q be (dgS (outOf mem base) (nameWords + instAt))
      (dgS (outOf mem base) (nameWords + preAt)) (dgS (outOf mem base) (nameWords + settledAt))
      (outOf mem base (nameWords + outsAt)) ds

theorem execution_answers (nb : ¬ Broken H Q) (known : ChainIn H Q Dg.zero ns)
    (joined : Joined H Q be C mem ns) {x y : Dg} (h : Executed H Q C mem inst (chain H ns) x y) :
    ∃ l : List Dg, ChainIn H Q x l ∧ chainFrom H x l = y ∧ ∀ z ∈ l, Answer H Q be inst z := by
  obtain ⟨names, name, base, j, count, eq, asked, lo, hi, slot, checked, start, ledger, finish, size, _, _⟩ := h
  have same := chain_eq nb asked known eq
  subst names
  obtain ⟨ds, batch⟩ := joined j name base lo hi slot checked
  rw [ledger, start, finish, size] at batch
  rcases batch with b | ⟨r, k, s, amount, p, _, rfl, ok, q, c, last⟩
  · refine ⟨_, b.hashed, b.endAt, ?_⟩
    intro z hz
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hz
    exact ⟨d, List.all_eq_true.mp b.valid d hd, b.asked d hd, rfl⟩
  · refine ⟨_, c, last, fun z hz => ?_⟩
    exact ⟨.stuck r k s amount kCall p, ok, q, (List.mem_singleton.mp hz).symm⟩

private theorem collect : ∀ l : List Dg, (∀ y ∈ l, Answer H Q be inst y) →
    ∃ bundle : List (Discharge E), bundle.all (Discharge.ok (H := H) be) = true ∧
      (∀ d ∈ bundle, d.Hashed H Q inst) ∧ bundle.map (Discharge.claim H inst) = l
  | [], _ => ⟨[], rfl, fun _ m => absurd m List.not_mem_nil, rfl⟩
  | y :: ys, all => by
    obtain ⟨d, ok, h, rfl⟩ := all y List.mem_cons_self
    obtain ⟨ds, valid, hashed, eq⟩ := collect ys (fun z m => all z (List.mem_cons_of_mem _ m))
    refine ⟨d :: ds, by simp [ok, valid], ?_, by rw [List.map_cons, eq]⟩
    intro a m
    rcases List.mem_cons.mp m with rfl | rest
    · exact h
    · exact hashed _ rest

/-- The other lanes have separate receivers. This includes refunds requiring
a checked Stuck answer. No unverified residual claims are allowed. -/
structure Receivers (H : Comp) (Q : Asked) (be : Backend E) (C : SRec → Prop) (mem : Heap) (inst : Dg) (ns : List Dg) : Prop where
  known : ChainIn H Q Dg.zero ns
  joined : Joined H Q be C mem ns
  one : ∀ y, ByOne H Q C mem inst (chain H ns) y → Answer H Q be inst y
  paired : ∀ y₀ y₁, PairedWith H Q C mem inst y₀ y₁ → Answer H Q be inst y₀
  orders : ∀ x y, Traded H Q C mem inst (chain H ns) x y →
    ∃ l : List Dg, ChainIn H Q x l ∧ chainFrom H x l = y ∧ ∀ z ∈ l, Answer H Q be inst z
  rights : ∀ x y, Righted H Q C mem inst (chain H ns) x y →
    ∃ l : List Dg, ChainIn H Q x l ∧ chainFrom H x l = y ∧ ∀ z ∈ l, Answer H Q be inst z

variable {M : Type} {K : SbpfWordSem.Dig → SbpfWordSem.Dig → SbpfWordSem.Dig}
  {env : ExecEnv} {r : Reading} {N : Native M} {sponge : SpongeRel}

/-- Compare the closing's actual return spine with the claimless child
statement used for settlement, then reconstruct the step receiver's bundle. -/
theorem closing_checks (hs : IsComp H Q sponge) (nb : ¬ Broken H Q)
    {rec : SRec} (sem : BookSem closingBook mem sponge rec)
    (entry : rec.region = 9#64) (ok : rec.status = 0#64)
    (keys : dgAt rec.carry 8 = chain H ns) (ledger : dgAt rec.carry 4 = inst)
    (recv : Receivers H Q (l1WithRuns K env r H Q N inst) (BookSem closingBook mem sponge) mem inst ns)
    (step : IsRun H Q inst (kidAt mem 0).pre (kidAt mem 0).post (kidAt mem 0).outs)
    {s : PanZk.Zkvm.SolanaSquared.Book.Settled} {n : Word} {ds es : List Crossing}
    (pre : dgAt rec.carry 0 = s.pre) (post : recAt mem (mem rec.ret).1 = s.post)
    (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
    (closed : (List.range 13).map (spineWord mem (mem rec.ret).2) =
      n :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))) :
    Checks K env r H Q N inst s.pre s.post ds es := by
  obtain ⟨left, run⟩ := closingBook_run hs mem rec sem entry ok
  rw [keys, ledger, pre] at run
  rw [run.outs] at closed
  simp only [Ac.words, List.cons.injEq] at closed
  obtain ⟨_, rest⟩ := closed
  obtain ⟨l0, rest⟩ := List.append_inj rest rfl
  obtain ⟨dp, ex⟩ := List.append_inj rest rfl
  have empty : left = Dg.zero := dg_of_words l0
  obtain ⟨x, proof, hin, outs⟩ := step
  obtain ⟨_, claims, dep, pay⟩ := outs_eq (a := (kidAt mem 0).claims) (b := (kidAt mem 0).deposits)
    (c := (kidAt mem 0).exits) (n := (kidAt mem 0).acts) outs
  obtain ⟨l, shown, asked, last, keptIn, residual⟩ := run.walked.walked recv.one recv.paired
    (fun a b h => h.elim (recv.orders a b) (fun h => h.elim (recv.rights a b) (execution_answers nb recv.known recv.joined)))
  have same : l.map (·.1) = x.claims := chain_eq nb asked hin.claims (last.trans claims.symm)
  have none : kept l = [] := chain_eq nb keptIn (show ChainIn H Q Dg.zero [] from trivial) (residual.symm.trans empty)
  have all : ∀ y ∈ x.claims, Answer H Q (l1WithRuns K env r H Q N inst) inst y := by
    rw [← same]
    intro y m
    rcases shown_or_kept m with h | h
    · exact shown y h
    · rw [none] at h
      exact absurd h List.not_mem_nil
  obtain ⟨bundle, valid, hashed, eq⟩ := collect _ all
  rw [run.starts, ← run.post, post] at proof
  refine .mk (n := (kidAt mem 0).acts) proof hin valid hashed (by rw [eq]; exact hin.claims) hd he ?_
  rw [outs, eq, claims, Kid.outs, dg_of_words dp, dg_of_words ex]

/-- Consequence for every nonempty write. The collision alternatives are
exactly the ones in the runtime theorem. -/
theorem custody_writes {cfg : Config} (bc : BookCfg H Q cfg) {s : PanZk.Zkvm.SolanaSquared.Book.Settled} {ds es : List Crossing}
    (checked : Checks K env r H Q N inst s.pre s.post ds es)
    {before : L2State} (g : Good before) (w : StateIn H Q before) (ri : RootIn H Q before)
    (root : rootOf H before = s.pre) (nd : NextDeposits H Q cfg before.inbox ds) :
    Broken H Q ∨ ∃ (acts : List (Action (Seen M ⊕ List (BookRun K)))) (after : L2State),
      applyAll cfg (l1WithRuns K env r H Q N inst) before acts = some after ∧ rootOf H after = s.post ∧
      ∀ a e b, acts = a ++ .exec e :: b → e.writes ≠ [] →
        (∃ m, applyAll cfg (l1WithRuns K env r H Q N inst) before a = some m) ∧
        (∃ runs, (e.evidence = .bytecode (.inr runs) ∨ e.evidence = .ordered (.inr runs)) ∧ runs ≠ []) ∧
        ∀ m, applyAll cfg (l1WithRuns K env r H Q N inst) before a = some m →
          ∀ runs, e.evidence = .bytecode (.inr runs) ∨ e.evidence = .ordered (.inr runs) →
            Ran env r m e runs ∨ RequiredClash env r (statementOf m e) runs := by
  refine (settled_batch_is_the_runtimes bc checked g w ri root nd).imp id ?_
  rintro ⟨acts, after, run, _, _, _, endAt, _, _, _, _, written, _⟩
  exact ⟨acts, after, run, endAt, written⟩

/-- Lift a tree-level `PanZk.Zkvm.SolanaSquared.Closing.Joined` premise to `CustodySbpf.Joined` at any closing heap. -/
theorem joined_of_closing {Says : Dg → (Nat → Word) → Prop} {ev : Dg → Backend E}
    (sound : ∀ base name, Checked C mem base name → Says name (outOf mem base))
    (j : PanZk.Zkvm.SolanaSquared.Closing.Joined H Q ev Says ns)
    (heq : ∀ i, ev i = be) :
    Joined H Q be C mem ns := by
  intro idx name base lo hi slot checked
  have h := j idx name (outOf mem base) lo hi slot (sound base name checked)
  rwa [heq] at h

open Classical in
/-- Leg-and-inside backend paired with `withRuns`, matching `Closing.insideBackend` on execution evidence. -/
private noncomputable def insideLeg (H : Comp) (Q : Asked) (ev : Dg → Backend (Seen M ⊕ List (BookRun K)))
    (Says : Dg → (Nat → Word) → Prop) (inst : Dg) : Backend (Seen M) where
  builtin _ _ := false
  bytecode _ _ := false
  ordered _ _ := false
  leg vk st _ := (provenBackend H Q Says inst).leg vk st () ||
    decide (∃ y g program b, Inside H Q inst y g program b ∧ vk = wide (ledgerVk H program g.code) ∧
      st = g.states H b ∧ Runs H Q ev Says b.inst b.pre b.post (saidOuts H b))
  handover vk u key n next _ := (provenBackend H Q Says inst).handover vk u key n next ()
  floor _ _ _ := false
  stuck r d p := (ev inst).stuck r d (.inl p)

open Classical in
/-- **Tree-level runtime safety over arbitrary folds and closings.**
Any tree of batches, folds, and closings (`Proofs`) under a registry with slot-6/7 execution
descriptors satisfying `PanZk.Zkvm.SolanaSquared.Closing.Joined` settles to kernel actions where every nonempty write comes
from `Svm.bpfExecute` (`Ran`) or a hash collision (`RequiredClash`). No `ns.length ≤ 6` restriction. -/
theorem tree_custody_writes {cfg : Config} {Says : Dg → (Nat → Word) → Prop}
    (bc : BookCfg H Q cfg) (hs : IsComp H Q sponge) (nb : ¬ Broken H Q)
    (hns : ChainIn H Q Dg.zero ns)
    (signed : ∀ name, ns[ordersKey]? = some name → ∀ S, Says name S → OrdersSay H Q S)
    (righted : ∀ name, ns[rightsKey]? = some name → ∀ S, Says name S → RightsSay H Q S)
    (joined : PanZk.Zkvm.SolanaSquared.Closing.Joined H Q (fun i => l1WithRuns K env r H Q N i) Says ns)
    {pre post : Dg} {n : Word} {ds es : List Crossing}
    (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
    (tree : Proofs H Q Says sponge ns inst pre post
      (n :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))))
    {before : L2State} (g : Good before) (w : StateIn H Q before) (ri : RootIn H Q before)
    (root : rootOf H before = pre) (nd : NextDeposits H Q cfg before.inbox ds) :
    let ev := fun i => l1WithRuns K env r H Q N i
    let be := withRuns K env r (insideLeg (M := M) (K := K) H Q ev Says inst)
    ∃ (acts : List (Action (Seen M ⊕ List (BookRun K)))) (after : L2State),
      applyAll cfg be before acts = some after ∧ Good after ∧ rootOf H after = post ∧
      acts.flatMap exitsOf = es.map (fun x => x.pays H) ∧
      ∀ a e b, acts = a ++ .exec e :: b → e.writes ≠ [] →
        (∃ m, applyAll cfg be before a = some m) ∧
        (∃ runs, (e.evidence = .bytecode (.inr runs) ∨ e.evidence = .ordered (.inr runs)) ∧ runs ≠ []) ∧
        ∀ m, applyAll cfg be before a = some m →
          ∀ runs, e.evidence = .bytecode (.inr runs) ∨ e.evidence = .ordered (.inr runs) →
            Ran env r m e runs ∨ RequiredClash env r (statementOf m e) runs := by
  intro ev be
  haveI : Nonempty (Seen M) := ⟨.oneTime default []⟩
  haveI : Nonempty (Seen M ⊕ List (BookRun K)) := ⟨.inr []⟩
  have runs : Runs H Q ev Says inst pre post
      (n :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))) :=
    tree_runs hs nb hns signed righted joined tree
  have sigs : TakesSigs H Q be inst := by
    refine withRuns_sigs ?_
    exact {
      leg := fun tx key com d0 a d1 before vk nonce slot u ps path small still ok =>
        let ⟨_, hok⟩ := (provenBackend_sigs Says inst).leg tx key com d0 a d1 before vk nonce slot u ps path small still ok
        ⟨.oneTime default [], by show (_ || _) = true; rw [hok]; rfl⟩
      change := fun vk key next n ps path small hu ok =>
        let ⟨_, hok⟩ := (provenBackend_sigs Says inst).change vk key next n ps path small hu ok
        ⟨.oneTime default [], hok⟩
    }
  have held_be : ∀ y, ShownBy H Q ev Says (Runs H Q ev Says) inst y → Held H Q be inst y := by
    intro y h
    rcases h with h | h | ⟨g', program, b, i, r'⟩
    · refine h.held fun tx key com d0 a d1 before vk nonce slot pr => ?_
      obtain ⟨_, ok⟩ := provenBackend_proofs Says inst tx key com d0 a d1 before vk nonce slot pr
      exact ⟨.inl (.oneTime default []), by show (_ || _) = true; rw [ok]; rfl⟩
    · exact (h.of_same_exec (be' := be) (by funext st p; cases p <;> rfl) rfl rfl (by funext r d p; cases p <;> rfl)).held
    · refine ⟨_, .leg (g'.tx H b) g'.key b.post g'.gain 0#64 0#64 b.pre (ledgerVk H program g'.code) g'.nonce g'.slot (.inl (.oneTime default [])) ?_, i.asked, i.leg.symm⟩
      show (_ || decide _) = true
      rw [decide_eq_true ⟨y, g', program, b, i, rfl, rfl, r'⟩, Bool.or_true]
  obtain ⟨acts, after, run, g', _, _, endAt, _, _, _, ex⟩ :=
    (closing_settles (cl := []) bc sigs held_be trivial (fun _ m => absurd m List.not_mem_nil) hd he runs.unfold g w ri root nd).resolve_left nb
  refine ⟨acts, after, run, g', endAt, ex, fun a e b pos nonempty => ?_⟩
  have kind : ∃ p, e.evidence = .bytecode p ∨ e.evidence = .ordered p := by
    subst pos
    have stepAt : ∀ {pre' : List (Action (Seen M ⊕ List (BookRun K)))} {s s' : L2State},
        applyAll cfg be s (pre' ++ .exec e :: b) = some s' →
        ∃ m m', PanZk.Zkvm.SolanaSquared.apply cfg be m (.exec e) = some m' := by
      intro pre'
      induction pre' with
      | nil =>
        intro s s' h
        simp only [List.nil_append, applyAll] at h
        split at h
        · cases h
        · rename_i m a'; exact ⟨s, m, a'⟩
      | cons x pre' ih =>
        intro s s' h
        simp only [List.cons_append, applyAll] at h
        split at h
        · cases h
        · exact ih h
    obtain ⟨m, m', hm⟩ := stepAt run
    obtain ⟨_, evid, _⟩ := PanZk.Zkvm.SolanaSquared.clear_some (PanZk.Zkvm.SolanaSquared.exec_clears hm).2
    have acc := evid.resolve_left nonempty
    cases hev : e.evidence with
    | bytecode p => exact ⟨p, .inl rfl⟩
    | ordered p => exact ⟨p, .inr rfl⟩
    | builtin p =>
      rw [hev] at acc
      cases p <;> simp [PanZk.Zkvm.SolanaSquared.evidenceOk, be, withRuns, insideLeg] at acc
  obtain ⟨p, hev⟩ := kind
  obtain ⟨hm, ⟨runs', rfl, someRun⟩, ran⟩ := applyAll_ran run a e b p pos hev nonempty
  refine ⟨hm, ⟨runs', hev, someRun⟩, fun m preRun runs hruns => ?_⟩
  have hEq : runs = runs' := by
    rcases hev with h1 | h1 <;> rcases hruns with h2 | h2
    · rw [h1] at h2; cases h2; rfl
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2; rfl
  subst hEq
  exact ran m preRun runs rfl

#assert_std_axioms execution_answers closing_checks custody_writes joined_of_closing tree_custody_writes

end SolanaLift.SolanaSquared.CustodySbpf
