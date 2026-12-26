-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.ChildSettles
import Dsig.Tactics.StdAxioms

/-!
# A run of the step book in hand: the finished check, the leaf and the kernel's step

Several statements about the ledger take as given what a proof of the step book states: `Sound` (a finished check under a key of the book says that the book made the step), `BookLeaf` (a leaf of a
recursion is a step between two headers whose claims hold and whose entries are L1's next) and `SolanaSquared.KernelStep` (one step of the kernel between two headers). `Sound.lean` proves what a run of
the book's semantics states (`solanaSquaredStepBook_semantics`). Here that theorem is put under each of the three, for a run that is in hand.

* `StepRan sponge inst pre post outs`: there is an accepted run of the step book with this statement (`StepRan.of_run`).
* `sound_of_runs`: `Sound` holds when a finished check is of such a run.
* `bookLeaf_of_ran`: such a run between two headers, with a bundle of discharges that the receiver checked and the entries that it holds, is a `BookLeaf`; `ran_runs_kernel`: so from a state the book keeps
  under the first header the kernel runs to one under the second.
* `kernelStep_of_leaf`: a leaf of one action, from a kept state, is a `KernelStep` over the blocks of the two states; `KernelStep.of_apply`: so is the kernel's own step.

What stays given: that a proof which was checked has a run. Of the proof L1 checks that is the soundness of the proof system (`hSat` and the link facts of `solanaSquaredStepBook_sound`); of the leaves that
a recursion or a fold took in it is the extraction (`StraightlineTreeReduction`), and `book_claim_unrefuted` and `proven_claim_unrefuted` take the leaves' statements for that reason.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Type} {cfg : Config} {be : Backend P} {sponge : SpongeRel}

/-- There is an accepted run of the step book for the instance `inst`, from the root `pre` to the root `post`, that returns the words `outs`. -/
def StepRan (sponge : SpongeRel) (inst pre post : Dg) (outs : List Word) : Prop :=
  ∃ (mem : Heap) (r : SRec), BookSem solanaSquaredStepBook mem sponge r ∧ r.region = 0#64 ∧ r.status = 0#64 ∧
    dgAt r.carry 4 = inst ∧ dgAt r.carry 0 = pre ∧ recAt mem (mem r.ret).1 = post ∧ (List.range 13).map (spineWord mem (mem r.ret).2) = outs

/-- An accepted run of the step book is `StepRan` with the statement that the run itself has. -/
theorem StepRan.of_run {mem : Heap} {r : SRec} (sem : BookSem solanaSquaredStepBook mem sponge r) (entry : r.region = 0#64) (ok : r.status = 0#64) :
    StepRan sponge (dgAt r.carry 4) (dgAt r.carry 0) (recAt mem (mem r.ret).1) ((List.range 13).map (spineWord mem (mem r.ret).2)) :=
  ⟨mem, r, sem, entry, ok, rfl, rfl, rfl, rfl⟩

/-- **A run of the step book is a step of the book** with the run's statement (`solanaSquaredStepBook_semantics`). -/
theorem StepRan.step (hs : IsComp H Q sponge) {inst pre post : Dg} {outs : List Word} (h : StepRan sponge inst pre post outs) :
    ∃ x : Left, BookStep H Q pre inst post x ∧ zeroAc.In H Q x ∧ (zeroAc.after H x).words = outs := by
  obtain ⟨mem, r, sem, entry, ok, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨x, step, hin, hw⟩ := solanaSquaredStepBook_semantics hs mem r sem entry ok
  exact ⟨x, step, hin, hw.symm⟩

/-- **`Sound` holds where a finished check is of a run of the book**, under any key: what `Sound` asks of the proof system is that a check which finished has such a run. -/
theorem sound_of_runs (hs : IsComp H Q sponge) (step : Dg → Prop) :
    Sound H Q (fun _ inst pre post n claims d e => StepRan sponge inst pre post (n :: (claims.words ++ (d.words ++ e.words)))) step := by
  unfold Sound
  intro _ _ _ _ _ _ _ _ _ h
  exact h.step hs

/-- A step of the book between two headers whose claims hold and whose entries are L1's next is a leaf. -/
theorem bookLeaf_of_step {inst : Dg} {x : Header × Header} {y : Left} (hh : HeaderIn H Q x.2)
    (step : BookStep H Q (headerRoot H x.1) inst (headerRoot H x.2) y) (held : ∀ z ∈ y.claims, Held H Q be inst z)
    (nd : ∀ s, header (commit H) s = x.1 → NextDeposits H Q cfg s.inbox y.deposits) : BookLeaf H Q cfg be inst x y :=
  ⟨hh, step, held, nd⟩

/-- **A run of the step book between two headers is a leaf**, for a receiver that holds a bundle of discharges, each of which it checked, and the entries `ds`, and compares their digests with the
run's outputs: the run's claims are the bundle's, in order, and its entries are `ds`. Or two blocks that were hashed collide. -/
theorem bookLeaf_of_ran (nb : ¬ Broken H Q) (hs : IsComp H Q sponge) {inst : Dg} {x : Header × Header} {n : Word}
    {bundle : List (Discharge P)} {ds es : List Crossing}
    (ran : StepRan sponge inst (headerRoot H x.1) (headerRoot H x.2)
      (n :: ((chain H (bundle.map (Discharge.claim H inst))).words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))))
    (hh : HeaderIn H Q x.2) (ok : bundle.all (Discharge.ok (H := H) be) = true) (hb : ∀ d ∈ bundle, d.Hashed H Q inst)
    (hc : ChainIn H Q Dg.zero (bundle.map (Discharge.claim H inst))) (hd : ChainIn H Q Dg.zero (inBlocks ds))
    (nd : ∀ s, header (commit H) s = x.1 → NextDeposits H Q cfg s.inbox ds) :
    ∃ y : Left, BookLeaf H Q cfg be inst x y ∧ w64 y.acts = n ∧ y.claims = bundle.map (Discharge.claim H inst) ∧ y.deposits = ds := by
  obtain ⟨y, step, hin, outs⟩ := ran.step hs
  obtain ⟨o₀, o₁, o₂, _⟩ := outs_eq outs
  have c0 : y.claims = bundle.map (Discharge.claim H inst) := chain_eq nb hin.claims hc o₁
  have d0 : y.deposits = ds := inBlocks_inj (chain_eq nb hin.deposits hd o₂)
  refine ⟨y, bookLeaf_of_step hh step (fun z m => ?_) (fun s e => by rw [d0]; exact nd s e), o₀, c0, d0⟩
  rw [c0] at m
  obtain ⟨d, hd', rfl⟩ := List.mem_map.1 m
  exact Discharge.held (List.all_eq_true.1 ok d hd') (hb d hd')

/-- **A run of the step book between two headers is a run of the kernel between states under them**: from any state the book keeps under the first header, as many actions of the kernel as the run's
first output says reach a state the book keeps under the second. The leaf `leaf_runs` asks for is the run's (`bookLeaf_of_step`). -/
theorem ran_runs_kernel [Nonempty P] (nb : ¬ Broken H Q) (hs : IsComp H Q sponge) (bc : BookCfg H Q cfg) {inst : Dg} (sigs : TakesSigs H Q be inst)
    {x : Header × Header} {n : Word} {bundle : List (Discharge P)} {ds es : List Crossing}
    (ran : StepRan sponge inst (headerRoot H x.1) (headerRoot H x.2)
      (n :: ((chain H (bundle.map (Discharge.claim H inst))).words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))))
    (hh : HeaderIn H Q x.2) (ok : bundle.all (Discharge.ok (H := H) be) = true) (hb : ∀ d ∈ bundle, d.Hashed H Q inst)
    (hc : ChainIn H Q Dg.zero (bundle.map (Discharge.claim H inst))) (hd : ChainIn H Q Dg.zero (inBlocks ds))
    (nd : ∀ s, header (commit H) s = x.1 → NextDeposits H Q cfg s.inbox ds) {s : L2State} (kept : Kept H Q s) (e : header (commit H) s = x.1) :
    ∃ (acts : List (Action P)) (s' : L2State), applyAll cfg be s acts = some s' ∧ Kept H Q s' ∧ header (commit H) s' = x.2 ∧ w64 acts.length = n := by
  obtain ⟨y, step, hin, outs⟩ := ran.step hs
  obtain ⟨o₀, o₁, o₂, _⟩ := outs_eq outs
  have c0 : y.claims = bundle.map (Discharge.claim H inst) := chain_eq nb hin.claims hc o₁
  have d0 : y.deposits = ds := inBlocks_inj (chain_eq nb hin.deposits hd o₂)
  have held : ∀ z ∈ y.claims, Held H Q be inst z := by
    intro z m
    rw [c0] at m
    obtain ⟨d, hd', rfl⟩ := List.mem_map.1 m
    exact Discharge.held (List.all_eq_true.1 ok d hd') (hb d hd')
  have nd' : ∀ s, header (commit H) s = x.1 → NextDeposits H Q cfg s.inbox y.deposits := fun s e => by rw [d0]; exact nd s e
  obtain ⟨acts, s', run, k', e', len⟩ := leaf_runs nb bc sigs (bookLeaf_of_step hh step held nd') kept e
  exact ⟨acts, s', run, k', e', by rw [len]; exact o₀⟩

/-- **The kernel's own step is a `KernelStep`** between the headers of its two states, over the blocks hashed for them. -/
theorem _root_.PanZk.Zkvm.SolanaSquared.KernelStep.of_apply {C : Commit} {s s' : L2State} {a : Action P} (h : apply cfg be s a = some s') :
    KernelStep C cfg be (hashed s ++ hashed s') (header C s, header C s') :=
  ⟨s, a, s', rfl, h, rfl, fun _ m => m⟩

/-- **A leaf of one action is a step of the kernel**: from a state the book keeps under the leaf's first header, the kernel's one action reaches a state under its second, which is `KernelStep` for the
book's commitment over the blocks of the two states. -/
theorem kernelStep_of_leaf [Nonempty P] (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) {inst : Dg} (sigs : TakesSigs H Q be inst) {x : Header × Header} {y : Left}
    (leaf : BookLeaf H Q cfg be inst x y) (one : y.acts = 1) {s : L2State} (kept : Kept H Q s) (e : header (commit H) s = x.1) :
    ∃ s' : L2State, Kept H Q s' ∧ KernelStep (commit H) cfg be (hashed s ++ hashed s') x := by
  obtain ⟨acts, s', run, k', e', len⟩ := leaf_runs nb bc sigs leaf kept e
  rw [one] at len
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 len
  simp only [applyAll] at run
  split at run
  · cases run
  · rename_i m ap
    obtain rfl := Option.some.inj run
    exact ⟨m, k', s, a, m, e, ap, e', fun _ h => h⟩

#assert_std_axioms StepRan.of_run StepRan.step sound_of_runs bookLeaf_of_step bookLeaf_of_ran ran_runs_kernel
  _root_.PanZk.Zkvm.SolanaSquared.KernelStep.of_apply kernelStep_of_leaf

end PanZk.Zkvm.SolanaSquared.Book
