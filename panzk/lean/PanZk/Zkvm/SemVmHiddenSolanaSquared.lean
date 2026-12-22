-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenBooks
import PanZk.Zkvm.SemVmHiddenSponge
import PanZk.Zkvm.SemVmHiddenRows

/-! A hiding proof of a SolanaSquared batch. The public boundary is the
state entry, including its eight carried words and thirteen outputs.
The arena link checks the return pair and every cell of the output spine.

The count is simultaneous over pre-states. The break alternative is scoped
to the finite table. As in `settles`, this requires coverage of the blocks
of the pre-state and the verifier's lists by the same oracle. -/

namespace PanZk.Zkvm.SolanaSquared.Book

open SemVmLinks SemVmRegionsEmit SemVmRegionsEmit.SemReg SemVmRefine SemVmState
open HiddenPlacement HiddenBookSound HiddenBooks HiddenSponge
open Dsig.Crypto.HiddenRun Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false

/-- The inbox advances exactly once per deposit, without wrapping. -/
theorem step_inbox_delta {H : Comp} {Q : Asked} {k : Nat} {c c' : Cx} {x : Left}
    (h : Step H Q k c x c') : c'.inbox.toNat = c.inbox.toNat + x.deposits.length := by
  cases h <;> first | rfl | exact succ_word (by assumption)

theorem run_inbox_delta {H : Comp} {Q : Asked} {k : Nat} {c : Cx} {x : Left} {r : Dg}
    (h : Run H Q k c x r) {s : L2State} (nb : ¬ Broken H Q)
    (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = r) :
    s.inbox = c.inbox.toNat + x.deposits.length := by
  induction h with
  | halt c _ ha ht => exact (rel_of_root nb g w ri ha ht e.symm).inbox
  | more step _ ih =>
    rw [ih e, step_inbox_delta step]
    simp [Left.add, Nat.add_assoc]

/-- Pins and the root copy checked by the wiring. This is the wide state record. -/
structure BatchPins (H : Comp) (T : Trace) (pre inst post : Dg) (n : Word) (ds es : List (Dg × Word)) : Prop where
  abi : T.stateAbi = some stepAbi
  copy : T.RootCopy (stateEntryRecord stepAbi T.obl)
  enabled : T.entry entryWEn = BitVec.allOnes 64
  region : T.entry entryWRegion = 0#64
  ok : T.entry entryWStatus = 0#64
  before : dgAt (entryPreRoots.map T.entry) 0 = pre
  instanceId : dgAt ((stateEntryArgs stepAbi T.obl).map T.entry) 0 = inst
  afterRoot : dgAt (entrySettledRoots.map T.entry) 0 = post
  outputs : (stateEntryOuts stepAbi T.obl).map T.entry =
    n :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))

/-- Read the public statement using the same lane semantics and arena link.
The ordinary entry record would omit both the pre-root and the instance. -/
theorem step_from_lanes {H : Comp} {Q : Asked} {T : Trace} {pre inst post : Dg} {n : Word}
    {ds es : List (Dg × Word)} (pins : BatchPins H T pre inst post n ds es)
    (hs : IsComp H Q T.spongeRel) (he : (stateEntryCircuit stepAbi T.obl).Sat T.entry)
    (ha : (arenaLink T).Ok)
    (lanes : ∀ l ∈ tableLanes T.tabs, l.2 wEn = BitVec.allOnes 64 →
      BookSem solanaSquaredStepBook (heapOf T.arena) T.spongeRel (recOfVals ((compile l.1).record.map l.2))) :
    ∃ x, BookStep H Q pre inst post x ∧ zeroAc.In H Q x ∧
      (zeroAc.after H x).words = n :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words)) := by
  obtain ⟨l, hl, eq⟩ := copy_gives_root _ _ pins.copy
  have en := congrArg List.head? eq
  simp [stateEntryRecord, entryRecord, CompiledSemRegion.record, pins.enabled] at en
  have sem := lanes l hl en.symm
  rw [← eq, stateEntry_record] at sem
  obtain ⟨x, hx, hin, hout⟩ := solanaSquaredStepBook_semantics hs _ _ sem pins.region pins.ok
  have reads := arena_gives_entry T ha
  rw [Trace.entryPorts, pins.abi] at reads
  obtain ⟨root, out⟩ := (stateEntry_reads stepAbi T.obl T.entry he (heapOf T.arena) reads).2.1 pins.ok
  refine ⟨x, ?_, hin, hout.symm.trans (Eq.trans ?_ pins.outputs)⟩
  · rw [← pins.before, ← pins.instanceId, ← pins.afterRoot, root]
    exact hx
  · simp only [stateEntryOuts, stepAbi, List.map_map]
    exact List.map_congr_left fun j hj => (out j (List.mem_range.mp hj)).symm

/-- The kernel knows exit assets and amounts. The tape also authenticates
the ordered recipient digests. The post-state cursor bounds exactly the
consumed interval of the queue specified by `NextDeposits`. -/
def BatchExecution {P : Type} (H : Comp) (Q : Asked) (cfg : Config) (be : Backend P)
    (pre inst post : Dg) (n : Word) (ds es : List (Dg × Word)) : Prop :=
  ∃ x, BookStep H Q pre inst post x ∧ x.claims = [] ∧ x.deposits = ds ∧ x.exits = es ∧
    ∀ s, Good s → StateIn H Q s → RootIn H Q s → rootOf H s = pre → NextDeposits cfg s.inbox ds →
    ∃ (acts : List (Action P)) (s' : L2State), applyAll cfg be s acts = some s' ∧
      Good s' ∧ StateIn H Q s' ∧ RootIn H Q s' ∧ rootOf H s' = post ∧
      s'.inbox = s.inbox + ds.length ∧ w64 acts.length = n ∧
      acts.flatMap exitsOf = es.map fun e => (native, e.2.toNat)

theorem batch_execution {H : Comp} {Q : Asked} {P : Type} [Nonempty P] {cfg : Config} {be : Backend P}
    {pre inst post : Dg} {n : Word} {ds es : List (Dg × Word)} (bc : BookCfg H Q cfg)
    (sigs : TakesSigs H Q be inst) (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
    {x : Left} (h : BookStep H Q pre inst post x) (hin : zeroAc.In H Q x)
    (outs : (zeroAc.after H x).words = n :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words)))
    (nb : ¬ Broken H Q) : BatchExecution H Q cfg be pre inst post n ds es := by
  obtain ⟨_, hc, hdg, heg⟩ := outs_eq outs
  have c0 : x.claims = [] := Classical.byContradiction fun ne => chain_ne_zero nb hin.claims ne hc
  have d0 := inBlocks_inj (chain_eq nb hin.deposits hd hdg)
  have e0 := outBlocks_inj (chain_eq nb hin.exits he heg)
  refine ⟨x, h, c0, d0, e0, fun s g w ri e nd => ?_⟩
  obtain ⟨as, t, ap, gt, wt, rt, et, len, ex⟩ := (settles bc sigs h hin hd he outs g w ri e nd).resolve_left nb
  obtain ⟨k, c, _, _, ha, ht, eq, run⟩ := h
  refine ⟨as, t, ap, gt, wt, rt, et, ?_, len, ex⟩
  rw [run_inbox_delta run nb gt wt rt et, d0, (rel_of_root nb g w ri ha ht (eq.trans e.symm)).inbox]

#assert_std_axioms step_inbox_delta run_inbox_delta step_from_lanes batch_execution

open HiddenRows

/-- The step book needs neither field nor integer multiplier runs.
This checks the operation lists, including the called regions. -/
theorem step_justWords : solanaSquaredStepBook.srcs.all (fun s => s.ops.all justWords) = true := by
  kernel_decide

theorem step_lane_words (G : Geom) (sh : Shape) (W : Nat → Nat) :
    ∀ l ∈ tableLanes (readTrace G solanaSquaredStepBook sh W).tabs, l.1.ops.all justWords = true := by
  intro l hl
  obtain ⟨t, ht, i, hi, rfl⟩ := mem_tableLanes.mp hl
  obtain ⟨src, h, lv, rfl⟩ := mem_readTabs ht
  exact List.all_eq_true.mp step_justWords src h

variable {R : Type} [LawfulField R] [DecidableEq R]

/-- The same coin space is used throughout. Take the larger of the two
numerators before adding the hiding product challenge. -/
def totalBound (R : Type) [LawfulField R] (G : Geom) (T : Trace) (rows : Nat) : Nat :=
  max (linkBound R G solanaSquaredStepBook T) rows

/-- Clear soundness obligations for the non-link runs. Their programs may
batch lanes and sponge slots together. The wiring includes the public pins. -/
structure BatchRuns (S : List R) (Q : List R → R → Bool) (cs : List (Co R (List R))) (rows : Nat)
    (G : Geom) (sh : Shape) (W : Nat → Nat) (pre inst post : Dg) (n : Word) (ds es : List (Dg × Word)) : Prop where
  regions : ∀ l ∈ tableLanes (readTrace G solanaSquaredStepBook sh W).tabs,
    WordRuns S Q cs rows (compile l.1).circuit l.2
  sponge : ∀ j, j < 2 ^ sh.spongeLg → WordRuns S Q cs rows turboShake12Sponge64Circuit (HiddenSponge.slot G sh W j)
  entry : WordRuns S Q cs rows (stateEntryCircuit stepAbi sh.obl) (readTrace G solanaSquaredStepBook sh W).entry
  wiring : SemVmLinks.Checked S Q cs rows
    (BatchPins turbo (readTrace G solanaSquaredStepBook sh W) pre inst post n ds es)

/-- **From a hiding proof to the L2 kernel.** For any committed words,
the public batch runs from every covered pre-state, two of the table's
inputs collide or one hashes to zero, or the entire chain accepts on at
most (totalBound + 1) / |S| of the coins. The clear bounds of the row and
wiring verifiers are inputs, as is the opening's binding to W. -/
theorem solanaSquared_hiding_proof_settles {P : Type} [Nonempty P] {cfg : Config} {be : Backend P}
    (S : List R) (hS : S.Nodup) (h2 : Char2 R) (G : Geom) (sh : Shape)
    (W : Nat → Nat) (hW : ∀ x, W x < 2 ^ 64)
    (hsh : ShapeOk G (readTrace G solanaSquaredStepBook sh W))
    (hg : G.hash = zkHash 12 sh.spongeLg G.hash.sel)
    (Q : List R → R → Bool) (hQ : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e)
    (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 19)
    (cs : List (Co R (List R))) (hruns : BookRuns cs node G solanaSquaredStepBook (readTrace G solanaSquaredStepBook sh W))
    (pre inst post : Dg) (n : Word) (ds es : List (Dg × Word))
    (rows : Nat) (checks : BatchRuns S Q cs rows G sh W pre inst post n ds es)
    (bc : BookCfg turbo (asked (readTrace G solanaSquaredStepBook sh W)) cfg)
    (sigs : TakesSigs turbo (asked (readTrace G solanaSquaredStepBook sh W)) be inst)
    (hd : ChainIn turbo (asked (readTrace G solanaSquaredStepBook sh W)) Dg.zero (inBlocks ds))
    (he : ChainIn turbo (asked (readTrace G solanaSquaredStepBook sh W)) Dg.zero (outBlocks es))
    (bank : Nat → R) (A : List R → Adv R) :
    let T := readTrace G solanaSquaredStepBook sh W
    BatchExecution turbo (asked T) cfg be pre inst post n ds es ∨ Broken turbo (asked T) ∨
      ((tuples S (Co.total cs)).filter (chainAccepts Q bank A cs [])).length * S.length ≤
        (totalBound R G T rows + 1) * S.length ^ Co.total cs := by
  intro T
  by_cases few : Few S Q cs (totalBound R G T rows) bank A
  · exact .inr (.inr few)
  by_cases broken : Broken turbo (asked T)
  · exact .inr (.inl broken)
  have lo : rows ≤ totalBound R G T rows := Nat.le_max_right _ _
  have li : linkBound R G solanaSquaredStepBook T ≤ totalBound R G T rows := Nat.le_max_left _ _
  have hSat := (regions_of_words _ (step_lane_words G sh W) checks.regions).sat hS few lo
  rcases solanaSquaredStep_hidden_trace_sound S hS h2 G sh W hW hsh Q hQ node h0 h1 hnd cs hruns hSat bank A
    with ⟨lanes, _⟩ | small
  · have links := placed_link_runs S hS h2 solanaSquaredStepBook solanaSquaredStep_ok G T W
      (placed_read _ _ _ _ hW solanaSquaredStep_ok.ids hsh)
      (fun t ht => by obtain ⟨s, hs, lv, rfl⟩ := mem_readTabs ht; exact hs)
      ((readTabs_ids _ _ _ _).nodup solanaSquaredStep_ok.ids) hsh Q hQ node h0 h1 hnd cs hruns
    have hs := read_isComp G sh W hg fun j hj => ((checks.sponge j hj).circuit rfl).sat hS few lo
    obtain ⟨x, step, hin, out⟩ := step_from_lanes (of_many hS few lo checks.wiring) hs
      ((checks.entry.circuit rfl).sat hS few lo) (of_many hS few li links.arena) lanes
    exact .inl (batch_execution bc sigs hd he step hin out broken)
  · exact .inr (.inr (Few.mono small li))

/-- Even an unused padding slot cannot return a different digest for the
same block without forcing the small-acceptance branch. -/
#tooth tooth_inconsistent_sponge : ∀ (S : List R), S.Nodup → ∀ (G : Geom) (sh : Shape) (W : Nat → Nat),
    G.hash = zkHash 12 sh.spongeLg G.hash.sel → ∀ (Q : List R → R → Bool)
    (cs : List (Co R (List R))) (rows : Nat),
    (∀ j, j < 2 ^ sh.spongeLg → WordRuns S Q cs rows turboShake12Sponge64Circuit (HiddenSponge.slot G sh W j)) →
    ∀ a b x y : Dg, x ≠ y →
    (readTrace G solanaSquaredStepBook sh W).spongeRel (a.words ++ b.words ++ x.words) →
    (readTrace G solanaSquaredStepBook sh W).spongeRel (a.words ++ b.words ++ y.words) →
    ∀ bank A, Few S Q cs rows bank A := by
  intro S hS G sh W hg Q cs rows runs a b x y ne hx hy bank A
  apply Classical.byContradiction
  intro many
  have hs := read_isComp G sh W hg fun j hj => ((runs j hj).circuit rfl).sat hS many (Nat.le_refl _)
  exact ne ((hs a b x hx).1.trans (hs a b y hy).1.symm)

#assert_std_axioms step_justWords step_lane_words solanaSquared_hiding_proof_settles tooth_inconsistent_sponge

end PanZk.Zkvm.SolanaSquared.Book
