-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenSettlement
import PanZk.Zkvm.SolanaSquaredBook.Court
import PanZk.Zkvm.SolanaSquaredBook.ClosedSound
import PanZk.Zkvm.SolanaSquaredBook.MempoolBook

/-! # Checking a closed batch against a receiver's queue

The receiver knows the state and the queue. It checks the registered assets, opens
the data carried by each entry, and compares the deposits in queue order. The
collision domain includes the state's commitment, as in `settlementInputs`.
The state trees in that domain are mathematical lists. No verifier enumerates them.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
set_option autoImplicit false

variable {H : Comp} {Q : Asked} {cfg : Config} {P : Permutation}

/-- Compare a short list of inputs with a finite record of hashes. -/
def recordedAll (log inputs : Queries) : Bool := inputs.all fun p => log.contains p

theorem covers_of_recordedAll {log inputs : Queries} (ok : recordedAll log inputs = true) :
    Covers (fun a b => (a,b) ∈ log) inputs :=
  fun a b mem => List.contains_iff_mem.mp (List.all_eq_true.mp ok (a,b) mem)

def checkRegisteredMints (H : Comp) (s : L2State) : Bool :=
  s.accounts.all fun e => match e.2 with
    | .mint _ b _ _ =>
      let x := mintOf H (nar e.1)
      (b == x.a && !fromL1 b) && s.registry.contains (mintReg x)
    | _ => true

theorem registered_of_check {s : L2State} (ok : checkRegisteredMints H s = true) : RegisteredMints H s := by
  intro e he n b m d eq
  have chk := List.all_eq_true.mp ok e he
  simp only [eq, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at chk
  exact ⟨chk.1, chk.2, chainIn_all _ _⟩

/-- Add the pre-state to the blocks of the run and its public comparisons. -/
def withState (H : Comp) (s : L2State) (Q : Asked) : Asked :=
  fun a b => (a,b) ∈ stateInputs H s ∨ Q a b

theorem checked_state (extra : Asked) {s : L2State} (good : Good s) (ok : checkRegisteredMints H s = true) :
    Kept H (withState H s extra) s := by
  have cov : Covers (withState H s extra) (stateInputs H s) := fun _ _ h => .inl h
  obtain ⟨w, r⟩ := cov.state (registered_of_check ok)
  exact ⟨good, w, r⟩

/-- The two header chains in the entry select the actual initial counters. -/
theorem BookStep.start (nb : ¬ Broken H Q) {s : L2State} (kept : Kept H Q s)
    {pre inst post : Dg} {x : Left} (h : BookStep H Q pre inst post x) (e : rootOf H s = pre) :
    ∃ (k : Nat) (c : Cx), c.op = 0#64 ∧ c.inst = inst ∧ Rel H Q c s ∧ Run H Q k c x post := by
  obtain ⟨k, c, idle, ci, a, b, root, run⟩ := h
  exact ⟨k, c, idle, ci, rel_of_root nb kept.good kept.within kept.root a b (root.trans e.symm), run⟩

/-- Decode the entry before comparing it with the deposit at this index.
Only value entries omit the opening. A token keeps its decimal bits. -/
def readEntry (H : Comp) (x : Crossing) (back payload : Dg) : Option Deposit :=
  if x.kind = kValue then some ⟨native, x.n.toNat, wide x.to, none, none, none⟩
  else if x.data ≠ carried H back payload then none
  else if x.kind = kCall then some ⟨native, x.n.toNat, wide x.to, some (wide payload), none, none⟩
  else if x.kind = kAccount then some ⟨native, x.n.toNat, wide x.to, none, some (wide payload), none⟩
  else if x.kind &&& 0xff#64 = kToken then some ⟨mintAsset H x.kind payload, x.n.toNat, wide x.to, none, none,
    some (bridgeReg (bridgeOf H payload x.kind))⟩
  else none

theorem entry_of_read {x : Crossing} {back payload : Dg} {d : Deposit}
    (hashed : x.kind ≠ kValue → Q back payload) (h : readEntry H x back payload = some d) :
    EntryIs H Q d x := by
  unfold readEntry at h
  split at h
  · exact .inl ⟨by assumption, (Option.some.inj h).symm⟩
  rename_i no
  split at h
  · cases h
  rename_i data
  have eq := Decidable.of_not_not data
  split at h
  · exact .inr (.inl ⟨by assumption, back, payload, hashed no, eq, (Option.some.inj h).symm⟩)
  split at h
  · exact .inr (.inr (.inl ⟨by assumption, back, payload, hashed no, eq, (Option.some.inj h).symm⟩))
  split at h
  · exact .inr (.inr (.inr ⟨by assumption, back, payload, hashed no, eq, (Option.some.inj h).symm⟩))
  · cases h

/-- Check both reads. A missing deposit can never match a failed decoding. -/
def checkQueue (H : Comp) (log : Queries) (queue : List Deposit) (n : Nat) (ds : List Crossing)
    (openings : Fin ds.length → Dg × Dg) : Bool :=
  (List.finRange ds.length).all fun i =>
    let p := openings i
    (ds[i].kind == kValue || log.contains p) &&
      (readEntry H ds[i] p.1 p.2).any (fun d => queue[n + i.val]? == some d)

theorem next_of_check {log : Queries} (incl : ∀ a b, (a,b) ∈ log → Q a b)
    {n : Nat} {ds : List Crossing} {openings : Fin ds.length → Dg × Dg}
    (ok : checkQueue H log cfg.deposits n ds openings = true) : NextDeposits H Q cfg n ds := by
  intro j hj
  let i : Fin ds.length := ⟨j, hj⟩
  have c := List.all_eq_true.mp ok i (List.mem_finRange i)
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem,
    Option.any_eq_true] at c
  obtain ⟨cov, d, r, q⟩ := c
  exact ⟨d, q, entry_of_read (fun no => incl _ _ (cov.resolve_left no)) r⟩

/-- Compare the committed claim chain with the chain actually visited by the
claim lanes. The two openings need the same collision domain. -/
theorem Rest.held (nb : ¬ Broken H Q) {inst : Dg} {here : Word × Word × Word} {ys : List Dg}
    (names : RunsHere P inst here) (rest : Rest H Q P inst here Dg.zero (chain H ys))
    (asked : ChainIn H Q Dg.zero ys) :
    ∀ y ∈ ys, Held H Q (closedBackend H Q P inst) inst y := by
  obtain ⟨cl, all, hc, ec⟩ := rest
  have e : ys = cl := chain_eq nb asked hc ec.symm
  exact fun y hy => (all y (e ▸ hy)).held (closedBackend_orders inst) (closedBackend_keys inst) names

/-- A zero status at the closed entry gives both the public words and the
internal claim checks for the same step. -/
theorem closed_of_run {sponge : SpongeRel} (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    {mem : Heap} {r : SRec} (sem : BookSem closedStepBook mem sponge r)
    (entry : r.region = 0#64) (ok : r.status = 0#64) :
    ClosedStep H Q P (dgAt r.carry 0) (dgAt r.carry 4) (recAt mem (mem r.ret).1)
      ((List.range 13).map (spineWord mem (mem r.ret).2)) :=
  closedStepBook_semantics hs hp mem r sem entry ok

/-- Match the count at word width. Keep the wrap alternative until there is
a bound on the run itself. In either case no earlier entry went back. -/
theorem ClosedStep.entries (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) {s : L2State} (kept : Kept H Q s)
    {pre inst post : Dg} (root : rootOf H s = pre) {ds es : List Crossing}
    (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
    (next : NextDeposits H Q cfg s.inbox ds)
    (step : ClosedStep H Q P pre inst post (w64 (owes es (w64 s.inbox) ds) ::
      (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words)))) (law : Mempool.Law) :
    BackFrom s.inbox es ∧ ∃ x, BookStep H Q pre inst post x ∧ x.deposits = ds ∧ x.exits = es ∧
      (x.acts < 2 ^ 64 → Ends H Q cfg (closedBackend H Q P inst) law s ds.length post) := by
  obtain ⟨x, h, hin, ⟨here, names, rest⟩, out⟩ := step
  have held := Rest.held nb names rest hin.claims
  have o := out.symm
  simp only [Ac.words, List.cons.injEq] at o
  obtain ⟨count, o⟩ := o
  obtain ⟨_, o⟩ := List.append_inj o rfl
  obtain ⟨od, oe⟩ := List.append_inj o rfl
  have dep := inBlocks_inj (chain_eq nb hin.deposits hd (dg_of_words od))
  subst ds
  have ex := outBlocks_inj (chain_eq nb hin.exits he (dg_of_words oe))
  subst es
  obtain ⟨k, c, idle, ci, rel, run⟩ := h.start nb kept root
  have least := acts_at_least run
  refine ⟨by rw [rel.inbox]; exact least.back, x, h, rfl, rfl, ?_⟩
  intro small
  have le := least.acts
  rw [idle, if_pos rfl, Nat.add_zero] at le
  have eq : w64 x.acts = w64 (owes x.exits c.inbox x.deposits) := by
    rw [rel.inbox, w64_of] at count; rw [← count]; simp [Ac.after, zeroAc]
  have len := w64_inj small (Nat.lt_of_le_of_lt le small) eq
  -- The closed backend never accepts a stuck claim. No failed call is
  -- admitted here on the authority of an external verifier.
  have honest : Honest H Q cfg (closedBackend H Q P inst) law := by
    intro _ _ _ _ _ _ _ failed
    cases failed
  exact (run_entries nb bc honest (closedBackend_keys inst).sigs run ci held).1 s idle len rel next

/-- Compare the thirteen returned words, the two lists and the queue. For
any count the receipt identifies the kernel actions, all the orders that
wrote accounts and the state they left. At the cost of the entries alone
we also get queue replay, subject to the action counter wrapping. -/
theorem checked_closed_batch {sponge : SpongeRel} {mem : Heap} {r : SRec} {n : Word}
    (sem : BookSem closedStepBook mem sponge r) (entry : r.region = 0#64) (ok : r.status = 0#64)
    (hp : IsPerm P sponge) {s : L2State} (good : Good s) (reg : checkRegisteredMints H s = true)
    (root : rootOf H s = dgAt r.carry 0) {log : Queries} {ds es : List Crossing}
    (lists : recordedAll log (chainInputs H Dg.zero (inBlocks ds) ++ chainInputs H Dg.zero (outBlocks es)) = true)
    {openings : Fin ds.length → Dg × Dg}
    (next : checkQueue H log cfg.deposits s.inbox ds openings = true)
    (words : (List.range 13).map (spineWord mem (mem r.ret).2) = n ::
      (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))) :
    let D := withState H s (fun a b => (a,b) ∈ log)
    let post := recAt mem (mem r.ret).1
    let inst := dgAt r.carry 4
    IsComp H D sponge → ¬ Broken H D → BookCfg H D cfg →
      (∃ (acts : List (Action Seal)) (t : L2State), applyAll cfg (closedBackend H D P inst) s acts = some t ∧
        Kept H D t ∧ rootOf H t = post ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map (fun e => e.pays H) ∧
        ∀ before e after, acts = before ++ .exec e :: after → e.writes ≠ [] →
          ∃ m o, applyAll cfg (closedBackend H D P inst) s before = some m ∧ RanAt H P cfg inst m e o ∧
            o.Runs H ∧ RunsHere P inst o.here ∧ (((o.items H P).filterMap EvItem.write?).map (·.1)).Nodup) ∧
      (n = w64 (owes es (w64 s.inbox) ds) → ∀ law : Mempool.Law,
        (∀ i : Word, i.toNat < s.inbox → wentBack es i = false) ∧
        ∃ x, BookStep H D (dgAt r.carry 0) inst post x ∧ x.deposits = ds ∧ x.exits = es ∧
          (2 ^ 64 ≤ x.acts ∨ ∃ as t, Mempool.Took cfg (closedBackend H D P inst) law s as t ∧
            t.inbox = s.inbox + ds.length ∧ Kept H D t ∧ rootOf H t = post)) := by
  intro D post inst hs nb bc
  have step := closed_of_run hs hp sem entry ok
  rw [words] at step
  have both : Covers D (chainInputs H Dg.zero (inBlocks ds) ++ chainInputs H Dg.zero (outBlocks es)) :=
    fun a b m => .inr (covers_of_recordedAll lists a b m)
  have nd : NextDeposits H D cfg s.inbox ds :=
    next_of_check (cfg := cfg) (log := log) (fun _ _ h => .inr h) next
  have kept : Kept H D s := checked_state _ good reg
  constructor
  · obtain ⟨acts, t, run, gt, wt, rt, et, len, exits⟩ :=
      (closed_settles bc (closedBackend_keys inst) (closedBackend_orders inst) both.split.1.chain
        both.split.2.chain step good kept.within kept.root root nd).resolve_left nb
    refine ⟨acts, t, run, ⟨gt, wt, rt⟩, et, len, exits, ?_⟩
    intro before e after eq writes
    obtain ⟨m, o, prev, r⟩ := closed_batch_is_orders bc run before e after eq writes
    exact ⟨m, o, prev, r, r.runs, r.names, (Order.Runs.shape (P := P) (E := Seal) r.runs).1⟩
  intro cost law
  rw [cost] at step
  obtain ⟨back, x, h, dx, ex, result⟩ :=
    step.entries nb bc kept root both.split.1.chain both.split.2.chain nd law
  refine ⟨fun i hi => not_back (back.mono hi), x, h, dx, ex, ?_⟩
  by_cases big : 2 ^ 64 ≤ x.acts
  · exact .inl big
  right
  obtain ⟨as, t, took, cursor, g, w, ri, e⟩ := result (Nat.lt_of_not_ge big)
  exact ⟨as, t, took, cursor, ⟨g, w, ri⟩, e⟩

#assert_std_axioms covers_of_recordedAll registered_of_check checked_state BookStep.start
  entry_of_read next_of_check Rest.held closed_of_run ClosedStep.entries checked_closed_batch

end PanZk.Zkvm.SolanaSquared.Book
