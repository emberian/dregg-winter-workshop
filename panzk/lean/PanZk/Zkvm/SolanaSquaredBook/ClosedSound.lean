-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.ClosedPaid
import PanZk.Zkvm.SolanaSquaredBook.ClosedSent
import PanZk.Zkvm.SolanaSquaredBook.ClosedStep

/-!
# What a proof of the closed step book settles

* `closedStepBook_semantics`, `closedStepBook_sound`: an accepted run is a step of the step book, every claim of which is an order that runs
  (`Shown`), and its public outputs are the step's with zero for the claims.
* `closed_settles`: who compares the outputs with a deposit list and an exit list, and holds nothing else, has a batch of the kernel under any verifiers
  that take such orders. There is no bundle, and no account of claims that L1 established (`l1_claims_chain_settles` needs either).
* `closed_batch_is_orders`: under `closedBackend`, which takes those orders and one-time signatures and nothing else, every transaction of that batch
  that wrote a Solana account is an order that ran at that point of the ledger (`RanAt`), a transfer of lamports or of tokens, and the entry of the queue taken
  in last carried its message.

All hold unless the blocks `Q` that were compressed are `Broken`. `P` is the permutation the sponge's aligned rows are of.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel} {E : Type} {cfg : Config} {be : Backend E}

theorem closedStepBook_anchors_ok : checkBookAnchors closedStepBook 0 = true := by
  apply PanZk.Zkvm.SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel

set_option maxRecDepth 20000 in
/-- Every region of the book meets its contract. -/
theorem closedStepBook_regions (hs : IsComp H Q sponge) (hp : IsPerm P sponge) :
    ∀ src ∈ closedStepBook.srcs, RegionSatisfiesContract closedStepBook sponge (closedContracts H Q P) src := by
  intro src m
  rcases List.mem_cons.1 m with rfl | m
  · exact close_region hp
  rcases List.mem_append.1 m with m | m
  · exact step_regions hs src m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with m | m | m | m <;> rw [m]
  · exact open_region hs
  · exact end_region
  · exact sent_region hs hp
  · exact paid_region hs hp

/-- **An accepted run of the book's semantics** from region `0` with status `0` is a step whose claims were checked. -/
theorem closedStepBook_semantics (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (mem : Heap) (rec : SRec)
    (sem : BookSem closedStepBook mem sponge rec) (entry : rec.region = 0#64) (ok : rec.status = 0#64) :
    Closes H Q P mem (dgAt rec.carry 0) (dgAt rec.carry 4) rec.ret :=
  (prove_sembook_sound closedStepBook 0 closedStepBook_anchors_ok sponge (closedContracts H Q P) (closedStepBook_regions hs hp) mem rec sem entry ok).2

/-- What a proof of the closed book says of its public words: roots, instance and outputs. -/
def ClosedStep (H : Comp) (Q : Asked) (P : Permutation) (pre inst post : Dg) (outs : List Word) : Prop :=
  ∃ x : Left, BookStep H Q pre inst post x ∧ zeroAc.In H Q x ∧ (∃ here, RunsHere P inst here ∧ Rest H Q P here Dg.zero (chain H x.claims)) ∧
    outs = ({ zeroAc.after H x with claims := Dg.zero } : Ac).words

/-- **What an accepted proof of the closed step book says**, under the hypotheses of `solanaSquaredStepBook_sound`. -/
theorem closedStepBook_sound (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (obl : Bool)
    (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ closedStepBook.srcs ∧ (SemReg.compile l.1).circuit.Sat l.2 ∧ (SemReg.compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (SemReg.compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (SemReg.compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (SemReg.compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(mem (l.2 a)).1, (mem (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (SemReg.compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (SemReg.compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit stepAbi obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord stepAbi obl).map we = (SemReg.compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts stepAbi obl, (we p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map we = [(mem (we a)).1, (mem (we a)).2])
    (hEntryReg : we entryWRegion = 0#64) (hOk : we entryWStatus = 0#64) :
    ClosedStep H Q P (dgAt (entryPreRoots.map we) 0) (dgAt ((stateEntryArgs stepAbi obl).map we) 0) (dgAt (entrySettledRoots.map we) 0)
      ((stateEntryOuts stepAbi obl).map we) := by
  obtain ⟨hC, hSettled, hOuts⟩ := (state_entry_contract closedStepBook stepAbi 0 obl closedStepBook_anchors_ok sponge
    (closedContracts H Q P) (closedStepBook_regions hs hp) mem lanes hSat hExec hArena hHash hTable we hEntrySat hwe hRoot
    hEntryArena hEntryReg).1 hOk
  obtain ⟨x, st, hin, rest, hw⟩ := hC.2
  refine ⟨x, ?_, hin, rest, ?_⟩
  · have e : dgAt (entrySettledRoots.map we) 0 = recAt mem (mem (we entryWRet0)).1 := by rw [hSettled]; rfl
    rw [e]; exact st
  · rw [← hw]
    simp only [stateEntryOuts, stepAbi, List.map_map]
    exact List.map_congr_left fun j hj => hOuts j (List.mem_range.mp hj)

/-! ## The kernel -/

/-- The verifiers take an order that runs, of a message for the instance `inst`, as the evidence of what it did. -/
def TakesOrders (H : Comp) (Q : Asked) (P : Permutation) (be : Backend E) (inst : Dg) : Prop :=
  ∀ o : Order, o.Runs H → RunsHere P inst o.here → o.Hashed H Q P → ∃ p, be.ordered (stOf (o.tx H P) o.slot feeW (o.items H P)) p = true

theorem wallet_good {n : Word} (h : n.toNat < lim) : goodSol (wallet n) = true := by
  simp only [wallet, goodSol, Bool.and_eq_true, decide_eq_true_eq, nar_wide]
  exact ⟨h, trivial⟩

theorem tokens_good {lam a n : Word} {x : Dg} (h : lam.toNat < lim) (ha : a ≠ 0#64) (hn : n.toNat < lim) : goodSol (tokens lam a n x) = true := by
  simp only [tokens, goodSol, Bool.and_eq_true, decide_eq_true_eq, nar_wide]
  exact ⟨⟨⟨h, ha⟩, hn⟩, trivial⟩

theorem Sent.Runs.after {s : Sent} (r : s.Runs) : (s.l - feeW - s.n).toNat = s.l.toNat - feeW.toNat - s.n.toNat ∧ (s.m + s.n).toNat = s.m.toNat + s.n.toNat := by
  have h := r.covers; have h₁ := lt_lim r.payer; have h₂ : s.m.toNat + s.n.toNat < 4611686018427387904 := r.fits
  have f : feeW.toNat = 5000 := rfl
  rw [f] at h ⊢
  constructor
  · rw [BitVec.toNat_sub, BitVec.toNat_sub, f]; omega
  · rw [BitVec.toNat_add]; omega

theorem Paid.Runs.after {t : Paid} (r : t.Runs H) : (t.l - feeW).toNat = t.l.toNat - feeW.toNat ∧ (t.a - t.n).toNat = t.a.toNat - t.n.toNat ∧
    (t.b + t.n).toNat = t.b.toNat + t.n.toNat := by
  have h := r.fee; have h₁ := lt_lim r.payer; have h₂ : t.b.toNat + t.n.toNat < 4611686018427387904 := r.fits
  have h₃ := r.covers; have h₄ := lt_lim r.held
  have f : feeW.toNat = 5000 := rfl
  rw [f] at h ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.toNat_sub, f]; omega
  · rw [BitVec.toNat_sub]; omega
  · rw [BitVec.toNat_add]; omega

/-- What an order that runs writes: accounts the book keeps, each once, and first of all that nobody signed it here. -/
theorem Order.Runs.shape {o : Order} (r : o.Runs H) :
    (((o.items H P).filterMap EvItem.write?).map (·.1)).Nodup ∧ (o.items H P).all EvItem.good = true ∧ ∀ p : E, orderedAs (o.items H P) (Evidence.ordered p) = true := by
  cases o with
  | lamports s =>
    have r : s.Runs := r
    have a := r.after
    have g₁ : goodSol (wallet (s.l - feeW - s.n)) = true := wallet_good (by rw [a.1]; exact Nat.lt_of_le_of_lt (by omega) r.payer)
    have g₂ : goodSol (wallet (s.m + s.n)) = true := wallet_good (by rw [a.2]; exact r.fits)
    refine ⟨?_, ?_, fun _ => rfl⟩
    · show [s.src, s.dst].Nodup
      simp [r.two]
    · simp only [Order.items, Sent.items, List.all_cons, List.all_nil, EvItem.good, Bool.and_true, Bool.and_eq_true, Option.map_some, Option.getD_some]
      refine ⟨trivial, ⟨g₁, wallet_good r.payer⟩, g₂, ?_⟩
      cases s.there
      · rfl
      · exact wallet_good r.held
  | tokens t =>
    have r : t.Runs H := r
    have a := r.after
    have g₁ : goodSol (wallet (t.l - feeW)) = true := wallet_good (by rw [a.1]; exact Nat.lt_of_le_of_lt (by omega) r.payer)
    have g₂ := tokens_good (x := t.own.digest P) r.lamports.1 r.asset (n := t.a - t.n) (by rw [a.2.1]; exact Nat.lt_of_le_of_lt (by omega) r.held)
    have g₃ := tokens_good (x := t.other.digest P) r.lamports.2 r.asset (n := t.b + t.n) (by rw [a.2.2]; exact r.fits)
    refine ⟨?_, ?_, fun _ => rfl⟩
    · show [t.payer, t.src, t.dst].Nodup
      simp [r.apart.1, r.apart.2.1, r.apart.2.2]
    · simp only [Order.items, Paid.items, List.all_cons, List.all_nil, EvItem.good, Bool.and_true, Bool.and_eq_true, Option.map_some, Option.getD_some]
      exact ⟨trivial, ⟨g₁, wallet_good r.payer⟩, ⟨g₂, tokens_good r.lamports.1 r.asset r.held⟩, g₃, tokens_good r.lamports.2 r.asset r.others⟩

/-- **A claim that was checked holds**, for verifiers that take orders. -/
theorem Shown.held {inst y : Dg} {here : Word × Word × Word} (takes : TakesOrders H Q P be inst) (names : RunsHere P inst here) (h : Shown H Q P here y) :
    Held H Q be inst y := by
  obtain ⟨o, runs, rfl, hashed⟩ := h
  obtain ⟨p, ok⟩ := takes o runs names hashed
  have shape := runs.shape (P := P) (E := E)
  refine Discharge.held (inst := inst) (d := .evidence (o.tx H P) o.slot feeW (o.items H P) (.ordered p)) ?_
    ⟨hashed.claim, fun _ _ _ _ _ e => (nomatch e), fun _ _ _ _ _ e => by cases e; exact hashed.items⟩
  simp only [Discharge.ok, evidenceOk, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨shape.1, shape.2.1⟩, shape.2.2 p⟩, ok⟩

/-- **A closed proof is a batch.** Its receiver compares the outputs with `n` actions, no claims, the deposits `ds` it made and the exits `es` it is asked
to pay, and looks at nothing else. Some `n` actions of the kernel then take the state under `pre` to one under `post`, or the blocks are broken. -/
theorem closed_settles [Nonempty E] (bc : BookCfg H Q cfg) {pre inst post : Dg} (sigs : TakesSigs H Q be inst) (takes : TakesOrders H Q P be inst) {n : Word}
    {ds es : List Crossing} (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
    (h : ClosedStep H Q P pre inst post (n :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))))
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = pre) (nd : NextDeposits H Q cfg s.inbox ds) :
    Broken H Q ∨ ∃ (acts : List (Action E)) (s' : L2State), applyAll cfg be s acts = some s' ∧ Good s' ∧ StateIn H Q s' ∧ RootIn H Q s' ∧
      rootOf H s' = post ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map fun e => (native, e.n.toNat) := by
  by_cases nb : Broken H Q
  · exact .inl nb
  obtain ⟨x, step, hin, ⟨here, names, cl, all, hc, ec⟩, outs⟩ := h
  have claims : x.claims = cl := chain_eq nb hin.claims hc ec.symm
  -- The outputs name the step's deposits, exits and count.
  have o := outs.symm
  simp only [Ac.words, List.cons.injEq] at o
  obtain ⟨o₀, o⟩ := o
  obtain ⟨_, o⟩ := List.append_inj o rfl
  obtain ⟨o₂, o₃⟩ := List.append_inj o rfl
  have d0 := inBlocks_inj (chain_eq nb hin.deposits hd (dg_of_words o₂))
  have e0 := outBlocks_inj (chain_eq nb hin.exits he (dg_of_words o₃))
  have n0 : w64 x.acts = n := by rw [← o₀]; simp [Ac.after, zeroAc]
  have held : ∀ y ∈ x.claims, Held H Q be inst y := fun y m => (all y (claims ▸ m)).held takes names
  refine (step_refines bc sigs step held g w ri e (by rw [d0]; exact nd)).imp id ?_
  rintro ⟨acts, s', run, g', w', r', e', len, ex⟩
  exact ⟨acts, s', run, g', w', r', e', by rw [len]; exact n0, by rw [ex, e0]⟩

/-- What shows a transaction or a leg to `closedBackend`: an order, or a one-time signature. -/
abbrev Seal := Order ⊕ (List (Dg × Dg) × List Dg)

open Classical in
/-- **The verifiers a closed proof stands for**: an order that ran, of a message for this instance that the queue carried; and one-time signatures. No other
evidence is good, and no upgrade or floor. -/
noncomputable def closedBackend (H : Comp) (Q : Asked) (P : Permutation) (inst : Dg) : Backend Seal where
  builtin _ _ := false
  bytecode _ _ := false
  ordered st p := p.elim (fun o => decide (o.Runs H ∧ RunsHere P inst o.here ∧ o.Hashed H Q P ∧ st = stOf (o.tx H P) o.slot feeW (o.items H P))) fun _ => false
  leg vk st p := p.elim (fun _ => false) ((sigBackend H Q inst).leg vk st)
  handover _ _ _ _ _ _ := false
  floor _ _ _ := false

theorem closedBackend_orders (inst : Dg) : TakesOrders H Q P (closedBackend H Q P inst) inst :=
  fun o r c h => ⟨.inl o, by classical exact decide_eq_true ⟨r, c, h, rfl⟩⟩

theorem closedBackend_sigs (inst : Dg) : TakesSigs H Q (closedBackend H Q P inst) inst :=
  fun tx key com d0 a d1 before vk nonce slot ps path h =>
    let ⟨p, hp⟩ := sigBackend_ok (H := H) (Q := Q) inst tx key com d0 a d1 before vk nonce slot ps path h
    ⟨.inr p, hp⟩

/-- What the ledger `l` held before a transfer of lamports and what the transaction wrote. -/
def Sent.Did (s : Sent) (l : Ledger) (writes : List (Key × Account)) : Prop :=
  get (wide s.src) l = some (.svm s.l.toNat none (wide emptyData)) ∧
    get (wide s.dst) l = (if s.there then some (.svm s.m.toNat none (wide emptyData)) else none) ∧
    writes = [(wide s.src, .svm (s.l.toNat - 5000 - s.n.toNat) none (wide emptyData)), (wide s.dst, .svm (s.m.toNat + s.n.toNat) none (wide emptyData))]

/-- The same of a transfer of tokens: `n` of the mint's asset went from the one account to the other, whose data the ledger's digests are of and stay of; the payer
paid the fee and owns the account they came from. -/
def Paid.Did (H : Comp) (P : Permutation) (t : Paid) (l : Ledger) (writes : List (Key × Account)) : Prop :=
  get (wide t.payer) l = some (.svm t.l.toNat none (wide emptyData)) ∧
    get (wide t.src) l = some (.svm t.ls.toNat (some (t.asset H, t.a.toNat)) (wide (t.own.digest P))) ∧
    get (wide t.dst) l = some (.svm t.ld.toNat (some (t.asset H, t.b.toNat)) (wide (t.other.digest P))) ∧
    writes = [(wide t.payer, .svm (t.l.toNat - 5000) none (wide emptyData)),
      (wide t.src, .svm t.ls.toNat (some (t.asset H, t.a.toNat - t.n.toNat)) (wide (t.own.digest P))),
      (wide t.dst, .svm t.ld.toNat (some (t.asset H, t.b.toNat + t.n.toNat)) (wide (t.other.digest P)))]

def Order.Did (H : Comp) (P : Permutation) : Order → Ledger → List (Key × Account) → Prop
  | .lamports s => s.Did
  | .tokens t => t.Did H P

/-- What a transaction `e` that wrote Solana accounts at the state `m` did: it is the order `o`, which ran there, and the entry of the queue taken in last carried
the message whose digest is the order's. -/
structure RanAt (H : Comp) (P : Permutation) (cfg : Config) (inst : Dg) (m : L2State) (e : Exec Seal) (o : Order) : Prop where
  runs : o.Runs H
  /-- Its message was written for this instance. -/
  names : RunsHere P inst o.here
  tx : e.tx = wide (o.tx H P)
  fee : e.fee = 5000
  slot : m.slot = o.slot.toNat
  did : o.Did H P m.accounts e.writes
  moves : e.legs = [] ∧ e.exits = []
  ordered : ∃ d, 0 < m.inbox ∧ cfg.deposits[m.inbox - 1]? = some d ∧ d.call = some (wide (o.salt P))

theorem Order.Runs.did {o : Order} (r : o.Runs H) {m : L2State} {e : Exec Seal} (st : statementOf m e = stOf (o.tx H P) o.slot feeW (o.items H P)) :
    o.Did H P m.accounts e.writes ∧ e.writes.length ≠ 0 := by
  have after := congrArg SvmStatement.after st
  have before := congrArg SvmStatement.before st
  have f : feeW.toNat = 5000 := rfl
  cases o with
  | lamports s =>
    have a := Sent.Runs.after r; rw [f] at a
    have after : e.writes = [(wide s.src, wallet (s.l - feeW - s.n)), (wide s.dst, wallet (s.m + s.n))] := after
    simp only [statementOf, after, List.map_cons, List.map_nil, stOf, Order.items, Sent.items, List.filterMap_cons, List.filterMap_nil, EvItem.write?, List.cons.injEq,
      Prod.mk.injEq, true_and, and_true] at before
    refine ⟨⟨before.1, ?_, ?_⟩, by rw [after]; simp⟩
    · rw [before.2]; rfl
    · rw [after, wallet, wallet, a.1, a.2]
  | tokens t =>
    have a := Paid.Runs.after r; rw [f] at a
    have after : e.writes = [(wide t.payer, wallet (t.l - feeW)), (wide t.src, Book.tokens t.ls (t.asset H) (t.a - t.n) (t.own.digest P)),
      (wide t.dst, Book.tokens t.ld (t.asset H) (t.b + t.n) (t.other.digest P))] := after
    simp only [statementOf, after, List.map_cons, List.map_nil, stOf, Order.items, Paid.items, List.filterMap_cons, List.filterMap_nil, EvItem.write?, List.cons.injEq,
      Prod.mk.injEq, true_and, and_true] at before
    refine ⟨⟨before.1, before.2.1, before.2.2, ?_⟩, by rw [after]; simp⟩
    rw [after, wallet, Book.tokens, Book.tokens, a.1, a.2.1, a.2.2]

theorem exec_is_order (bc : BookCfg H Q cfg) {inst : Dg} {m m' : L2State} {e : Exec Seal} (h : exec cfg (closedBackend H Q P inst) m e = some m')
    (some_ : e.writes ≠ []) : ∃ o, RanAt H P cfg inst m e o := by
  classical
  have clear := (exec_clears h).2
  have acc := (clear_some clear).2.1.resolve_left some_
  cases ev : e.evidence with
  | builtin p => rw [ev] at acc; cases acc
  | bytecode p => rw [ev] at acc; cases acc
  | ordered p =>
    rw [ev] at acc
    cases p with
    | inr p => cases acc
    | inl o =>
      obtain ⟨runs, names, hashed, st⟩ := of_decide_eq_true (show decide (o.Runs H ∧ RunsHere P inst o.here ∧ o.Hashed H Q P ∧
        statementOf m e = stOf (o.tx H P) o.slot feeW (o.items H P)) = true from acc)
      have tx : e.tx = wide (o.tx H P) := congrArg SvmStatement.tx st
      obtain ⟨d, x, pos, there, call, salt⟩ := ordered_in_turn clear some_ ev
      have own := bc.salt (o.salt P) Dg.zero o.keys hashed.salt hashed.names
      rw [tx] at salt
      have same : x = wide (o.salt P) := Option.some.inj (salt.symm.trans own)
      refine ⟨o, runs, names, tx, congrArg SvmStatement.fee st, congrArg SvmStatement.slot st, (runs.did st).1, ⟨?_, ?_⟩, d, pos, there, same ▸ call⟩
      · have c : (statementOf m e).calls = [] := by rw [st]; cases o <;> rfl
        exact List.map_eq_nil_iff.1 c
      · have c : (statementOf m e).exits = [] := by rw [st]; cases o <;> rfl
        exact c

/-- **Every Solana write of a closed batch is an order that ran.** -/
theorem closed_batch_is_orders (bc : BookCfg H Q cfg) {inst : Dg} : ∀ {acts : List (Action Seal)} {s s' : L2State},
    applyAll cfg (closedBackend H Q P inst) s acts = some s' → ∀ before e after, acts = before ++ .exec e :: after → e.writes ≠ [] →
      ∃ m o, applyAll cfg (closedBackend H Q P inst) s before = some m ∧ RanAt H P cfg inst m e o
  | [], _, _, _, before, _, _, q, _ => by simp at q
  | a :: acts, s, s', h, before, e, after, q, some_ => by
    simp only [applyAll] at h
    split at h
    · cases h
    rename_i s₁ e₁
    cases before with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at q
      obtain ⟨rfl, _⟩ := q
      obtain ⟨o, ho⟩ := exec_is_order bc e₁ some_
      exact ⟨s, o, rfl, ho⟩
    | cons b before =>
      simp only [List.cons_append, List.cons.injEq] at q
      obtain ⟨rfl, q⟩ := q
      obtain ⟨m, o, run, ran⟩ := closed_batch_is_orders bc h before e after q some_
      exact ⟨m, o, by simp only [applyAll, e₁]; exact run, ran⟩

/-- **L1 settles a closed batch by one proof.** It holds the proof's outputs, in which the claims are zero, and the entries and exits it told itself. With whoever
signed, or nobody: the state goes where the kernel's own actions take it, and each Solana account written is written by a transfer that ran, whose message its
queue carried. L1 carries nothing out and hears of no claim. -/
theorem closed_settles_on_l1 (bc : BookCfg H Q cfg) {pre inst post : Dg} {n : Word} {ds es : List Crossing}
    (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
    (h : ClosedStep H Q P pre inst post (n :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))))
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = pre) (nd : NextDeposits H Q cfg s.inbox ds) :
    Broken H Q ∨ ∃ (acts : List (Action Seal)) (s' : L2State), applyAll cfg (closedBackend H Q P inst) s acts = some s' ∧
      rootOf H s' = post ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map (fun e => (native, e.n.toNat)) ∧
      ∀ before x after, acts = before ++ .exec x :: after → x.writes ≠ [] →
        ∃ m t, applyAll cfg (closedBackend H Q P inst) s before = some m ∧ RanAt H P cfg inst m x t := by
  haveI : Nonempty Seal := ⟨.inr ([], [])⟩
  refine (closed_settles bc (closedBackend_sigs inst) (closedBackend_orders inst) hd he h g w ri e nd).imp id ?_
  rintro ⟨acts, s', run, _, _, _, e', len, ex⟩
  exact ⟨acts, s', run, e', len, ex, closed_batch_is_orders bc run⟩

/-! ## The hypotheses are met, and what is refused -/

/-- A transfer that runs. -/
def aTransfer : Sent := ⟨⟨7#64, 0#64, 0#64, 0#64⟩, ⟨8#64, 0#64, 0#64, 0#64⟩, Dg.zero, 100#64, 6000#64, 0#64, false, 3#64⟩

theorem aTransfer_runs : aTransfer.Runs := by constructor <;> decide

/-- A payer without the fee, a transfer to itself, and one to the bridge do not run. -/
#tooth tooth_what_does_not_run : ¬ ({ aTransfer with l := 5099#64 } : Sent).Runs ∧ ¬ ({ aTransfer with dst := aTransfer.src } : Sent).Runs ∧
    ¬ ({ aTransfer with dst := bridgeKey } : Sent).Runs :=
  ⟨fun h => absurd h.covers (by decide), fun h => h.two rfl, fun h => h.bridge rfl⟩

/-- **A write that no order makes is no claim of a closed run**: whatever is claimed of a transaction, if its blocks are not those of an order that runs, then it
is not among the claims checked, or the blocks are broken. -/
#tooth tooth_no_other_claim : ∀ {l : List Dg}, ChainIn H Q Dg.zero l → (∀ o : Order, o.Runs H → l ≠ evBlocks H (o.tx H P) o.slot feeW (o.items H P)) →
    Broken H Q ∨ ∀ here, ¬ Shown H Q P here (chain H l) := by
  intro l hl no
  by_cases nb : Broken H Q
  · exact .inl nb
  refine .inr fun here h => ?_
  generalize e : chain H l = y at h
  obtain ⟨o, runs, _, hashed⟩ := h
  exact no o runs (chain_eq nb hl hashed.claim e)

/-- **Tokens go only from the payer's own account, to one of the same mint, and no more than there are.** -/
#tooth tooth_tokens_that_do_not_go : ∀ {t : Paid}, t.own.owner ≠ t.payer ∨ t.other.mint ≠ t.own.mint ∨ t.a.toNat < t.n.toNat → ¬ t.Runs H := by
  rintro t (h | h | h) r
  · exact h r.owner
  · exact h r.mint
  · exact absurd r.covers (by omega)

/-- The bytes of the closed step book, and the digest that names it in a statement. -/
def closedStateBook : ByteArray := encodeStateBook closedStepBook stepAbi
def closedBookDigest : List UInt8 :=
  Dsig.Emit.turboShake256List closedStateBook.data.toList SemVmBookDigest.bookDomain SemVmBookDigest.digestBytes

#assert_std_axioms closedStepBook_regions closedStepBook_semantics closedStepBook_sound closed_settles closedBackend_orders closedBackend_sigs exec_is_order
  closed_batch_is_orders closed_settles_on_l1 aTransfer_runs tooth_what_does_not_run tooth_no_other_claim tooth_tokens_that_do_not_go

end PanZk.Zkvm.SolanaSquared.Book
