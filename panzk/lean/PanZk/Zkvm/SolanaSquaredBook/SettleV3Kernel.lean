-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.CustodyInputC
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Sound
import PanZk.Zkvm.SolanaSquaredBook.MempoolBook

/-!
# What a custody statement settles of the kernel

* `EntersAs.entryIs`, `Taken.next`: the records that a run walked are the next entries of a queue that has them (`depositOf`).
* `custody_settles`: with that queue as the kernel's, the run is a batch of the kernel from the ledger under the root before to one under
  the root after, which takes in those records and pays the exits that the statement's tree is of; every transaction of it that wrote a
  Solana account is an order that ran.
* `forced_custody_actions`: without a committee the very same actions are the records in
  queue order, or the action counter wrapped. `SettledBy` bounds the record count alone.

All hold unless the blocks `Q` that were compressed are `Broken`.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {cfg : Config}

/-! ## The queue -/

/-- The entry of the kernel's queue that a record of the vault's inbox is: so many lamports for its recipient, or so many of the asset of its mint, which stay where the mint is registered with
these decimals. -/
def depositOf (H : Comp) (r : Record) : Deposit :=
  if r.mint = Dg.zero then ⟨native, r.amount.toNat, wide r.recipient, none, none, none⟩
  else ⟨mintAsset H (tokenKind r.decimals) r.mint, r.amount.toNat, wide r.recipient, none, none, some (bridgeReg (bridgeOf H r.mint (tokenKind r.decimals)))⟩

theorem depositOf_call (r : Record) : (depositOf H r).call = none := by unfold depositOf; split <;> rfl
theorem depositOf_account (r : Record) : (depositOf H r).account = none := by unfold depositOf; split <;> rfl

theorem tokenKind_low (d : Word) : tokenKind d &&& 0xff#64 = kToken := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [tokenKind, kToken, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h : i < 8
  · have e : decide (i < 8) = true := decide_eq_true h
    simp only [e, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_or]
    have : (0xff#64).getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [this, Bool.and_true]
  · have z : (0xff#64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]
      have : Nat.testBit 255 i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [this, Bool.and_false]
    have z' : (5#64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]
      have : Nat.testBit 5 i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 5 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [this, Bool.and_false]
    rw [z, Bool.and_false, z']

/-- A record that enters is the entry of the queue that it is. -/
theorem EntersAs.entryIs {r : Record} {x : Crossing} (h : EntersAs H r x) (c : r.Carried Q) : EntryIs H Q (depositOf H r) x := by
  cases h with
  | lamports native =>
    refine .inl ⟨rfl, ?_⟩
    simp only [depositOf, native, if_true]
  | tokens minted =>
    refine .inr (.inr (.inr ⟨tokenKind_low _, r.refund, r.mint, ?_, rfl, ?_⟩))
    · have := c
      simp only [Record.Carried, minted, if_false] at this
      exact this
    · simp only [depositOf, minted, if_false]

/-- The crossing made by the host, including its single call of carried
on the record's refund address and mint (also for the zero mint). -/
def custodyCrossing (H : Comp) (r : Record) : Crossing :=
  let m := r.mint
  let kind := custodyKind ⟨m.a⟩ ⟨m.b⟩ ⟨m.c⟩ ⟨m.d⟩ ⟨r.decimals⟩
  ⟨r.recipient, r.amount, kind.toBitVec, carried H r.refund m⟩

theorem custodyCrossing_enters (H : Comp) (r : Record) : EntersAs H r (custodyCrossing H r) := by
  have zero : (UInt64.ofBitVec r.mint.a = 0 ∧ UInt64.ofBitVec r.mint.b = 0 ∧
      UInt64.ofBitVec r.mint.c = 0 ∧ UInt64.ofBitVec r.mint.d = 0) ↔ r.mint = Dg.zero := by
    generalize r.mint = m
    cases m
    simp only [Dg.zero, Dg.mk.injEq, ← UInt64.toBitVec_inj, show (0 : UInt64).toBitVec = 0#64 from rfl]
  simp only [custodyCrossing, custodyKind, zero]
  split
  · rename_i h
    rw [h]
    exact .lamports r h
  · rename_i h
    exact .tokens r h

/-- The list check consumes one consecutive index for each entry.
The host uses checked subtraction from the final cursor to get the first. -/
def custodyOrdered (ref : Word) : Word → List Record → Bool
  | _, [] => true
  | i, r :: rs =>
    custodyInOrder ⟨i⟩ ⟨r.seq⟩ ⟨r.posted⟩ ⟨ref⟩ && custodyOrdered ref (i + 1#64) rs

theorem custody_taken {ref i : Word} {rs : List Record} {ds : List Crossing}
    (matches_ : ds = rs.map (custodyCrossing H)) (ok : custodyOrdered ref i rs = true) :
    Taken H ref i rs ds := by
  subst ds
  induction rs generalizing i with
  | nil => exact .nil _
  | cons r rs ih =>
    rw [custodyOrdered, Bool.and_eq_true, custodyInOrder, decide_eq_true_eq] at ok
    exact .cons (congrArg UInt64.toBitVec ok.1.1) (UInt64.le_iff_toNat_le.mp ok.1.2)
      (custodyCrossing_enters H r) (ih ok.2)

/-- **The records a run walked are the queue's next entries**, where the queue has them at their numbers. -/
theorem Taken.next {ref : Word} : ∀ {i : Word} {rs : List Record} {ds : List Crossing} (n : Nat), Taken H ref i rs ds → (∀ r ∈ rs, r.Carried Q) →
    (∀ j (hj : j < rs.length), cfg.deposits[n + j]? = some (depositOf H rs[j])) → NextDeposits H Q cfg n ds := by
  intro i rs ds n t
  induction t generalizing n with
  | nil => intro _ _ j hj; exact absurd hj (Nat.not_lt_zero _)
  | cons seq old enters rest ih =>
    intro carried queue j hj
    match j with
    | 0 =>
      have q := queue 0 (Nat.zero_lt_succ _)
      exact ⟨_, q, enters.entryIs (carried _ List.mem_cons_self)⟩
    | j + 1 =>
      have hj' : j < _ := Nat.lt_of_succ_lt_succ hj
      have := ih (n + 1) (fun r m => carried r (List.mem_cons_of_mem _ m)) (fun k hk => by
        have q := queue (k + 1) (Nat.succ_lt_succ hk)
        rw [show n + 1 + k = n + (k + 1) by omega]; exact q) j hj'
      rw [show n + (j + 1) = n + 1 + j by omega]
      exact this

/-- With the deposit comparison in Custody::new and the emitted checks,
the records satisfy Taken and the kernel sees the next entries. Ask for
exactly the carried calls made by crossing_of. -/
theorem custody_next {ref i : Word} {rs : List Record} {ds : List Crossing}
    (matches_ : ds = rs.map (custodyCrossing H)) (ok : custodyOrdered ref i rs = true)
    (logged : ∀ r ∈ rs, Q r.refund r.mint)
    (queue : ∀ j (hj : j < rs.length), cfg.deposits[i.toNat + j]? = some (depositOf H rs[j])) :
    Taken H ref i rs ds ∧ NextDeposits H Q cfg i.toNat ds := by
  have t := custody_taken matches_ ok
  refine ⟨t, t.next i.toNat (fun r hr => ?_) queue⟩
  unfold Record.Carried
  split
  · rename_i z
    exact z ▸ logged r hr
  · exact logged r hr

/-! ## The kernel -/

/-- Custody never enters a call. In particular a refunded token costs one action. -/
theorem Taken.owes_eq {ref i : Word} {rs : List Record} {ds : List Crossing}
    (h : Taken H ref i rs ds) (es : List Crossing) : owes es i ds = rs.length := by
  induction h with
  | nil => rfl
  | @cons i r x rs ds _ _ enters _ ih =>
    have ne : x.kind ≠ kCall := by
      cases enters with
      | lamports => exact (by decide : kValue ≠ kCall)
      | tokens =>
        intro e
        have t := tokenKind_low r.decimals
        change tokenKind r.decimals = kCall at e
        rw [e] at t
        exact absurd t (by decide)
    simp only [owes, ne, false_and, ite_false, ih, List.length_cons, Nat.add_comm 1]

/-- The final header counts entries independently of the action word. -/
theorem Run.final_inbox {k : Nat} {c : Cx} {x : Left} {r : Dg} (run : Run H Q k c x r)
    (nb : ¬ Broken H Q) {u : L2State} (g : Good u) (w : StateIn H Q u) (ri : RootIn H Q u)
    (root : rootOf H u = r) : u.inbox = c.inbox.toNat + x.deposits.length := by
  induction run with
  | halt c _ h₁ h₂ => exact (rel_of_root nb g w ri h₁ h₂ root.symm).inbox
  | @more k k' c c' x y r step _ ih =>
    have move : c'.inbox.toNat = c.inbox.toNat + x.deposits.length := by
      cases step <;> first | rfl | exact succ_word (by assumption)
    rw [ih root, move, Nat.add_assoc, Left.add, List.length_append]

/-- An action either leaves the cursor alone or takes exactly its next entry. -/
private theorem cursor_step {E : Type} {be : Backend E} {s u : L2State} {a : Action E}
    (h : apply cfg be s a = some u) :
    u.inbox = s.inbox ∨ u.inbox = s.inbox + 1 ∧ (a = .deposit ∨ ∃ d, a = .refund d) := by
  cases a with
  | exec e => exact .inl (Mempool.exec_inbox h)
  | tick | register => obtain rfl := (Option.some.inj h).symm; exact .inl rfl
  | create => obtain ⟨_, _, _, _, rfl⟩ := create_some h; exact .inl rfl
  | draw => obtain ⟨_, _, rfl⟩ := draw_some h; exact .inl rfl
  | upgrade =>
    simp only [apply] at h
    split at h
    · obtain ⟨_, _, _, _, rfl⟩ := rekey_some h
      exact .inl rfl
    · cases h
  | deposit =>
    simp only [apply] at h
    split at h
    · cases h
    split at h
    · cases h
    obtain rfl := (Option.some.inj h).symm
    exact .inr ⟨rfl, .inl rfl⟩
  | refund d =>
    rw [(refund_some h).2.2]
    exact .inr ⟨rfl, .inr ⟨d, rfl⟩⟩

private theorem cursor_le {E : Type} {be : Backend E} {s u : L2State} {as : List (Action E)}
    (h : applyAll cfg be s as = some u) : u.inbox ≤ s.inbox + as.length := by
  induction as generalizing s with
  | nil => obtain rfl := Option.some.inj h; exact Nat.le_refl _
  | cons a as ih =>
    simp only [applyAll] at h
    split at h
    · cases h
    rename_i v ev
    have := ih h
    rw [List.length_cons]
    rcases cursor_step ev with same | ⟨next, _⟩ <;> omega

/-- One action per record, in queue order. A refund is possible only when credit fails. -/
def forcedPlan {E : Type} (H : Comp) (cfg : Config) (s : L2State) : List Record → List (Action E)
  | [] => []
  | r :: rs =>
    let d := depositOf H r
    (if (Mempool.credit cfg s d).isSome then .deposit else .refund d) ::
      forcedPlan H cfg (Mempool.take cfg (fun _ _ => none) s d) rs

/-- **D1.** The cursor, the word comparison and the queue determine the entire list and the
end state. The only remaining alternative is at least one full turn of the action counter. -/
theorem forced_custody_actions {E : Type} {be : Backend E} {s u : L2State} {as : List (Action E)}
    {rs : List Record} (run : applyAll cfg be s as = some u)
    (queue : ∀ j (hj : j < rs.length), cfg.deposits[s.inbox + j]? = some (depositOf H rs[j]))
    (cursor : u.inbox = s.inbox + rs.length) (few : rs.length < 2 ^ 64)
    (count : w64 as.length = w64 rs.length) :
    2 ^ 64 ≤ as.length ∨ as.length = rs.length ∧ as = forcedPlan H cfg s rs ∧
      u = Mempool.replay cfg (fun _ _ => none) s (rs.map (depositOf H)) := by
  by_cases big : 2 ^ 64 ≤ as.length
  · exact .inl big
  have len := w64_inj (Nat.lt_of_not_ge big) few count
  refine .inr ⟨len, ?_⟩
  clear few big count
  induction rs generalizing as s with
  | nil =>
    have e : as = [] := List.length_eq_zero_iff.mp len
    subst as
    exact ⟨rfl, (Option.some.inj run).symm⟩
  | cons r rs ih =>
    cases as with
    | nil => simp at len
    | cons a as =>
      have tail : as.length = rs.length := Nat.succ.inj len
      simp only [applyAll] at run
      split at run
      · cases run
      rename_i v ev
      have le := cursor_le run
      rw [List.length_cons] at cursor
      rcases cursor_step ev with same | ⟨next, kind⟩
      · omega
      have first : cfg.deposits[s.inbox]? = some (depositOf H r) := queue 0 (by simp)
      have rest := ih run (fun j hj => by
        rw [next, Nat.add_assoc, Nat.add_comm 1]
        exact queue (j + 1) (Nat.succ_lt_succ hj)) (by omega) tail
      have one : a = (if (Mempool.credit cfg s (depositOf H r)).isSome then .deposit else .refund (depositOf H r)) ∧
          Mempool.take cfg (fun _ _ => none) s (depositOf H r) = v := by
        rcases kind with rfl | ⟨d, rfl⟩
        · rw [Mempool.apply_deposit first] at ev
          refine ⟨by rw [ev]; rfl, ?_⟩
          unfold Mempool.take
          rw [ev, depositOf_call]
        · obtain ⟨q, why, rfl⟩ := refund_some ev
          obtain rfl := Option.some.inj (first.symm.trans q)
          have fail : Mempool.credit cfg s (depositOf H r) = none := by
            simp only [depositOf_call, depositOf_account, Option.isSome_none, Bool.false_eq_true, or_false] at why
            rw [Mempool.credit, why]; rfl
          simp only [Mempool.take, fail, Option.isSome_none, Bool.false_eq_true, ite_false]
          exact ⟨trivial, rfl⟩
      simp only [forcedPlan, Mempool.replay, List.map_cons, List.foldl_cons, one.2]
      exact ⟨by rw [one.1, rest.1], rest.2⟩

/-- Each non-halt row can end at most one action. This is the size check needed
when supplying a counted tape in place of the unbounded relational run. -/
theorem Tape.action_bound {rows k : Nat} {c : Cx} {x : Left} {r : Dg}
    (t : Tape H Q rows k c x r) : x.acts ≤ rows := by
  induction t with
  | halt => exact Nat.le_refl _
  | @more rows k k' c c' x y r step _ ih =>
    have le : x.acts ≤ 1 := by cases step <;> first | exact (Nat.zero_le 1) | exact (Nat.le_refl 1)
    change x.acts + y.acts ≤ rows + 1
    omega

/-- The word equality alone cannot discharge the size alternative. -/
#tooth tooth_action_word_wrap : w64 (2 ^ 64 + 1) = w64 1 ∧ 2 ^ 64 + 1 ≠ (1 : Nat) := by decide

/-- A native credit followed by a token refund. A tick has the right cost for
the second record but leaves the cursor one short. -/
#tooth tooth_forced_refund :
    let r : Record := ⟨0#64, 0#64, Dg.zero, 5#64, Dg.zero, Dg.zero, 0#64, Dg.zero⟩
    let t := { r with seq := 1#64, mint := ⟨1#64, 0#64, 0#64, 0#64⟩ }
    let c := { Example.cfg with bridged := fun a => a == native, deposits := [depositOf H r, depositOf H t] }
    let s := { Example.start with accounts := [] }
    let as : List (Action Seal) := [.deposit, .refund (depositOf H t)]
    let u := Mempool.replay c (fun _ _ => none) s ([r,t].map (depositOf H))
    ∀ be : Backend Seal, applyAll c be s as = some u ∧
      as.length < 2 ^ 64 ∧ as = forcedPlan H c s [r,t] ∧ u.inbox = 2 ∧
      (applyAll c be s [.deposit, .tick]).map (·.inbox) = some 1 ∧
      ∃ ds, Taken H 0#64 0#64 [r,t] ds ∧ as.length = owes [] 0#64 ds := by
  intro r t c s as u be
  obtain ⟨x, hx⟩ := EntersAs.total H r
  obtain ⟨y, hy⟩ := EntersAs.total H t
  have taken : Taken H 0#64 0#64 [r,t] [x,y] :=
    .cons rfl (Nat.le_refl _) hx (.cons rfl (Nat.le_refl _) hy (.nil _))
  have keeps : Mempool.Keeps (fun _ _ => none) := fun _ _ _ e => nomatch e
  have two : u.inbox = 2 := by
    simp only [u, Mempool.replay, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      Mempool.take_inbox keeps]
    rfl
  let v := Mempool.take c (fun _ _ => none) s (depositOf H r)
  have first : apply c be s .deposit = some v := by rfl
  have second : apply c be v (.refund (depositOf H t)) = some u := by
    have nonzero : t.mint ≠ Dg.zero := by change (⟨1#64,0#64,0#64,0#64⟩ : Dg) ≠ Dg.zero; decide
    have off : c.bridged (depositOf H t).asset = false := by
      simp only [depositOf, nonzero, ite_false]
      exact beq_eq_false_iff_ne.2 (mintAsset_ne_native H _ _)
    have fail : SolanaSquared.taken c v (depositOf H t) = none := by simp [SolanaSquared.taken, credited, off]
    rw [apply, ite_eq_left ⟨rfl, .inl fail⟩]
    change some (Mempool.back v) = some (Mempool.take c (fun _ _ => none) v (depositOf H t))
    rw [Mempool.take, Mempool.credit, fail]; rfl
  have run : applyAll c be s as = some u := by
    rw [show as = [.deposit, .refund (depositOf H t)] from rfl, applyAll_one first, applyAll_one second]
    rfl
  have queue : ∀ j (hj : j < [r,t].length), c.deposits[s.inbox + j]? = some (depositOf H [r,t][j]) := by
    intro j hj
    have cases : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases cases with rfl | rfl <;> rfl
  have lt : as.length < 2^64 := (by decide : 2 < 2^64)
  have plan := (forced_custody_actions run queue two lt rfl).resolve_left (Nat.not_le.mpr lt)
  exact ⟨run, lt, plan.2.1, two, by rfl, _, taken, (taken.owes_eq []).symm⟩

/-- **A proof of the custody book settles a batch of the kernel.** The ledger `st` is under the root before, and the queue `cfg.deposits`
has the records the run walked at the ledger's count of entries. Then some actions of the kernel, under the verifiers that take orders and
what keys say and nothing else, take `st` to a ledger under the root after; they pay the exits that the statement's tree is of, and every
transaction among them that wrote a Solana account is an order that ran. The statement's tree, number and lamports are of those exits'
leaves, its count of entries is the ledger's before with the records, and its chain is the vault's over them. -/
theorem custody_settles_with_good (bc : BookCfg H Q cfg) {pre vault : Dg} {s : Settled} (h : SettledBy H Q P pre vault s)
    {st : L2State} (g : Good st) (w : StateIn H Q st) (ri : RootIn H Q st) (e : rootOf H st = pre) :
    Broken H Q ∨ ∃ (inst : Dg) (here : Word × Word × Word) (rs : List Record) (ds es : List Crossing) (prev : Dg),
      InstOf P vault inst here ∧ Taken H s.ref (w64 st.inbox) rs ds ∧ rs.length < 2 ^ 64 ∧
      s.inbox = (if rs = [] then Dg.zero else linked keccakF24 prev rs) ∧ s.consumedTo = w64 st.inbox + w64 rs.length ∧
      s.exits = exitRoot keccakF24 vault (es.map exitLeaf) ∧ s.count = w64 es.length ∧ s.total.toNat = solTotal (es.map exitLeaf) ∧
      (s.committee ≠ Dg.zero → Approved H Q inst s) ∧ (s.committee = Dg.zero → s.rotation = Dg.zero) ∧
      ((∀ j (hj : j < rs.length), cfg.deposits[st.inbox + j]? = some (depositOf H rs[j])) →
        ∃ (acts : List (Action Seal)) (st' : L2State), applyAll cfg (closedBackend H Q P inst) st acts = some st' ∧
          rootOf H st' = s.post ∧ acts.flatMap exitsOf = es.map (fun x => x.pays H) ∧
          es.length ≤ 2048 ∧ st'.inbox = st.inbox + rs.length ∧
          (s.committee = Dg.zero → w64 acts.length = w64 rs.length ∧
            (2 ^ 64 ≤ acts.length ∨ acts.length = owes es (w64 st.inbox) ds ∧
              acts = forcedPlan H cfg st rs ∧ st' = Mempool.replay cfg (fun _ _ => none) st (rs.map (depositOf H)))) ∧
          Good st' ∧ StateIn H Q st' ∧ RootIn H Q st' ∧
          ∀ before x after, acts = before ++ .exec x :: after → x.writes ≠ [] →
            ∃ m t, applyAll cfg (closedBackend H Q P inst) st before = some m ∧ RanAt H P cfg inst m x t) := by
  by_cases nb : Broken H Q
  · exact .inl nb
  obtain ⟨inst, here, x, i0, rs, ds, es, prev, io, step, hin, named, ⟨acc, done, reg, held, fees, slot, bond, o₁, o₂, o₃⟩, taken, carried, hd, ed, he, ee, exitsFit,
    _, _, exits, count, total, inbox, upTo, few, approved, forced⟩ := h
  -- The count of entries that the run opened is the ledger's.
  have i0e : i0 = w64 st.inbox := by
    obtain ⟨k, c, op, ci, h₁, h₂, ep, run⟩ := step
    have rel := rel_of_root nb g w ri h₁ h₂ (ep.trans e.symm)
    have t := chain_eq nb o₂ h₂ (o₃.trans ep.symm)
    simp only [topBlocks, List.cons.injEq, and_true] at t
    have a := chain_eq nb o₁ h₁ t.1
    simp only [accBlocks, List.cons.injEq, Dg.mk.injEq, and_true] at a
    rw [a.2.2.2, rel.inbox, w64_of]
  subst i0e
  refine .inr ⟨inst, here, rs, ds, es, prev, io, taken, few, inbox, upTo, exits, count, total, approved, fun z => (forced z).1, fun queue => ?_⟩
  have nd : NextDeposits H Q cfg st.inbox ds := taken.next st.inbox carried queue
  have closed : ClosedStep H Q P pre inst s.post (w64 x.acts :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))) := by
    refine ⟨x, step, hin, named, ?_⟩
    rw [ed, ee]
    simp only [Ac.words, Ac.after, zeroAc, chain, BitVec.zero_add]
  haveI : Nonempty Seal := ⟨none⟩
  rcases closed_settles bc (closedBackend_keys inst) (closedBackend_orders inst) hd he closed g w ri e nd with
    b | ⟨acts, st', run, g', w', ri', root, len, pays⟩
  · exact absurd b nb
  have cursor : st'.inbox = st.inbox + rs.length := by
    obtain ⟨k, c, op, ci, h₁, h₂, ep, tape⟩ := step
    have rel := rel_of_root nb g w ri h₁ h₂ (ep.trans e.symm)
    have dep := inBlocks_inj (chain_eq nb hd hin.deposits ed)
    rw [tape.final_inbox nb g' w' ri' root, rel.inbox, taken.length, dep]
  refine ⟨acts, st', run, root, pays, exitsFit, cursor, fun z => ?_, g', w', ri', closed_batch_is_orders bc run⟩
  have count := len.trans (forced z).2
  rw [taken.owes_eq]
  exact ⟨count, forced_custody_actions run queue cursor few count⟩

/-- The one-batch interface for callers that do not continue from the new ledger. -/
theorem custody_settles (bc : BookCfg H Q cfg) {pre vault : Dg} {s : Settled} (h : SettledBy H Q P pre vault s)
    {st : L2State} (g : Good st) (w : StateIn H Q st) (ri : RootIn H Q st) (e : rootOf H st = pre) :
    Broken H Q ∨ ∃ (inst : Dg) (here : Word × Word × Word) (rs : List Record) (ds es : List Crossing) (prev : Dg),
      InstOf P vault inst here ∧ Taken H s.ref (w64 st.inbox) rs ds ∧ rs.length < 2 ^ 64 ∧
      s.inbox = (if rs = [] then Dg.zero else linked keccakF24 prev rs) ∧ s.consumedTo = w64 st.inbox + w64 rs.length ∧
      s.exits = exitRoot keccakF24 vault (es.map exitLeaf) ∧ s.count = w64 es.length ∧ s.total.toNat = solTotal (es.map exitLeaf) ∧
      (s.committee ≠ Dg.zero → Approved H Q inst s) ∧ (s.committee = Dg.zero → s.rotation = Dg.zero) ∧
      ((∀ j (hj : j < rs.length), cfg.deposits[st.inbox + j]? = some (depositOf H rs[j])) →
        ∃ (acts : List (Action Seal)) (st' : L2State), applyAll cfg (closedBackend H Q P inst) st acts = some st' ∧
          rootOf H st' = s.post ∧ acts.flatMap exitsOf = es.map (fun x => x.pays H) ∧
          es.length ≤ 2048 ∧ st'.inbox = st.inbox + rs.length ∧
          (s.committee = Dg.zero → w64 acts.length = w64 rs.length ∧
            (2 ^ 64 ≤ acts.length ∨ acts.length = owes es (w64 st.inbox) ds ∧
              acts = forcedPlan H cfg st rs ∧ st' = Mempool.replay cfg (fun _ _ => none) st (rs.map (depositOf H)))) ∧
          ∀ before x after, acts = before ++ .exec x :: after → x.writes ≠ [] →
            ∃ m t, applyAll cfg (closedBackend H Q P inst) st before = some m ∧ RanAt H P cfg inst m x t) := by
  refine (custody_settles_with_good bc h g w ri e).imp_right ?_
  rintro ⟨inst, here, rs, ds, es, prev, io, taken, few, inbox, upTo, exits, count, total, approved, rotation, step⟩
  refine ⟨inst, here, rs, ds, es, prev, io, taken, few, inbox, upTo, exits, count, total, approved, rotation, fun queue => ?_⟩
  obtain ⟨acts, st', run, root, pays, fits, cursor, forced, _, _, _, orders⟩ := step queue
  exact ⟨acts, st', run, root, pays, fits, cursor, forced, orders⟩

#assert_std_axioms custodyCrossing_enters custody_taken custody_next
#assert_std_axioms tokenKind_low EntersAs.entryIs Taken.next Taken.owes_eq Run.final_inbox
  forced_custody_actions Tape.action_bound tooth_action_word_wrap tooth_forced_refund custody_settles_with_good custody_settles

end PanZk.Zkvm.SolanaSquared.Book
