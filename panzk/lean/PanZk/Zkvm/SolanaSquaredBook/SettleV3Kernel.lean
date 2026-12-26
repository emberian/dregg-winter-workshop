-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Sound

/-!
# What a custody statement settles of the kernel

* `EntersAs.entryIs`, `Taken.next`: the records that a run walked are the next entries of a queue that has them (`depositOf`).
* `custody_settles`: with that queue as the kernel's, the run is a batch of the kernel from the ledger under the root before to one under
  the root after, which takes in those records and pays the exits that the statement's tree is of; every transaction of it that wrote a
  Solana account is an order that ran.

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

/-- The entry of the kernel's queue that a record of the vault's inbox is: so many lamports, or so many of the asset of its mint, for its
recipient, and nothing along. -/
def depositOf (r : Record) : Deposit := ⟨if r.mint = Dg.zero then native else mintAsset r.mint, r.amount.toNat, wide r.recipient, none, none⟩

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
theorem EntersAs.entryIs {r : Record} {x : Crossing} (h : EntersAs H r x) (c : r.Carried Q) : EntryIs H Q (depositOf r) x := by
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

/-- **The records a run walked are the queue's next entries**, where the queue has them at their numbers. -/
theorem Taken.next {ref : Word} : ∀ {i : Word} {rs : List Record} {ds : List Crossing} (n : Nat), Taken H ref i rs ds → (∀ r ∈ rs, r.Carried Q) →
    (∀ j (hj : j < rs.length), cfg.deposits[n + j]? = some (depositOf rs[j])) → NextDeposits H Q cfg n ds := by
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

/-! ## The kernel -/

/-- **A proof of the custody book settles a batch of the kernel.** The ledger `st` is under the root before, and the queue `cfg.deposits`
has the records the run walked at the ledger's count of entries. Then some actions of the kernel, under the verifiers that take orders and
what keys say and nothing else, take `st` to a ledger under the root after; they pay the exits that the statement's tree is of, and every
transaction among them that wrote a Solana account is an order that ran. The statement's tree, number and lamports are of those exits'
leaves, its count of entries is the ledger's before with the records, and its chain is the vault's over them. -/
theorem custody_settles (bc : BookCfg H Q cfg) {pre vault : Dg} {s : Settled} (h : SettledBy H Q P pre vault s)
    {st : L2State} (g : Good st) (w : StateIn H Q st) (ri : RootIn H Q st) (e : rootOf H st = pre) :
    Broken H Q ∨ ∃ (inst : Dg) (here : Word × Word × Word) (rs : List Record) (ds es : List Crossing) (prev : Dg),
      InstOf P vault inst here ∧ Taken H s.ref (w64 st.inbox) rs ds ∧ rs.length < 2 ^ 64 ∧
      s.inbox = (if rs = [] then Dg.zero else linked keccakF24 prev rs) ∧ s.consumedTo = w64 st.inbox + w64 rs.length ∧
      s.exits = exitRoot keccakF24 vault (es.map exitLeaf) ∧ s.count = w64 es.length ∧ s.total.toNat = solTotal (es.map exitLeaf) ∧
      (s.committee ≠ Dg.zero → Approved H Q inst s) ∧ (s.committee = Dg.zero → s.rotation = Dg.zero) ∧
      ((∀ j (hj : j < rs.length), cfg.deposits[st.inbox + j]? = some (depositOf rs[j])) →
        ∃ (acts : List (Action Seal)) (st' : L2State), applyAll cfg (closedBackend H Q P inst) st acts = some st' ∧
          rootOf H st' = s.post ∧ acts.flatMap exitsOf = es.map (fun x => x.pays) ∧
          ∀ before x after, acts = before ++ .exec x :: after → x.writes ≠ [] →
            ∃ m t, applyAll cfg (closedBackend H Q P inst) st before = some m ∧ RanAt H P cfg inst m x t) := by
  by_cases nb : Broken H Q
  · exact .inl nb
  obtain ⟨inst, here, x, i0, rs, ds, es, prev, io, step, hin, named, ⟨acc, done, reg, held, fees, slot, bond, o₁, o₂, o₃⟩, taken, carried, hd, ed, he, ee, _,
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
  rcases closed_settles_on_l1 bc hd he closed g w ri e nd with b | ⟨acts, st', run, root, _, pays, orders⟩
  · exact absurd b nb
  · exact ⟨acts, st', run, root, pays, orders⟩

#assert_std_axioms tokenKind_low EntersAs.entryIs Taken.next custody_settles

end PanZk.Zkvm.SolanaSquared.Book
