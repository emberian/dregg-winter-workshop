-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaKept

/-!
# The flagged entries are exactly the net changes

A put looks at the tree produced by earlier puts. The producer instead
compares each account to the *first* ledger and takes its record from the
*last*. Strict order lets us justify both choices, including when a key
was written several times by the underlying batches.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.Keep

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {es : List Entry}

private theorem rising_pairwise {xs : List Nat} (h : Rising xs) : xs.Pairwise (· < ·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      obtain ⟨xy, tail⟩ := h
      have p := ih tail
      refine List.pairwise_cons.mpr ⟨?_, p⟩
      intro z m
      rcases List.mem_cons.mp m with rfl | m
      · exact xy
      · exact Nat.lt_trans xy ((List.pairwise_cons.mp p).1 z m)

private theorem no_repeat (rise : Rising (es.map (Entry.rank H))) :
    es.Pairwise (fun a b => a.record.head? ≠ b.record.head?) := by
  have h := List.pairwise_map.mp (rising_pairwise rise)
  apply h.imp
  intro a b lt eq
  change a.rank H < b.rank H at lt
  simp only [Entry.rank, eq, Nat.lt_irrefl] at lt

private theorem missing {i : Nat} (none : ∀ e ∈ es, ∀ k, e.record.head? = some k → slotOf k ≠ i) :
    lastAt (records es) i = Option.none := by
  cases h : lastAt (records es) i with
  | none => rfl
  | some R =>
    obtain ⟨m, k, head, eq⟩ := lastAt_some h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp m
    exact False.elim (none e he k head eq)

/-- Every entry names an actual change over the input tree, and its record
gives the final leaf. -/
private theorem at_entry (nb : ¬ Broken H Q) {a b : Dg} (puts : FlagPuts H Q a es b) :
    ∀ {f : Nat → Dg}, WholeIn H Q f → a = mapRoot H f →
    es.Pairwise (fun x y => x.record.head? ≠ y.record.head?) →
    ∀ e ∈ es, ∃ k, e.record.head? = some k ∧ (e.new = true ↔ f (slotOf k) = Dg.zero) ∧
      f (slotOf k) ≠ chain H e.record ∧ over H f (records es) (slotOf k) = chain H e.record := by
  induction puts with
  | nil => intro f w root distinct e m; cases m
  | @cons a b c e es k old hd six hashed was flag moved put _ ih =>
    intro f w root distinct x m
    obtain ⟨old_eq, next, whole⟩ := put_opens nb was (val_of hd (by omega) hashed) put w root
    obtain ⟨apart, tail⟩ := List.pairwise_cons.mp distinct
    have disjoint : ∀ y ∈ es, ∀ j, y.record.head? = some j → slotOf j ≠ slotOf k := by
      intro y hy j hj eq
      exact apart y hy (by rw [hd, hj, slotOf_inj eq])
    rw [show records (e :: es) = e.record :: records es from rfl, over_cons hd]
    rcases List.mem_cons.mp m with rfl | m
    · refine ⟨k, hd, by rwa [← old_eq], by rwa [← old_eq], ?_⟩
      unfold over
      rw [missing disjoint]
      exact set_self
    · obtain ⟨j, hj, fresh, change, last⟩ := ih whole next tail x m
      rw [set_else (disjoint x m j hj)] at fresh change
      exact ⟨j, hj, fresh, change, last⟩

/-- The account leaves differ exactly at the keys of the list. For every
such key the last ledger supplies the actual six-block record, and the
first supplies the presence bit. -/
structure Net (H : Comp) (s t : L2State) (es : List Entry) : Prop where
  once : es.Pairwise (fun a b => a.record.head? ≠ b.record.head?)
  entry : ∀ e ∈ es, ∃ x ∈ t.accounts, e.record = enc x.1 x.2 ∧
    (e.new = true ↔ accLeaf H s.accounts (slot x.1) = Dg.zero)
  changed : ∀ i, accLeaf H s.accounts i ≠ accLeaf H t.accounts i ↔
    ∃ e ∈ es, ∃ k, e.record.head? = some k ∧ slotOf k = i

theorem Shown.net (nb : ¬ Broken H Q) {pre post d r c m : Dg} (sh : Shown H Q pre post es d r c m)
    {s t : L2State} (w : StateIn H Q s) (ri : RootIn H Q s) (start : rootOf H s = pre)
    (good : Good t) (w' : StateIn H Q t) (ri' : RootIn H Q t) (finish : rootOf H t = post) :
    Net H s t es := by
  obtain ⟨a, _, _, _, _, b, low, top, rfl, puts, rising, low', top', rfl⟩ := sh
  have ea := (root_is nb ri low top start).1
  have eb := (root_is nb ri' low' top' finish).1
  obtain ⟨endRoot, whole⟩ := puts.puts.over nb w.ledger.tree ea
  have last := whole_inj nb w'.ledger.tree whole (eb.symm.trans endRoot)
  have distinct := no_repeat rising
  have atKey := at_entry nb puts w.ledger.tree ea distinct
  refine ⟨distinct, ?_, ?_⟩
  · intro e he
    obtain ⟨k, hk, flag, _, leaf⟩ := atKey e he
    have eq := (congrFun last (slotOf k)).trans leaf
    have hashed := puts.puts.hashed _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    obtain ⟨v, get, enc_eq⟩ := get_of_leaf nb hashed hk good.ledger.keys w'.ledger.records eq
    exact ⟨_, mem_of_get_at get, enc_eq.symm, by rw [slot_wide]; exact flag⟩
  · intro i
    rw [last]
    constructor
    · intro ne
      unfold over at ne
      split at ne
      · rename_i R found
        obtain ⟨m, k, head, eq⟩ := lastAt_some found
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp m
        exact ⟨e, he, k, head, eq⟩
      · exact False.elim (ne rfl)
    · rintro ⟨e, he, k, head, rfl⟩
      obtain ⟨j, hj, _, changed, finalLeaf⟩ := atKey e he
      have eq := Option.some.inj (hj.symm.trans head)
      subst j
      rwa [finalLeaf]

#assert_std_axioms Shown.net

end PanZk.Zkvm.SolanaSquared.Book.Keep
