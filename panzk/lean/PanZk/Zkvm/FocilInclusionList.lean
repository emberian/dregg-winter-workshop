-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# Inclusion lists: what a leader may leave out of a batch that a quorum seals

Each seat broadcasts a signed list of the transactions it has seen for a slot. A leader proposes a batch, and a seat signs it only if every valid
transaction of the lists it has is in the batch, or the batch is full of valid transactions that come before that one (`honestVoterAcceptsAnchor`).
Transactions are ranked by fee rate, the higher first, and then by digest, the lower first (`before`).

* `one_honest_voter_in_quorum_forces_inclusion`: with less than a third of the stake corrupt, whatever more than two thirds of it signed has a signer that kept
  the rule, and nothing that signer had seen was left out while there was room for it.
* `seen_by_a_third_is_included`: the sender does not know which seat that will be. A transaction that honest seats with a third of the stake have seen is
  demanded in every quorum. `tooth_one_seat_alone_is_passed_over`: one seat that has seen it is not enough, for a quorum can form without that seat.
* `focil_never_deadlocks_honest_leader`: the leader that packs the union of its lists by the rule (`packFocilUnion`) is accepted by every honest seat whose
  lists it has, whether or not the batch is full. `tooth_a_list_the_leader_lacks_stalls_it`: so seats must stop taking lists in before the leader does.
* `stuffing_is_refused`, `tooth_empty_stuffing_refused`: invalid entries, repeated ones and ones of a lower rank make no batch full.

`valid` is what a seat can tell of a transaction by itself, against the state before the batch, its size and fee rate included. Two valid transactions may still
exclude each other when they run; both can be in a batch, because a locked batch settles whatever its orders come to
(`BlindSequencing.opened_batch_is_a_kernel_batch`).
-/

namespace PanZk.Zkvm.FocilInclusionList

set_option autoImplicit false

/-! ## Stake -/

section Stake

variable {N : Nat}

def weigh (stake : Fin N → Nat) (S : Fin N → Bool) : List (Fin N) → Nat
  | [] => 0
  | i :: l => (if S i then stake i else 0) + weigh stake S l

/-- The raw stake of the seats in `S`. -/
def quorumStake (stake : Fin N → Nat) (S : Fin N → Bool) : Nat := weigh stake S (List.finRange N)

def totalStake (stake : Fin N → Nat) : Nat := quorumStake stake fun _ => true

theorem weigh_disjoint (stake : Fin N → Nat) (S W : Fin N → Bool) (no : ∀ v, S v = true → W v = false) :
    ∀ l, weigh stake S l + weigh stake W l ≤ weigh stake (fun _ => true) l
  | [] => Nat.le_refl 0
  | i :: l => by
    have ih := weigh_disjoint stake S W no l
    have := no i
    simp only [weigh]
    cases hS : S i <;> cases hW : W i <;> simp_all <;> omega

theorem weigh_not (stake : Fin N → Nat) (S : Fin N → Bool) :
    ∀ l, weigh stake S l + weigh stake (fun v => !S v) l = weigh stake (fun _ => true) l
  | [] => rfl
  | i :: l => by
    have ih := weigh_not stake S l
    simp only [weigh]
    by_cases hS : S i = true <;> simp [hS] <;> omega

/-- Two sets of seats with more than all the stake between them share a seat. -/
theorem stakes_meet {stake : Fin N → Nat} {S W : Fin N → Bool} (h : totalStake stake < quorumStake stake S + quorumStake stake W) :
    ∃ v, S v = true ∧ W v = true := by
  apply Classical.byContradiction
  intro no
  have := weigh_disjoint stake S W (fun v hS => by
    cases hW : W v with
    | false => rfl
    | true => exact absurd ⟨v, hS, hW⟩ no) (List.finRange N)
  simp only [totalStake, quorumStake] at h
  omega

/-- With less than a third of the stake corrupt, the honest seats alone are a quorum. -/
theorem honest_are_a_quorum {stake : Fin N → Nat} {bad : Fin N → Bool} (hbad : 3 * quorumStake stake bad < totalStake stake) :
    2 * totalStake stake < 3 * quorumStake stake fun v => !bad v := by
  have := weigh_not stake bad (List.finRange N)
  simp only [totalStake, quorumStake] at *
  omega

/-- **Every quorum has an honest seat.** -/
theorem quorum_has_honest_seat {stake : Fin N → Nat} {bad S : Fin N → Bool} (hbad : 3 * quorumStake stake bad < totalStake stake)
    (sealed : 2 * totalStake stake < 3 * quorumStake stake S) : ∃ v, S v = true ∧ bad v = false := by
  have := honest_are_a_quorum hbad
  obtain ⟨v, hS, hv⟩ := stakes_meet (stake := stake) (S := S) (W := fun v => !bad v) (by omega)
  exact ⟨v, hS, by simpa using hv⟩

end Stake

/-! ## Transactions and their order -/

/-- A transaction as a list names it. The digest is read as a number, its first byte the highest. -/
structure TxEntry where
  digest : Nat
  bytes : Nat
  feeRate : Nat
deriving DecidableEq, Repr

/-- What may be in a batch, and what a list may demand. -/
def counts (valid : TxEntry → Bool) (e : TxEntry) : Bool := decide (0 < e.bytes) && valid e

/-- `a` has the higher rank. -/
def before (a b : TxEntry) : Bool := decide (b.feeRate < a.feeRate ∨ a.feeRate = b.feeRate ∧ a.digest < b.digest)

/-- `before`, made total: entries that differ in size alone have an order too. -/
def ranks (a b : TxEntry) : Bool :=
  decide (b.feeRate < a.feeRate ∨ a.feeRate = b.feeRate ∧ (a.digest < b.digest ∨ a.digest = b.digest ∧ a.bytes ≤ b.bytes))

theorem ranks_trans (a b c : TxEntry) (h : ranks a b = true) (h' : ranks b c = true) : ranks a c = true := by
  simp only [ranks, decide_eq_true_eq] at *; omega

theorem ranks_total (a b : TxEntry) : (ranks a b || ranks b a) = true := by
  simp only [ranks, Bool.or_eq_true, decide_eq_true_eq]; omega

theorem ranks_antisymm {a b : TxEntry} (h : ranks a b = true) (h' : ranks b a = true) : a = b := by
  cases a; cases b
  simp only [ranks, decide_eq_true_eq, TxEntry.mk.injEq] at *; omega

theorem before_of_ranks {a b : TxEntry} (h : ranks a b = true) (ne : a.digest ≠ b.digest) : before a b = true := by
  simp only [ranks, before, decide_eq_true_eq] at *; omega

def batchBytes (l : List TxEntry) : Nat := (l.map (·.bytes)).sum

/-- The transaction with `e`'s digest is in `l`. -/
def carries (l : List TxEntry) (e : TxEntry) : Bool := l.any fun x => x.digest == e.digest

/-- The bytes in `l` of the transactions that rank before `e`. -/
def outranking (l : List TxEntry) (e : TxEntry) : Nat := batchBytes (l.filter (before · e))

theorem batchBytes_cons (e : TxEntry) (l : List TxEntry) : batchBytes (e :: l) = e.bytes + batchBytes l := by simp [batchBytes]

theorem batchBytes_append (l l' : List TxEntry) : batchBytes (l ++ l') = batchBytes l + batchBytes l' := by simp [batchBytes]

theorem carries_iff {l : List TxEntry} {e : TxEntry} : carries l e = true ↔ ∃ x ∈ l, x.digest = e.digest := by simp [carries]

theorem carries_of_mem {l : List TxEntry} {e : TxEntry} (h : e ∈ l) : carries l e = true := carries_iff.2 ⟨e, h, rfl⟩

theorem batchBytes_perm {l l' : List TxEntry} (h : l.Perm l') : batchBytes l = batchBytes l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [batchBytes_cons, batchBytes_cons, ih]
  | swap x y l => simp only [batchBytes_cons]; omega
  | trans _ _ a b => exact a.trans b

/-- Distinct entries that are all in `l'` have no more bytes than `l'`. -/
theorem batchBytes_le_of_subset : ∀ {l l' : List TxEntry}, l.Nodup → (∀ e ∈ l, e ∈ l') → batchBytes l ≤ batchBytes l'
  | [], _, _, _ => by simp [batchBytes]
  | e :: l, l', nd, sub => by
    obtain ⟨no, nd⟩ := List.nodup_cons.1 nd
    rw [batchBytes_perm (List.perm_cons_erase (sub e List.mem_cons_self)), batchBytes_cons, batchBytes_cons]
    have := batchBytes_le_of_subset (l' := l'.erase e) nd fun x hx => by
      have ne : x ≠ e := fun h => no (h ▸ hx)
      exact (List.mem_erase_of_ne ne).2 (sub x (List.mem_cons_of_mem _ hx))
    omega

theorem outranking_le (l : List TxEntry) (e : TxEntry) : outranking l e ≤ batchBytes l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    unfold outranking at *
    rw [List.filter_cons]
    split <;> simp only [batchBytes_cons] <;> omega

/-- What ranks before `e` leaves room for `e` in any list that has it. -/
theorem outranking_and_itself {l : List TxEntry} {e : TxEntry} (h : e ∈ l) : outranking l e + e.bytes ≤ batchBytes l := by
  have self : before e e = false := by simp [before]
  rw [batchBytes_perm (List.perm_cons_erase h), batchBytes_cons]
  have p := (List.perm_cons_erase h).filter (before · e)
  rw [List.filter_cons, self] at p
  have := batchBytes_perm p
  have := outranking_le (l.erase e) e
  unfold outranking at *
  simp_all
  omega

theorem distinct_nodup {l : List TxEntry} (h : l.Pairwise fun a b => a.digest ≠ b.digest) : l.Nodup :=
  h.imp fun ne e => ne (congrArg _ e)

/-! ## Lists -/

/-- What seat `seat` signed for `slot`. -/
structure InclusionList (N : Nat) where
  seat : Fin N
  slot : Nat
  entries : List TxEntry

/-- What the seats of a slot check by: the slot, the bytes that one list may name, the bytes of a batch, whether a list is signed by its seat, and whether a transaction is valid. -/
structure Rules (N : Nat) where
  slot : Nat
  maxIlBytes : Nat
  capBytes : Nat
  signed : InclusionList N → Bool
  valid : TxEntry → Bool

variable {N : Nat}

/-- A list that counts. Any other is dropped, and demands nothing. -/
def Rules.admits (R : Rules N) (l : InclusionList N) : Bool :=
  R.signed l && l.slot == R.slot && decide (batchBytes l.entries ≤ R.maxIlBytes)

/-- What the lists that a seat has seen demand. -/
def observedUnion (R : Rules N) (seen : List (InclusionList N)) : List TxEntry :=
  ((seen.filter R.admits).flatMap (·.entries)).filter (counts R.valid)

theorem mem_observedUnion {R : Rules N} {seen : List (InclusionList N)} {e : TxEntry} :
    e ∈ observedUnion R seen ↔ (∃ l ∈ seen, R.admits l = true ∧ e ∈ l.entries) ∧ counts R.valid e = true := by
  simp [observedUnion, and_assoc]

/-! ## The packing -/

/-- Take each entry in turn that is not there yet and fits. -/
def packGreedy (cap : Nat) : List TxEntry → List TxEntry → List TxEntry
  | taken, [] => taken
  | taken, e :: es => if carries taken e = true ∨ cap < batchBytes taken + e.bytes then packGreedy cap taken es else packGreedy cap (taken ++ [e]) es

/-- The valid entries of all the lists, each once, in their order. -/
def canonicalUnion (valid : TxEntry → Bool) (lists : List (List TxEntry)) : List TxEntry :=
  ((lists.flatten.filter (counts valid)).eraseDups).mergeSort ranks

/-- **The batch that a set of lists makes.** -/
def packFocilUnion (valid : TxEntry → Bool) (capBytes : Nat) (lists : List (List TxEntry)) : List TxEntry :=
  packGreedy capBytes [] (canonicalUnion valid lists)

theorem mem_canonicalUnion {valid : TxEntry → Bool} {lists : List (List TxEntry)} {e : TxEntry} :
    e ∈ canonicalUnion valid lists ↔ (∃ l ∈ lists, e ∈ l) ∧ counts valid e = true := by
  simp only [canonicalUnion, List.mem_mergeSort, List.mem_eraseDups, List.mem_filter, List.mem_flatten]

theorem canonicalUnion_sorted (valid : TxEntry → Bool) (lists : List (List TxEntry)) : (canonicalUnion valid lists).Pairwise (ranks · ·) :=
  List.pairwise_mergeSort ranks_trans ranks_total _

theorem nodup_eraseDups : ∀ (n : Nat) (l : List TxEntry), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨by simp [List.mem_eraseDups], nodup_eraseDups n _ ?_⟩
    have := List.length_filter_le (fun b => !b == a) l
    simp only [List.length_cons] at h
    omega

/-- **The batch depends on what the lists name and on nothing else**: not on the order they came in, nor on who repeats what. -/
theorem pack_is_canonical (valid : TxEntry → Bool) (cap : Nat) {lists lists' : List (List TxEntry)}
    (same : ∀ e, (∃ l ∈ lists, e ∈ l) ↔ ∃ l ∈ lists', e ∈ l) : packFocilUnion valid cap lists = packFocilUnion valid cap lists' := by
  have nd : ∀ ls, (canonicalUnion valid ls).Nodup := fun ls => (List.mergeSort_perm _ _).nodup_iff.2 (nodup_eraseDups _ _ (Nat.le_refl _))
  have : canonicalUnion valid lists = canonicalUnion valid lists' :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ => ranks_antisymm) (canonicalUnion_sorted valid _) (canonicalUnion_sorted valid _)
      ((List.perm_ext_iff_of_nodup (nd _) (nd _)).2 fun e => by rw [mem_canonicalUnion, mem_canonicalUnion, same])
  unfold packFocilUnion
  rw [this]

theorem pack_mem {cap : Nat} {e : TxEntry} : ∀ (es taken : List TxEntry), e ∈ packGreedy cap taken es → e ∈ taken ∨ e ∈ es
  | [], _, h => .inl h
  | x :: es, taken, h => by
    unfold packGreedy at h
    split at h
    · exact (pack_mem es _ h).imp id (List.mem_cons_of_mem _)
    · rcases pack_mem es _ h with h | h
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · exact .inr (by rw [List.mem_singleton.1 h]; exact List.mem_cons_self)
      · exact .inr (List.mem_cons_of_mem _ h)

theorem pack_fits {cap : Nat} : ∀ (es taken : List TxEntry), batchBytes taken ≤ cap → batchBytes (packGreedy cap taken es) ≤ cap
  | [], _, h => h
  | x :: es, taken, h => by
    unfold packGreedy
    split
    · exact pack_fits es _ h
    · refine pack_fits es _ ?_
      rw [batchBytes_append]
      simp [batchBytes] at *
      omega

theorem pack_distinct {cap : Nat} : ∀ (es taken : List TxEntry), taken.Pairwise (fun a b => a.digest ≠ b.digest) →
    (packGreedy cap taken es).Pairwise fun a b => a.digest ≠ b.digest
  | [], _, h => h
  | x :: es, taken, h => by
    unfold packGreedy
    split
    · exact pack_distinct es _ h
    · rename_i no
      refine pack_distinct es _ (List.pairwise_append.2 ⟨h, List.pairwise_singleton _ _, fun a ha b hb e => no (.inl ?_)⟩)
      rw [List.mem_singleton.1 hb] at e
      exact carries_iff.2 ⟨a, ha, e⟩

theorem pack_keeps {cap : Nat} : ∀ (es taken : List TxEntry), ∃ more, packGreedy cap taken es = taken ++ more
  | [], taken => ⟨[], by simp [packGreedy]⟩
  | x :: es, taken => by
    unfold packGreedy
    split
    · exact pack_keeps es taken
    · obtain ⟨more, h⟩ := pack_keeps (cap := cap) es (taken ++ [x])
      exact ⟨x :: more, by rw [h]; simp⟩

/-- **What the packing leaves out found no room behind what ranks before it.** -/
theorem pack_leaves_out {cap : Nat} {e : TxEntry} : ∀ (es taken : List TxEntry), es.Pairwise (ranks · ·) → (∀ a ∈ taken, ∀ b ∈ es, ranks a b = true) →
    e ∈ es → carries (packGreedy cap taken es) e = true ∨ cap < outranking (packGreedy cap taken es) e + e.bytes
  | x :: es, taken, sorted, past, he => by
    obtain ⟨first, sorted⟩ := List.pairwise_cons.1 sorted
    have past' : ∀ a ∈ taken, ∀ b ∈ es, ranks a b = true := fun a ha b hb => past a ha b (List.mem_cons_of_mem _ hb)
    unfold packGreedy
    split
    · rename_i out
      rcases List.mem_cons.1 he with rfl | he
      · obtain ⟨more, h⟩ := pack_keeps (cap := cap) es taken
        rw [h]
        by_cases c : carries taken e = true
        · obtain ⟨y, hy, d⟩ := carries_iff.1 c
          exact .inl (carries_iff.2 ⟨y, List.mem_append_left _ hy, d⟩)
        · have full := out.resolve_left c
          have all : taken.filter (before · e) = taken := List.filter_eq_self.2 fun a ha =>
            before_of_ranks (past a ha e List.mem_cons_self) fun d => c (carries_iff.2 ⟨a, ha, d⟩)
          right
          unfold outranking
          rw [List.filter_append, all, batchBytes_append]
          omega
      · exact pack_leaves_out es taken sorted past' he
    · have there : ∀ a ∈ taken ++ [x], ∀ b ∈ es, ranks a b = true := fun a ha b hb => by
        rcases List.mem_append.1 ha with ha | ha
        · exact past' a ha b hb
        · rw [List.mem_singleton.1 ha]; exact first b hb
      rcases List.mem_cons.1 he with rfl | he
      · obtain ⟨more, h⟩ := pack_keeps (cap := cap) es (taken ++ [e])
        rw [h]
        exact .inl (carries_of_mem (by simp))
      · exact pack_leaves_out es _ sorted there he

/-! ## The rule of a seat -/

/-- **When an honest seat signs a batch**: all in it is valid, nothing is in it twice, it is not too large, and each valid transaction that the seat has seen demanded is in it, or did not fit behind
those in it that rank before it. -/
def honestVoterAcceptsAnchor (valid : TxEntry → Bool) (capBytes : Nat) (proposed observed : List TxEntry) : Prop :=
  (∀ e ∈ proposed, counts valid e = true) ∧ proposed.Pairwise (fun a b => a.digest ≠ b.digest) ∧ batchBytes proposed ≤ capBytes ∧
    ∀ tx ∈ observed, counts valid tx = true → carries proposed tx = true ∨ capBytes < outranking proposed tx + tx.bytes

instance (valid : TxEntry → Bool) (capBytes : Nat) (proposed observed : List TxEntry) : Decidable (honestVoterAcceptsAnchor valid capBytes proposed observed) := by
  unfold honestVoterAcceptsAnchor; infer_instance

section Accepted

variable {valid : TxEntry → Bool} {cap : Nat} {proposed observed : List TxEntry} {tx : TxEntry}

/-- What is left out of an accepted batch did not fit in it. -/
theorem accepted_or_full (h : honestVoterAcceptsAnchor valid cap proposed observed) (seen : tx ∈ observed) (ok : counts valid tx = true) :
    carries proposed tx = true ∨ cap < batchBytes proposed + tx.bytes :=
  (h.2.2.2 tx seen ok).imp id fun f => by have := outranking_le proposed tx; omega

/-- `pool` is all there is to choose from: what is in the batch, and the transaction. If what ranks before the transaction there leaves room for it, it is in the batch. -/
theorem accepted_carries (h : honestVoterAcceptsAnchor valid cap proposed observed) (seen : tx ∈ observed) (ok : counts valid tx = true) {pool : List TxEntry}
    (all : ∀ e ∈ proposed, e ∈ pool) (room : outranking pool tx + tx.bytes ≤ cap) : carries proposed tx = true := by
  refine (h.2.2.2 tx seen ok).resolve_right fun full => ?_
  have : outranking proposed tx ≤ outranking pool tx := batchBytes_le_of_subset ((distinct_nodup h.2.1).filter _) fun e he => by
    obtain ⟨m, b⟩ := List.mem_filter.1 he
    exact List.mem_filter.2 ⟨all e m, b⟩
  omega

/-- Where the digest of a valid transaction says all of it, the entry itself is there. -/
theorem carried_is_the_entry (h : honestVoterAcceptsAnchor valid cap proposed observed) (ok : counts valid tx = true)
    (pins : ∀ a b, counts valid a = true → counts valid b = true → a.digest = b.digest → a = b) (c : carries proposed tx = true) : tx ∈ proposed := by
  obtain ⟨x, hx, d⟩ := carries_iff.1 c
  exact pins x tx (h.1 x hx) ok d ▸ hx

/-- **No stuffing.** A batch with something invalid in it, or something twice, or where what ranks before a demanded transaction leaves room for it, is signed by no honest seat that has seen that
transaction. -/
theorem stuffing_is_refused (seen : tx ∈ observed) (ok : counts valid tx = true) (out : carries proposed tx = false)
    (stuffed : (∃ e ∈ proposed, counts valid e = false) ∨ ¬ proposed.Pairwise (fun a b => a.digest ≠ b.digest) ∨ outranking proposed tx + tx.bytes ≤ cap) :
    ¬ honestVoterAcceptsAnchor valid cap proposed observed := by
  intro h
  rcases stuffed with ⟨e, he, no⟩ | two | room
  · rw [h.1 e he] at no; cases no
  · exact two h.2.1
  · rcases h.2.2.2 tx seen ok with c | full
    · rw [out] at c; cases c
    · omega

end Accepted

/-! ## A quorum -/

/-- The honest seats that signed kept the rule, each by the lists it had. -/
def SignedByRule (R : Rules N) (bad S : Fin N → Bool) (seen : Fin N → List (InclusionList N)) (proposed : List TxEntry) : Prop :=
  ∀ v, S v = true → bad v = false → honestVoterAcceptsAnchor R.valid R.capBytes proposed (observedUnion R (seen v))

/-- What a sealed batch owes a transaction. `pool` is any list that has the batch and the transaction in it: all that was valid in the slot, say. -/
structure Owed (cap : Nat) (proposed : List TxEntry) (tx : TxEntry) : Prop where
  /-- All of it fits, so the transaction is in. -/
  fits : ∀ pool : List TxEntry, (∀ e ∈ proposed, e ∈ pool) → tx ∈ pool → batchBytes pool ≤ cap → carries proposed tx = true
  /-- Not all fits, but the transaction does behind what ranks before it. -/
  ranked : ∀ pool : List TxEntry, (∀ e ∈ proposed, e ∈ pool) → outranking pool tx + tx.bytes ≤ cap → carries proposed tx = true
  /-- It is out only if at least `cap - tx.bytes + 1` bytes that rank before it are in. -/
  full : carries proposed tx = true ∨ cap + 1 ≤ outranking proposed tx + tx.bytes

theorem owed_of_accepted {valid : TxEntry → Bool} {cap : Nat} {proposed observed : List TxEntry} {tx : TxEntry} (h : honestVoterAcceptsAnchor valid cap proposed observed)
    (seen : tx ∈ observed) (ok : counts valid tx = true) : Owed cap proposed tx where
  fits _ all mem room := accepted_carries h seen ok all (Nat.le_trans (outranking_and_itself mem) room)
  ranked _ all room := accepted_carries h seen ok all room
  full := h.2.2.2 tx seen ok

/-- **One honest seat in the quorum is enough.** More than two thirds of the stake signed the batch and less than a third is corrupt. Then some honest seat signed, and all in the batch is valid and there
once; and every valid transaction of the lists that this seat had is in it if there was room, and otherwise gave way to valid transactions that rank before it. -/
theorem one_honest_voter_in_quorum_forces_inclusion {stake : Fin N → Nat} {bad S : Fin N → Bool} {R : Rules N} {seen : Fin N → List (InclusionList N)}
    {proposed : List TxEntry} (hbad : 3 * quorumStake stake bad < totalStake stake) (sealed : 2 * totalStake stake < 3 * quorumStake stake S)
    (rule : SignedByRule R bad S seen proposed) :
    ∃ v, S v = true ∧ bad v = false ∧ (∀ e ∈ proposed, counts R.valid e = true) ∧ proposed.Pairwise (fun a b => a.digest ≠ b.digest) ∧
      ∀ tx ∈ observedUnion R (seen v), Owed R.capBytes proposed tx := by
  obtain ⟨v, hS, hv⟩ := quorum_has_honest_seat hbad sealed
  have h := rule v hS hv
  exact ⟨v, hS, hv, h.1, h.2.1, fun tx m => owed_of_accepted h m (mem_observedUnion.1 m).2⟩

/-- **A transaction that honest seats with a third of the stake have seen is owed by every sealed batch**, whichever seats seal it. -/
theorem seen_by_a_third_is_included {stake : Fin N → Nat} {bad S W : Fin N → Bool} {R : Rules N} {seen : Fin N → List (InclusionList N)}
    {proposed : List TxEntry} {tx : TxEntry} (sealed : 2 * totalStake stake < 3 * quorumStake stake S) (rule : SignedByRule R bad S seen proposed)
    (honest : ∀ v, W v = true → bad v = false) (saw : ∀ v, W v = true → tx ∈ observedUnion R (seen v))
    (third : totalStake stake ≤ 3 * quorumStake stake W) : Owed R.capBytes proposed tx := by
  obtain ⟨v, hS, hW⟩ := stakes_meet (stake := stake) (S := S) (W := W) (by omega)
  exact owed_of_accepted (rule v hS (honest v hW)) (saw v hW) (mem_observedUnion.1 (saw v hW)).2

/-- Sent to every honest seat, it needs no count of who saw it. -/
theorem broadcast_is_included {stake : Fin N → Nat} {bad S : Fin N → Bool} {R : Rules N} {seen : Fin N → List (InclusionList N)}
    {proposed : List TxEntry} {tx : TxEntry} (hbad : 3 * quorumStake stake bad < totalStake stake) (sealed : 2 * totalStake stake < 3 * quorumStake stake S)
    (rule : SignedByRule R bad S seen proposed) (saw : ∀ v, bad v = false → tx ∈ observedUnion R (seen v)) : Owed R.capBytes proposed tx := by
  obtain ⟨v, hS, hv⟩ := quorum_has_honest_seat hbad sealed
  exact owed_of_accepted (rule v hS hv) (saw v hv) (mem_observedUnion.1 (saw v hv)).2

/-! ## The honest leader -/

/-- The batch that a leader makes of the lists it has. -/
def leaderBatch (R : Rules N) (lists : List (InclusionList N)) : List TxEntry :=
  packFocilUnion R.valid R.capBytes ((lists.filter R.admits).map (·.entries))

theorem pack_accepted (valid : TxEntry → Bool) (cap : Nat) (lists : List (List TxEntry)) {observed : List TxEntry} (has : ∀ e ∈ observed, ∃ l ∈ lists, e ∈ l) :
    honestVoterAcceptsAnchor valid cap (packFocilUnion valid cap lists) observed := by
  refine ⟨fun e he => ?_, pack_distinct _ _ .nil, pack_fits _ _ (by simp [batchBytes]), fun tx seen ok => ?_⟩
  · rcases pack_mem _ _ he with h | h
    · cases h
    · exact (mem_canonicalUnion.1 h).2
  · exact pack_leaves_out _ _ (canonicalUnion_sorted valid lists) (by simp) (mem_canonicalUnion.2 ⟨has tx seen, ok⟩)

/-- **An honest leader is never refused.** It has every list that the honest seats have. Then each of them accepts its batch, full or not; together they are a quorum; and if all that the lists demand
fits, all of it is in. The seats' lists need not agree with each other. -/
theorem focil_never_deadlocks_honest_leader {stake : Fin N → Nat} {bad : Fin N → Bool} {R : Rules N} {seen : Fin N → List (InclusionList N)} {lists : List (InclusionList N)}
    (hbad : 3 * quorumStake stake bad < totalStake stake) (has : ∀ v, bad v = false → ∀ l ∈ seen v, l ∈ lists) :
    (∀ v, bad v = false → honestVoterAcceptsAnchor R.valid R.capBytes (leaderBatch R lists) (observedUnion R (seen v))) ∧
      (2 * totalStake stake < 3 * quorumStake stake fun v => !bad v) ∧
      (batchBytes (canonicalUnion R.valid ((lists.filter R.admits).map (·.entries))) ≤ R.capBytes → ∀ tx ∈ observedUnion R lists, carries (leaderBatch R lists) tx = true) := by
  have ok : ∀ mine : List (InclusionList N), (∀ l ∈ mine, l ∈ lists) → honestVoterAcceptsAnchor R.valid R.capBytes (leaderBatch R lists) (observedUnion R mine) :=
    fun mine sub => pack_accepted _ _ _ fun e he => by
      obtain ⟨⟨l, hl, a, m⟩, _⟩ := mem_observedUnion.1 he
      exact ⟨l.entries, List.mem_map.2 ⟨l, List.mem_filter.2 ⟨sub l hl, a⟩, rfl⟩, m⟩
  refine ⟨fun v hv => ok _ (has v hv), honest_are_a_quorum hbad, fun room tx htx => ?_⟩
  obtain ⟨⟨l, hl, a, m⟩, c⟩ := mem_observedUnion.1 htx
  refine (owed_of_accepted (ok lists fun _ h => h) htx c).fits _ (fun e he => ?_)
    (mem_canonicalUnion.2 ⟨⟨l.entries, List.mem_map.2 ⟨l, List.mem_filter.2 ⟨hl, a⟩, rfl⟩, m⟩, c⟩) room
  exact (pack_mem _ _ he).resolve_left (by simp)

/-! ## Teeth

A batch has room for 10 bytes. `wanted` has 4 of them and pays 5 a byte. -/

def wanted : TxEntry := ⟨50, 4, 5⟩
/-- Invalid: it says that it pays 9. -/
def bogus : TxEntry := ⟨99, 10, 9⟩
/-- Valid, and it pays more. -/
def dear : TxEntry := ⟨30, 5, 6⟩
/-- Valid, and it pays less. -/
def cheap : TxEntry := ⟨20, 10, 1⟩
def toyValid (e : TxEntry) : Bool := e.digest != 99

/-- **A leader cannot leave `wanted` out by saying that the batch is full.** An empty batch, one filled by an invalid entry, by one entry twice, or by one that pays less, is refused, and the one with
`wanted` is accepted. The last two lines are why the seat looks at more than the bytes: by these alone the invalid entry and the repeated one would do. -/
#tooth tooth_empty_stuffing_refused :
    (∀ proposed ∈ [[], [bogus], [dear, dear], [cheap]], ¬ honestVoterAcceptsAnchor toyValid 10 proposed [wanted]) ∧
      honestVoterAcceptsAnchor toyValid 10 [dear, wanted] [wanted] ∧
      10 < batchBytes [bogus] + wanted.bytes ∧ 10 < batchBytes [dear, dear] + wanted.bytes := by
  decide

/-- **One honest seat that has seen a transaction is not enough.** Four seats of stake 1, the last corrupt. Seat 0 alone has seen `wanted`, and the other three are a quorum that seals an empty batch by
the rule. -/
#tooth tooth_one_seat_alone_is_passed_over :
    let stake : Fin 4 → Nat := fun _ => 1
    let bad : Fin 4 → Bool := (· == 3)
    let S : Fin 4 → Bool := (· != 0)
    let observed : Fin 4 → List TxEntry := fun v => if v = 0 then [wanted] else []
    3 * quorumStake stake bad < totalStake stake ∧ 2 * totalStake stake < 3 * quorumStake stake S ∧
      (∀ v, S v = true → bad v = false → honestVoterAcceptsAnchor toyValid 10 [] (observed v)) ∧ carries [] wanted = false := by
  decide

/-- **A list that a seat has and the leader has not** makes the seat refuse a leader that did nothing wrong. -/
#tooth tooth_a_list_the_leader_lacks_stalls_it :
    honestVoterAcceptsAnchor toyValid 10 [dear] [dear] ∧ ¬ honestVoterAcceptsAnchor toyValid 10 [dear] [dear, wanted] := by
  decide

#assert_std_axioms weigh_disjoint weigh_not stakes_meet honest_are_a_quorum quorum_has_honest_seat ranks_trans ranks_total ranks_antisymm before_of_ranks
  batchBytes_cons batchBytes_append carries_iff carries_of_mem batchBytes_perm batchBytes_le_of_subset outranking_le outranking_and_itself distinct_nodup
  mem_observedUnion mem_canonicalUnion canonicalUnion_sorted nodup_eraseDups pack_is_canonical pack_mem pack_fits pack_distinct pack_keeps pack_leaves_out
  accepted_or_full accepted_carries carried_is_the_entry stuffing_is_refused owed_of_accepted one_honest_voter_in_quorum_forces_inclusion
  seen_by_a_third_is_included broadcast_is_included pack_accepted focil_never_deadlocks_honest_leader tooth_empty_stuffing_refused
  tooth_one_seat_alone_is_passed_over tooth_a_list_the_leader_lacks_stalls_it

end PanZk.Zkvm.FocilInclusionList
