-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.CompactBatchRounds

/-!
# Choosing rows and refusing to close an openable batch

One seat per unit of normalized voting stake. The proposed runtime assigns a member a disjoint
range of these seats, checks every proof of its bundle, and counts the entire range once.
Agreement of verified threshold decodings is an explicit requirement on preprocessing,
row verification and reconstruction. It is not a theorem about those primitives here.

An honest holder of a verified threshold refuses a fresh close. Reproposing a close
requires an earlier close polka. More than f honest holders at each possible first
close prevent a close entirely. The progress result assumes that the new leader receives
the honest members' rows and certified locks, and its two voting phases are delivered.
It makes no assumption that all members saw the same rows.
-/
namespace PanZk.Pool.CompactBatchEnding.Rounds
set_option autoImplicit false

abbrev Bundle := List (Nat × Nat)

def verified (b : Batch) (xs : Bundle) : Prop :=
  b.threshold ≤ xs.length ∧ (xs.map Prod.fst).Nodup ∧
    ∀ i v, (i,v) ∈ xs → i ∈ b.seats ∧ b.verify i v

def DecodeAgreement (b : Batch) : Prop :=
  ∀ xs ys, verified b xs → verified b ys →
    ∀ o ∈ b.orders, b.decode xs o = b.decode ys o

theorem verified_dispositions_agree (b : Batch) (consistent : DecodeAgreement b)
    (xs ys : Bundle) (hx : verified b xs) (hy : verified b ys) :
    b.orders.map (classify b xs) = b.orders.map (classify b ys) := by
  apply List.map_congr_left
  intro o ho
  simp only [classify, consistent xs ys hx hy o ho]

theorem no_leader_subset_choice (b : Batch) (consistent : DecodeAgreement b)
    (p q : Proposal) (hp : verified b p.rows) (hq : verified b q.rows) :
    decideBatch b p = decideBatch b q := by
  simp only [decideBatch, ite_eq_right (Nat.not_lt.mpr hp.1), ite_eq_right (Nat.not_lt.mpr hq.1),
    verified_dispositions_agree b consistent p.rows q.rows hp hq]

-- Only rows for this lock can appear in a view. Persistence is an external requirement.
abbrev Views := Nat → Nat → Bundle

-- Duplicates, late invalid rows and irrelevant extras cannot revoke a quorum.
def hasThreshold (b : Batch) (xs : Bundle) : Prop :=
  ∃ ys : Bundle, ys ⊆ xs ∧ verified b ys

theorem keeps_threshold (b : Batch) (xs ys : Bundle) (more : xs ⊆ ys)
    (ready : hasThreshold b xs) : hasThreshold b ys := by
  obtain ⟨zs, sub, ok⟩ := ready
  exact ⟨zs, fun _ hx => more (sub hx), ok⟩

-- The reference names the earlier round whose authenticated prevotes the voter
-- received with the proposal. An unbacked number never suffices.
abbrev Proofs := Nat → Nat → Option Nat

def justifiedClose (b : Batch) (bad : Nat → Bool) (h : Journal) (r : Nat) (proof : Option Nat) :=
  ∃ k < r, proof = some k ∧ quorum b bad (h k).prevotes .closed

def Guarded (b : Batch) (bad : Nat → Bool) (h : Journal) (n : Nat)
    (seen : Views) (proofs : Proofs) : Prop :=
  ∀ r < n, ∀ i ∈ b.seats, bad i = false → hasThreshold b (seen r i) → ∀ p,
    ((h r).prevotes.logged i = some p ∨ (h r).commits.logged i = some p) →
      decideBatch b p = .closed → justifiedClose b bad h r (proofs r i)

variable {b : Batch} {bad : Nat → Bool} {h : Journal} {n r : Nat}
  {seen : Views} {proofs : Proofs} {expired : Nat → Prop}

theorem refuses_fresh_close (guarded : Guarded b bad h n seen proofs)
    (hr : r < n) (i : Nat) (seat : i ∈ b.seats) (honest : bad i = false)
    (ready : hasThreshold b (seen r i))
    (fresh : ¬ justifiedClose b bad h r (proofs r i)) :
    signed b bad (h r).prevotes .closed i = false ∧
    signed b bad (h r).commits .closed i = false := by
  have refuse := guarded r hr i seat honest ready
  constructor
  · cases e : signed b bad (h r).prevotes .closed i
    · rfl
    · obtain ⟨p,hp,eq⟩ := signed_is_logged honest e
      exact False.elim (fresh (refuse p (.inl hp) eq))
  · cases e : signed b bad (h r).commits .closed i
    · rfl
    · obtain ⟨p,hp,eq⟩ := signed_is_logged honest e
      exact False.elim (fresh (refuse p (.inr hp) eq))

private theorem disjoint_count (xs : List Nat) (a c : Nat → Bool)
    (disjoint : ∀ i ∈ xs, a i → c i = false) :
    (xs.filter a).length + (xs.filter c).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have small := ih fun j hj => disjoint j (List.mem_cons_of_mem _ hj)
    have here := disjoint i (by simp)
    cases ha : a i <;> cases hc : c i <;> simp [ha, hc] at here ⊢ <;> omega

def Blocking (b : Batch) (bad : Nat → Bool) (seen : Views) (r : Nat) : Prop :=
  ∃ holders : Nat → Bool, b.faults < (b.seats.filter holders).length ∧
    ∀ i ∈ b.seats, holders i → bad i = false ∧ hasThreshold b (seen r i)

theorem no_first_close_polka (guarded : Guarded b bad h n seen proofs)
    (evidence : ∀ k < n, Blocking b bad seen k) (hr : r < n) :
    ¬quorum b bad (h r).prevotes .closed := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro polka
    obtain ⟨holders,enough,ready⟩ := evidence r hr
    have bound := disjoint_count b.seats holders (signed b bad (h r).prevotes .closed) (by
      intro i seat holder
      obtain ⟨honest,rows⟩ := ready i seat holder
      have fresh : ¬justifiedClose b bad h r (proofs r i) := by
        rintro ⟨k,kr,_,old⟩
        exact ih k kr (Nat.lt_trans kr hr) old
      exact (refuses_fresh_close guarded hr i seat honest rows fresh).1)
    unfold quorum Batch.threshold at polka
    omega

theorem no_close_with_blocking_evidence (ok : Legal b bad expired h n)
    (few : (b.seats.filter bad).length ≤ b.faults)
    (guarded : Guarded b bad h n seen proofs) (evidence : ∀ k < n, Blocking b bad seen k)
    (hr : r < n) : ¬quorum b bad (h r).commits .closed :=
  fun cert => no_first_close_polka guarded evidence hr (receipt_has_polka ok few hr cert)

theorem opened_receipt_agrees_with_local_rows (ok : Legal b bad expired h n)
    (consistent : DecodeAgreement b)
    (few : (b.seats.filter bad).length ≤ b.faults) (hr : r < n)
    {x : Outcome} (receipt : quorum b bad (h r).commits x) (opened : x ≠ .closed)
    (localRows : Proposal) (good : verified b localRows.rows) :
    x = decideBatch b localRows := by
  obtain ⟨i,seat,sig,_,honest⟩ := honest_intersection b _ _ bad receipt receipt few
  obtain ⟨p,hp,rfl⟩ := signed_is_logged honest sig
  rcases (ok.commit r hr i seat honest p hp).1.2 with ⟨empty,_⟩ | ready
  · have pos : 0 < b.threshold := by
      have := b.bound
      unfold Batch.threshold
      omega
    exact False.elim (opened (by simp [decideBatch, empty, pos]))
  · exact no_leader_subset_choice b consistent p localRows ready good

structure Reports where
  rows : Bundle
  lock : Nat → Option (Nat × Proposal)

-- The leader checks every reported lock against the earlier polka, even when
-- the reporter is dishonest. Honest members send their latest lock and rows.
structure Received (b : Batch) (bad : Nat → Bool) (expired : Nat → Prop)
    (h : Journal) (n : Nat) (seen : Views) (reports : Reports) : Prop where
  rows : ∀ i ∈ b.seats, bad i = false → seen n i ⊆ reports.rows
  covers : ∀ i ∈ b.seats, bad i = false → ∀ k < n, ∀ p, (h k).commits.logged i = some p →
    ∃ s q, reports.lock i = some (s,q) ∧ k ≤ s
  certified : ∀ i ∈ b.seats, ∀ k p, reports.lock i = some (k,p) →
    k < n ∧ admissible b expired k p ∧ quorum b bad (h k).prevotes (decideBatch b p)

def reported (b : Batch) (reports : Reports) (k : Nat) : Prop :=
  ∃ i ∈ b.seats, ∃ p, reports.lock i = some (k,p)

-- With no reported lock the leader tries all supplied rows before timing out.
theorem choose_reported (ok : Legal b bad expired h n)
    (few : (b.seats.filter bad).length ≤ b.faults)
    {reports : Reports} (got : Received b bad expired h n seen reports)
    (monotone : ∀ k < n, expired k → expired n)
    (available : hasThreshold b reports.rows ∨ expired n) :
    ∃ p proof, admissible b expired n p ∧
      (∀ i ∈ b.seats, bad i = false → permits b bad h i n (decideBatch b p)) ∧
      (∀ i ∈ b.seats, bad i = false → hasThreshold b (seen n i) →
        decideBatch b p = .closed → justifiedClose b bad h n proof) := by
  rcases latest (reported b reports) n with noneYet | ⟨k,kn,⟨i,seat,p,hp⟩,top⟩
  · have openChoice : ∀ x, ∀ i ∈ b.seats, bad i = false → permits b bad h i n x := by
      intro x i seat honest k kn p hp
      obtain ⟨s,q,hq,_⟩ := got.covers i seat honest k kn p hp
      exact False.elim (noneYet s (got.certified i seat s q hq).1 ⟨i,seat,q,hq⟩)
    by_cases ready : hasThreshold b reports.rows
    · obtain ⟨xs,_,verifiedRows⟩ := ready
      refine ⟨⟨b.lock,xs⟩, none, ⟨rfl, .inr verifiedRows⟩, openChoice _, ?_⟩
      intro i seat honest localReady closed
      simp [decideBatch, verifiedRows.1] at closed
    · refine ⟨⟨b.lock,[]⟩, none, ⟨rfl, .inl ⟨rfl, available.resolve_left ready⟩⟩, openChoice _, ?_⟩
      intro i seat honest localReady closed
      exact False.elim (ready (keeps_threshold b _ _ (got.rows i seat honest) localReady))
  obtain ⟨_,⟨locked,valid⟩,polka⟩ := got.certified i seat k p hp
  refine ⟨p, some k, ⟨locked, valid.imp_left (fun a => ⟨a.1, monotone k kn a.2⟩)⟩, ?_, ?_⟩
  · intro j sj honest r rn q hq
    obtain ⟨s,v,hv,rs⟩ := got.covers j sj honest r rn q hq
    have rk := Nat.le_trans rs (top s (got.certified j sj s v hv).1 ⟨j,sj,v,hv⟩)
    rcases Nat.eq_or_lt_of_le rk with eq | lt
    · subst r
      exact .inl (polka_unique few (ok.commit k kn j sj honest q hq).2 polka)
    · exact .inr ⟨k,lt,kn,polka⟩
  · intro j sj honest ready closed
    exact ⟨k,kn,rfl,closed ▸ polka⟩

def carry (proofs : Proofs) (n : Nat) (proof : Option Nat) : Proofs :=
  fun r i => if r = n then proof else proofs r i

theorem guarded_leader_finishes (ok : Legal b bad expired h n) (free : unusedFrom h n)
    (guarded : Guarded b bad h n seen proofs)
    (few : (b.seats.filter bad).length ≤ b.faults)
    {reports : Reports} (got : Received b bad expired h n seen reports)
    (monotone : ∀ k < n, expired k → expired n)
    (available : hasThreshold b reports.rows ∨ expired n) :
    ∃ p proof, Completed b bad expired h n p ∧
      Guarded b bad (advance h n bad p) (n+1) seen (carry proofs n proof) := by
  obtain ⟨p,proof,good,perm,withEvidence⟩ := choose_reported ok few got monotone available
  refine ⟨p, proof, complete_permitted ok free few good perm, ?_⟩
  intro r hr i seat honest ready q ballot closed
  by_cases eq : r = n
  · subst r
    have same : p = q := by simpa [advance, delivered, honest] using ballot
    subst q
    obtain ⟨k,kn,cert,votes⟩ := withEvidence i seat honest ready closed
    exact ⟨k,kn,by simpa [carry] using cert, by simpa [advance, Nat.ne_of_lt kn] using votes⟩
  · simp only [advance, ite_eq_right eq] at ballot
    obtain ⟨k,kr,cert,votes⟩ := guarded r (by omega) i seat honest ready q ballot closed
    exact ⟨k,kr,by simpa [carry,eq] using cert, by simpa [advance, show k ≠ n by omega] using votes⟩

private def unstable : Batch :=
  ⟨⟨2,5,7⟩, [⟨1,[5],4⟩], [0,1,2,3], 1, by decide, by decide, 2,
   fun i r => i == r, fun xs _ => if xs.contains (0,0) then some 10 else none, id⟩

private theorem verified_example (xs : Bundle) (count : 3 ≤ xs.length)
    (unique : (xs.map Prod.fst).Nodup)
    (ok : ∀ p ∈ xs, p.1 ∈ [0,1,2,3] ∧ p.1 = p.2) : verified unstable xs := by
  refine ⟨count, unique, ?_⟩
  intro i v mem
  obtain ⟨seat,eq⟩ := ok (i,v) mem
  exact ⟨seat, beq_iff_eq.mpr eq⟩

#tooth unstable_decoder_fails_the_requirement : ¬DecodeAgreement unstable := by
  intro consistent
  have a : verified unstable [(0,0),(1,1),(2,2)] :=
    verified_example _ (by decide) (by decide) (by decide)
  have c : verified unstable [(1,1),(2,2),(3,3)] :=
    verified_example _ (by decide) (by decide) (by decide)
  have eq := consistent _ _ a c ⟨1,[5],4⟩ (by decide)
  change (some 10 : Option Nat) = none at eq
  contradiction

#tooth verified_rows_alone_do_not_force_identical_decoding :
    decideBatch unstable ⟨unstable.lock, [(0,0),(1,1),(2,2)]⟩ ≠
    decideBatch unstable ⟨unstable.lock, [(1,1),(2,2),(3,3)]⟩ := by decide

#tooth two_refusals_block_a_four_seat_close :
    let ballots : Ballots := ⟨fun i => if i < 2 then none else some ⟨unstable.lock,[]⟩, fun _ _ => true⟩
    (unstable.seats.filter (signed unstable (· == 3) ballots .closed)).length < unstable.threshold := by decide

#tooth one_refusal_still_allows_a_four_seat_close :
    let ballots : Ballots := ⟨fun i => if i = 0 then none else some ⟨unstable.lock,[]⟩, fun _ _ => true⟩
    (unstable.seats.filter (signed unstable (· == 3) ballots .closed)).length = unstable.threshold := by decide

-- Four seats. D (3) signs a round-1 close prevote, then disappears. A (0)
-- precommits the close, B (1) only prevotes it. C (2) has a full opening.
private def badD : Nat → Bool := (· == 3)
private def shut : Proposal := ⟨unstable.lock, []⟩
private def opened : Proposal := ⟨unstable.lock, [(0,0),(1,1),(2,2)]⟩
private def ab (d : Bool) : Ballots :=
  ⟨fun i => if i < 2 then some shut else none, fun _ o => d && o == .closed⟩
private def splitLog : Journal :=
  fun r => if r = 1 then ⟨ab true, ⟨fun i => if i = 0 then some shut else none, fun _ _ => false⟩⟩
    else ⟨emptyBallots,emptyBallots⟩

#tooth split_after_partial_close :
    quorum unstable badD (splitLog 1).prevotes .closed ∧
    ¬ quorum unstable badD (splitLog 1).commits .closed ∧
    hasThreshold unstable opened.rows ∧
    ¬ permits unstable badD splitLog 0 2 (decideBatch unstable opened) ∧
    ¬ quorum unstable badD (ab false) .closed ∧
    justifiedClose unstable badD splitLog 2 (some 1) ∧
    quorum unstable badD (advance splitLog 2 badD shut 2).commits .closed := by
  have polka : quorum unstable badD (splitLog 1).prevotes .closed := by unfold quorum; decide
  refine ⟨polka, ?_, ?_, ?_, ?_, ⟨1,by decide,rfl,polka⟩, ?_⟩
  · unfold quorum
    decide
  · exact ⟨opened.rows, fun _ hx => hx, verified_example _ (by decide) (by decide) (by decide)⟩
  · intro allowed
    rcases allowed 1 (by decide) shut rfl with eq | ⟨k,lt,gt,_⟩
    · exact (by decide : decideBatch unstable shut ≠ decideBatch unstable opened) eq
    · omega
  · unfold quorum
    decide
  · unfold quorum
    decide

end PanZk.Pool.CompactBatchEnding.Rounds

#assert_std_axioms
  PanZk.Pool.CompactBatchEnding.Rounds.verified_dispositions_agree
  PanZk.Pool.CompactBatchEnding.Rounds.no_leader_subset_choice
  PanZk.Pool.CompactBatchEnding.Rounds.refuses_fresh_close
  PanZk.Pool.CompactBatchEnding.Rounds.no_close_with_blocking_evidence
  PanZk.Pool.CompactBatchEnding.Rounds.opened_receipt_agrees_with_local_rows
  PanZk.Pool.CompactBatchEnding.Rounds.guarded_leader_finishes
  PanZk.Pool.CompactBatchEnding.Rounds.verified_rows_alone_do_not_force_identical_decoding
  PanZk.Pool.CompactBatchEnding.Rounds.two_refusals_block_a_four_seat_close
  PanZk.Pool.CompactBatchEnding.Rounds.keeps_threshold
  PanZk.Pool.CompactBatchEnding.Rounds.unstable_decoder_fails_the_requirement
  PanZk.Pool.CompactBatchEnding.Rounds.one_refusal_still_allows_a_four_seat_close
  PanZk.Pool.CompactBatchEnding.Rounds.no_first_close_polka
  PanZk.Pool.CompactBatchEnding.Rounds.choose_reported
  PanZk.Pool.CompactBatchEnding.Rounds.split_after_partial_close
