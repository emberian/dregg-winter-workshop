-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.CompactBatchEnding

/-!
# Durable ballots for one locked batch across leader changes

The input at each round is the per-seat WAL after that round, with absent entries for
messages lost before persistence. A reboot keeps those entries. An honest virtual seat
has one prevote and one precommit slot per round. Dishonest seats can sign conflicting
values. A polka is a prevote quorum. Signing a precommit requires seeing the polka.
The history retains the polkas for proposing a locked value again.

The progress step assumes a fresh round, delivery to and from all honest seats and
access to their saved precommits and polkas. The leader has either a newly verified
threshold opening or permission to propose an empty bundle after a timeout. A prior
lock can supersede this fallback. No time bound or liveness during a partition follows.
-/
namespace PanZk.Pool.CompactBatchEnding.Rounds
set_option autoImplicit false

structure Ballots where
  logged : Nat → Option Proposal
  byzantine : Nat → Outcome → Bool

structure Turn where
  prevotes : Ballots
  commits : Ballots

abbrev Journal := Nat → Turn

def signed (b : Batch) (bad : Nat → Bool) (a : Ballots) (x : Outcome) (i : Nat) : Bool :=
  if bad i then a.byzantine i x else (a.logged i).map (decideBatch b) == some x

def quorum (b : Batch) (bad : Nat → Bool) (a : Ballots) (x : Outcome) : Prop :=
  b.threshold ≤ (b.seats.filter (signed b bad a x)).length

def admissible (b : Batch) (expired : Nat → Prop) (r : Nat) (p : Proposal) : Prop :=
  p.lock = b.lock ∧
  ((p.rows = [] ∧ expired r) ∨
    (b.threshold ≤ p.rows.length ∧ (p.rows.map Prod.fst).Nodup ∧
      ∀ i v, (i,v) ∈ p.rows → i ∈ b.seats ∧ b.verify i v))

-- An intervening polka for x justifies leaving a conflicting lock.
def permits (b : Batch) (bad : Nat → Bool) (h : Journal) (i r : Nat) (x : Outcome) : Prop :=
  ∀ s < r, ∀ p, (h s).commits.logged i = some p →
    decideBatch b p = x ∨ ∃ k, s < k ∧ k < r ∧ quorum b bad (h k).prevotes x

structure Legal (b : Batch) (bad : Nat → Bool) (expired : Nat → Prop)
    (h : Journal) (endRound : Nat) : Prop where
  prevote : ∀ r < endRound, ∀ i ∈ b.seats, bad i = false → ∀ p,
    (h r).prevotes.logged i = some p →
    admissible b expired r p ∧ permits b bad h i r (decideBatch b p)
  commit : ∀ r < endRound, ∀ i ∈ b.seats, bad i = false → ∀ p,
    (h r).commits.logged i = some p →
    admissible b expired r p ∧ quorum b bad (h r).prevotes (decideBatch b p)

variable {b : Batch} {bad : Nat → Bool} {expired : Nat → Prop} {h : Journal}
  {r s n : Nat} {x y : Outcome}

theorem signed_is_logged {a : Ballots} {i : Nat} (honest : bad i = false)
    (sig : signed b bad a x i) :
    ∃ p, a.logged i = some p ∧ decideBatch b p = x := by
  simpa [signed, honest, Option.map_eq_some_iff] using sig

theorem polka_unique (few : (b.seats.filter bad).length ≤ b.faults)
    {a : Ballots} (qx : quorum b bad a x) (qy : quorum b bad a y) : x = y := by
  obtain ⟨i,_,hx,hy,hi⟩ := honest_intersection b _ _ bad qx qy few
  obtain ⟨p,hp,rfl⟩ := signed_is_logged hi hx
  obtain ⟨q,hq,rfl⟩ := signed_is_logged hi hy
  rw [hp] at hq
  cases hq
  rfl

theorem receipt_has_polka (ok : Legal b bad expired h n)
    (few : (b.seats.filter bad).length ≤ b.faults)
    (hr : r < n) (cert : quorum b bad (h r).commits x) :
    quorum b bad (h r).prevotes x := by
  obtain ⟨i,seat,hx,_,hi⟩ := honest_intersection b _ _ bad cert cert few
  obtain ⟨p,hp,rfl⟩ := signed_is_logged hi hx
  exact (ok.commit r hr i seat hi p hp).2

theorem later_polka_agrees (ok : Legal b bad expired h n)
    (few : (b.seats.filter bad).length ≤ b.faults)
    (cert : quorum b bad (h r).commits x) (le : r ≤ s) (hs : s < n)
    (polka : quorum b bad (h s).prevotes y) : x = y := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · subst s
      exact polka_unique few (receipt_has_polka ok few hs cert) polka
    obtain ⟨i,seat,hx,hy,hi⟩ := honest_intersection b _ _ bad cert polka few
    obtain ⟨p,hp,rfl⟩ := signed_is_logged hi hx
    obtain ⟨q,hq,rfl⟩ := signed_is_logged hi hy
    rcases (ok.prevote s hs i seat hi q hq).2 r lt p hp with same | ⟨k,rk,ks,qk⟩
    · exact same
    · exact ih k ks (Nat.le_of_lt rk) (Nat.lt_trans ks hs) qk

theorem two_logged_receipts_agree (ok : Legal b bad expired h n)
    (few : (b.seats.filter bad).length ≤ b.faults)
    (hr : r < n) (hs : s < n)
    (cx : quorum b bad (h r).commits x) (cy : quorum b bad (h s).commits y) : x = y := by
  rcases Nat.le_total r s with le | le
  · exact later_polka_agrees ok few cx le hs (receipt_has_polka ok few hs cy)
  · exact (later_polka_agrees ok few cy le hr (receipt_has_polka ok few hr cx)).symm

theorem latest (P : Nat → Prop) (n : Nat) :
    (∀ k < n, ¬P k) ∨ ∃ r < n, P r ∧ ∀ k < n, P k → k ≤ r := by
  induction n with
  | zero => left; omega
  | succ n ih =>
    by_cases hn : P n
    · exact .inr ⟨n, by omega, hn, fun k hk _ => by omega⟩
    rcases ih with no | ⟨r,hr,p,top⟩
    · left
      intro k hk
      by_cases e : k = n
      · exact e.symm ▸ hn
      · exact no k (by omega)
    · right
      refine ⟨r, by omega, p, ?_⟩
      intro k hk hp
      exact top k (by by_cases e : k = n; subst k; contradiction; omega) hp

def hasLock (b : Batch) (bad : Nat → Bool) (h : Journal) (s : Nat) : Prop :=
  ∃ i ∈ b.seats, bad i = false ∧ ∃ p, (h s).commits.logged i = some p

theorem leader_can_choose (ok : Legal b bad expired h n)
    (few : (b.seats.filter bad).length ≤ b.faults)
    (monotone : ∀ r < n, expired r → expired n)
    (fresh : ∃ p, admissible b expired n p) :
    ∃ p, admissible b expired n p ∧
      ∀ i ∈ b.seats, bad i = false → permits b bad h i n (decideBatch b p) := by
  rcases latest (hasLock b bad h) n with no | ⟨r,hr,⟨i,seat,hi,p,hp⟩,top⟩
  · obtain ⟨p,good⟩ := fresh
    exact ⟨p, good, fun i seat hi s hs q hq => False.elim (no s hs ⟨i,seat,hi,q,hq⟩)⟩
  obtain ⟨⟨lock,good⟩,polka⟩ := ok.commit r hr i seat hi p hp
  refine ⟨p, ⟨lock, good.imp_left (fun a => ⟨a.1, monotone r hr a.2⟩)⟩, ?_⟩
  intro j seat' hj s hs q hq
  have le := top s hs ⟨j,seat',hj,q,hq⟩
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · subst s
    exact .inl (polka_unique few (ok.commit r hr j seat' hj q hq).2 polka)
  · exact .inr ⟨r,lt,hr,polka⟩

-- The complete delivery schedule needs no signature from a faulty member.
def delivered (bad : Nat → Bool) (p : Proposal) : Ballots :=
  ⟨fun i => if bad i then none else some p, fun _ _ => false⟩

def advance (h : Journal) (n : Nat) (bad : Nat → Bool) (p : Proposal) : Journal :=
  fun k => if k = n then ⟨delivered bad p, delivered bad p⟩ else h k

private theorem count_honest (xs : List Nat) (bad : Nat → Bool) :
    (xs.filter (fun i => !bad i)).length + (xs.filter bad).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih => cases e : bad i <;> simp [e] <;> omega

theorem delivered_quorum (few : (b.seats.filter bad).length ≤ b.faults) (p : Proposal) :
    quorum b bad (delivered bad p) (decideBatch b p) := by
  have eq : signed b bad (delivered bad p) (decideBatch b p) = fun i => !bad i := by
    funext i
    cases e : bad i <;> simp [signed, delivered, e]
  unfold quorum Batch.threshold
  rw [eq]
  have := count_honest b.seats bad
  omega

theorem extension_legal (ok : Legal b bad expired h n)
    (few : (b.seats.filter bad).length ≤ b.faults) {p : Proposal}
    (good : admissible b expired n p)
    (allowed : ∀ i ∈ b.seats, bad i = false → permits b bad h i n (decideBatch b p)) :
    Legal b bad expired (advance h n bad p) (n+1) := by
  have keep : ∀ k < n, advance h n bad p k = h k := by
    intro k hk
    simp [advance, Nat.ne_of_lt hk]
  constructor
  · intro r hr i seat hi q hq
    have info : admissible b expired r q ∧ permits b bad h i r (decideBatch b q) := by
      by_cases eq : r = n
      · subst r
        simp [advance, delivered, hi] at hq
        cases hq
        exact ⟨good, allowed i seat hi⟩
      · rw [keep r (by omega)] at hq
        exact ok.prevote r (by omega) i seat hi q hq
    refine ⟨info.1, ?_⟩
    intro s hs a ha
    rw [keep s (by omega)] at ha
    rcases info.2 s hs a ha with eq | ⟨k,sk,kr,votes⟩
    · exact .inl eq
    · exact .inr ⟨k,sk,kr, by rw [keep k (by omega)]; exact votes⟩
  · intro r hr i seat hi q hq
    by_cases eq : r = n
    · subst r
      simp [advance, delivered, hi] at hq
      cases hq
      exact ⟨good, by simpa [advance] using delivered_quorum few p⟩
    · rw [keep r (by omega)] at hq ⊢
      exact ok.commit r (by omega) i seat hi q hq

def emptyBallots : Ballots := ⟨fun _ => none, fun _ _ => false⟩

-- The leader must move above every durable vote, even one in a partial round.
def unusedFrom (h : Journal) (n : Nat) : Prop :=
  ∀ k, n ≤ k → h k = ⟨emptyBallots, emptyBallots⟩

def extendsLog (h h' : Journal) : Prop :=
  ∀ k i p, ((h k).prevotes.logged i = some p → (h' k).prevotes.logged i = some p) ∧
           ((h k).commits.logged i = some p → (h' k).commits.logged i = some p)

def prepare (h : Journal) (n : Nat) (bad : Nat → Bool) (p : Proposal) : Journal :=
  fun k => if k = n then ⟨delivered bad p, emptyBallots⟩ else h k

structure Completed (b : Batch) (bad : Nat → Bool) (expired : Nat → Prop)
    (h : Journal) (n : Nat) (p : Proposal) : Prop where
  kept : extendsLog h (prepare h n bad p)
  prepared : Legal b bad expired (prepare h n bad p) (n+1)
  polka : quorum b bad (prepare h n bad p n).prevotes (decideBatch b p)
  persisted : extendsLog (prepare h n bad p) (advance h n bad p)
  continued : Legal b bad expired (advance h n bad p) (n+1)
  next : unusedFrom (advance h n bad p) (n+1)
  receipt : quorum b bad (advance h n bad p n).commits (decideBatch b p)
  unique : ∀ k < n+1, ∀ z, quorum b bad (advance h n bad p k).commits z → z = decideBatch b p

theorem complete_permitted (ok : Legal b bad expired h n) (free : unusedFrom h n)
    (few : (b.seats.filter bad).length ≤ b.faults) {p : Proposal}
    (good : admissible b expired n p)
    (allowed : ∀ i ∈ b.seats, bad i = false → permits b bad h i n (decideBatch b p)) :
    Completed b bad expired h n p := by
  have extended := extension_legal ok few good allowed
  have cert : quorum b bad (advance h n bad p n).commits (decideBatch b p) := by
    simpa [advance] using delivered_quorum few p
  have old : ∀ k < n, prepare h n bad p k = h k := by
    intro k hk
    simp [prepare, Nat.ne_of_lt hk]
  refine ⟨?_, ?_, ?_, ?_, extended, ?_, cert,
    fun k hk _ q => two_logged_receipts_agree extended few hk (by omega) q cert⟩
  · intro k i a
    by_cases eq : k = n
    · subst k
      simp [free n (Nat.le_refl n), emptyBallots]
    · simp [prepare, eq]
  · constructor
    · intro r hr i seat hi q hq
      have info : admissible b expired r q ∧ permits b bad h i r (decideBatch b q) := by
        by_cases eq : r = n
        · subst r
          simp [prepare, delivered, hi] at hq
          cases hq
          exact ⟨good, allowed i seat hi⟩
        · rw [old r (by omega)] at hq
          exact ok.prevote r (by omega) i seat hi q hq
      refine ⟨info.1, ?_⟩
      intro s hs a ha
      rw [old s (by omega)] at ha
      rcases info.2 s hs a ha with eq | ⟨k,sk,kr,votes⟩
      · exact .inl eq
      · exact .inr ⟨k,sk,kr, by rw [old k (by omega)]; exact votes⟩
    · intro r hr i seat hi q hq
      by_cases eq : r = n
      · simp [prepare, eq, emptyBallots] at hq
      · rw [old r (by omega)] at hq ⊢
        exact ok.commit r (by omega) i seat hi q hq
  · simpa [prepare] using delivered_quorum few p
  · intro k i a
    by_cases eq : k = n <;> simp [eq, prepare, advance, emptyBallots]
  · intro k hk
    simpa [advance, show k ≠ n by omega] using free k (by omega)

theorem new_leader_finishes (ok : Legal b bad expired h n) (free : unusedFrom h n)
    (few : (b.seats.filter bad).length ≤ b.faults)
    (monotone : ∀ r < n, expired r → expired n)
    (fresh : ∃ p, admissible b expired n p) :
    ∃ p, Completed b bad expired h n p := by
  obtain ⟨p,good,allowed⟩ := leader_can_choose ok few monotone fresh
  exact ⟨p, complete_permitted ok free few good allowed⟩

theorem after_timeout (ok : Legal b bad expired h n) (free : unusedFrom h n)
    (few : (b.seats.filter bad).length ≤ b.faults) (elapsed : expired n) :
    ∃ p, Completed b bad expired h n p := by
  exact new_leader_finishes ok free few (fun _ _ _ => elapsed)
    ⟨⟨b.lock,[]⟩, rfl, .inl ⟨rfl, elapsed⟩⟩

private def sample : Batch :=
  ⟨⟨2,5,7⟩, [⟨1,[5],4⟩], [0,1,2,3], 1, by decide, by decide, 2,
   fun i r => i == r, fun _ _ => some 10, id⟩
private def paid : Proposal := ⟨sample.lock, [(0,0),(1,1),(2,2)]⟩
private def shut : Proposal := ⟨sample.lock, []⟩
private def equivocation : Ballots :=
  ⟨fun i => if i < 2 then some paid else some shut, fun _ _ => true⟩

#tooth one_faulty_signature_is_not_a_second_quorum :
    (sample.seats.filter (signed sample (· == 3) equivocation (decideBatch sample paid))).length = 3 ∧
    (sample.seats.filter (signed sample (· == 3) equivocation .closed)).length = 2 := by decide

private def lastRound : Journal :=
  fun k => if k = 0 then ⟨delivered (· == 3) paid, delivered (· == 3) paid⟩
    else ⟨emptyBallots, emptyBallots⟩

#tooth cannot_replace_durable_round : ¬unusedFrom lastRound 0 := by
  intro free
  have h := congrArg (fun t => t.commits.logged 0) (free 0 (Nat.le_refl 0))
  change (some paid : Option Proposal) = none at h
  contradiction

#tooth replacing_leader_keeps_historical_slot :
    (advance lastRound 1 (· == 3) paid 0).commits.logged 2 = some paid ∧
    (advance lastRound 1 (· == 3) paid 1).commits.logged 2 = some paid ∧
    (advance lastRound 1 (· == 3) paid 1).commits.logged 3 = none := by decide

#tooth no_immediate_switch_after_lock :
    ¬ permits sample (· == 3) lastRound 0 1 .closed := by
  intro h
  rcases h 0 (by decide) paid rfl with wrong | ⟨k,hk,kn,_⟩
  · exact (by decide : decideBatch sample paid ≠ .closed) wrong
  · omega

end PanZk.Pool.CompactBatchEnding.Rounds

#assert_std_axioms
  PanZk.Pool.CompactBatchEnding.Rounds.two_logged_receipts_agree
  PanZk.Pool.CompactBatchEnding.Rounds.leader_can_choose
  PanZk.Pool.CompactBatchEnding.Rounds.new_leader_finishes
  PanZk.Pool.CompactBatchEnding.Rounds.after_timeout
  PanZk.Pool.CompactBatchEnding.Rounds.one_faulty_signature_is_not_a_second_quorum
  PanZk.Pool.CompactBatchEnding.Rounds.replacing_leader_keeps_historical_slot
  PanZk.Pool.CompactBatchEnding.Rounds.no_immediate_switch_after_lock
  PanZk.Pool.CompactBatchEnding.Rounds.cannot_replace_durable_round
