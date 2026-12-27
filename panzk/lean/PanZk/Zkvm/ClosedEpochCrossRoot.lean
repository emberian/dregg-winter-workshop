-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CrossInstanceAtomicCommit
import PanZk.Zkvm.SolanaSquaredL2

/-!
# Stakers who are gone, deadlines of other steps, and ledgers under several roots

What `CrossInstanceAtomicCommit` needs of an arbiter is `Arbiter.Sound`: a table that is reached certifies one statement a number, whenever it signs. Stakers who
have left have nothing at stake, so somebody may have all their keys one day and certify another past.

**A term that is closed for ever** (`Voters`). A staker signs a term's statements with keys of that term, and the one that ends it at a place of its own,
`handover`, for which it has a key apart. It loses all keys of the term, writes that down, and only then lets that signature go.

* `handover_requires_dedicated_position_and_erasure`: a handover signed by stake `q`, while no more than `κ + q - total - 1` was corrupt, leaves no certificate
  of stake `κ` for ever that has no signer who signed it before the handover and on the rules. So whoever has all the keys that are left certifies nothing that was not certified already
  (`a_retired_table_cannot_fork`).
* `closed_epochs_are_sound`: an arbiter whose every table is at most a third corrupt until its term is handed over is sound, all of its tables corrupt afterwards.
* `tooth_a_handover_at_an_ordinary_position`: with the last statement signed as any other, all rules kept, the table certifies a second past.

**A deadline is of one step** (`wrongHeight_anti_framing`). An outcome on the wrong side of a deadline convicts by the deadline of the step that it names alone
(Rust `audit::judge`). `tooth_a_deadline_of_another_step`: by any other an honest arbiter is convicted.

**Ledgers under several roots** (`stitch_conservation_across_privateL3_and_venue`). A step has an account in each of its ledgers: a private child's, a venue's, whichever kernel's under
whichever root. All that pay do it by one outcome, a commit only when everybody's was there, and in each ledger every asset is what it was but for what its vault gained. Nothing goes
from one root to another: what changes hands in a ledger was in that ledger.

The ledger result checks paired Take transfers and relies on the lane verifier's soundness (`Cell.Honors`).
Key erasure by the staker's program remains a hypothesis (`Voters.erases`).
-/

namespace PanZk.Zkvm.ClosedEpochCrossRoot

open PanZk.Zkvm.Samasika.Finality
open PanZk.Zkvm.ArbiterPanel
open PanZk.Zkvm.CrossInstanceAtomicCommit

set_option autoImplicit false

variable {ι α : Type}

/-! ## Keys of a term -/

/-- Where a staker signs: once at each number of a term, and once at its end. -/
inductive Position where
  | number (n : Nat)
  | handover
  deriving DecidableEq, Repr

/-- The position at which a statement counts, and no other. -/
def position (A : Arbiter ι α) : Statement α → Position
  | [] => .number 0
  | b :: k => if A.ends b k then .handover else .number (k.length + 1)

/-- What an arbiter's stakers have signed, by the time, and who had been corrupted by then. -/
structure Voters (A : Arbiter ι α) where
  /-- By the time `t` staker `i` had signed `x` with its keys of the term `e`, at the position `p`. -/
  sent : Nat → ι → Nat → Position → Statement α → Prop
  bad : Nat → ι → Bool
  later : ∀ {t t' i e p x}, t ≤ t' → sent t i e p x → sent t' i e p x
  /-- A signature counts under the key of its term and position alone. -/
  checked : ∀ i b k, A.net.signs i (b :: k) → ∃ t, sent t i (A.term k) (position A (b :: k)) (b :: k)
  /-- Who is on the rules when it signs a handover has lost every key of the term by then. -/
  erases : ∀ {t i e x}, bad t i = false → sent t i e .handover x → ∀ {t' p y}, sent t' i e p y → sent t i e p y
  /-- Between them the stakers on the rules sign one statement a number (`CertifiedGrowth.stakers_sign_one_statement`). -/
  one : ∀ {t t' i j e e' p p' x y}, bad t i = false → bad t' j = false → sent t i e p x → sent t' j e' p' y → x.length = y.length → x = y
  writes : ∀ {t i e p b k}, bad t i = false → sent t i e p (b :: k) → Writes A.law (A.book k) (A.book (b :: k))
  timely : ∀ {t i e p b k q r}, bad t i = false → sent t i e p (b :: k) → A.book k q = none → A.book (b :: k) q = some r → A.inTime (b :: k) q r

variable {A : Arbiter ι α}

/-- **A handover at its own position, with the keys lost before it, closes a term for ever.** `closing`: stake `q` handed over by the time `t₀`. `few`: of the table at most
`κ + q - total - 1` was corrupt then. Whatever stake `κ` ever certifies in that term, at whatever position and time, one of its signers had signed by `t₀`, on the rules. -/
theorem handover_requires_dedicated_position_and_erasure (V : Voters A) {T : Table ι} {e t₀ q κ : Nat} {h₀ : Statement α} {a₀ : ι → Bool}
    (closing : ∀ i ∈ T.voters, a₀ i = true → V.sent t₀ i e .handover h₀) (handed : q ≤ T.signed a₀) (few : T.signed (V.bad t₀) + T.total + 1 ≤ κ + q)
    {p : Position} {x : Statement α} {a : ι → Bool} (cert : ∀ i ∈ T.voters, a i = true → ∃ t, V.sent t i e p x) (enough : κ ≤ T.signed a) :
    ∃ i ∈ T.voters, a i = true ∧ V.bad t₀ i = false ∧ V.sent t₀ i e p x := by
  have u := weight_and_or T.stake T.voters a₀ a
  have v := Nat.le_trans (weight_le_all T.stake T.voters fun i => a₀ i || a i) T.total_ge
  have w := weight_split T.stake T.voters (fun i => a₀ i && a i) (V.bad t₀)
  unfold Table.signed at *
  obtain ⟨i, hi, x⟩ := exists_of_weight_pos (stake := T.stake) (l := T.voters) (s := fun i => (a₀ i && a i) && !V.bad t₀ i) (by omega)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at x
  obtain ⟨t, s⟩ := cert i hi x.1.2
  exact ⟨i, hi, x.1.2, x.2, V.erases x.2 (closing i hi x.1.1) s⟩

/-- **So no table that is gone certifies another past**: two certificates of its term of one number are of one statement, and one of the handover's number is the handover. -/
theorem a_retired_table_cannot_fork (V : Voters A) {T : Table ι} {e t₀ q κ : Nat} {h₀ : Statement α} {a₀ : ι → Bool}
    (closing : ∀ i ∈ T.voters, a₀ i = true → V.sent t₀ i e .handover h₀) (handed : q ≤ T.signed a₀) (few : T.signed (V.bad t₀) + T.total + 1 ≤ κ + q)
    {p p' : Position} {x y : Statement α} {a a' : ι → Bool} (cx : ∀ i ∈ T.voters, a i = true → ∃ t, V.sent t i e p x) (kx : κ ≤ T.signed a)
    (cy : ∀ i ∈ T.voters, a' i = true → ∃ t, V.sent t i e p' y) (ky : κ ≤ T.signed a') (len : x.length = y.length) : x = y := by
  obtain ⟨i, _, _, bi, si⟩ := handover_requires_dedicated_position_and_erasure V closing handed few cx kx
  obtain ⟨j, _, _, bj, sj⟩ := handover_requires_dedicated_position_and_erasure V closing handed few cy ky
  exact V.one bi bj si sj len

/-- The table after `g` is at most a third corrupt for as long as it certifies: always, or up to the time when a quorum handed over. -/
def Voters.Held (V : Voters A) (g : Statement α) : Prop :=
  (∀ t, (A.net.table g).Third (V.bad t)) ∨ ∃ t₀ a₀ h₀, (∀ i ∈ (A.net.table g).voters, a₀ i = true → V.sent t₀ i (A.term g) .handover h₀) ∧
    (A.net.table g).Quorum a₀ ∧ (A.net.table g).Third (V.bad t₀)

/-- What finitely many signed they had all signed at some time. -/
theorem Voters.by_then (V : Voters A) {e : Nat} {p : Position} {x : Statement α} {a : ι → Bool} : ∀ (l : List ι), (∀ i ∈ l, a i = true → ∃ t, V.sent t i e p x) →
    ∃ t, ∀ i ∈ l, a i = true → V.sent t i e p x
  | [], _ => ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | i :: l, h => by
    obtain ⟨t, ht⟩ := V.by_then l fun j hj => h j (List.mem_cons_of_mem _ hj)
    by_cases ai : a i = true
    · obtain ⟨t', ht'⟩ := h i List.mem_cons_self ai
      refine ⟨max t t', fun j hj aj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact V.later (Nat.le_max_right _ _) ht'
      · exact V.later (Nat.le_max_left _ _) (ht j hj aj)
    · refine ⟨t, fun j hj aj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact absurd aj ai
      · exact ht j hj aj

/-- Whatever a held table certifies, a staker signed it while on the rules. -/
theorem Voters.Held.signer {V : Voters A} {g x : Statement α} (held : V.Held g) (c : A.ByTable g x) : ∃ i t p, V.bad t i = false ∧ V.sent t i (A.term g) p x := by
  obtain ⟨b, k, a, rfl, term, ha, qa⟩ := c
  have sent : ∀ i ∈ (A.net.table g).voters, a i = true → ∃ t, V.sent t i (A.term g) (position A (b :: k)) (b :: k) := fun i hi ai => term ▸ V.checked i b k (ha i hi ai)
  rcases held with third | ⟨t₀, a₀, h₀, closing, q₀, third⟩
  · obtain ⟨t, ht⟩ := V.by_then _ sent
    obtain ⟨i, hi, ai, oi⟩ := (A.net.table g).quorum_has (third t).twoThirds qa
    exact ⟨i, t, _, oi, ht i hi ai⟩
  · obtain ⟨i, _, _, bi, si⟩ := handover_requires_dedicated_position_and_erasure V (q := 2 * (A.net.table g).total / 3 + 1) (κ := 2 * (A.net.table g).total / 3 + 1)
      closing (by unfold Table.Quorum at q₀; omega) (by unfold Table.Third at third; omega) sent (by unfold Table.Quorum at qa; omega)
    exact ⟨i, t₀, _, bi, si⟩

/-- **An arbiter that hands over so is sound for good**, whoever has the keys of its old stakers later. So the panel's theorems hold of it. -/
theorem closed_epochs_are_sound (V : Voters A) (held : ∀ g, A.Line g → V.Held g) : A.Sound where
  one g l x y cx cy len := by
    obtain ⟨i, t, p, bi, si⟩ := (held g l).signer cx
    obtain ⟨j, t', p', bj, sj⟩ := (held g l).signer cy
    exact V.one bi bj si sj len
  writes g l b k c := by
    obtain ⟨i, t, p, bi, si⟩ := (held g l).signer c
    exact V.writes bi si
  timely g l b k q r c free is := by
    obtain ⟨i, t, p, bi, si⟩ := (held g l).signer c
    exact V.timely bi si free is

/-- **A handover that is signed like any other statement closes nothing.** Four stakers, all on the rules at the time `0`, when they end the term; they would lose their keys
for a signature at `handover`, and nobody asked for one there. At the time `1` somebody has all their keys, and certifies another statement of that number. -/
#tooth tooth_a_handover_at_an_ordinary_position : ∃ (sent : Nat → Nat → Nat → Position → Statement Nat → Prop) (bad : Nat → Nat → Bool) (h₀ x : Statement Nat),
    (∀ t i e y, bad t i = false → sent t i e .handover y → ∀ t' p z, sent t' i e p z → sent t i e p z) ∧
    (∀ t t' i j e e' p p' y z, bad t i = false → bad t' j = false → sent t i e p y → sent t' j e' p' z → y = z) ∧
    toyTable.Third (bad 0) ∧ (∀ i ∈ toyTable.voters, sent 0 i 0 (.number 2) h₀) ∧ (∀ i ∈ toyTable.voters, sent 1 i 0 (.number 2) x) ∧ x.length = h₀.length ∧ x ≠ h₀ := by
  refine ⟨fun t _ _ p y => p = .number 2 ∧ (y = [[2, 1], [1]] ∨ (t = 1 ∧ y = [[3, 1], [1]])), fun t _ => decide (t = 1), [[2, 1], [1]], [[3, 1], [1]],
    fun _ _ _ _ _ h => by simp at h, ?_, by decide, fun _ _ => ⟨rfl, .inl rfl⟩, fun _ _ => ⟨rfl, .inr ⟨rfl, rfl⟩⟩, rfl, by decide⟩
  rintro t t' i j e e' p p' y z b b' ⟨_, y₁ | ⟨rfl, _⟩⟩ ⟨_, z₁ | ⟨rfl, _⟩⟩
  · exact y₁.trans z₁.symm
  · simp at b'
  · simp at b
  · simp at b

/-! ### A term that was handed over -/

namespace Toy

open CrossInstanceAtomicCommit.Toy (one written by_the_law)

/-- The statement that ends the first term. -/
def last : Statement Nat := [[2, 1], [1]]

/-- The stakes of the second term are others'. -/
def others : Table Nat := ⟨[4, 5, 6, 7], fun _ => 1, 4, by decide, by decide⟩

/-- Three stakers of the first term sign its end. The fourth was away, and one day signs whatever it is asked to. -/
def arb : Arbiter Nat Nat where
  net := { table := fun g => if g.length ≤ 1 then toyTable else others, signs := fun i h => (i < 3 ∧ h = last) ∨ i = 3 }
  base := [[1]]
  book h := if h.length ≤ 1 then fun _ => none else written
  law := Law one True (fun _ _ _ => False) 0
  term h := if h.length ≤ 1 then 0 else 1
  inTime _ _ r := r.slot < 10

/-- From the time `1` on everybody of the first term is corrupt. -/
def voters : Voters arb where
  sent t i e p x := (i < 3 ∧ e = 0 ∧ p = .handover ∧ x = last) ∨ (i = 3 ∧ 1 ≤ t)
  bad t i := decide (1 ≤ t ∧ i < 4)
  later le h := h.imp id fun ⟨a, b⟩ => ⟨a, Nat.le_trans b le⟩
  checked i b k h := by
    rcases h with ⟨lt, e⟩ | e
    · exact ⟨0, .inl ⟨lt, by cases e; rfl, by cases e; rfl, e⟩⟩
    · exact ⟨1, .inr ⟨e, Nat.le_refl 1⟩⟩
  erases b h _ _ _ h' := by
    simp only [decide_eq_false_iff_not] at b
    rcases h' with h' | ⟨e, _⟩
    · exact .inl h'
    · rcases h with ⟨lt, _⟩ | ⟨_, le⟩
      · omega
      · exact absurd ⟨le, by omega⟩ b
  one b b' h h' _ := by
    simp only [decide_eq_false_iff_not] at b b'
    rcases h with ⟨_, _, _, e⟩ | ⟨_, le⟩
    · rcases h' with ⟨_, _, _, e'⟩ | ⟨_, le⟩
      · exact e.trans e'.symm
      · exact absurd ⟨le, by omega⟩ b'
    · exact absurd ⟨le, by omega⟩ b
  writes b h := by
    simp only [decide_eq_false_iff_not] at b
    rcases h with ⟨_, _, _, e⟩ | ⟨_, le⟩
    · cases e; exact by_the_law
    · exact absurd ⟨le, by omega⟩ b
  timely b h _ is := by
    simp only [decide_eq_false_iff_not] at b
    rcases h with ⟨_, _, _, e⟩ | ⟨_, le⟩
    · cases e
      change written _ = some _ at is
      show _ < 10
      rcases Book.set_cases is with ⟨_, rfl⟩ | ⟨_, is⟩
      · decide
      · rcases Book.set_cases is with ⟨_, rfl⟩ | ⟨_, is⟩
        · decide
        · simp at is
    · exact absurd ⟨le, by omega⟩ b

/-- **The hypotheses are met, with a whole table corrupt**, which is no arbiter that is safe in the old sense. -/
theorem sound : arb.Sound ∧ ¬ ∀ t, toyTable.Third (voters.bad t) := by
  refine ⟨closed_epochs_are_sound voters fun g _ => ?_, fun h => absurd (h 1) (by decide)⟩
  by_cases short : g.length ≤ 1
  · refine .inr ⟨0, fun i => decide (i < 3), last, fun i _ hi => .inl ⟨by simpa using hi, by simp [arb, short], rfl, rfl⟩, ?_, ?_⟩
    · simp only [arb, short, ite_true]; decide
    · simp only [arb, short, ite_true]; decide
  · refine .inl fun t => ?_
    have none_ : others.signed (voters.bad t) = 0 := by
      unfold Table.signed
      rw [weight_congr (b := fun _ => false) _ fun i hi => ?_, weight_none]
      have : 4 ≤ i := by simp only [others, List.mem_cons, List.not_mem_nil, or_false] at hi; omega
      simp only [voters, decide_eq_false_iff_not]; omega
    simp only [arb, short, ite_false]
    unfold Table.Third
    rw [none_]; exact Nat.zero_le _

end Toy

/-! ## A deadline is of one step -/

/-- An arbiter prepares a commit before the deadline, and leaves the first view from it on. -/
def OnTime (deadline : Nat) : Place → Record → Prop
  | .prepare 0, r => r.slot < deadline
  | .enter 1, r => deadline ≤ r.slot
  | _, _ => True

/-- When an entry convicts by its time (Rust `audit::Fault::Late`). `lane`: the step that is judged, and the arbiter's deadline in it. `step`: the one that the entry is of. -/
def LateVerdict {σ : Type} (lane : σ × Nat) (step : σ) (p : Place) (r : Record) : Prop := step = lane.1 ∧ ¬ OnTime lane.2 p r

/-- **Nobody is framed by the deadline of another step.** An arbiter that kept each step's own deadline is convicted by none of its entries, in whichever step it is judged. -/
theorem wrongHeight_anti_framing {σ : Type} {deadline : σ → Nat} {wrote : σ → Place → Record → Prop} (honest : ∀ x p r, wrote x p r → OnTime (deadline x) p r)
    (judged : σ) {step : σ} {p : Place} {r : Record} (w : wrote step p r) : ¬ LateVerdict (judged, deadline judged) step p r := fun ⟨e, late⟩ => by
  have e : step = judged := e
  subst e
  exact late (honest _ p r w)

/-- Without the name an honest commit in one step convicts in another. -/
#tooth tooth_a_deadline_of_another_step : ∃ (deadline : Bool → Nat) (wrote : Bool → Place → Record → Prop) (r : Record),
    (∀ x p r, wrote x p r → OnTime (deadline x) p r) ∧ wrote true (.prepare 0) r ∧ ¬ OnTime (deadline false) (.prepare 0) r :=
  ⟨fun x => if x then 100 else 10, fun x p r => x = true ∧ p = .prepare 0 ∧ r.slot = 12, ⟨.vote .commit, 12⟩, by
    rintro _ _ r ⟨rfl, rfl, e⟩; simp [OnTime, e], ⟨rfl, rfl, rfl⟩, by simp [OnTime]⟩

/-! ## Ledgers under several roots -/

open PanZk.Zkvm.SolanaSquared (Config Backend L2State Action Asset supply net applyAll solanaSquared_zero_inflation
  Key Leg Exec Evidence VkAccount ofDeltas get get_put legCfg_some legAllCfg exec exec_clears clear_some
  writeAll flow amounts balanced_net net_append net_adjust)
/-- A step is the 32-byte root of its agreement. Each ledger separately names its
local transaction with a 50-byte digest. -/
abbrev StepId := BitVec 256
abbrev TxId := PanZk.Zkvm.SolanaSquared.Digest

/-- The account a party locks and where its asset must go under either outcome.
The terms are supplied independently of the ledger's trace. -/
structure Terms where
  escrow : Key
  payer : Key
  payee : Key
  asset : Asset
  amount : Nat
  positive : 0 < amount
  separate : escrow ≠ payer ∧ escrow ≠ payee

def Terms.toKey (t : Terms) : Outcome → Key
  | .commit => t.payee
  | .fail => t.payer

theorem Terms.distinct (t : Terms) (o : Outcome) : t.escrow ≠ t.toKey o := by
  cases o
  · exact t.separate.2
  · exact t.separate.1

/-- The batch on a ledger, and its decoder for the step, party number and
decision in a Take proof. No outcome label is attached to the ledger. -/
structure Cell where
  Proof : Type
  cfg : Config
  verifiers : Backend Proof
  before : L2State
  after : L2State
  did : List (Action Proof)
  ran : applyAll cfg verifiers before did = some after
  party : Nat
  readTake : Proof → Option (StepId × Nat × Outcome)

/-- A direct transfer between two verifier accounts, as in the swap's Take.
The surrounding batch may contain arbitrary other actions. -/
def transfer {B : Type} (tx : TxId) (ev : Evidence B) (d r : Leg B) : Exec B :=
  ⟨tx, [], ev, [d, r], [], 0⟩

/-- The proof names the common step and this party. Each ledger has its own transaction.
A commit debits the agreed amount. A refund may return less, including zero. -/
def Cell.Receipt (c : Cell) (step : StepId) (t : Terms) (o : Outcome) : Prop :=
  ∃ tx ev d r, Action.exec (transfer tx ev d r) ∈ c.did ∧
    c.readTake d.proof = some (step, c.party, o) ∧ d.key = t.escrow ∧ r.key = t.toKey o ∧
    (∀ z ∈ d.deltas, z.asset ≠ t.asset → z.delta.toInt = 0) ∧
    net (ofDeltas d.deltas) t.asset ≤ 0 ∧
    (o = .commit → net (ofDeltas d.deltas) t.asset = -(t.amount : Int))

/-- The verifier checks the escrow leg against the local transaction, with the
agreement and party read from that leg's proof. -/
def Cell.Honors (c : Cell) (step : StepId) (t : Terms) (P : Panel) (h : Heard) (all : Prop) : Prop :=
  ∀ (v : VkAccount) tx slot (d : Leg c.Proof) o, d.key = t.escrow →
    c.readTake d.proof = some (step, c.party, o) →
    c.verifiers.leg v.vk (v.states tx slot d) d.proof = true →
    Decided P h o ∧ (o = .commit → all)

/-- Verifying enough distinct signed accept votes in a single view suffices.
Panel safety establishes the lock condition on commit. -/
theorem Cell.honors_of_words {c : Cell} {step : StepId} {t : Terms} {P : Panel}
    {all passes : Prop} {arb : Nat → Arbiter ι α} {off : Nat → Bool}
    (E : Enlisted P all passes arb off)
    (votes : ∀ (v : VkAccount) tx slot (d : Leg c.Proof) o, d.key = t.escrow →
      c.readTake d.proof = some (step, c.party, o) →
      c.verifiers.leg v.vk (v.states tx slot d) d.proof = true →
      ∃ view signers, P.l ≤ count P.m signers ∧ ∀ j, j < P.m → signers j = true →
        ∃ s r, (arb j).Word s (.accept view) r ∧ r.entry = .vote o) :
    c.Honors step t P (says arb passes) all := by
  intro v tx slot d o key read ok
  obtain ⟨view, signers, enough, words⟩ := votes v tx slot d o key read ok
  have quorum : Enough P.l P.m fun j => says arb passes j (.accept view) (.vote o) :=
    ⟨signers, enough, fun j hj sj => .inl (words j hj sj)⟩
  exact ⟨⟨view, quorum⟩, fun e => commit_is_shown E.panel (e ▸ quorum)⟩

private theorem other_assets_zero {asset a : Asset} (ne : a ≠ asset) :
    ∀ ds : PanZk.Bushel.DeltaVec, (∀ z ∈ ds, z.asset ≠ asset → z.delta.toInt = 0) →
      net (ofDeltas ds) a = 0
  | [], _ => rfl
  | z :: ds, only => by
    have ih := other_assets_zero ne ds fun x hx => only x (List.mem_cons_of_mem _ hx)
    change (if z.asset = a then z.delta.toInt else 0) + net (ofDeltas ds) a = 0
    rw [ih, Int.add_zero]
    split
    · next h => exact only z List.mem_cons_self (h ▸ ne)
    · rfl

/-- Execution at the precise position of a transaction in a batch. -/
theorem exec_in_run {B : Type} {cfg : Config} {be : Backend B} {e : Exec B} :
    ∀ {acts : List (Action B)} {s z : L2State}, applyAll cfg be s acts = some z → Action.exec e ∈ acts →
      ∃ pre post u v, acts = pre ++ .exec e :: post ∧ applyAll cfg be s pre = some u ∧
        exec cfg be u e = some v ∧ applyAll cfg be v post = some z
  | [], _, _, _, m => by cases m
  | x :: xs, s, z, ran, m => by
    simp only [applyAll] at ran
    split at ran
    · cases ran
    rename_i u hx
    rcases List.mem_cons.mp m with rfl | tail
    · exact ⟨[], xs, s, u, rfl, rfl, hx, ran⟩
    obtain ⟨pre, post, v, w, eq, before, took, after⟩ := exec_in_run ran tail
    exact ⟨x :: pre, post, v, w, by rw [eq]; rfl, by simp only [applyAll, hx, before], took, after⟩

/-- The precise debited and credited account states inside the run, including both
verified statements on the same transaction and slot, and the change of every asset. -/
def Cell.Landed (c : Cell) (step : StepId) (t : Terms) (o : Outcome) : Prop :=
  ∃ tx pre post u v ev, ∃ paid : Nat, ∃ (d r : Leg c.Proof) (x y : VkAccount),
    c.did = pre ++ .exec (transfer tx ev d r) :: post ∧
    applyAll c.cfg c.verifiers c.before pre = some u ∧ exec c.cfg c.verifiers u (transfer tx ev d r) = some v ∧
    applyAll c.cfg c.verifiers v post = some c.after ∧ c.readTake d.proof = some (step, c.party, o) ∧
    d.key = t.escrow ∧ r.key = t.toKey o ∧
    c.verifiers.leg x.vk (x.states tx u.slot d) d.proof = true ∧
    c.verifiers.leg y.vk (y.states tx u.slot r) r.proof = true ∧
    get t.escrow u.accounts = some (.vk x) ∧ get t.escrow v.accounts = some (.vk (x.after d)) ∧
    get (t.toKey o) u.accounts = some (.vk y) ∧ get (t.toKey o) v.accounts = some (.vk (y.after r)) ∧
    net (ofDeltas d.deltas) t.asset = -(paid : Int) ∧ (o = .commit → paid = t.amount) ∧
    ∀ a, let n := if a = t.asset then (paid : Int) else 0
         net (x.after d).port a = net x.port a - n ∧ net (y.after r).port a = net y.port a + n

theorem Cell.Receipt.lands {c : Cell} {step : StepId} {t : Terms} {o : Outcome}
    {P : Panel} {h : Heard} {all : Prop} (receipt : c.Receipt step t o) (law : c.Honors step t P h all) :
    c.Landed step t o ∧ Decided P h o ∧ (o = .commit → all) := by
  obtain ⟨tx, ev, d, r, mem, read, kd, kr, only, outflow, commit⟩ := receipt
  let paid := (-net (ofDeltas d.deltas) t.asset).toNat
  have debit : net (ofDeltas d.deltas) t.asset = -(paid : Int) := by unfold paid; omega
  have full : o = .commit → paid = t.amount := fun h => by have := commit h; omega
  obtain ⟨pre, post, u, v, inRun, before, took, after⟩ := exec_in_run c.ran mem
  obtain ⟨_, _, l, written, l', writes, legs, bal, _, out⟩ := clear_some (exec_clears took).2
  simp only [transfer, writeAll, Option.some.injEq, Prod.mk.injEq] at writes
  obtain ⟨rfl, rfl⟩ := writes
  simp only [transfer, legAllCfg] at legs
  split at legs
  · cases legs
  rename_i mid legD
  split at legs
  · cases legs
  rename_i last legR
  obtain ⟨x, gx, hx, _, rfl⟩ := legCfg_some legD
  obtain ⟨y, gy, hy, _, rfl⟩ := legCfg_some legR
  have ne : d.key ≠ r.key := by rw [kd, kr]; exact t.distinct o
  rw [get_put, ite_eq_right ne] at gy
  refine ⟨⟨tx, pre, post, u, v, ev, paid, d, r, x, y, inRun, before, took, after, read, kd, kr,
    hx, hy, kd ▸ gx, ?_, kr ▸ gy, ?_, debit, full, ?_⟩, law x tx u.slot d o kd read hx⟩
  · rw [out, ← kd]
    simp only [← Option.some.inj legs, get_put, ite_eq_right (Ne.symm ne), ite_true]
  · rw [out, ← kr]
    simp only [← Option.some.inj legs, get_put, ite_true]
  · intro a
    have eq := balanced_net bal a
    simp only [flow, transfer, List.nil_append, List.flatMap_cons, List.flatMap_nil, amounts,
      List.map_nil, List.append_nil, net_append, net] at eq
    have hd : net (ofDeltas d.deltas) a = -(if a = t.asset then (paid : Int) else 0) := by
      by_cases same : a = t.asset
      · subst a; rw [ite_eq_left rfl]; exact debit
      · rw [ite_eq_right same, other_assets_zero same d.deltas only]; rfl
    simp only [VkAccount.after, net_adjust]
    split at eq <;> omega

/-- What the ledgers have of `a` between them. -/
def total (f : Cell → L2State) (a : Asset) (cs : List Cell) : Int := (cs.map fun c => supply (f c) a).sum

/-- What their vaults have of it. -/
def vaults (f : Cell → L2State) (a : Asset) (cs : List Cell) : Int := (cs.map fun c => net (f c).vault a).sum

theorem cells_conserve (a : Asset) : ∀ cs : List Cell, (∀ c ∈ cs, c.cfg.counted a = true) → total Cell.after a cs - total Cell.before a cs = vaults Cell.after a cs - vaults Cell.before a cs
  | [], _ => rfl
  | c :: cs, k => by
    have ih := cells_conserve a cs fun x m => k x (List.mem_cons_of_mem _ m)
    have h := solanaSquared_zero_inflation a c.did c.ran (k c List.mem_cons_self)
    simp only [total, vaults, List.map_cons, List.sum_cons] at *
    omega

/-- Every ledger executes its own transaction under one shared step and decision. It debits the escrow and credits the payee on commit, the payer
on fail for the actual refund. The enclosing batches conserve supply up to their vault changes, of every asset that the vaults count. -/
theorem stitch_conservation_across_privateL3_and_venue {P : Panel} {all passes : Prop}
    {arb : Nat → Arbiter ι α} {off : Nat → Bool} (E : Enlisted P all passes arb off)
    (step : StepId) (terms : Nat → Terms) {cells : List Cell} (ne : cells ≠ [])
    (laws : ∀ c ∈ cells, c.Honors step (terms c.party) P (says arb passes) all)
    (takes : ∀ c ∈ cells, ∃ o, c.Receipt step (terms c.party) o) :
    (∃ o, Decided P (says arb passes) o ∧ (o = .commit → all) ∧
      ∀ c ∈ cells, c.Landed step (terms c.party) o) ∧
    ∀ a, (∀ c ∈ cells, c.cfg.counted a = true) → total Cell.after a cells - total Cell.before a cells =
      vaults Cell.after a cells - vaults Cell.before a cells := by
  refine ⟨?_, fun a k => cells_conserve a cells k⟩
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil cells ne
  obtain ⟨o, r⟩ := takes c hc
  obtain ⟨_, d, lock⟩ := r.lands (laws c hc)
  refine ⟨o, d, lock, fun b hb => ?_⟩
  obtain ⟨o', r'⟩ := takes b hb
  obtain ⟨landed, d', _⟩ := r'.lands (laws b hb)
  exact one_safe_panel_agrees E d' d ▸ landed

namespace TransferExample

open PanZk.Zkvm.SolanaSquared.Example (cfg start pool cell payer)
open PanZk.Zkvm.SolanaSquared (native)
open PanZk.Zkvm.CrossInstanceAtomicCommit.Toy (one a_step_is_done)
set_option exponentiation.threshold 512

abbrev Ticket := TxId × StepId × Nat × Outcome

def agreement : StepId := 17#256

def be (o : Outcome) : Backend Ticket where
  builtin _ _ := false
  bytecode _ _ := false
  leg _ st p := decide (p.1 = st.tx ∧ p.2.2.2 = o)
  handover _ _ _ _ _ _ := false
  floor _ _ _ := false

def terms : Outcome → Terms
  | .commit => ⟨pool, payer, cell, native, 30, by decide, by decide⟩
  | .fail => ⟨pool, cell, payer, native, 400, by decide, by decide⟩

def debit (ticket : Ticket) : Leg Ticket := ⟨pool, 1#400, [⟨native, -30#64⟩], ticket, 0⟩
def credit (ticket : Ticket) : Leg Ticket := ⟨cell, 95#400, [⟨native, 30#64⟩], ticket, 0⟩
def batch (tx : TxId) (i : Nat) (o : Outcome) : List (Action Ticket) :=
  let ticket := (tx, agreement, i, o)
  [.exec (transfer tx (.builtin ticket) (debit ticket) (credit ticket))]

def ledger (tx : TxId) (i : Nat) (o : Outcome)
    (ok : (applyAll cfg (be o) start (batch tx i o)).isSome) : Cell where
  Proof := Ticket
  cfg := cfg
  verifiers := be o
  before := start
  after := (applyAll cfg (be o) start (batch tx i o)).get ok
  did := batch tx i o
  ran := (Option.some_get ok).symm
  party := i
  readTake p := some p.2

theorem receipt (tx : TxId) (i : Nat) (o : Outcome) (ok) :
    (ledger tx i o ok).Receipt agreement (terms o) o := by
  let ticket := (tx, agreement, i, o)
  refine ⟨tx, .builtin ticket, debit ticket, credit ticket, List.mem_cons_self, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · cases o <;> rfl
  · cases o <;> rfl
  · intro z hz ne
    obtain rfl := List.mem_singleton.mp hz
    exact absurd (by cases o <;> rfl) ne
  · cases o <;> change (-30#64 : BitVec 64).toInt + 0 ≤ 0 <;> decide
  · intro eq; subst o; change (-30#64 : BitVec 64).toInt + 0 = -(30 : Int); decide

theorem honors {P : Panel} {h : Heard} {all : Prop} (tx : TxId) (i : Nat) (o : Outcome) (ok)
    (decision : Decided P h o) (locked : o = .commit → all) :
    (ledger tx i o ok).Honors agreement (terms o) P h all := by
  intro v localTx slot d q _ read acc
  change some d.proof.2 = some (agreement, i, q) at read
  change decide (d.proof.1 = localTx ∧ d.proof.2.2.2 = o) = true at acc
  rw [Option.some.inj read] at acc
  have eq : q = o := (of_decide_eq_true acc).2
  subst q
  exact ⟨decision, locked⟩

def left := ledger (3#400) 0 .commit (by kernel_decide)
def right := ledger (4#400) 1 .commit (by kernel_decide)
def refund := ledger (3#400) 0 .fail (by kernel_decide)

/-- Neither a refund label nor a different agreement can be attached to a successful Take. -/
#tooth tooth_no_relabel :
    left.Landed agreement (terms .commit) .commit ∧ ¬ left.Receipt agreement (terms .commit) .fail ∧
    ¬ left.Receipt (18#256) (terms .commit) .commit := by
  have taken := receipt (3#400) 0 .commit (by kernel_decide)
  have law := honors (3#400) 0 .commit (by kernel_decide) (all := True)
    (a_step_is_done.answered.1 _ rfl).1 (fun _ => trivial)
  refine ⟨(taken.lands law).1, ?_, ?_⟩
  · rintro ⟨tx, ev, d, r, mem, _, _, key, _⟩
    have e := congrArg Exec.legs (Action.exec.inj (List.mem_singleton.mp mem))
    have er : r = credit (3#400, agreement, 0, .commit) := (List.cons.inj (List.cons.inj e).2).1
    rw [er] at key
    exact absurd key (by decide)
  · rintro ⟨tx, ev, d, r, mem, read, _⟩
    have e := congrArg Exec.legs (Action.exec.inj (List.mem_singleton.mp mem))
    have ed : d = debit (3#400, agreement, 0, .commit) := (List.cons.inj e).1
    rw [ed] at read
    exact absurd read (by decide)

/-- A common step is payable on ledgers where the transaction digests differ. -/
#tooth tooth_two_transactions :
    left.after.done = [3#400] ∧ right.after.done = [4#400] ∧
    ∀ c ∈ [left, right], c.Landed agreement (terms .commit) .commit := by
  refine ⟨by kernel_decide, by kernel_decide, ?_⟩
  have votes := (a_step_is_done.answered.1 _ rfl).1
  have landed : ∀ (tx : TxId) (i : Nat) (ok), (ledger tx i .commit ok).Landed agreement (terms .commit) .commit :=
    fun tx i ok => ((receipt tx i .commit ok).lands
      (honors tx i .commit ok (all := True) votes (fun _ => trivial))).1
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact landed _ _ _
  · obtain rfl := List.mem_singleton.mp hc
    exact landed _ _ _

/-- The escrow has 300 against 400 agreed. A fail can return 30 to the payer. -/
#tooth tooth_refund_shortfall :
    refund.Landed agreement (terms .fail) .fail ∧
    (get pool refund.before.accounts).map (fun v => net v.holds native) = some 300 ∧
    (get cell refund.after.accounts).map (fun v => net v.holds native) = some 30 ∧
    (terms .fail).amount = 400 := by
  have fail : Decided one (fun _ p e => p = .accept 0 ∧ e = .vote .fail) .fail :=
    ⟨0, fun _ => true, by decide, fun _ _ _ => ⟨rfl, rfl⟩⟩
  have law := honors (3#400) 0 .fail (by kernel_decide) (all := False) fail (fun h => Outcome.noConfusion h)
  exact ⟨((receipt _ _ _ _).lands law).1, by kernel_decide, by kernel_decide, rfl⟩

end TransferExample

#assert_std_axioms handover_requires_dedicated_position_and_erasure a_retired_table_cannot_fork closed_epochs_are_sound Toy.sound wrongHeight_anti_framing cells_conserve
  Terms.distinct Cell.honors_of_words other_assets_zero exec_in_run Cell.Receipt.lands stitch_conservation_across_privateL3_and_venue TransferExample.receipt TransferExample.honors
  TransferExample.tooth_no_relabel TransferExample.tooth_two_transactions TransferExample.tooth_refund_shortfall

end PanZk.Zkvm.ClosedEpochCrossRoot
