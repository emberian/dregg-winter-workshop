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

Not covered: that a staker's program does lose its keys (`Voters.erases` is a rule of it); and that the leg by which a ledger's account of the step ended is of its `outcome`, to the payee on a
commit and to the payer on a fail, which whoever checks the leg compares (Rust `LaneLeg::check`).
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

open PanZk.Zkvm.SolanaSquared (Config Backend L2State Action Asset supply net applyAll solanaSquared_zero_inflation)

/-- A ledger with an account of the step: what its kernel did from before the step to after it, and how the account ended. What was confirmed there, `all`, is what that account was shown. -/
structure Cell where
  Proof : Type
  cfg : Config
  verifiers : Backend Proof
  before : L2State
  after : L2State
  did : List (Action Proof)
  ran : applyAll cfg verifiers before did = some after
  outcome : Outcome

/-- What the ledgers have of `a` between them. -/
def total (f : Cell → L2State) (a : Asset) (cs : List Cell) : Int := (cs.map fun c => supply (f c) a).sum

/-- What their vaults have of it. -/
def vaults (f : Cell → L2State) (a : Asset) (cs : List Cell) : Int := (cs.map fun c => net (f c).vault a).sum

theorem cells_conserve (a : Asset) : ∀ cs : List Cell, total Cell.after a cs - total Cell.before a cs = vaults Cell.after a cs - vaults Cell.before a cs
  | [] => rfl
  | c :: cs => by
    have ih := cells_conserve a cs
    have h := solanaSquared_zero_inflation a c.did c.ran
    simp only [total, vaults, List.map_cons, List.sum_cons] at *
    omega

/-- **A step across roots makes nothing and is done everywhere or nowhere.** `cells`: ledgers with an account of the step, each under any root, with any verifiers: a private child's
beside a venue's. Every account paid, by what `l` arbiters of the panel say. Then there is one outcome that all of them paid by; if it is a commit everybody's was there; and of each
asset the ledgers have what they had, but for what their vaults gained. -/
theorem stitch_conservation_across_privateL3_and_venue {P : Panel} {all passes : Prop} {arb : Nat → Arbiter ι α} {off : Nat → Bool} (E : Enlisted P all passes arb off)
    {cells : List Cell} (ne : cells ≠ []) (paid : ∀ c ∈ cells, LaneRun P (says arb passes) all (.paid c.outcome)) :
    (∃ o, (∀ c ∈ cells, c.outcome = o) ∧ (o = .commit → all)) ∧
      ∀ a, total Cell.after a cells - total Cell.before a cells = vaults Cell.after a cells - vaults Cell.before a cells := by
  refine ⟨?_, fun a => cells_conserve a cells⟩
  cases cells with
  | nil => exact absurd rfl ne
  | cons c cs =>
    have mine := paid c List.mem_cons_self
    exact ⟨c.outcome, fun d hd => atomic E (paid d hd) mine, fun e => commit_was_locked (e ▸ mine)⟩

#assert_std_axioms handover_requires_dedicated_position_and_erasure a_retired_table_cannot_fork closed_epochs_are_sound Toy.sound wrongHeight_anti_framing cells_conserve
  stitch_conservation_across_privateL3_and_venue

end PanZk.Zkvm.ClosedEpochCrossRoot
