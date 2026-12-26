-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dsig.Compiler.SlabSupercompile
import PanZk.Zkvm.SovereignAgent

/-!
# PanZk.ZkLean.AutonomousBountyLoop — an agent that pays for a cheaper brain, and takes it

An agent without a key (`PanZk.Zkvm.SovereignAgent`) thinks with a brain: a circuit, and the order in which a keeper computes its words. Each
thought is proved, so a brain with fewer rows costs its keepers less. The agent puts a bounty on its own brain:

1. it pays the bounty's account as it pays anybody, by an act that `SpendOk` admits; the account collects the payment (`Turn.post`);
2. anybody offers another brain (`Turn.hunt`). It has to answer every prompt as the one in force does, be computed from the prompt alone, and weigh
   less. The offer names its finder in the statement that is proved, and the prize goes there;
3. the agent chooses the brain in force by its own act `become`, and `Terms.delay` slots after that cut anybody puts it in (`Move.adopt`).

`self_optimizing_agent_ratchet_converges_and_preserves_floor` covers any number of turns. Each accepted offer makes
the brain lighter, so the first brain's weight bounds their number. Prizes stay within the initial escrow plus what
the agent posted. The treasury stays at or above the lesser of its initial balance and the reserve, and spending
stays within each epoch's cap. The brain in force and the one the agent thinks with both answer as the first did.
`settles` shows that even an unending sequence of turns changes the brain only finitely often.

**An agent that is its own bounty** (`Upgrades`, `Life`). A brain cannot know its bounty's address: the address has the first brain in it. So an agent can take offers itself, by one rule of its
account and out of its treasury. Whoever offers a brain that the claim holds of has it put in force, and is paid at once what the epoch's cap and the reserve leave (`fee`). There is nothing to
choose, since the brain thinks what the one before it would have (`same_thought`), so no `Become`, no delay and no other account is needed, and `Turn.act`'s condition on the mind falls away:
`self_paid_ratchet` has it from the rule. This is what `solana_squared::agent::Move::Improve` does in the ledger.

**What a brain must have beside the right answers.** `Same` says that a witness exists. It is there too for a circuit that asks for the factors
of a number, and only its author would have it. `Brain.runs` closes that: the order of the circuit reaches every word from words of the prompt
(`Circuit.runOkFast`), so whoever has the prompt has the witness (`anybody_runs_it`). The inputs are among the first `given` public words: a brain
that took its own answer as an input would be one that nobody can run.

**What naming the finder does.** A fixed proof names one finder (`proof_names_one_finder`). Only that finder is
credited (`finder_is_paid`), and a successful offer cannot be taken again (`no_second_prize`). A replay proof contains
a claim and a public list of passes. A second finder can put their name into a new proof using the same passes
(`tooth_replay_fixes_finder`). Offers are therefore sent sealed until their place in the ledger is fixed, and `PanZk.ZkLean.SealedBounty` says what that gives.

**What this does not say.** That the agent's brain names only the brain in force is a condition of `Turn.act`: a mind is its own choice, and
nothing in the ledger holds it to its bounty. The bounds on money hold without it (`reserve_never_touched`).
-/

namespace PanZk.ZkLean.AutonomousBountyLoop

set_option autoImplicit false

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall Dsig.Compiler.SlabSupercompile
open Dsig.Compiler.FutamuraWordMembrane (BushelMembraneSpec evalMembraneOutputs buildResidualVk captureBushelMembrane futamuraMembrane_eval_eq)
open PanZk.Zkvm.SolanaSquared PanZk.Zkvm.SolanaSquared.Sovereign

abbrev Word := BitVec 64

/-! ## Brains -/

/-- A circuit, its input words, and the order in which the rest is computed. -/
structure Brain where
  circuit : SlabCircuit
  inputs : List Nat
  order : List Def
  deriving DecidableEq, Repr

def Brain.whole (b : Brain) : Circuit := ⟨b.circuit, []⟩

/-- A brain calls no coprocessor. -/
def noFns : Fns := fun _ => none

/-- The brain accepts these public words: the prompt's, then the thought's. -/
def Brain.Accepts (b : Brain) (pub : List Word) : Prop := ∃ w, b.whole.Sat pub w

/-- Every word is computed, in the order given, from words of the prompt: the first `n` public words. -/
def Brain.runs (n : Nat) (b : Brain) : Bool :=
  (b.whole.runOkFast noFns b.inputs b.order && b.inputs.all fun i => (b.circuit.pubIoWords.take n).contains i) &&
    b.circuit.pubIoWords.all fun i => decide (i < b.circuit.numWords)

def Brain.weight (W : Weights) (b : Brain) : Nat := (costOf b.whole).weigh W

/-- **Whoever has the prompt has the witness.** From the public words alone (`start` has them at the inputs), the order gives every word of any witness. -/
theorem anybody_runs_it {given : Nat} {b : Brain} (h : b.runs given = true) {pub : List Word} {w start : Nat → Word} (hs : b.whole.Sat pub w)
    (prompt : ∀ k (hk : k < b.circuit.pubIoWords.length), k < given → start (b.circuit.pubIoWords[k]) = pub.getD k 0#64) :
    ∀ k, k < b.circuit.numWords → b.whole.run noFns b.order start k = w k := by
  simp only [Brain.runs, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  refine b.whole.run_eq noFns (fun _ _ _ hb => by simp [Brain.whole] at hb) b.inputs b.order (Circuit.runOk_of_fast h.1.1) pub w start hs fun i hi => ?_
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 (h.1.2 i hi)
  rw [List.length_take] at hk
  rw [List.getElem_take] at e
  have hp : k < pub.length := by rw [hs.1.1]; exact Nat.lt_of_lt_of_le hk (Nat.min_le_right _ _)
  rw [← e, prompt k (by omega) (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  exact (hs.1.2.1 k hp (show k < b.circuit.pubIoWords.length by omega)).symm

/-- So a prompt has one thought: two answers that a brain accepts on it are one. -/
theorem one_thought {given : Nat} {b : Brain} (h : b.runs given = true) {p q : List Word}
    (hp : b.Accepts p) (hq : b.Accepts q) (same : ∀ k, k < given → p.getD k 0#64 = q.getD k 0#64) : p = q := by
  obtain ⟨v, hv⟩ := hp
  obtain ⟨w, hw⟩ := hq
  have a := anybody_runs_it h hv (start := v) fun k hk _ => by
    have hk' : k < p.length := by rw [hv.1.1]; exact hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']; exact hv.1.2.1 k hk' hk
  have b' := anybody_runs_it h hw (start := v) fun k hk hg => by
    have hk' : k < p.length := by rw [hv.1.1]; exact hk
    rw [← same k hg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']; exact hv.1.2.1 k hk' hk
  apply List.ext_getElem (hv.1.1.trans hw.1.1.symm)
  intro k h1 h2
  have hk : k < b.circuit.pubIoWords.length := hv.1.1 ▸ h1
  rw [← hv.1.2.1 k h1 hk, ← hw.1.2.1 k h2 hk]
  simp only [Brain.runs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have lt := h.2 _ (List.getElem_mem hk)
  exact (a _ lt).symm.trans (b' _ lt)

/-! ## Offers -/

/-- What an offer states: this brain for that one, found by `finder`. -/
structure Claim where
  old : Brain
  new : Brain
  finder : Key
  deriving DecidableEq

/-- What a bounty asks of an offer. -/
structure Asks where
  weights : Weights
  /-- Lamports for each unit of weight saved. -/
  reward : Nat
  /-- The public words that are the prompt's. -/
  given : Nat

structure Claim.Holds (A : Asks) (c : Claim) : Prop where
  same : Same c.old.whole c.new.whole
  runs : c.new.runs A.given = true
  lighter : c.new.weight A.weights < c.old.weight A.weights
  /-- It commits no more words. -/
  words : c.new.circuit.numWords ≤ c.old.circuit.numWords

/-- A receiver of proofs of claims. -/
structure Checker (A : Asks) (P : Type) where
  goal : P → Claim
  verify : P → Bool
  valid : ∀ p, verify p = true → (goal p).Holds A

/-- Match the proof's entire goal before using the verified improvement. -/
def Checker.accepts {A : Asks} {P : Type} (K : Checker A P) (c : Claim) (p : P) : Bool :=
  decide (K.goal p = c) && K.verify p

theorem Checker.checked_goal {A : Asks} {P : Type} (K : Checker A P) {c : Claim} {p : P}
    (ok : K.accepts c p = true) : K.goal p = c := by
  simp only [Checker.accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.1

theorem Checker.sound {A : Asks} {P : Type} (K : Checker A P) (c : Claim) (p : P)
    (ok : K.accepts c p = true) : c.Holds A := by
  rw [← K.checked_goal ok]
  unfold Checker.accepts at ok
  rw [Bool.and_eq_true] at ok
  exact K.valid p ok.2

/-- An offer as it is sent: whom its envelope names to be paid, the statement and its proof. -/
structure Offer (P : Type) where
  owner : Key
  claim : Claim
  proof : P

structure ReplayProof where
  goal : Claim
  passes : List Pass

/-- The receiver that replays a list of passes itself. -/
def replays (A : Asks) : Checker A ReplayProof where
  goal := ReplayProof.goal
  verify p :=
    let c := p.goal
    c.old.circuit.blocks.isEmpty && c.new.runs A.given && decide (c.new.weight A.weights < c.old.weight A.weights) &&
      decide (c.new.circuit.numWords ≤ c.old.circuit.numWords) &&
      match replay c.old.whole p.passes with
      | some d => d.calls.isEmpty && decide (d.base = c.new.circuit)
      | none => false
  valid p h := by
    obtain ⟨c, ps⟩ := p
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hb, hr⟩, hl⟩, hw⟩, h⟩ := h
    split at h
    · rename_i d hd
      simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
      have e : d = c.new.whole := by obtain ⟨base, calls⟩ := d; obtain ⟨rfl, rfl⟩ := h; rfl
      exact ⟨e ▸ replay_same hb hd, hr, hl, hw⟩
    · cases h

/-! ## The loop -/

variable {M P : Type}

structure World (M : Type) where
  agent : Agent M
  /-- The brain in force at the bounty. -/
  brain : Brain
  escrow : Nat := 0
  /-- Lamports that the bounty took in, and paid out in prizes, so far. -/
  posted : Nat := 0
  paid : Nat := 0
  /-- Offers taken. -/
  taken : Nat := 0
  /-- What each finder was paid. -/
  earned : Key → Nat := fun _ => 0

/-- Who is who: the agent's surroundings and terms, the key of each brain, the bounty's account and what it asks. -/
structure Setting (M P : Type) where
  host : Host M
  terms : Terms
  key : Brain → Digest
  /-- A mind that is a brain has the brain's key. -/
  names : ∀ d, host.digest (.vk d) = d
  home : Key
  asks : Asks
  checker : Checker asks P

/-- `d` is a payment to the bounty. -/
def Setting.toHome (S : Setting M P) (d : Due) : Prop := d.to = S.home ∧ d.way = .here

/-- What an offer of `next` earns. -/
def Setting.prize (S : Setting M P) (w : World M) (next : Brain) : Nat :=
  min w.escrow (S.asks.reward * (w.brain.weight S.asks.weights - next.weight S.asks.weights))

/-- `next` is in force, and `finder` has the prize for it. -/
def World.after (S : Setting M P) (w : World M) (next : Brain) (finder : Key) : World M :=
  { w with
    brain := next, escrow := w.escrow - S.prize w next, paid := w.paid + S.prize w next, taken := w.taken + 1
    earned := fun k => if k = finder then w.earned k + S.prize w next else w.earned k }

/-- The bounty takes the offer `x`: it is of the brain in force, its proof is accepted, and its envelope and its statement name one finder. -/
structure Takes (S : Setting M P) (w : World M) (x : Offer P) : Prop where
  current : x.claim.old = w.brain
  owner : x.owner = x.claim.finder
  proved : S.checker.accepts x.claim x.proof = true

/-- **One turn**, by anybody. -/
inductive Turn (S : Setting M P) : World M → World M → Prop where
  /-- A move of the agent's account that pays the bounty nothing. The minds that it puts in are the brain in force. -/
  | act {w : World M} {slot : Nat} {m : Move M} {t : Agent M} (one : step S.host S.terms slot w.agent m = some t)
      (mind : ∀ x, m = .adopt x → x = .vk (S.key w.brain)) (other : ∀ i d, m = .collect i → w.agent.dues[i]? = some d → ¬ S.toHome d) :
      Turn S w { w with agent := t }
  /-- The bounty collects what the agent paid it. -/
  | post {w : World M} {slot i : Nat} {d : Due} {t : Agent M} (due : w.agent.dues[i]? = some d) (home : S.toHome d)
      (one : step S.host S.terms slot w.agent (.collect i) = some t) :
      Turn S w { w with agent := t, escrow := w.escrow + d.lamports, posted := w.posted + d.lamports }
  /-- An offer is taken: its brain and its finder are those of the statement that was proved. -/
  | hunt {w : World M} (x : Offer P) (takes : Takes S w x) : Turn S w (w.after S x.claim.new x.claim.finder)

inductive Turns (S : Setting M P) : World M → World M → Prop where
  | nil (w : World M) : Turns S w w
  | cons {u v w : World M} (one : Turn S u v) (rest : Turns S v w) : Turns S u w

variable {S : Setting M P} {u v w : World M}

theorem Turns.append (a : Turns S u v) (b : Turns S v w) : Turns S u w := by
  induction a with
  | nil => exact b
  | cons one _ ih => exact .cons one (ih b)

/-- What a turn does to the agent is one of its account's moves, or nothing. -/
theorem Turn.agent (h : Turn S u v) : Sovereign.Run S.host S.terms u.agent v.agent := by
  cases h with
  | act one _ _ => exact .cons one (.nil _)
  | post _ _ one => exact .cons one (.nil _)
  | hunt => exact .nil _

theorem Turns.agent (h : Turns S u v) : Sovereign.Run S.host S.terms u.agent v.agent := by
  induction h with
  | nil => exact .nil _
  | cons one _ ih => exact one.agent.append ih

/-- What a turn does to the bounty. -/
structure Kept (S : Setting M P) (u v : World M) : Prop where
  same : Same u.brain.whole v.brain.whole
  /-- A unit lighter for each offer taken. -/
  lighter : v.brain.weight S.asks.weights + v.taken ≤ u.brain.weight S.asks.weights + u.taken
  counts : u.taken ≤ v.taken
  still : v.taken = u.taken → v.brain = u.brain
  words : v.brain.circuit.numWords ≤ u.brain.circuit.numWords
  runs : u.brain.runs S.asks.given = true → v.brain.runs S.asks.given = true
  books : v.escrow + v.paid + u.posted = u.escrow + u.paid + v.posted
  more : u.posted ≤ v.posted
  prizes : v.paid + S.asks.reward * v.brain.weight S.asks.weights ≤ u.paid + S.asks.reward * u.brain.weight S.asks.weights

theorem Kept.refl (u : World M) : Kept S u u :=
  ⟨Same.refl _, Nat.le_refl _, Nat.le_refl _, fun _ => rfl, Nat.le_refl _, id, rfl, Nat.le_refl _, Nat.le_refl _⟩

theorem Kept.trans (a : Kept S u v) (b : Kept S v w) : Kept S u w where
  same := a.same.trans b.same
  lighter := Nat.le_trans b.lighter a.lighter
  counts := Nat.le_trans a.counts b.counts
  still e := by have := a.counts; have := b.counts; exact (b.still (by omega)).trans (a.still (by omega))
  words := Nat.le_trans b.words a.words
  runs := b.runs ∘ a.runs
  books := by have := a.books; have := b.books; omega
  more := Nat.le_trans a.more b.more
  prizes := Nat.le_trans b.prizes a.prizes

theorem Turn.kept (h : Turn S u v) : Kept S u v := by
  cases h with
  | act => exact ⟨Same.refl _, Nat.le_refl _, Nat.le_refl _, fun _ => rfl, Nat.le_refl _, id, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | post =>
    exact ⟨Same.refl _, Nat.le_refl _, Nat.le_refl _, fun _ => rfl, Nat.le_refl _, id, by dsimp only; omega, by dsimp only; omega, Nat.le_refl _⟩
  | hunt x takes =>
    have holds := S.checker.sound _ _ takes.proved
    rw [show x.claim = ⟨u.brain, x.claim.new, x.claim.finder⟩ by rw [← takes.current]] at holds
    generalize x.claim.new = next at holds
    have light : next.weight S.asks.weights < u.brain.weight S.asks.weights := holds.lighter
    have le1 : S.prize u next ≤ u.escrow := Nat.min_le_left _ _
    have le2 : S.prize u next ≤ S.asks.reward * (u.brain.weight S.asks.weights - next.weight S.asks.weights) := Nat.min_le_right _ _
    have split : S.asks.reward * (u.brain.weight S.asks.weights - next.weight S.asks.weights) + S.asks.reward * next.weight S.asks.weights =
        S.asks.reward * u.brain.weight S.asks.weights := by rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt light)]
    exact {
      same := holds.same
      lighter := by dsimp only [World.after]; omega
      counts := Nat.le_succ _
      still := fun e => absurd e (Nat.succ_ne_self _)
      words := holds.words
      runs := fun _ => holds.runs
      books := by dsimp only [World.after]; omega
      more := Nat.le_refl _
      prizes := by dsimp only [World.after]; omega }

theorem Turns.kept (h : Turns S u v) : Kept S u v := by
  induction h with
  | nil => exact .refl _
  | cons one _ ih => exact one.kept.trans ih

/-! ## The mind of the agent -/

/-- The agent thinks with a brain that answers as the one in force does, and is no lighter. -/
def Thinks (S : Setting M P) (w : World M) : Prop :=
  ∃ b, w.agent.mind = .vk (S.key b) ∧ Same b.whole w.brain.whole ∧ w.brain.weight S.asks.weights ≤ b.weight S.asks.weights

/-- A move that changes the mind is `adopt`. -/
theorem mind_changes {H : Host M} {T : Terms} {slot : Nat} {s t : Agent M} {m : Move M} (h : step H T slot s m = some t) :
    t.mind = s.mind ∨ ∃ x, m = .adopt x ∧ t.mind = x := by
  cases m with
  | adopt x =>
    simp only [step] at h
    split at h
    · split at h
      · cases h; exact .inr ⟨x, rfl, rfl⟩
      · cases h
    · cases h
  | mail l => simp only [step] at h; split at h <;> cases h; exact .inl rfl
  | fund n => cases h; exact .inl rfl
  | cut =>
    simp only [step, Agent.cutOff] at h
    split at h
    · cases h
    · split at h
      · cases h; exact .inl rfl
      · split at h
        · cases h; exact .inl rfl
        · cases h
  | crank x =>
    obtain ⟨c, b, th, _, _, _, _, _, rfl⟩ := crank_some h
    exact .inl rfl
  | pass => obtain ⟨c, _, _, rfl⟩ := pass_some h; exact .inl rfl
  | collect i => obtain ⟨d, _, _, rfl⟩ := collect_some h; exact .inl rfl
  | fulfil k r =>
    simp only [step, Option.bind_eq_some_iff] at h
    obtain ⟨a, _, d, _, h⟩ := h
    split at h
    · cases h; exact .inl rfl
    · cases h
  | lapse i =>
    simp only [step, Option.bind_eq_some_iff] at h
    obtain ⟨d, _, h⟩ := h
    split at h
    · cases h; exact .inl rfl
    · cases h
  | fundVec ds => simp only [step] at h; split at h <;> cases h; exact .inl rfl
  | collectAsset i =>
    obtain ⟨d, _, h⟩ := Option.map_eq_some_iff.1 h
    cases h; exact .inl rfl
  | lapseAsset i =>
    simp only [step, Option.bind_eq_some_iff] at h
    obtain ⟨d, _, h⟩ := h
    split at h
    · cases h; exact .inl rfl
    · cases h

theorem Turn.thinks (h : Turn S u v) (t : Thinks S u) : Thinks S v := by
  obtain ⟨b, hm, hs, hl⟩ := t
  cases h with
  | act one mind _ =>
    rcases mind_changes one with e | ⟨x, rfl, e⟩
    · exact ⟨b, e.trans hm, hs, hl⟩
    · exact ⟨u.brain, e.trans (mind x rfl), Same.refl _, Nat.le_refl _⟩
  | post _ _ one =>
    rcases mind_changes one with e | ⟨x, e, _⟩
    · exact ⟨b, e.trans hm, hs, hl⟩
    · cases e
  | hunt x takes =>
    have k := (Turn.hunt (w := u) x takes).kept
    exact ⟨b, hm, hs.trans k.same, by have := k.lighter; dsimp only [World.after] at this ⊢; omega⟩

theorem Turns.thinks (h : Turns S u v) (t : Thinks S u) : Thinks S v := by
  induction h with
  | nil => exact t
  | cons one _ ih => exact ih (one.thinks t)

/-- A stored nomination comes either from the initial schedule or from a concrete
episode of this run. Later episodes can keep it, replace it or clear it. -/
private theorem nomination_source {H : Host M} {T : Terms} {a b : Agent M} {d : Digest} {due : Nat}
    (run : Sovereign.Run H T a b) (scheduled : b.next = some (d, due)) :
    a.next = some (d, due) ∨
    ∃ s t slot c beacon shown th,
      Sovereign.Run H T a s ∧ step H T slot s (.crank shown) = some t ∧ Sovereign.Run H T t b ∧
      s.cut = some c ∧ H.beacon (c.slot + 1) = some beacon ∧
      H.thought (s.asks c) (H.seed (s.asks c) beacon) shown = some th ∧
      .become d ∈ (outcome T (s.asks c) th).acts ∧ t.next = some (d, due) ∧ due = c.slot + T.delay := by
  induction run with
  | nil => exact .inl scheduled
  | @cons a mid b slot m one rest ih =>
    rcases ih scheduled with stored | ⟨s, t, atSlot, c, beacon, shown, th, pre, details⟩
    · rcases (a_mind_is_its_own_choice one).2 with keep | clear |
        ⟨c, beacon, shown, th, key, cut, draw, crank, think, act, next⟩
      · exact .inl (keep.symm.trans stored)
      · rw [clear] at stored; cases stored
      · subst m
        obtain ⟨rfl, htime⟩ := Prod.mk.inj (Option.some.inj (stored.symm.trans next))
        exact .inr ⟨a, mid, slot, c, beacon, shown, th, .nil _, one, rest, cut, draw, think, act, stored, htime⟩
    · exact .inr ⟨s, t, atSlot, c, beacon, shown, th, .cons one pre, details⟩

/-- From an empty schedule, adopting the current brain requires an earlier episode
that named its key. The delay runs from the cut of that episode. -/
theorem adopted_in_its_time {slot : Nat} {x : Mind M} {t : Agent M}
    (history : Turns S v u) (empty : v.agent.next = none)
    (one : step S.host S.terms slot u.agent (.adopt x) = some t)
    (mind : x = .vk (S.key u.brain)) :
    t.mind = .vk (S.key u.brain) ∧
    ∃ s r atSlot c beacon shown th,
      Sovereign.Run S.host S.terms v.agent s ∧
      step S.host S.terms atSlot s (.crank shown) = some r ∧
      Sovereign.Run S.host S.terms r u.agent ∧
      s.cut = some c ∧ S.host.beacon (c.slot + 1) = some beacon ∧
      S.host.thought (s.asks c) (S.host.seed (s.asks c) beacon) shown = some th ∧
      .become (S.key u.brain) ∈ (outcome S.terms (s.asks c) th).acts ∧
      r.next = some (S.key u.brain, c.slot + S.terms.delay) ∧
      u.agent.next = some (S.key u.brain, c.slot + S.terms.delay) ∧
      c.slot + S.terms.delay ≤ slot := by
  simp only [step] at one
  split at one
  · rename_i d due hn _
    split at one
    · rename_i ok
      cases one
      have stored : u.agent.next = some (S.key u.brain, due) := by rw [hn, ← ok.1, mind, S.names]
      rcases nomination_source history.agent stored with old |
        ⟨s, r, atSlot, c, beacon, shown, th, pre, crank, post, cut, draw, thought, act, next, rfl⟩
      · rw [empty] at old; cases old
      · exact ⟨mind, s, r, atSlot, c, beacon, shown, th, pre, crank, post, cut, draw, thought, act, next, stored, ok.2⟩
    · cases one
  · cases one

/-- A fabricated entry dated zero admits immediate adoption under the account rule.
With a positive delay no run from an empty schedule can have left this entry. -/
#tooth tooth_fabricated_schedule :
    ∀ (S : Setting M P) (u : World M), u.agent.next = none → 0 < S.terms.delay →
    let f : World M := { u with agent := { u.agent with cut := none, next := some (S.key u.brain, 0) } }
    (∃ t, step S.host S.terms 0 f.agent (.adopt (.vk (S.key f.brain))) = some t) ∧ ¬ Turns S u f := by
  intro S u empty delay f
  have accepted : step S.host S.terms 0 f.agent (.adopt (.vk (S.key f.brain))) =
      some { f.agent with mind := .vk (S.key f.brain), next := none } := by
    simp [step, f, S.names]
  refine ⟨⟨_, accepted⟩, ?_⟩
  intro history
  obtain ⟨_, _, _, _, c, _, _, _, _, _, _, _, _, _, _, _, _, time⟩ :=
    adopted_in_its_time history empty accepted rfl
  omega

/-! ## The membrane -/

/-- The brain is the residual of a policy: it accepts the hidden words, the holes and what the policy gives on them, and nothing else. -/
def IsMembrane (tables : List (List Word)) (spec : BushelMembraneSpec) (policy : List Word) (b : Brain) : Prop :=
  ∀ pub, b.Accepts pub ↔ ∃ hid holes, hid.length = spec.numHiddenState ∧ holes.length = spec.numHoles ∧
    pub = hid ++ holes ++ evalMembraneOutputs tables [] hid holes (buildResidualVk tables spec policy).residualOutputs

theorem IsMembrane.of_same {tables : List (List Word)} {spec : BushelMembraneSpec} {policy : List Word} {a b : Brain} (h : IsMembrane tables spec policy a)
    (same : Same a.whole b.whole) : IsMembrane tables spec policy b := fun pub => (same pub).symm.trans (h pub)

/-- What such a brain gives is what the policy itself gives, public parameters and all. -/
theorem IsMembrane.gives {tables : List (List Word)} {spec : BushelMembraneSpec} {policy : List Word} {b : Brain} (h : IsMembrane tables spec policy b)
    {pub : List Word} (acc : b.Accepts pub) : ∃ hid holes, hid.length = spec.numHiddenState ∧ holes.length = spec.numHoles ∧
      pub = hid ++ holes ++ evalMembraneOutputs tables policy hid holes spec.outputs := by
  obtain ⟨hid, holes, h1, h2, e⟩ := (h pub).1 acc
  refine ⟨hid, holes, h1, h2, ?_⟩
  rw [e]
  exact congrArg _ (futamuraMembrane_eval_eq (fun _ => 0#400) tables spec policy hid holes (Vector.replicate 4 0#64))

/-! ## The loop, whole -/

/-- **Any number of turns, by anybody.** From an agent that is `Good` and thinks with a brain as good as the one in force:

* `taken` offers made the brain at least that much lighter, so there are at most as many as the first brain weighs;
* what was paid in prizes is within what was in escrow and what the agent posted, and within `reward` for each unit of weight saved;
* the treasury is above its reserve, or where it was, and what is spent in the epoch is within its cap;
* the brain in force accepts what the first one did, runs from a prompt alone, and is the residual of the same policy; and the agent thinks with one that
  answers the same. -/
theorem self_optimizing_agent_ratchet_converges_and_preserves_floor (h : Turns S u v) (good : Good S.terms u.agent) (thinks : Thinks S u)
    (runs : u.brain.runs S.asks.given = true) {tables : List (List Word)} {spec : BushelMembraneSpec} {policy : List Word}
    (membrane : IsMembrane tables spec policy u.brain) :
    (v.brain.weight S.asks.weights + (v.taken - u.taken) ≤ u.brain.weight S.asks.weights ∧ (v.taken ≠ u.taken → v.brain.weight S.asks.weights < u.brain.weight S.asks.weights)) ∧
    (v.paid - u.paid ≤ u.escrow + (v.posted - u.posted) ∧
      v.paid + S.asks.reward * v.brain.weight S.asks.weights ≤ u.paid + S.asks.reward * u.brain.weight S.asks.weights) ∧
    (min u.agent.treasury S.terms.reserve ≤ v.agent.treasury ∧ v.agent.spent ≤ S.terms.epochCap ∧ Good S.terms v.agent) ∧
    ((∀ pub, v.brain.Accepts pub ↔ u.brain.Accepts pub) ∧ v.brain.runs S.asks.given = true ∧ IsMembrane tables spec policy v.brain ∧ Thinks S v) := by
  have k := h.kept
  have g := h.agent.good good
  have l := k.lighter
  have c := k.counts
  have b := k.books
  have m := k.more
  exact ⟨⟨by omega, fun ne => by omega⟩, ⟨by omega, k.prizes⟩, ⟨reserve_never_touched h.agent good, g.cap, g⟩,
    fun pub => (k.same pub).symm, k.runs runs, membrane.of_same k.same, h.thinks thinks⟩

/-- **It comes to rest**: turns without end change the brain finitely often. -/
theorem settles (f : Nat → World M) (h : ∀ n, Turn S (f n) (f (n + 1))) : ∃ N, ∀ n, N ≤ n → (f n).brain = (f N).brain := by
  have run : ∀ m d, Turns S (f m) (f (m + d)) := fun m d => by
    induction d with
    | zero => exact .nil _
    | succ d ih => exact ih.append (.cons (h (m + d)) (.nil _))
  have key : ∀ k m, (f m).brain.weight S.asks.weights ≤ k → ∃ N, ∀ n, N ≤ n → (f n).brain = (f N).brain := by
    intro k
    induction k with
    | zero =>
      intro m hm
      refine ⟨m, fun n hn => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      have t := (run m d).kept
      have := t.lighter; have := t.counts
      exact t.still (by omega)
    | succ k ih =>
      intro m hm
      by_cases rest : ∀ n, m ≤ n → (f n).brain = (f m).brain
      · exact ⟨m, rest⟩
      · simp only [Classical.not_forall] at rest
        obtain ⟨n, hn, ne⟩ := rest
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        have t := (run m d).kept
        have := t.lighter; have := t.counts
        have : (f (m + d)).taken ≠ (f m).taken := fun e => ne (t.still e)
        exact ih (m + d) (by omega)
  exact key _ 0 (Nat.le_refl _)

/-! ## An agent that is its own bounty -/

/-- What an improvement can be paid in `slot`: what the epoch's cap leaves, and what is over the reserve. -/
def spare (T : Terms) (s : Agent M) (slot : Nat) : Nat := min (T.epochCap - s.used T slot) (s.treasury - T.reserve)

/-- What `next` earns in place of `old`. -/
def fee (S : Setting M P) (slot : Nat) (s : Agent M) (old next : Brain) : Nat :=
  min (S.asks.reward * (old.weight S.asks.weights - next.weight S.asks.weights)) (spare S.terms s slot)

/-- The agent after it: the epoch is that of `slot`, as at a cut. -/
def improved (S : Setting M P) (slot : Nat) (s : Agent M) (old next : Brain) : Agent M :=
  { s with
    mind := .vk (S.key next), treasury := s.treasury - fee S slot s old next, epoch := slot / S.terms.epochSlots
    spent := s.used S.terms slot + fee S slot s old next, assetVaults := resetVaultEpoch (slot / S.terms.epochSlots == s.epoch) s.assetVaults }

/-- The account takes the offer `x` in `slot`, where `old` is the brain that the receiver holds under the agent's key. No episode is under way: its seed is of the mind that it was cut for. -/
structure Upgrades (S : Setting M P) (slot : Nat) (s : Agent M) (old : Brain) (x : Offer P) : Prop where
  idle : s.cut = none
  mind : s.mind = .vk (S.key old)
  of : x.claim.old = old
  owner : x.owner = x.claim.finder
  proved : S.checker.accepts x.claim x.proof = true

theorem Upgrades.holds {S : Setting M P} {slot : Nat} {s : Agent M} {old : Brain} {x : Offer P} (h : Upgrades S slot s old x) :
    Claim.Holds S.asks ⟨old, x.claim.new, x.claim.finder⟩ := by
  have := S.checker.sound _ _ h.proved
  rwa [show x.claim = ⟨old, x.claim.new, x.claim.finder⟩ by rw [← h.of]] at this

/-- A fee is a spending that the agent's terms admit. -/
theorem fee_is_admitted {S : Setting M P} {s : Agent M} (good : Good S.terms s) (slot : Nat) (old next : Brain) (some_ : 0 < fee S slot s old next) :
    SpendOk (s.used S.terms slot) (fee S slot s old next) S.terms.epochCap s.treasury S.terms.reserve := by
  have := good.used slot
  unfold SpendOk fee spare at *
  omega

/-- The agent is as good as it was, and what is over the reserve is all that it paid with. -/
theorem improved_good {S : Setting M P} {s : Agent M} (good : Good S.terms s) (slot : Nat) (old next : Brain) (idle : s.cut = none) :
    Good S.terms (improved S slot s old next) ∧ min s.treasury S.terms.reserve ≤ (improved S slot s old next).treasury := by
  have := good.used slot
  refine ⟨{ cap := ?_, dues := good.dues, inbox := good.inbox, cut := fun c h => ?_, made := good.made, apart := good.apart }, ?_⟩
  · show s.used S.terms slot + fee S slot s old next ≤ _
    unfold fee spare; omega
  · rw [show (improved S slot s old next).cut = s.cut from rfl, idle] at h; cases h
  · show _ ≤ s.treasury - fee S slot s old next
    unfold fee spare; omega

/-- The other assets are as they were, and the epoch's counts of them begin anew with the epoch. -/
theorem improved_assets {S : Setting M P} {s : Agent M} (safe : AssetsSafe S.terms s) (slot : Nat) (old next : Brain) (idle : s.cut = none) :
    AssetsSafe S.terms (improved S slot s old next) ∧ ∀ a, (improved S slot s old next).treasuryAt a = if a = native then (improved S slot s old next).treasury else s.treasuryAt a := by
  constructor
  · intro a ne
    refine ⟨?_, fun c h => ?_⟩
    · show (vaultGet (resetVaultEpoch _ s.assetVaults) a).2 ≤ _
      rw [vaultGet_reset]
      have := (safe a ne).1
      split <;> simp_all
    · rw [show (improved S slot s old next).cut = s.cut from rfl, idle] at h; cases h
  · intro a
    unfold Agent.treasuryAt
    split
    · rfl
    · show (vaultGet (resetVaultEpoch _ s.assetVaults) a).1 = _
      rw [vaultGet_reset]

/-- **The new brain thinks what the old one would have**: on one prompt the two accept one answer. -/
theorem same_thought {S : Setting M P} {slot : Nat} {s : Agent M} {old : Brain} {x : Offer P} (h : Upgrades S slot s old x) {p q : List Word}
    (hp : old.Accepts p) (hq : x.claim.new.Accepts q) (prompt : ∀ k, k < S.asks.given → p.getD k 0#64 = q.getD k 0#64) : p = q :=
  one_thought h.holds.runs ((h.holds.same p).1 hp) hq prompt

/-- Moves of the account by anybody, and improvements; `n` of them, which paid `paid`. The minds that it chooses itself are left out: they are no improvements, and `Life` is what
happens from one such choice to the next. -/
inductive Life (S : Setting M P) : Agent M → Brain → Nat → Nat → Agent M → Brain → Prop where
  | nil (s : Agent M) (b : Brain) : Life S s b 0 0 s b
  | act {s t u : Agent M} {b c : Brain} {n paid slot : Nat} {m : Move M} (one : step S.host S.terms slot s m = some t) (keeps : t.mind = s.mind)
      (rest : Life S t b n paid u c) : Life S s b n paid u c
  | improve {s u : Agent M} {b c : Brain} {n paid slot : Nat} (x : Offer P) (up : Upgrades S slot s b x)
      (rest : Life S (improved S slot s b x.claim.new) x.claim.new n paid u c) : Life S s b (n + 1) (fee S slot s b x.claim.new + paid) u c

/-- **An agent that nobody has the key of pays for cheaper brains and thinks with them.** However many offers are taken, by whomever and between whatever moves of its account:

* its mind is the key of the brain in force, which accepts what the first one did and runs from a prompt alone;
* each offer made the brain a unit lighter at least, so there are no more of them than the first brain weighs, and all of them together were paid `reward` for each unit saved at most;
* the treasury is above the reserve, or where it was, and what is spent in an epoch is within the cap. -/
theorem self_paid_ratchet {S : Setting M P} {s t : Agent M} {a b : Brain} {n paid : Nat} (h : Life S s a n paid t b) (good : Good S.terms s)
    (mind : s.mind = .vk (S.key a)) (runs : a.runs S.asks.given = true) :
    (t.mind = .vk (S.key b) ∧ (∀ pub, b.Accepts pub ↔ a.Accepts pub) ∧ b.runs S.asks.given = true) ∧
      (b.weight S.asks.weights + n ≤ a.weight S.asks.weights ∧ paid + S.asks.reward * b.weight S.asks.weights ≤ S.asks.reward * a.weight S.asks.weights) ∧
      min s.treasury S.terms.reserve ≤ t.treasury ∧ t.spent ≤ S.terms.epochCap ∧ Good S.terms t := by
  induction h with
  | nil => exact ⟨⟨mind, fun _ => .rfl, runs⟩, ⟨by omega, by omega⟩, by omega, good.cap, good⟩
  | act one keeps _ ih =>
    obtain ⟨x, y, z, w⟩ := ih (step_good good one) (keeps.trans mind) runs
    exact ⟨x, y, by have := step_reserve good one; omega, w⟩
  | @improve s _ b _ _ _ slot x up _ ih =>
    have holds := up.holds
    have light : x.claim.new.weight S.asks.weights < b.weight S.asks.weights := holds.lighter
    obtain ⟨g, r⟩ := improved_good good slot b x.claim.new up.idle
    obtain ⟨⟨m, same, run⟩, ⟨less, prizes⟩, z, w⟩ := ih g rfl holds.runs
    refine ⟨⟨m, fun pub => (same pub).trans (holds.same pub).symm, run⟩, ⟨by omega, ?_⟩, by omega, w⟩
    have le : fee S slot s b x.claim.new ≤ S.asks.reward * (b.weight S.asks.weights - x.claim.new.weight S.asks.weights) := Nat.min_le_left _ _
    rw [Nat.mul_sub] at le
    have := Nat.mul_le_mul_left S.asks.reward (Nat.le_of_lt light)
    omega

/-- The proof of an offer that was taken is no offer of anybody else's, at this agent or another. -/
theorem upgrade_names_one_finder {S : Setting M P} {slot slot' : Nat} {s s' : Agent M} {old old' : Brain} {x y : Offer P} (h : Upgrades S slot s old x)
    (copy : y.proof = x.proof) (h' : Upgrades S slot' s' old' y) : y.owner = x.owner ∧ y.claim = x.claim := by
  have e : y.claim = x.claim := (S.checker.checked_goal h'.proved).symm.trans (copy ▸ S.checker.checked_goal h.proved)
  exact ⟨h'.owner.trans ((congrArg Claim.finder e).trans h.owner.symm), e⟩

#assert_std_axioms Upgrades.holds fee_is_admitted improved_good improved_assets same_thought self_paid_ratchet upgrade_names_one_finder

/-! ## Who is paid -/

/-- **The finder is paid**: a turn that takes an offer credits the whole prize to the finder that its statement names, and nobody else anything. -/
theorem finder_is_paid {x : Offer P} (takes : Takes S w x) :
    Turn S w (w.after S x.claim.new x.claim.finder) ∧ x.owner = x.claim.finder ∧
      (w.after S x.claim.new x.claim.finder).earned x.owner = w.earned x.owner + S.prize w x.claim.new ∧
      ∀ k, k ≠ x.owner → (w.after S x.claim.new x.claim.finder).earned k = w.earned k :=
  ⟨.hunt x takes, takes.owner, by simp [World.after, takes.owner], fun k ne => by simp [World.after, takes.owner ▸ ne]⟩

/-- Whoever earned something by a turn is the owner of an offer that was taken. -/
theorem earned_by_an_offer (h : Turn S u v) {k : Key} (more : v.earned k ≠ u.earned k) :
    ∃ x : Offer P, Takes S u x ∧ x.owner = k ∧ v = u.after S x.claim.new k ∧ v.earned k = u.earned k + S.prize u x.claim.new := by
  cases h with
  | act => exact absurd rfl more
  | post => exact absurd rfl more
  | hunt x takes =>
    by_cases e : k = x.claim.finder
    · subst e; exact ⟨x, takes, takes.owner, rfl, by simp [World.after]⟩
    · exact absurd (by simp [World.after, e]) more

/-- A fixed proof determines the claim and the recipient across all accepting worlds.
Changing the envelope owner and claim finder together still fails. -/
theorem proof_names_one_finder {x : Offer P} (accepted : Takes S w x) :
    (∀ c, S.checker.accepts c x.proof = true → c = x.claim) ∧
    (∀ y : Offer P, y.proof = x.proof → Takes S v y → y.owner = x.owner ∧ y.claim.finder = x.claim.finder) ∧
    (∀ thief, thief ≠ x.claim.finder →
      ¬ Takes S v { x with owner := thief, claim := { x.claim with finder := thief } }) := by
  have fixed : ∀ c, S.checker.accepts c x.proof = true → c = x.claim := fun _ check =>
    (S.checker.checked_goal check).symm.trans (S.checker.checked_goal accepted.proved)
  refine ⟨fixed, ?_, ?_⟩
  · intro y same taken
    have chk := taken.proved
    rw [same] at chk
    have hf := congrArg Claim.finder (fixed _ chk)
    exact ⟨taken.owner.trans (hf.trans accepted.owner.symm), hf⟩
  · intro thief ne taken
    exact ne (congrArg Claim.finder (fixed _ taken.proved))

/-- **A brain earns once**: after it was taken, whatever follows, no offer of it, or of any brain as heavy, is accepted under any name. -/
theorem no_second_prize {next : Brain} {finder : Key} (h : Turns S (w.after S next finder) v) {heavy : Brain} (as_ : next.weight S.asks.weights ≤ heavy.weight S.asks.weights)
    (who : Key) (p : P) : S.checker.accepts ⟨v.brain, heavy, who⟩ p = false := by
  cases e : S.checker.accepts ⟨v.brain, heavy, who⟩ p with
  | false => rfl
  | true =>
    have light : heavy.weight S.asks.weights < v.brain.weight S.asks.weights := (S.checker.sound _ _ e).lighter
    have k := h.kept
    have := k.lighter; have := k.counts
    dsimp only [World.after] at *
    omega

/-- Presenting a copy before the original cannot divert payment. A changed
finder fails verification, even with different old and new brains. A copy
that is taken pays the original finder and exhausts the improvement for
every subsequent offer. This concerns copies of the same proof. -/
theorem front_run_refused {x : Offer P} (accepted : Takes S w x) :
    (∀ c : Claim, c.finder ≠ x.claim.finder → S.checker.accepts c x.proof = false) ∧
    ∀ (a : World M) (y : Offer P), y.proof = x.proof → Takes S a y →
      let paid := a.after S y.claim.new y.claim.finder
      y.claim = x.claim ∧ y.owner = x.owner ∧ Turn S a paid ∧
      paid.earned x.owner = a.earned x.owner + S.prize a x.claim.new ∧
      (∀ k, k ≠ x.owner → paid.earned k = a.earned k) ∧
      ∀ b, Turns S paid b → ∀ k p, S.checker.accepts ⟨b.brain, x.claim.new, k⟩ p = false := by
  have fixed := (proof_names_one_finder (v := w) accepted).1
  constructor
  · intro c ne
    cases h : S.checker.accepts c x.proof with
    | false => rfl
    | true => exact absurd (congrArg Claim.finder (fixed c h)) ne
  intro a y copy takes paid
  have check := takes.proved
  rw [copy] at check
  have claim := fixed _ check
  have owner := (proof_names_one_finder accepted).2.1 y copy takes |>.1
  obtain ⟨turn, _, credit, rest⟩ := finder_is_paid takes
  refine ⟨claim, owner, turn, ?_, ?_, ?_⟩
  · rw [owner, claim] at credit
    simpa only [paid, claim] using credit
  · intro k ne
    exact rest k (by rw [owner]; exact ne)
  · intro b suffix k p
    rw [← claim]
    exact no_second_prize suffix (Nat.le_refl _) k p

#assert_std_axioms front_run_refused

/-- A circuit whose order does not reach a word from the prompt is accepted from nobody, whatever its proof: the factors of a number are such words. -/
theorem no_ransom {A : Asks} (K : Checker A P) {c : Claim} (locked : c.new.runs A.given = false) (p : P) : K.accepts c p = false := by
  cases e : K.accepts c p with
  | false => rfl
  | true => rw [(K.sound c p e).runs] at locked; cases locked

/-! ## An offer that is taken -/

/-- `c * a + c * b`, all public but the two products: words `c a b lo₁ hi₁ lo₂ hi₂ x`. -/
def twoProducts : Brain :=
  let c : SlabCircuit := {
    numWords := 8, pubIoWords := [0, 1, 2, 7]
    andRows := [Dsig.Compiler.WRegion.Slab.sumRow (.word 3) (.word 5) (.shift 3 (.sll 1)) (.shift 5 (.sll 1)) false 7]
    mulRows := [⟨.word 0, .word 1, .word 3, .word 4⟩, ⟨.word 0, .word 2, .word 5, .word 6⟩] }
  ⟨c, [0, 1, 2], [.mul 0, .mul 1, .sum 7 0]⟩

def factored : List Pass :=
  match twoProducts.circuit.mulRows, twoProducts.circuit.andRows with
  | [m, n], [s] => [.factor (.word 0) (.word 1) (.word 2) 3 4 5 6 7 m n s
      (Dsig.Compiler.WRegion.Slab.sumRow (.word 1) (.word 2) (.shift 1 (.sll 1)) (.shift 2 (.sll 1)) false 3), .subst []]
  | _, _ => []

/-- `c * (a + b)`: words `c a b s hi x`. -/
def oneProduct : Brain :=
  match replay twoProducts.whole factored with
  | some d => ⟨d.base, [0, 1, 2], [.sum 3 0, .mul 0]⟩
  | none => twoProducts

/-- A product counts for 16, an AND row for 4, a shifted term for 1, a read for 8, and a unit for 5 lamports. -/
def demoAsks : Asks := ⟨⟨16, 4, 1, 8⟩, 5, 3⟩

def demoProof : ReplayProof := ⟨⟨twoProducts, oneProduct, 7#400⟩, factored⟩

/-- A copied proof is refused after a finder edit. The passes are public, so
changing the proof's own goal as well lets a second finder replay them. -/
#tooth tooth_replay_fixes_finder :
    ∀ (A : Asks) (p : ReplayProof), (replays A).accepts p.goal p = true →
    ∀ thief, thief ≠ p.goal.finder →
    let changed := { p.goal with finder := thief }
    (replays A).accepts changed p = false ∧
      (replays A).accepts changed { p with goal := changed } = true := by
  intro A p valid thief ne changed
  have diff : p.goal ≠ changed := fun e => ne (congrArg Claim.finder e).symm
  unfold Checker.accepts at valid
  rw [Bool.and_eq_true] at valid
  constructor
  · unfold Checker.accepts
    rw [show (replays A).goal p = p.goal from rfl, decide_eq_false diff, Bool.false_and]
  · unfold Checker.accepts
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true rfl, valid.2⟩

#guard (replays demoAsks).accepts ⟨twoProducts, oneProduct, 7#400⟩ demoProof
#guard !(replays demoAsks).accepts ⟨twoProducts, oneProduct, 8#400⟩ demoProof
#guard costOf twoProducts.whole == ⟨2, 1, 7, 0⟩ && costOf oneProduct.whole == ⟨1, 1, 7, 0⟩ && oneProduct.circuit.numWords == 6
-- The way back is refused, and so is a brain that takes its answer as an input.
#guard !(replays demoAsks).accepts ⟨oneProduct, twoProducts, 7#400⟩ ⟨⟨oneProduct, twoProducts, 7#400⟩, []⟩
#guard !({ oneProduct with inputs := [0, 1, 2, 5] } : Brain).runs demoAsks.given

#assert_std_axioms tooth_fabricated_schedule tooth_replay_fixes_finder
#assert_std_axioms Checker.checked_goal Checker.sound nomination_source Turn.agent Kept.refl Kept.trans Turn.kept Turn.thinks
#assert_std_axioms anybody_runs_it one_thought Turns.append Turns.agent Turns.kept mind_changes Turns.thinks adopted_in_its_time IsMembrane.of_same IsMembrane.gives
  self_optimizing_agent_ratchet_converges_and_preserves_floor settles finder_is_paid earned_by_an_offer proof_names_one_finder no_second_prize no_ransom

end PanZk.ZkLean.AutonomousBountyLoop
