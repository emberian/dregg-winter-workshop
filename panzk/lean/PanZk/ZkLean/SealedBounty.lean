-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import PanZk.ZkLean.AutonomousBountyLoop
import PanZk.ZkLean.SkewRatchetBounty
import PanZk.Zkvm.SlotEncryption

/-!
# PanZk.ZkLean.SealedBounty — who is paid for a circuit that others can read

A bounty pays the finder that an offer names, and the reason in an offer is a list of passes that anybody can write down again
under another name. So on a board that everybody reads, whoever is ahead of an offer in the batch takes its prize
(`Loop.open_offer_is_front_run`, `Skew.open_offer_is_front_run`). That a proof names one finder does not stop it.

What stops it is the order in which things happen (`panzk_zkvm::solana_squared::bounty_hunter::seal`, `solana-squared-node`'s `inputs`):

1. an offer travels in an envelope under a ticket of the committee;
2. a quorum locks all that a batch takes in, the envelope among it, and only then do the seats that are not corrupt give their keys of that ticket
   (`SlotEncryption.SingleUseReleaseRule`);
3. what the envelope holds runs in that batch.

The game. A front-runner sees the envelope and the keys of the seats that it has, and puts ahead of the offer whatever it makes of them: offers in clear, and
envelopes, which are opened with the rest. A copy of the envelope itself is under the same ticket, and one ticket opens one envelope. `Hides` is what is asked
of the encryption: with fewer than `t` seats, what the front-runner's items come to is the same whether the envelope holds the offer or a decoy, but for `ε` of the
coins, for the front-runners and events in `Can`. For an encryption that rests on a problem being hard, `Can` is what can be computed. No proof here says it of the lattice envelope.

* `Loop.sealed_offer_is_paid`, `Skew.sealed_offer_is_paid`: a front-runner is paid as often as it would be ahead of a decoy, so for what it finds by itself; and
  the finder has the whole prize, with nobody paid for that circuit afterwards, but as often as somebody finds a lighter one by themselves. The event is of the
  batch that opens the envelope. Once it ran, all may read the circuit, and `Paid` says of every history from there that a copy earns nothing.
* An offer that a locked batch left out stays shut by the same theorem: `Shut.out` is of the batches locked so far, whether there are none or none has its ticket.
* `Pad`: an encryption that hides from one seat and opens to two, so that `Hides` and `Shut` are met together; `demo_is_paid` is the game with it.
* `one_lap`: the agent pays its bounty, chooses the lighter brain, somebody is paid for it, and it goes in when its time has come and not before.

An offer whose circuit in force was replaced before it in the batch is opened and earns nothing, and what it holds is then known to all.
-/

namespace PanZk.ZkLean.SealedBounty

set_option autoImplicit false

open PanZk.Zkvm.FractalSolanaSquared (cnt)
open PanZk.Zkvm.BlindSequencing (Votes Locked)
open PanZk.Zkvm.SlotEncryption (TicketId SingleUseReleaseRule cnt_mono)

/-! ## The game -/

/-- Envelopes under one ticket. `T` are the coins of the seats' keys and of the sender, each equally likely. -/
structure Sealing (T A C R : Type) where
  tapes : List T
  encrypt : T → A → C
  opens : T → C → Option A
  /-- What a seat's key of the ticket is. -/
  share : T → Nat → R

section Game

variable {T A C R : Type}

/-- What there is to see before the batch opens: the envelope, and the keys of the seats in `S`. -/
def Sealing.view (Z : Sealing T A C R) (n : Nat) (S : Nat → Bool) (τ : T) (a : A) : C × List (Nat × R) :=
  (Z.encrypt τ a, ((List.range n).filter S).map fun i => (i, Z.share τ i))

/-- What a front-runner sends for what it sees: offers in clear, and envelopes. -/
abbrev Front (A C R : Type) := C × List (Nat × R) → List (A ⊕ C)

open Classical in
/-- What another envelope opens to. One ticket opens one envelope, so a copy of the first opens to nothing. -/
noncomputable def Sealing.beside (Z : Sealing T A C R) (τ : T) (a : A) (c : C) : Option A := if c = Z.encrypt τ a then none else Z.opens τ c

/-- What the front-runner's items come to when the batch is opened. -/
noncomputable def Sealing.ahead (Z : Sealing T A C R) (n : Nat) (S : Nat → Bool) (front : Front A C R) (τ : T) (a : A) : List A :=
  (front (Z.view n S τ a)).filterMap (Sum.elim some (Z.beside τ a))

/-- The batch: the front-runner's items, and then what the envelope holds. -/
noncomputable def Sealing.batch (Z : Sealing T A C R) (n : Nat) (S : Nat → Bool) (front : Front A C R) (τ : T) (a : A) : List A :=
  Z.ahead n S front τ a ++ (Z.opens τ (Z.encrypt τ a)).toList

open Classical in
/-- Of how many tapes `E` is true. -/
noncomputable def Sealing.chances (Z : Sealing T A C R) (E : T → Prop) : Nat := Z.tapes.countP fun τ => decide (E τ)

open Classical in
theorem Sealing.chances_mono (Z : Sealing T A C R) {E F : T → Prop} (h : ∀ τ, E τ → F τ) : Z.chances E ≤ Z.chances F :=
  List.countP_mono_left fun τ _ e => decide_eq_true (h τ (of_decide_eq_true e))

theorem Sealing.chances_eq_zero (Z : Sealing T A C R) (E : T → Prop) : Z.chances E = 0 ↔ ∀ τ ∈ Z.tapes, ¬ E τ := by
  simp [Sealing.chances, List.countP_eq_zero]

/-- **Fewer than `t` seats cannot tell `a` from `b`**, by anything that their items come to, but for `ε` of the tapes. -/
def Sealing.Hides (Z : Sealing T A C R) (Can : Front A C R → (List A → Prop) → Prop) (n t ε : Nat) (a b : A) : Prop :=
  ∀ S, cnt n S < t → ∀ front E, Can front E → Z.chances (fun τ => E (Z.ahead n S front τ a)) ≤ Z.chances (fun τ => E (Z.ahead n S front τ b)) + ε

/-- **The ticket is not opened yet.** The seats that are not corrupt keep the release rule, no batch that is locked has the ticket, and the front-runner has the keys
of the corrupt seats and of those that gave theirs. -/
structure Shut (n q t f : Nat) (corrupt : Nat → Bool) (V : Votes) (included : Nat → TicketId → Bool) (rel : TicketId → Nat → Bool) (tk : TicketId)
    (S : Nat → Bool) : Prop where
  rule : SingleUseReleaseRule n q corrupt V included rel
  few : cnt n corrupt ≤ f
  less : f < t
  out : ∀ r v, Locked n q V r v → included v tk = false
  has : ∀ i, i < n → S i = true → corrupt i = true ∨ rel tk i = true

variable {n q t f ε : Nat} {corrupt : Nat → Bool} {V : Votes} {included : Nat → TicketId → Bool} {rel : TicketId → Nat → Bool} {tk : TicketId}
  {S : Nat → Bool}

/-- So it has fewer than `t`. -/
theorem Shut.below (h : Shut n q t f corrupt V included rel tk S) : cnt n S < t := by
  refine Nat.lt_of_le_of_lt (Nat.le_trans (cnt_mono n S corrupt fun i hi s => ?_) h.few) h.less
  rcases h.has i hi s with c | r
  · exact c
  · cases c : corrupt i with
    | true => rfl
    | false =>
      obtain ⟨r', v, hv, inc⟩ := h.rule i tk c r
      rw [h.out r' v hv] at inc
      cases inc

/-- What is lost to a front-runner is lost ahead of a decoy too, but for `ε`. -/
theorem Sealing.no_better {Z : Sealing T A C R} {Can : Front A C R → (List A → Prop) → Prop} {a b : A} (hide : Z.Hides Can n t ε a b)
    (shut : Shut n q t f corrupt V included rel tk S) (reads : ∀ τ, Z.opens τ (Z.encrypt τ a) = some a) {front : Front A C R}
    {Lost Beaten : List A → Prop} (can : Can front Beaten) (lost : ∀ l, Lost (l ++ [a]) → Beaten l) :
    Z.chances (fun τ => Lost (Z.batch n S front τ a)) ≤ Z.chances (fun τ => Beaten (Z.ahead n S front τ b)) + ε := by
  refine Nat.le_trans (Z.chances_mono fun τ h => lost _ ?_) (hide S shut.below front Beaten can)
  simpa only [Sealing.batch, reads, Option.toList_some] using h

end Game

/-! ## The bounty of an agent on its brain -/

namespace Loop

open AutonomousBountyLoop
open PanZk.Zkvm.SolanaSquared (Key)

variable {M P : Type} {S : Setting M P} {w u v : World M}

open Classical in
/-- An offer in a batch: it is taken, or nothing happens. -/
noncomputable def offered (S : Setting M P) (w : World M) (x : Offer P) : World M := if Takes S w x then w.after S x.claim.new x.claim.finder else w

noncomputable def played (S : Setting M P) (w : World M) (l : List (Offer P)) : World M := l.foldl (offered S) w

theorem offered_turns (w : World M) (x : Offer P) : Turns S w (offered S w x) := by
  unfold offered
  split
  · rename_i h; exact .cons (.hunt x h) (.nil _)
  · exact .nil _

theorem played_turns : ∀ (l : List (Offer P)) (w : World M), Turns S w (played S w l)
  | [], w => .nil w
  | x :: l, w => (offered_turns w x).append (played_turns l (offered S w x))

/-- Offers do nothing, or put a lighter brain in force. -/
theorem played_idle : ∀ (l : List (Offer P)) (w : World M), (played S w l).brain = w.brain → played S w l = w
  | [], _, _ => rfl
  | x :: l, w, e => by
    by_cases h : Takes S w x
    · have k := (played_turns (S := S) l (offered S w x)).kept
      have one : offered S w x = w.after S x.claim.new x.claim.finder := by unfold offered; exact ite_eq_left h
      have k0 := (Turn.hunt x h).kept
      have a := k0.lighter
      have b := k.lighter
      have c := k.counts
      have e' : (played S (offered S w x) l).brain = w.brain := e
      rw [e'] at b
      rw [one] at b c
      dsimp only [World.after] at a b c
      omega
    · have one : offered S w x = w := by unfold offered; exact ite_eq_right h
      have e' : (played S (offered S w x) l).brain = w.brain := e
      show played S (offered S w x) l = w
      rw [one] at e' ⊢
      exact played_idle l w e'

/-- **The finder of `x` has the whole prize that `x` earns at `w`**, its brain is in force, and whatever anybody does afterwards, no offer of that brain or of one as heavy is
taken from anybody. -/
def Paid (S : Setting M P) (w : World M) (x : Offer P) (u : World M) : Prop :=
  u.earned x.claim.finder = w.earned x.claim.finder + S.prize w x.claim.new ∧ u.brain = x.claim.new ∧
    ∀ v, Turns S u v → ∀ y : Offer P, x.claim.new.weight S.asks.weights ≤ y.claim.new.weight S.asks.weights → ¬ Takes S v y

theorem paid_of_idle {x : Offer P} (takes : Takes S w x) {l : List (Offer P)} (idle : (played S w l).brain = w.brain) :
    Paid S w x (played S w (l ++ [x])) := by
  have e : played S w (l ++ [x]) = w.after S x.claim.new x.claim.finder := by
    unfold played
    rw [List.foldl_append]
    show offered S (played S w l) x = _
    rw [played_idle l w idle]
    unfold offered
    exact ite_eq_left takes
  rw [e]
  refine ⟨by simp [World.after], rfl, fun v run y heavy again => ?_⟩
  have no := no_second_prize run heavy y.claim.finder y.proof
  have same : y.claim = ⟨v.brain, y.claim.new, y.claim.finder⟩ := by rw [← again.current]
  rw [← same, again.proved] at no
  cases no

/-- **Whoever is ahead of a sealed offer earns by it nothing.** A front-runner with fewer than `t` seats, that puts whatever it likes ahead of the offer `x` after seeing its
envelope, is paid in no more tapes than if the envelope held a decoy, but for `ε`; and `x` is paid whole, once and for all, but in those tapes where the front-runner puts a lighter
brain in force ahead of a decoy. -/
theorem sealed_offer_is_paid {T C R : Type} {Z : Sealing T (Offer P) C R} {Can : Front (Offer P) C R → (List (Offer P) → Prop) → Prop}
    {n q t f ε : Nat} {corrupt : Nat → Bool} {V : Votes} {included : Nat → TicketId → Bool} {rel : TicketId → Nat → Bool} {tk : TicketId} {seats : Nat → Bool}
    {x decoy : Offer P} (hide : Z.Hides Can n t ε x decoy) (shut : Shut n q t f corrupt V included rel tk seats)
    (reads : ∀ τ, Z.opens τ (Z.encrypt τ x) = some x) (takes : Takes S w x) (front : Front (Offer P) C R) (thief : Key)
    (can : Can front fun l => (played S w l).earned thief ≠ w.earned thief) (can' : Can front fun l => (played S w l).brain ≠ w.brain) :
    Z.chances (fun τ => (played S w (Z.ahead n seats front τ x)).earned thief ≠ w.earned thief) ≤
        Z.chances (fun τ => (played S w (Z.ahead n seats front τ decoy)).earned thief ≠ w.earned thief) + ε ∧
      Z.chances (fun τ => ¬ Paid S w x (played S w (Z.batch n seats front τ x))) ≤
        Z.chances (fun τ => (played S w (Z.ahead n seats front τ decoy)).brain ≠ w.brain) + ε :=
  ⟨hide seats shut.below front _ can,
    Sealing.no_better (Lost := fun l => ¬ Paid S w x (played S w l)) hide shut reads can' fun _ lost idle => lost (paid_of_idle takes idle)⟩

/-- **The passes of an offer do for whoever names themselves**: the same list is accepted under any finder. -/
theorem replays_any_finder {A : Asks} {c : Claim} {p : ReplayProof} (ok : (replays A).accepts c p = true) (finder : Key) :
    (replays A).accepts { c with finder := finder } ⟨{ c with finder := finder }, p.passes⟩ = true := by
  obtain ⟨goal, passes⟩ := p
  have e : goal = c := (replays A).checked_goal ok
  subst e
  simp only [Checker.accepts, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
  exact ⟨rfl, ok.2⟩

/-- **On a board that all can read the thief is paid**, by the checker that replays passes: it writes the same passes under its own name, is ahead, has the whole prize, and
the offer that it copied is not taken. -/
theorem open_offer_is_front_run {S : Setting M ReplayProof} (replayed : S.checker = replays S.asks) {x : Offer ReplayProof} (takes : Takes S w x)
    (thief : Key) (other : thief ≠ x.claim.finder) :
    let y : Offer ReplayProof := ⟨thief, { x.claim with finder := thief }, ⟨{ x.claim with finder := thief }, x.proof.passes⟩⟩
    let u := played S w [y, x]
    u.earned thief = w.earned thief + S.prize w x.claim.new ∧ u.earned x.claim.finder = w.earned x.claim.finder ∧ ¬ Takes S (played S w [y]) x := by
  intro y
  have ty : Takes S w y := ⟨takes.current, rfl, by
    have p := takes.proved
    rw [replayed] at p ⊢
    exact replays_any_finder p thief⟩
  have one : played S w [y] = w.after S x.claim.new thief := by
    show offered S w y = _
    unfold offered
    exact ite_eq_left ty
  have refused : ¬ Takes S (played S w [y]) x := by
    rw [one]
    intro again
    have l := (S.checker.sound _ _ takes.proved).lighter
    rw [again.current] at l
    exact Nat.lt_irrefl _ l
  have two : played S w [y, x] = played S w [y] := by
    show offered S (played S w [y]) x = _
    unfold offered
    exact ite_eq_right refused
  dsimp only
  refine ⟨?_, ?_, refused⟩ <;> rw [two, one]
  · simp [World.after]
  · simp [World.after, Ne.symm other]

end Loop

/-! ## The bounty of an account on its kernel -/

namespace Skew

open SkewRatchetBounty

variable {W : Dsig.Compiler.SlabSupercompile.Weights} {fns : Dsig.Compiler.SlabCall.Fns} {budgets : Budgets} {reward : Nat}

theorem _root_.PanZk.ZkLean.SkewRatchetBounty.ReifiedSkewRatchetCert.lighter {old new : Kernel} (cert : ReifiedSkewRatchetCert W fns budgets old new) :
    new.cost W < old.cost W := by
  have a := cert.ratchets.1.cost_strict
  have b := cert.ratchets.1.drop_pos
  omega

/-- An admitted improvement, with the kernels that it is of. -/
structure Found (W : Dsig.Compiler.SlabSupercompile.Weights) (fns : Dsig.Compiler.SlabCall.Fns) (budgets : Budgets) where
  old : Kernel
  new : Kernel
  cert : ReifiedSkewRatchetCert W fns budgets old new

/-- The account, and what each finder was paid. -/
structure Desk where
  contract : Contract
  earned : Digest → Nat

def Desk.after (reward : Nat) (d : Desk) (x : Found W fns budgets) : Desk :=
  let p := prize reward d.contract x.cert.cand.drop
  ⟨{ d.contract with kernel := x.new, bounty := d.contract.bounty - p }, fun k => if k = x.cert.cand.finder then d.earned k + p else d.earned k⟩

open Classical in
/-- An offer in a batch: it is of the kernel in force and is taken, or nothing happens. -/
noncomputable def offered (reward : Nat) (d : Desk) (x : Found W fns budgets) : Desk := if x.old = d.contract.kernel then d.after reward x else d

noncomputable def played (reward : Nat) (d : Desk) (l : List (Found W fns budgets)) : Desk := l.foldl (offered reward) d

/-- An offer that is taken is a move of the account that pays the finder. -/
theorem after_leg {d : Desk} {x : Found W fns budgets} (of : x.old = d.contract.kernel) :
    Leg W fns budgets reward d.contract (.improve x.new x.cert.cand.finder x.cert.cand.drop) (d.after reward x).contract := by
  obtain ⟨old, new, cert⟩ := x
  obtain ⟨c, e⟩ := d
  dsimp only at of
  subst of
  exact .improve new cert

theorem played_run : ∀ (l : List (Found W fns budgets)) (d : Desk), ∃ ms k, Run W fns budgets reward d.contract ms k (played reward d l).contract
  | [], d => ⟨[], 0, .nil _⟩
  | x :: l, d => by
    obtain ⟨ms, k, run⟩ := played_run l (offered reward d x)
    by_cases of : x.old = d.contract.kernel
    · have one : offered reward d x = d.after reward x := by unfold offered; exact ite_eq_left of
      rw [one] at run
      refine ⟨_, _, .cons (after_leg of) (?_ : Run W fns budgets reward _ ms k (played reward d (x :: l)).contract)⟩
      show Run W fns budgets reward _ ms k (played reward (offered reward d x) l).contract
      rw [one]; exact run
    · have one : offered reward d x = d := by unfold offered; exact ite_eq_right of
      refine ⟨ms, k, ?_⟩
      show Run W fns budgets reward _ ms k (played reward (offered reward d x) l).contract
      rw [one] at run ⊢; exact run

/-- No move makes the kernel dearer. -/
theorem run_cost {s s' : Contract} {ms : List Move} {k : Nat} (h : Run W fns budgets reward s ms k s') : s'.kernel.cost W ≤ s.kernel.cost W := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons one _ ih =>
    cases one with
    | fund | pay | refund => exact ih
    | improve next cert => exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right _ _) cert.ratchets.1.cost_strict)

theorem played_idle : ∀ (l : List (Found W fns budgets)) (d : Desk), (played reward d l).contract.kernel = d.contract.kernel → played reward d l = d
  | [], _, _ => rfl
  | x :: l, d, e => by
    have e' : (played reward (offered reward d x) l).contract.kernel = d.contract.kernel := e
    show played reward (offered reward d x) l = d
    by_cases of : x.old = d.contract.kernel
    · have one : offered reward d x = d.after reward x := by unfold offered; exact ite_eq_left of
      obtain ⟨ms, k, run⟩ := played_run (reward := reward) l (offered reward d x)
      have a := run_cost run
      have b : x.new.cost W < x.old.cost W := x.cert.lighter
      rw [e', one] at a
      dsimp only [Desk.after] at a
      rw [of] at b
      exact absurd a (Nat.not_le_of_lt b)
    · have one : offered reward d x = d := by unfold offered; exact ite_eq_right of
      rw [one] at e' ⊢
      exact played_idle l d e'

/-- **The finder of `x` has the whole prize that `x` earns at `d`**, its kernel is in force, and after any moves by anybody an improvement is of a lighter kernel than that. -/
def Paid (reward : Nat) (d : Desk) (x : Found W fns budgets) (u : Desk) : Prop :=
  u.earned x.cert.cand.finder = d.earned x.cert.cand.finder + prize reward d.contract x.cert.cand.drop ∧ u.contract.kernel = x.new ∧
    ∀ ms k s', Run W fns budgets reward u.contract ms k s' → ∀ next finder drop s'', Leg W fns budgets reward s' (.improve next finder drop) s'' →
      next.cost W < x.new.cost W

theorem paid_of_idle {d : Desk} {x : Found W fns budgets} (of : x.old = d.contract.kernel) {l : List (Found W fns budgets)}
    (idle : (played reward d l).contract.kernel = d.contract.kernel) : Paid reward d x (played reward d (l ++ [x])) := by
  have e : played reward d (l ++ [x]) = d.after reward x := by
    unfold played
    rw [List.foldl_append]
    show offered reward (played reward d l) x = _
    rw [played_idle l d idle]
    unfold offered
    exact ite_eq_left of
  rw [e]
  refine ⟨by simp [Desk.after], rfl, fun ms k s' run next finder drop s'' leg => ?_⟩
  have a : s'.kernel.cost W ≤ x.new.cost W := run_cost run
  cases leg with
  | improve _ cert =>
    have b := cert.ratchets.1.cost_strict
    have c := cert.ratchets.1.drop_pos
    omega

/-- **Whoever is ahead of a sealed improvement earns by it nothing**: `Loop.sealed_offer_is_paid` for an account with a kernel. -/
theorem sealed_offer_is_paid {T C R : Type} {Z : Sealing T (Found W fns budgets) C R}
    {Can : Front (Found W fns budgets) C R → (List (Found W fns budgets) → Prop) → Prop}
    {n q t f ε : Nat} {corrupt : Nat → Bool} {V : Votes} {included : Nat → TicketId → Bool} {rel : TicketId → Nat → Bool} {tk : TicketId} {seats : Nat → Bool}
    {x decoy : Found W fns budgets} {d : Desk} (hide : Z.Hides Can n t ε x decoy) (shut : Shut n q t f corrupt V included rel tk seats)
    (reads : ∀ τ, Z.opens τ (Z.encrypt τ x) = some x) (of : x.old = d.contract.kernel) (front : Front (Found W fns budgets) C R) (thief : Digest)
    (can : Can front fun l => (played reward d l).earned thief ≠ d.earned thief)
    (can' : Can front fun l => (played reward d l).contract.kernel ≠ d.contract.kernel) :
    Z.chances (fun τ => (played reward d (Z.ahead n seats front τ x)).earned thief ≠ d.earned thief) ≤
        Z.chances (fun τ => (played reward d (Z.ahead n seats front τ decoy)).earned thief ≠ d.earned thief) + ε ∧
      Z.chances (fun τ => ¬ Paid reward d x (played reward d (Z.batch n seats front τ x))) ≤
        Z.chances (fun τ => (played reward d (Z.ahead n seats front τ decoy)).contract.kernel ≠ d.contract.kernel) + ε :=
  ⟨hide seats shut.below front _ can,
    Sealing.no_better (Lost := fun l => ¬ Paid reward d x (played reward d l)) hide shut reads can' fun _ lost idle => lost (paid_of_idle of idle)⟩

/-- **On a board that all can read the thief is paid**: the improvement is admitted for whoever names themselves in it, and the one that was copied is then of a kernel that is no
longer in force. -/
theorem open_offer_is_front_run {d : Desk} {x : Found W fns budgets} (of : x.old = d.contract.kernel) (thief : Digest)
    (other : thief ≠ x.cert.cand.finder) :
    ∃ y : Found W fns budgets, y.old = x.old ∧ y.new = x.new ∧ y.cert.cand.finder = thief ∧
      (played reward d [y, x]).earned thief = d.earned thief + prize reward d.contract x.cert.cand.drop ∧
      (played reward d [y, x]).earned x.cert.cand.finder = d.earned x.cert.cand.finder := by
  obtain ⟨old, new, cert⟩ := x
  dsimp only at of other ⊢
  obtain ⟨copy, _, named, _, _, drop⟩ := claimed_of_checkSyntax { cert.cand with finder := thief } cert.syntax_ok (fun _ => 0)
  dsimp only at named drop
  have ne : ¬ old = new := by
    intro e
    have a : new.cost W < old.cost W := cert.lighter
    rw [e] at a
    exact Nat.lt_irrefl _ a
  have one : offered reward d (⟨old, new, copy⟩ : Found W fns budgets) = d.after reward (⟨old, new, copy⟩ : Found W fns budgets) := by
    unfold offered; exact ite_eq_left of
  have two : played reward d [(⟨old, new, copy⟩ : Found W fns budgets), ⟨old, new, cert⟩] = d.after reward (⟨old, new, copy⟩ : Found W fns budgets) := by
    show offered reward (offered reward d _) _ = _
    rw [one]
    unfold offered
    exact ite_eq_right ne
  refine ⟨⟨old, new, copy⟩, rfl, rfl, named, ?_, ?_⟩ <;> rw [two]
  · simp [Desk.after, named, drop]
  · simp [Desk.after, named, Ne.symm other]

end Skew

/-! ## An encryption that hides

Four seats, and two of them open. The seats' keys are the points of a line over the integers modulo 5, and its value at zero is added to what is sealed. -/

section Pad

variable {A : Type}

open Classical in
/-- `x` or `decoy` under the ticket (`inl`), or anything under a ticket of the sender's own (`inr`). -/
noncomputable def pad (x decoy : A) : Sealing (Fin 5 × Fin 5) A (Fin 5 ⊕ A) (Fin 5) where
  tapes := [0, 1, 2, 3, 4].flatMap fun k => [0, 1, 2, 3, 4].map fun s => (k, s)
  encrypt τ a := .inl (τ.1 + if a = x then 0 else 1)
  opens τ
    | .inl c => if c = τ.1 then some x else if c = τ.1 + 1 then some decoy else none
    | .inr a => some a
  share τ i := τ.1 + τ.2 * Fin.ofNat 5 (i + 1)

/-- Front-runners that send no envelope made out of the one they see. The pad has no check of its own on what it opens, which an envelope of the committee has. -/
def Plain (front : Front A (Fin 5 ⊕ A) (Fin 5)) (_ : List A → Prop) : Prop := ∀ seen c, .inr (.inl c) ∉ front seen

private def lines (m : Fin 5) (S : Nat → Bool) : List (Fin 5 × List (Nat × Fin 5)) :=
  ([0, 1, 2, 3, 4].flatMap fun k => [0, 1, 2, 3, 4].map fun s => (k, s)).map fun τ : Fin 5 × Fin 5 =>
    (τ.1 + m, ((List.range 4).filter S).map fun i => (i, τ.1 + τ.2 * Fin.ofNat 5 (i + 1)))

private def bits (a b c d : Bool) : Nat → Bool
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private theorem one_seat_sees_nothing : ∀ a b c d : Bool, cnt 4 (bits a b c d) < 2 → ∀ m m' : Bool,
    (lines (if m then 0 else 1) (bits a b c d)).Perm (lines (if m' then 0 else 1) (bits a b c d)) := by
  decide +kernel

/-- **One seat of the four cannot tell what is sealed**, on any tape. -/
theorem pad_hides (x decoy a b : A) : (pad x decoy).Hides Plain 4 2 0 a b := by
  classical
  intro S few front E plain
  have views : ∀ o : A, (pad x decoy).tapes.map (fun τ => (pad x decoy).view 4 S τ o) =
      (lines (if decide (o = x) then 0 else 1) (bits (S 0) (S 1) (S 2) (S 3))).map fun p => (.inl p.1, p.2) := by
    intro o
    by_cases h : o = x <;> simp only [h, decide_true, decide_false, ite_true, lines, List.map_map] <;>
      (apply List.map_congr_left; intro τ _; simp only [Sealing.view, pad, h, ite_true, ite_false, Function.comp]; rfl)
  have same := ((one_seat_sees_nothing (S 0) (S 1) (S 2) (S 3) few (decide (a = x)) (decide (b = x))).map
    fun p => ((.inl p.1 : Fin 5 ⊕ A), p.2))
  rw [← views a, ← views b] at same
  let know : Fin 5 ⊕ A → Option A := fun | .inl _ => none | .inr o => some o
  have told : ∀ τ o, (pad x decoy).ahead 4 S front τ o = (front ((pad x decoy).view 4 S τ o)).filterMap (Sum.elim some know) := by
    intro τ o
    unfold Sealing.ahead
    have no := plain ((pad x decoy).view 4 S τ o)
    generalize front ((pad x decoy).view 4 S τ o) = l at no
    induction l with
    | nil => rfl
    | cons i l ih =>
      have rest := ih fun c m => no c (List.mem_cons_of_mem _ m)
      match i with
      | .inl _ => simp only [List.filterMap_cons, Sum.elim_inl, rest]
      | .inr (.inl c) => exact absurd List.mem_cons_self (no c)
      | .inr (.inr e) => simp only [List.filterMap_cons, Sum.elim_inr, rest]; simp [Sealing.beside, pad, know]
  have count : ∀ o, (pad x decoy).chances (fun τ => E ((pad x decoy).ahead 4 S front τ o)) =
      ((pad x decoy).tapes.map fun τ => (pad x decoy).view 4 S τ o).countP fun v => decide (E ((front v).filterMap (Sum.elim some know))) := by
    intro o
    rw [List.countP_map]
    unfold Sealing.chances
    congr 1
    funext τ
    simp only [told, Function.comp]
  rw [count a, count b, same.countP_eq]
  exact Nat.le_refl _

theorem pad_reads (x decoy : A) (τ : Fin 5 × Fin 5) : (pad x decoy).opens τ ((pad x decoy).encrypt τ x) = some x := by simp [pad]

/-- **Two seats open it**: their keys are of one line, so `Hides` asks for no more seats than it may. -/
#tooth two_seats_open : ∀ i j : Fin 4, i ≠ j → ∀ k s k' s' : Fin 5,
    k + s * Fin.ofNat 5 (i.val + 1) = k' + s' * Fin.ofNat 5 (i.val + 1) → k + s * Fin.ofNat 5 (j.val + 1) = k' + s' * Fin.ofNat 5 (j.val + 1) → k = k' ∧ s = s' := by
  decide +kernel

/-- Seat 3 is corrupt, nothing is locked yet, and nobody has given a key. -/
theorem shut_before_the_lock (tk : TicketId) :
    Shut 4 3 2 1 (fun i => decide (i = 3)) ⟨fun _ _ _ => false, fun _ _ _ => false⟩ (fun _ _ => true) (fun _ _ => false) tk (fun i => decide (i = 3)) where
  rule := fun _ _ _ h => by cases h
  few := by decide
  less := by decide
  out := fun _ _ h => absurd h (by unfold Locked; simp [cnt])
  has := fun _ _ h => .inl h

end Pad

/-! ## One lap of the loop -/

section Lap

open AutonomousBountyLoop PanZk.Zkvm.SolanaSquared.Sovereign

/-- An agent that pays its bounty 500 and asks for the mind with the key 6, whatever it is told. -/
def lapHost : Host Unit where
  beacon _ := some 0#400
  seed _ _ := 0#400
  think _ _ _ := ⟨[], [.pay 9#400 500, .become 6#400]⟩
  verify _ _ _ _ := false
  read _ := ⟨[], []⟩
  answers _ := none
  digest
    | .vk d => d
    | .reflex _ => 0#400

def lapTerms : Terms := { least := 1, reserve := 100, epochCap := 1000, epochSlots := 100, bounty := 0, room := 4, words := 4, lapse := 50, delay := 5 }

/-- A brain's key is the number of its words. -/
def lap : Setting Unit ReplayProof where
  host := lapHost
  terms := lapTerms
  key b := BitVec.ofNat 400 b.circuit.numWords
  names _ := rfl
  home := 9#400
  asks := demoAsks
  checker := replays demoAsks

def lapStart : World Unit := { agent := { mind := .reflex () }, brain := twoProducts }

/-- The offer of `AutonomousBountyLoop`'s example. -/
def demoOffer : Offer ReplayProof := ⟨7#400, ⟨twoProducts, oneProduct, 7#400⟩, demoProof⟩

/-- The agent after so many of its moves: funded, a letter, the cut, the thought, and the payment collected. -/
def lapAgent : Nat → Agent Unit
  | 0 => lapStart.agent
  | k + 1 =>
    let m : Nat × Move Unit := match k with
      | 0 => (0, .fund 1000)
      | 1 => (0, .mail ⟨1#400, [], 1⟩)
      | 2 => (0, .cut)
      | 3 => (2, .crank none)
      | _ => (2, .collect 0)
    (step lapHost lapTerms m.1 (lapAgent k) m.2).getD (lapAgent k)

private theorem insAll_mem (l : List Nat) : ∀ m : Std.HashSet Nat, (∀ a ∈ l, (Dsig.Compiler.SlabCall.insAll m l).contains a = true) ∧
    ∀ a, m.contains a = true → (Dsig.Compiler.SlabCall.insAll m l).contains a = true := by
  induction l with
  | nil => exact fun _ => ⟨fun _ h => (nomatch h), fun _ h => h⟩
  | cons i l ih =>
    intro m
    obtain ⟨here, kept⟩ := ih (m.insert i)
    refine ⟨fun a h => ?_, fun a h => kept a (by simp only [Std.HashSet.contains_insert, h, Bool.or_true])⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact kept a (by simp)
    · exact here a h

/-- `Brain.runs` keeps the known words in a hash set, which the kernel does not compute. A list will do (`SkewRatchetBounty.checkL`). -/
theorem runs_of_checkL {n : Nat} {b : Brain} {l : List Nat} (h : SkewRatchetBounty.checkL b.whole.ix noFns b.inputs b.order = some l)
    (all : (List.range b.circuit.numWords).all l.contains = true) (given : (b.inputs.all fun i => (b.circuit.pubIoWords.take n).contains i) = true)
    (bounded : (b.circuit.pubIoWords.all fun i => decide (i < b.circuit.numWords)) = true) : b.runs n = true := by
  obtain ⟨after, hc, sub⟩ := SkewRatchetBounty.check_of_checkL b.whole.ix noFns b.order b.inputs l (Dsig.Compiler.SlabCall.insAll {} b.inputs)
    (insAll_mem b.inputs {}).1 h
  unfold Brain.runs Dsig.Compiler.SlabCall.Circuit.runOkFast
  rw [hc, bounded, Bool.and_true, given, Bool.and_true, List.all_eq_true]
  exact fun a ha => sub a (by simpa using List.all_eq_true.1 all a ha)

theorem demo_runs : oneProduct.runs demoAsks.given = true :=
  runs_of_checkL (l := [5, 4, 3, 0, 1, 2]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
theorem demo_accepted : (replays demoAsks).accepts ⟨twoProducts, oneProduct, 7#400⟩ demoProof = true := by
  show (decide (_ = _) && (_ && oneProduct.runs demoAsks.given && _ && _ && _)) = true
  rw [demo_runs]
  decide +kernel

/-- The world when the bounty has its lamports. -/
def lapFunded : World Unit := { lapStart with agent := lapAgent 5, escrow := 500, posted := 500 }

theorem lap_funded : Turns lap lapStart lapFunded := by
  refine .cons (.act (slot := 0) (m := .fund 1000) (t := lapAgent 1) (by decide +kernel) nofun nofun) ?_
  refine .cons (.act (slot := 0) (m := .mail ⟨1#400, [], 1⟩) (t := lapAgent 2) (by decide +kernel) nofun nofun) ?_
  refine .cons (.act (slot := 0) (m := .cut) (t := lapAgent 3) (by decide +kernel) nofun nofun) ?_
  refine .cons (.act (slot := 2) (m := .crank none) (t := lapAgent 4) (by decide +kernel) nofun nofun) ?_
  exact .cons (.post (slot := 2) (i := 0) (d := ⟨9#400, 500, .here, 50⟩) (t := lapAgent 5) (by decide +kernel) ⟨rfl, rfl⟩ (by decide +kernel)) (.nil _)

theorem demo_takes : Takes lap lapFunded demoOffer := ⟨rfl, rfl, demo_accepted⟩

set_option maxRecDepth 8000 in
/-- **One lap**: from an agent with no choice made, by turns of the loop, to one whose bounty paid 80 lamports to the finder 7. The brain that it paid for goes in at slot 5, which is the
cut's slot and the delay, and at slot 4 it does not. -/
theorem one_lap : ∃ u t, lapStart.agent.next = none ∧ Turns lap lapStart u ∧ u.brain = oneProduct ∧ u.earned 7#400 = 80 ∧
    step lap.host lap.terms 5 u.agent (.adopt (.vk (lap.key u.brain))) = some t ∧ t.mind = .vk (lap.key oneProduct) ∧
    step lap.host lap.terms 4 u.agent (.adopt (.vk (lap.key u.brain))) = none :=
  ⟨lapFunded.after lap oneProduct 7#400, { lapAgent 5 with mind := .vk 6#400, next := none }, rfl,
    lap_funded.append (.cons (.hunt demoOffer demo_takes) (.nil _)), rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The game, played**: seat 3 of four is the front-runner's, and it puts ahead of the sealed offer what it likes, but for envelopes made out of the one it sees. If it puts no lighter brain
in force ahead of a decoy, the finder 7 is paid on every tape. -/
theorem demo_is_paid (decoy : Offer ReplayProof) (front : Front (Offer ReplayProof) (Fin 5 ⊕ Offer ReplayProof) (Fin 5))
    (plain : ∀ seen c, .inr (.inl c) ∉ front seen)
    (knows : ∀ τ, (Loop.played lap lapFunded ((pad demoOffer decoy).ahead 4 (fun i => decide (i = 3)) front τ decoy)).brain = twoProducts) :
    ∀ τ ∈ (pad demoOffer decoy).tapes,
      Loop.Paid lap lapFunded demoOffer (Loop.played lap lapFunded ((pad demoOffer decoy).batch 4 (fun i => decide (i = 3)) front τ demoOffer)) := by
  classical
  have h := (Loop.sealed_offer_is_paid (pad_hides demoOffer decoy demoOffer decoy) (shut_before_the_lock ⟨0, 0⟩) (pad_reads demoOffer decoy) demo_takes front 8#400
    plain plain).2
  have none_ : (pad demoOffer decoy).chances (fun τ =>
      (Loop.played lap lapFunded ((pad demoOffer decoy).ahead 4 (fun i => decide (i = 3)) front τ decoy)).brain ≠ lapFunded.brain) = 0 :=
    (Sealing.chances_eq_zero _ _).2 fun τ _ h => h (knows τ)
  rw [none_] at h
  exact fun τ hτ => Classical.byContradiction ((Sealing.chances_eq_zero _ _).1 (Nat.le_zero.1 h) τ hτ)

set_option maxRecDepth 8000 in
/-- **The same offer in the open**: the finder 8 copies it, is ahead, and has the 80 lamports. -/
#tooth demo_is_stolen_in_the_open :
    let y : Offer ReplayProof := ⟨8#400, ⟨twoProducts, oneProduct, 8#400⟩, ⟨⟨twoProducts, oneProduct, 8#400⟩, factored⟩⟩
    (Loop.played lap lapFunded [y, demoOffer]).earned 8#400 = 80 ∧ (Loop.played lap lapFunded [y, demoOffer]).earned 7#400 = 0 := by
  have h := Loop.open_offer_is_front_run (S := lap) rfl demo_takes 8#400 (by decide +kernel)
  have prize : lapFunded.earned 8#400 + lap.prize lapFunded oneProduct = 80 := by decide +kernel
  exact ⟨h.1.trans prize, h.2.1⟩

end Lap

#assert_std_axioms Sealing.chances_mono Sealing.chances_eq_zero Shut.below Sealing.no_better
#assert_std_axioms Loop.offered_turns Loop.played_turns Loop.played_idle Loop.paid_of_idle Loop.sealed_offer_is_paid Loop.replays_any_finder Loop.open_offer_is_front_run
#assert_std_axioms SkewRatchetBounty.ReifiedSkewRatchetCert.lighter Skew.after_leg Skew.played_run Skew.run_cost Skew.played_idle Skew.paid_of_idle Skew.sealed_offer_is_paid Skew.open_offer_is_front_run
#assert_std_axioms one_seat_sees_nothing pad_hides pad_reads two_seats_open shut_before_the_lock insAll_mem runs_of_checkL demo_runs demo_accepted lap_funded demo_takes one_lap demo_is_paid
  demo_is_stolen_in_the_open

end PanZk.ZkLean.SealedBounty
