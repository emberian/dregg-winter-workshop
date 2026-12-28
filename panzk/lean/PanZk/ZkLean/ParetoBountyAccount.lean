-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import PanZk.ZkLean.DirectCircuit

/-!
# PanZk.ZkLean.ParetoBountyAccount — an account that pays whoever makes its circuit cheaper

A `Contract` has a circuit in force, the count of lamports it has released, a principal, and a bounty. There are three moves:

* `fund`: anybody adds to the principal or the bounty;
* `pay`: the owner releases what the circuit accepts, out of the principal;
* `improve`: anybody puts another circuit in force, on a proof of `Ratchets` about the one in force and theirs
  (`PanZk.ZkLean.ParetoRatchetFloor`), if every private wire of theirs follows from the two counts (`DirectCircuit.direct`), and is paid
  `prize`: `reward` lamports for each constraint row saved, or what is left of the bounty.

`Ratchets` alone would let a stranger lock the owner out. It holds of a circuit that makes the same payments and also asks for two factors of a
number (`DirectCircuit.locked_ratchets`), and only its author has the wires of a payment.

`Run` is any number of moves by anybody, with what was paid in prizes. Over every run:

* `books`: the principal changes by what was funded and what was paid, never by a prize; the bounty by what was funded and the
  prizes. `principal_conservation_under_any_ratchet_sequence` is the case of improvements alone;
* `keeps_floor`: a circuit admitted for a floor (`VaultAdmits`) stays admitted, and the updates accepted are those of the first
  circuit. So one floor proof, about the first circuit, does for all that follow, and each is a verifier admitted for the
  treasury's identity (`AgileVerifier.vault_admits_agile`);
* `exit_live`: while the principal covers the cap there is a payment of a lamport or more, whoever improved the circuit;
* `owner_finds_the_way_out`: and the owner has it. The private wires of that payment are the ones that `DirectCircuit.wires` computes from the
  counts before and after, and each of them fits in 64 bits. For a count that fits, `found_by_trying` decides whether an amount can
  be paid by comparing it with the remaining principal and checking the gates once;
* `prizes_bounded`: the prizes are at most `reward` for each row by which the circuit is cheaper at the end. Going there in more
  steps earns nothing more, and `surplus_stays`: a bounty beyond that is nobody's. `no_bounce`: no circuit is in force again once it was improved on;
* `prizes_exact`: with a bounty that covers the rows there are, they are exactly that, whatever the steps.
-/

namespace PanZk.ZkLean.ParetoBountyAccount

set_option autoImplicit false

open PanZk.ZkLean.VkRefinement (CircuitDesc CircuitSat add)
open PanZk.ZkLean.VaultFloor (FloorSpec VaultAdmits allows_iff add_eq)
open PanZk.ZkLean.ParetoRatchetFloor
open PanZk.ZkLean.DirectCircuit (direct wires rowsOf direct_wires accepts_iff_wires)

structure Contract where
  circuit : CircuitDesc
  /-- Lamports paid out so far: what the circuit takes from before to after. -/
  released : Nat
  principal : Nat
  bounty : Nat

inductive Move where
  | fund (principal bounty : Nat)
  | pay (amount : Nat)
  | improve (next : CircuitDesc)

noncomputable section

/-- What an improvement to `next` earns. -/
def prize (reward : Nat) (s : Contract) (next : CircuitDesc) : Nat :=
  min s.bounty (reward * (cost s.circuit - cost next))

/-- What a move pays in prizes. -/
def Move.won (reward : Nat) (s : Contract) : Move → Nat
  | .improve next => prize reward s next
  | _ => 0

/-- What a move puts into the account, less what it takes out. -/
def Move.gain (reward : Nat) (s : Contract) : Move → Int
  | .fund p b => (p : Int) + b
  | .pay w => -(w : Int)
  | .improve next => -(prize reward s next : Int)

def Move.toPrincipal : Move → Nat
  | .fund p _ => p
  | _ => 0
def Move.toBounty : Move → Nat
  | .fund _ b => b
  | _ => 0
def Move.paid : Move → Nat
  | .pay w => w
  | _ => 0
/-- One for an improvement. -/
def Move.improves : Move → Nat
  | .improve _ => 1
  | _ => 0

def sumOf (f : Move → Nat) : List Move → Nat
  | [] => 0
  | m :: l => f m + sumOf f l

/-- **One move.** That the owner signed a payment, and who is paid, is not said here. -/
inductive Step (reward : Nat) (s : Contract) : Move → Contract → Prop where
  | fund (p b : Nat) : Step reward s (.fund p b) { s with principal := s.principal + p, bounty := s.bounty + b }
  | pay (w : Nat) (sat : Accepts s.circuit s.released (s.released + w)) (has : w ≤ s.principal) :
      Step reward s (.pay w) { s with released := s.released + w, principal := s.principal - w }
  | improve (next : CircuitDesc) (proved : Ratchets (.mk s.circuit next)) (found : direct next = true) :
      Step reward s (.improve next) { s with circuit := next, bounty := s.bounty - prize reward s next }

/-- Moves one after another, and what they paid in prizes. -/
inductive Run (reward : Nat) : Contract → List Move → Nat → Contract → Prop where
  | nil (s : Contract) : Run reward s [] 0 s
  | cons {s s' s'' : Contract} {m : Move} {ms : List Move} {n : Nat} (one : Step reward s m s') (rest : Run reward s' ms n s'') :
      Run reward s (m :: ms) (m.won reward s + n) s''

variable {reward : Nat} {s s' : Contract} {m : Move} {ms : List Move} {n : Nat}

theorem Run.append {t : Contract} {l : List Move} {k : Nat} (a : Run reward s ms n s') (b : Run reward s' l k t) :
    Run reward s (ms ++ l) (n + k) t := by
  induction a with
  | nil => simpa using b
  | cons one _ ih => rw [Nat.add_assoc]; exact .cons one (ih b)

theorem prize_le_bounty (next : CircuitDesc) : prize reward s next ≤ s.bounty := Nat.min_le_left _ _

/-- What the account holds for its principal and its bounty changes by what a move puts in, less what it takes out. -/
theorem Step.gains (h : Step reward s m s') :
    ((s'.principal + s'.bounty : Nat) : Int) = ((s.principal + s.bounty : Nat) : Int) + m.gain reward s := by
  cases h with
  | fund p b => simp only [Move.gain]; omega
  | pay w _ has => simp only [Move.gain]; omega
  | improve next _ => have := prize_le_bounty (reward := reward) (s := s) next; simp only [Move.gain]; omega

/-! ## The principal and the bounty -/

/-- **The books of a contract.** Prizes come out of the bounty and out of nothing else. -/
theorem books (h : Run reward s ms n s') :
    s'.principal + sumOf Move.paid ms = s.principal + sumOf Move.toPrincipal ms ∧
      s'.released = s.released + sumOf Move.paid ms ∧ s'.bounty + n = s.bounty + sumOf Move.toBounty ms := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | @cons s _ _ _ _ _ one _ ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    cases one with
    | fund p b => simp only [sumOf, Move.paid, Move.toPrincipal, Move.toBounty, Move.won] at *; omega
    | pay w _ has => simp only [sumOf, Move.paid, Move.toPrincipal, Move.toBounty, Move.won] at *; omega
    | improve next _ =>
      have := prize_le_bounty (reward := reward) (s := s) next
      simp only [sumOf, Move.paid, Move.toPrincipal, Move.toBounty, Move.won] at *; omega

/-- **Improvements never touch the principal**, however many there are and whoever sends them: it is what it was, nothing was
released, and all they were paid came out of the bounty. -/
theorem principal_conservation_under_any_ratchet_sequence (h : Run reward s ms n s') (only : ∀ m ∈ ms, ∃ next, m = .improve next) :
    s'.principal = s.principal ∧ s'.released = s.released ∧ s'.bounty + n = s.bounty := by
  have none_ : ∀ l : List Move, (∀ m ∈ l, ∃ next, m = .improve next) →
      sumOf Move.paid l = 0 ∧ sumOf Move.toPrincipal l = 0 ∧ sumOf Move.toBounty l = 0 := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨rfl, rfl, rfl⟩
    | cons m l ih =>
      intro hl
      obtain ⟨next, rfl⟩ := hl m List.mem_cons_self
      simpa [sumOf, Move.paid, Move.toPrincipal, Move.toBounty] using ih fun m hm => hl m (List.mem_cons_of_mem _ hm)
  have b := books h
  obtain ⟨z1, z2, z3⟩ := none_ ms only
  omega

/-! ## The floor -/

/-- The circuit at the end accepts what the first one did, and costs a row less for each improvement at least. -/
theorem same_updates (h : Run reward s ms n s') :
    (∀ i o, Accepts s'.circuit i o ↔ Accepts s.circuit i o) ∧ cost s'.circuit + sumOf Move.improves ms ≤ cost s.circuit := by
  induction h with
  | nil => exact ⟨fun _ _ => Iff.rfl, Nat.le_refl _⟩
  | cons one _ ih =>
    obtain ⟨i1, i2⟩ := ih
    cases one with
    | fund | pay => exact ⟨i1, by simpa [sumOf, Move.improves] using i2⟩
    | improve next proved =>
      obtain ⟨r1, r2, _⟩ := ratchets_iff.1 proved
      exact ⟨fun i o => (i1 i o).trans (r1 i o).symm, by simp only [sumOf, Move.improves] at *; omega⟩

/-- **A floor proof about the first circuit is one about every circuit that is ever in force.** -/
theorem keeps_floor {f : FloorSpec} (h : Run reward s ms n s') (adm : VaultAdmits (.mk f s.circuit)) :
    VaultAdmits (.mk f s'.circuit) := by
  rw [admits_iff] at adm ⊢
  have same := (same_updates h).1
  exact ⟨fun i o a => adm.1 i o ((same i o).1 a), fun i => (adm.2 i).imp fun _ a => (same i _).2 a⟩

/-- **The way out is there**: while the principal covers the cap, a payment of a lamport or more and no more than the cap. -/
theorem exit_live {unit count : Nat} (adm : VaultAdmits (.mk (.mk unit count) s.circuit)) (has : unit * count ≤ s.principal) :
    ∃ w s', 0 < w ∧ w ≤ unit * count ∧ Step reward s (.pay w) s' := by
  obtain ⟨safe, live⟩ := admits_iff _ _ |>.1 adm
  obtain ⟨w, a⟩ := live s.released
  have cap := (allows_iff.1 (safe _ _ a)).2
  rw [add_eq] at a cap
  have : w.succ ≤ unit * count := by omega
  exact ⟨w.succ, _, Nat.succ_pos w, this, .pay _ a (Nat.le_trans this has)⟩

/-- **Nobody's improvements take the way out from the owner**, or let a payment go over the cap. -/
theorem exit_live_after {unit count : Nat} (h : Run reward s ms n s') (adm : VaultAdmits (.mk (.mk unit count) s.circuit))
    (has : unit * count ≤ s'.principal) : ∃ w t, 0 < w ∧ w ≤ unit * count ∧ Step reward s' (.pay w) t :=
  exit_live (keeps_floor h adm) has

/-- Every circuit that is ever in force has its wires in the open, if the first one does. -/
theorem keeps_direct (h : Run reward s ms n s') (d : direct s.circuit = true) : direct s'.circuit = true := by
  induction h with
  | nil => exact d
  | cons one _ ih =>
    cases one with
    | fund | pay => exact ih d
    | improve next _ found => exact ih found

/-- **The owner has the way out, and not only its author.** After any moves by anybody, while the principal covers the cap and the count has room for it, there
is a payment of a lamport or more whose private wires are computed from the two counts alone, each a word. -/
theorem owner_finds_the_way_out {unit count : Nat} (h : Run reward s ms n s') (adm : VaultAdmits (.mk (.mk unit count) s.circuit))
    (d : direct s.circuit = true) (has : unit * count ≤ s'.principal) (room : s'.released + unit * count < 2 ^ 64) :
    ∃ w t, 0 < w ∧ w ≤ unit * count ∧ Step reward s' (.pay w) t ∧
      CircuitSat s'.circuit s'.released (s'.released + w) (wires s'.circuit s'.released (s'.released + w)) ∧
      ∀ j k, j < rowsOf s'.circuit → wires s'.circuit s'.released (s'.released + w) j k < 2 ^ 64 := by
  obtain ⟨w, t, pos, cap, st⟩ := exit_live_after h adm has
  have a : Accepts s'.circuit s'.released (s'.released + w) := by cases st with | pay _ sat _ => exact sat
  exact ⟨w, t, pos, cap, st, direct_wires (keeps_direct h d) (by omega) (by omega) a⟩

/-- After any run, payment is possible exactly when the remaining principal covers it
and the wires computed from the two counts satisfy the circuit. -/
theorem found_by_trying (h : Run reward s ms n s') (d : direct s.circuit = true) {w : Nat} (room : s'.released + w < 2 ^ 64) :
    (∃ t, Step reward s' (.pay w) t) ↔ w ≤ s'.principal ∧
      CircuitSat s'.circuit s'.released (s'.released + w) (wires s'.circuit s'.released (s'.released + w)) := by
  have test := accepts_iff_wires (i := s'.released) (keeps_direct h d) (by omega) room
  constructor
  · rintro ⟨t, st⟩
    cases st with
    | pay _ sat has => exact ⟨has, test.mp sat⟩
  · rintro ⟨has, sat⟩
    exact ⟨_, .pay w (test.mpr sat) has⟩

/-- The same valid wires permit payment only after one more lamport is funded.
Even a bounty of twenty cannot make up the missing lamport of principal. -/
#tooth tooth_bounty_cannot_fund_payment :
    let a : Contract := ⟨DirectCircuit.fourPays, 0, 19, 20⟩
    CircuitSat a.circuit 0 20 (wires a.circuit 0 20) ∧
      (¬ ∃ t, Step 1 a (.pay 20) t) ∧ ∃ t, Run 1 a [.fund 1 0, .pay 20] 0 t := by
  intro a
  have sat := (DirectCircuit.fourPays_accepts 0 20).mpr rfl
  refine ⟨(accepts_iff_wires (i := 0) (o := 20) DirectCircuit.fourPays_direct (by decide) (by decide)).mp sat, ?_,
    ⟨_, .cons (.fund 1 0) (.cons (.pay 20 sat (by decide : 20 ≤ 19 + 1)) (.nil _))⟩⟩
  rintro ⟨_, st⟩
  cases st with
  | pay _ _ has => exact (by decide : ¬ 20 ≤ 19) has

theorem pay_capped {unit count w : Nat} (adm : VaultAdmits (.mk (.mk unit count) s.circuit)) (h : Step reward s (.pay w) s') :
    w ≤ unit * count := by
  cases h with
  | pay _ sat _ => have := (allows_iff.1 ((admits_iff _ _ |>.1 adm).1 _ _ sat)).2; omega

/-! ## The prizes -/

theorem rows_saved {a b : Nat} (h : b ≤ a) : reward * (a - b) + reward * b = reward * a := by
  rw [← Nat.mul_add, Nat.sub_add_cancel h]

/-- **At most `reward` for each row saved in all.** An improvement cut into small ones earns no more than at once. -/
theorem prizes_bounded (h : Run reward s ms n s') : n + reward * cost s'.circuit ≤ reward * cost s.circuit := by
  induction h with
  | nil => simp
  | @cons s _ _ _ _ _ one _ ih =>
    cases one with
    | fund | pay => simpa [Move.won] using ih
    | improve next proved =>
      have := rows_saved (reward := reward) (Nat.le_of_lt (ratchets_iff.1 proved).2.1)
      have : prize reward s next ≤ reward * (cost s.circuit - cost next) := Nat.min_le_right _ _
      simp only [Move.won] at *; omega

/-- **What a bounty has beyond the rows there are stays for good**, whatever anybody does: no move but a prize takes from it. So a contract's book refuses to take it in (`PanZk.Zkvm.SolanaSquared.Contract.bounty_is_earned`). -/
theorem surplus_stays (h : Run reward s ms n s') : s.bounty + sumOf Move.toBounty ms ≤ s'.bounty + reward * cost s.circuit := by
  have := prizes_bounded h
  have := (books h).2.2
  omega

/-- **Exactly that**, when the bounty covers all the rows there are. -/
theorem prizes_exact (h : Run reward s ms n s') (covers : reward * cost s.circuit ≤ s.bounty) :
    n + reward * cost s'.circuit = reward * cost s.circuit := by
  induction h with
  | nil => simp
  | @cons s _ _ _ _ _ one _ ih =>
    cases one with
    | fund p b => simpa [Move.won] using ih (Nat.le_trans covers (Nat.le_add_right _ _))
    | pay => simpa [Move.won] using ih covers
    | improve next proved =>
      have saved := rows_saved (reward := reward) (Nat.le_of_lt (ratchets_iff.1 proved).2.1)
      have full : prize reward s next = reward * (cost s.circuit - cost next) := Nat.min_eq_right (by omega)
      have := ih (by show reward * cost next ≤ s.bounty - prize reward s next; omega)
      simp only [Move.won] at *; omega

/-- **No circuit comes back**: after an improvement, whatever follows, another circuit is in force than before it. So a prize is
not to be had twice for the same rows. -/
theorem no_bounce (h : Run reward s ms n s') (some_ : 0 < sumOf Move.improves ms) : s'.circuit ≠ s.circuit := by
  intro e
  have := (same_updates h).2
  rw [e] at this; omega

/-! ## What is not taken -/

/-- A circuit that costs as much or more is put in force by nobody. -/
theorem no_dearer {next : CircuitDesc} (h : cost s.circuit ≤ cost next) : ¬ Step reward s (.improve next) s' := by
  intro st; cases st with
  | improve _ proved => exact not_ratchets_of_cost h proved

/-- Nor one that accepts an update the circuit in force does not, or lacks one that it accepts. -/
theorem no_other {next : CircuitDesc} {i o : Nat} (h : ¬ (Accepts s.circuit i o ↔ Accepts next i o)) :
    ¬ Step reward s (.improve next) s' := by
  intro st; cases st with
  | improve _ proved => exact h ((ratchets_iff.1 proved).1 i o)

/-- **Nor one whose payments only its author can make**, though a certificate of `Ratchets` may be there for it. -/
theorem no_locked (m : Nat) : ¬ Step reward s (.improve (DirectCircuit.lockedPay m)) s' := by
  intro st; cases st with
  | improve _ _ found => rw [DirectCircuit.locked_not_direct] at found; cases found

/-- `1 + 0 = 0`: cheaper than any, and it pays nobody. -/
theorem no_dead {f : FloorSpec} (adm : VaultAdmits (.mk f s.circuit)) :
    ¬ Step reward s (.improve (.mk (.succ .zero) (.cons (.add (.lit (.succ .zero)) (.lit .zero) (.lit .zero)) .nil))) s' := by
  intro st; cases st with
  | improve _ proved => exact dead_not_ratchets adm.2 proved

end

#assert_std_axioms books principal_conservation_under_any_ratchet_sequence same_updates keeps_floor exit_live exit_live_after
  keeps_direct owner_finds_the_way_out found_by_trying tooth_bounty_cannot_fund_payment no_locked pay_capped prizes_bounded surplus_stays prizes_exact no_bounce no_dearer no_other no_dead

end PanZk.ZkLean.ParetoBountyAccount
