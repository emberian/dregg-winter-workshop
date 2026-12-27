-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.D12Ledger
import Dreggference.R1Composition
import PanZk.Bushel.AuthorizedCharge

/-!
# Buying from the proceeds of a managed R1 job

The ledger here is `D12Ledger.State`, stepped by `D12Ledger.step`, whose
admission the Rust ledger links (`D12Room.step64`, `room64`)
and whose transitions `d12_ledger_replays_lean_vectors` replays on
`ChainShieldedPool`. The worker's collection is `retain`: the PayWord
settlement of the channel with the ticket `commit_retained` installs in
the same append. A purchase is `purchase`: the private payment the wallet
builds once D12Room.split64 admits the split, releasing the ticket when it
is a circulation (`commit_circulation`).

What each proof states (`D12Ledger.Proved`) follows here from the notes
the appends carry: the channel's deposit is the proceeds and the refund,
and the note paying a purchase is the payment, the change and a zero
padding note. The host still authenticates the mandate, selected
history, funded order and delivery cut as in R1Composition, and the
spend authority of each note through its proof. A retained ticket
reserves checkpoint space; it is never a spend credential.
-/

namespace Dreggference.R1Circulation
open R1Session R1Delivery R1Composition D12Ledger D12Room
set_option autoImplicit false

/-- The PayWord outputs of channel `c` at split `p`: the worker's proceeds
and, when positive, the payer's refund. Each new position is given by its
commitment and nullifier. -/
def proceeds (c : Note) (p : Split) (earned refund : Nat × Nat) : List Note :=
  ⟨earned.1, c.asset, p.paid, earned.2⟩ ::
    (if p.refund = 0 then [] else [⟨refund.1, c.asset, p.refund, refund.2⟩])

/-- The worker's collection of channel `c` that keeps a ticket. -/
def retain (c : Note) (p : Split) (earned refund : Nat × Nat) : Op :=
  .collect true true c.nf (proceeds c p earned refund) true

/-- The supplier's payment, the payer's change and a zero padding note. -/
def outputs (n : Note) (amount : Nat) (supplier change pad : Nat × Nat) : List Note :=
  [⟨supplier.1, n.asset, amount, supplier.2⟩, ⟨change.1, n.asset, n.amount - amount, change.2⟩,
    ⟨pad.1, n.asset, 0, pad.2⟩]

/-- A private purchase from note `n`: burn its nullifier and a dummy's,
append the three outputs and publish both delivery frames. -/
def purchase (n : Note) (amount dummy : Nat) (supplier change pad : Nat × Nat)
    (release : Option Nat) : Op :=
  .spend true true [n.nf, dummy] n.asset 0 (outputs n amount supplier change pad) 2 release

theorem retain_proved {s : State} {c : Note} {p : Split} {earned refund : Nat × Nat}
    (funded : c ∈ s.leaves) (deposit : c.amount = p.paid + p.refund) :
    Proved s (retain c p earned refund) := by
  refine ⟨c, funded, rfl, ?_, ?_⟩
  · intro o m
    simp only [proceeds] at m
    split at m
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
      subst m; rfl
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
      rcases m with rfl | rfl <;> rfl
  · simp only [proceeds, total]
    split <;> simp_all

theorem purchase_proved {s : State} {n : Note} {amount dummy : Nat}
    {supplier change pad : Nat × Nat} {release : Option Nat}
    (held : n ∈ s.leaves) (within : amount ≤ n.amount) :
    Proved s (purchase n amount dummy supplier change pad release) := by
  refine ⟨[n], n.asset, List.singleton_sublist.mpr held, by simp, ?_, ?_, by simp⟩
  · intro o m
    simp only [outputs, List.mem_cons, List.mem_nil_iff, or_false] at m
    rcases m with rfl | rfl | rfl <;> rfl
  · simp only [outputs, total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- A held ticket always pays for the room of one more private payment
releasing it: the checkpoint admits a two-nullifier, three-output spend
with at most two frames whenever the ledger's own nullifier, commitment,
vault and capacity checks pass, whatever else has been appended since the
ticket was taken. -/
theorem ticket_room {t : State} {c : Nat} (holds : c ∈ t.tickets)
    (roomed : room t.leaves.length t.spent.length t.memos t.tickets.length)
    (covered : ∀ x ∈ t.tickets, x ∈ t.refunds)
    {burn : List Nat} {asset debit frames : Nat} {outs : List Note}
    (two : burn.length = spendMarkers) (three : outs.length = spendLeaves)
    (few : frames ≤ spendFrames)
    (ok : admitSpend t true true burn asset debit outs = 0) :
    ∃ u, step t (.spend true true burn asset debit outs frames (some c)) = .ok u := by
  have released : D12Ledger.held t.tickets (some c) = some (t.tickets.erase c) := by
    simp [D12Ledger.held, holds]
  have len := List.length_erase_of_mem holds
  have pos : 0 < t.tickets.length := List.length_pos_of_mem holds
  have fits : room (t.leaves.length + outs.length) (burn.length + t.spent.length)
      (t.memos + frames) (t.tickets.erase c).length := by
    rw [len, two, three]
    unfold room leaves markers memos spendLeaves spendMarkers spendFrames at *
    omega
  have keep : ∀ x ∈ t.tickets.erase c, x ∈ t.refunds :=
    fun x m => covered x (List.mem_of_mem_erase m)
  simp only [step, D12Ledger.admit_spend, released, Option.isSome_some, ↓reduceIte, ok, ne_eq,
    not_true_eq_false, settle, D12Ledger.post, Option.getD_some, List.length_append]
  rw [if_pos ⟨fits, keep⟩]
  exact ⟨_, rfl⟩

private theorem debited_zero (v : Nat → Nat) (a : Nat) : debited v a 0 = v := by
  funext b
  simp [debited]

/-- Collect any split of a funded channel, keep its ticket, and buy from
the proceeds with the ticket. For any ledger, split and amount: the
purchase is admitted whenever its nullifiers are fresh and its
commitments nonzero; both appends keep every vault at or above what
unspent notes claim and leave the vaults unchanged; the ticket is gone;
the payment, the change and the refund are the whole deposit; and no
later append can burn the channel or the earned note again. -/
theorem retain_then_purchase {s mid : State} {c : Note} {p : Split}
    {earned refund : Nat × Nat} {amount dummy : Nat} {supplier change pad : Nat × Nat}
    (backed : Backed s) (funded : c ∈ s.leaves) (deposit : c.amount = p.paid + p.refund)
    (kept : step s (retain c p earned refund) = .ok mid)
    (price : Payable p.paid amount)
    (nonzero : 0 ∉ [earned.2, dummy]) (distinct : [earned.2, dummy].Nodup)
    (unused : ∀ x ∈ [earned.2, dummy], x ∉ mid.spent)
    (cms : ∀ o ∈ outputs ⟨earned.1, c.asset, p.paid, earned.2⟩ amount supplier change pad,
      o.cm ≠ 0)
    (fits : mid.leaves.length + 3 ≤ D12Ledger.capacity) :
    ∃ final, step mid (purchase ⟨earned.1, c.asset, p.paid, earned.2⟩ amount dummy
        supplier change pad (some c.nf)) = .ok final ∧
      Backed mid ∧ Backed final ∧ final.vault = s.vault ∧ final.tickets = s.tickets ∧
      c.nf ∈ final.spent ∧ earned.2 ∈ final.spent ∧
      amount + (p.paid - amount) + p.refund = c.amount ∧ 0 < p.paid - amount ∧
      ∀ op u, step final op = .ok u → c.nf ∉ op.burn ∧ earned.2 ∉ op.burn := by
  obtain ⟨_, _, _, hmid, roomed, covered⟩ := collect_ok kept
  have apos := price.1
  have alt := price.2
  have earnedHeld : (⟨earned.1, c.asset, p.paid, earned.2⟩ : Note) ∈ mid.leaves := by
    rw [hmid]; simp [proceeds]
  have admit : admitSpend mid true true [earned.2, dummy] c.asset 0
      (outputs ⟨earned.1, c.asset, p.paid, earned.2⟩ amount supplier change pad) = 0 := by
    apply debitCode_eq_zero.mpr
    simp only [decide_eq_true_eq]
    exact ⟨trivial, trivial, nonzero, distinct, unused, Nat.zero_le _,
      by simpa [outputs] using fits, cms⟩
  have holds : c.nf ∈ mid.tickets := by rw [hmid]; simp
  obtain ⟨final, done⟩ := ticket_room (frames := 2) holds roomed covered rfl rfl (by decide) admit
  have midBacked := step_backed backed (retain_proved funded deposit) kept
  have finalBacked := step_backed midBacked (purchase_proved earnedHeld (by show amount ≤ p.paid; omega)) done
  obtain ⟨tickets, e, _, hfin, _⟩ := spend_ok done
  rw [hmid] at e
  simp only [D12Ledger.held, List.mem_cons, true_or, ↓reduceIte, List.erase_cons_head,
    Option.some.injEq] at e
  refine ⟨final, done, midBacked, finalBacked, ?_, ?_, ?_, ?_, by omega, by omega, ?_⟩
  · rw [hfin, debited_zero, hmid]
  · rw [hfin, ← e]
  · rw [hfin, hmid]; simp
  · rw [hfin]; simp
  · intro op u later
    obtain ⟨_, _, _, fresh, _⟩ := step_ok later
    have hc : c.nf ∈ final.spent := by rw [hfin, hmid]; simp
    have he : earned.2 ∈ final.spent := by rw [hfin]; simp
    exact ⟨fun m => fresh _ m hc, fun m => fresh _ m he⟩

variable {D E : Type} [DecidableEq D] (b : Leg D E)

/-- `retain_then_purchase` for one R1 job. R1Session fixes that job at
four groups of 24 projections and two units a group, so the split is
`tick * 2` earned and `(capacity base - tick) * 2` refunded. The worker's
first winning claim is the only transfer on the channel, whatever claims
follow, and it pays for an independent purchase on the ledger. -/
theorem circulate {base tick : Nat} {earlier : List Event} {W : Type} [DecidableEq W]
    (terms : b.order.capacity = capacity base)
    (releasesOk : checkReleases b tick = true)
    (cut : base + tick = 4 → ordered (.earned :: earlier) = true)
    (pos : 0 < tick) {hash : W → W} {word root : W}
    (voucher : TabEscrow.iter hash tick word = root) (now : Nat) (rest : List (Attempt W))
    {s mid : State} {c : Note} {earned refund : Nat × Nat} {amount dummy : Nat}
    {supplier change pad : Nat × Nat}
    (backed : Backed s) (funded : c ∈ s.leaves)
    (deposit : c.amount = b.order.capacity * b.order.unitPrice)
    (kept : step s (retain c ⟨tick * 2, (capacity base - tick) * 2⟩ earned refund) = .ok mid)
    (price : Payable (tick * 2) amount)
    (nonzero : 0 ∉ [earned.2, dummy]) (distinct : [earned.2, dummy].Nodup)
    (unused : ∀ x ∈ [earned.2, dummy], x ∉ mid.spent)
    (cms : ∀ o ∈ outputs ⟨earned.1, c.asset, tick * 2, earned.2⟩ amount supplier change pad,
      o.cm ≠ 0)
    (fits : mid.leaves.length + 3 ≤ D12Ledger.capacity) :
    transfers hash base root none (⟨now, tick, word⟩ :: rest) =
      [⟨tick * 2, (capacity base - tick) * 2⟩] ∧
    (∀ k, k < tick → (b.release k).leaf = b.order.leaf ∧
      (b.release k).tick = k + 1 ∧ (b.release k).increment = 2 ∧
      (b.winner k).state.spent = 0) ∧
    (∀ m, 24 * base ≤ m → m < 24 * (base + tick) →
      Checked b b.order.worker b.order.leaf m) ∧
    (base + tick = 4 → Delivered b earlier b.order.worker b.order.leaf) ∧
    ∃ final, step mid (purchase ⟨earned.1, c.asset, tick * 2, earned.2⟩ amount dummy
        supplier change pad (some c.nf)) = .ok final ∧
      Backed final ∧ final.vault = s.vault ∧ final.tickets = s.tickets ∧
      amount + (tick * 2 - amount) + (capacity base - tick) * 2 = c.amount ∧
      0 < tick * 2 - amount ∧
      ∀ op u, step final op = .ok u → c.nf ∉ op.burn ∧ earned.2 ∉ op.burn := by
  have groups : ∀ k, k < tick → accepted b k := fun _ => accepted_of_check b releasesOk
  obtain ⟨paid, releases, checks, delivery⟩ := earned_split b terms groups cut pos voucher now rest
  have bound := ((prefix_of_groups b terms groups cut).bounds pos).1
  have split := (schedule pos bound).2.2.1
  have unit : b.order.unitPrice = 2 := by
    obtain ⟨_, step, _, _, cost, rate, _⟩ :=
      PanZk.Bushel.AgentContinuation.R1Authorization.authorize_sound
        (b.host 0) b.order (groups 0 pos)
    simpa [step, cost] using rate
  rw [terms, unit, ← split] at deposit
  obtain ⟨final, done, _, finalBacked, vault, tickets, _, _, whole, change, later⟩ :=
    retain_then_purchase backed funded deposit kept price nonzero distinct unused cms fits
  exact ⟨paid, releases, checks, delivery, final, done, finalBacked, vault, tickets, whole,
    change, later⟩

open PanZk.Bushel.AgentContinuation
open PanZk.Bushel.AgentContinuation.AuthorizedCharge

/-- The provider's suspended tool call specifies which earned position
to spend and whom to pay. Its form digest includes this specification. -/
structure Invoice where
  receipt : Nat
  supplier : Nat

/-- An agent's purchase on the ledger under PanZk's AuthorizedCharge: the
premise `take … = some (out, next)` is that model's abstract World and
take, whose grant facts this theorem restates; the ledger part is the
admitted purchase. The debit the grant meters is the supplier's payment
on the ledger, the payer keeps positive change, and no vault moves. The
wallet's D12Room.onward64 decides `price`. -/
theorem agent_purchase {K P : Type} [DecidableEq K]
    (world : World D Invoice E K P) (f : Form D Invoice K)
    (auth : Check D E K) (m : Mandate D) (a : FillStmt D K × P) (now : Nat)
    {pending : Pending D E} {liveGrant : D} {out : Outcome D} {next : Option (Pending D E)}
    (approved : take world f auth m a now liveGrant (some pending) = some (out, next))
    {mid final : State} {n : Note} {dummy : Nat} {supplier change pad : Nat × Nat}
    {release : Option Nat} (price : Payable n.amount m.debit)
    (paid : step mid (purchase n m.debit dummy supplier change pad release) = .ok final) :
    m.form = world.formDigest f ∧ m.grant = liveGrant ∧ out.debit = m.debit ∧ next = none ∧
    (∃ bounds grant, f.bounds = some bounds ∧
      world.invoke f.owner bounds.slot bounds.target bounds.op = some grant ∧
      pending.spent + m.debit ≤ grant.cap ∧ m.debit ≤ bounds.maxSpend ∧
      out.asset = some bounds.asset ∧ now ≤ grant.expiry) ∧
    0 < n.amount - out.debit ∧ out.debit + (n.amount - out.debit) = n.amount ∧
    final.vault = mid.vault ∧
    final.leaves = mid.leaves ++ outputs n out.debit supplier change pad := by
  obtain ⟨form, grant, _, _, _, _, _, debit, _⟩ := pinned world f auth m a now approved
  have gone := ((take_iff world f auth m a now).mp approved).2.2.2.2
  obtain ⟨_, _, _, rfl, _⟩ := spend_ok paid
  have apos := price.1
  have alt := price.2
  refine ⟨form, grant, debit, gone, ?_, by omega, by omega, debited_zero _ _,
    by rw [debit]⟩
  simpa only [debit] using cumulative world f auth m a now approved

#assert_std_axioms retain_proved purchase_proved ticket_room retain_then_purchase circulate
  agent_purchase
end Dreggference.R1Circulation
