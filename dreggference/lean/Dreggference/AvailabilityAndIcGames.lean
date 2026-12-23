-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-!
# Bounded-griefer availability and multi-role incentive compatibility

**Part A, availability against a griefer with a bounded budget.**

* `shadowSlot_sybil_zero_critical_stall`: in a `(k + r, k)` column-shard pool whose decoder waits
  only for bonded slots, with at most `r` of the `k + r` bonded slots late, the critical path is
  done by the deadline, and at every time it is done exactly when it would be with no newcomer at
  all: a newcomer coalition that aborts every shadow slot adds zero latency.
  Tooth `tooth_unbonded_primary_slots_sybil_stall`: let more than `r` unbonded newcomers into the
  slots the decoder waits for and, by aborting, they stall it forever with zero bond.
* `preemptive_wfq_bounded_barrier_delay`: with GPU work preempted at block boundaries
  (`block ≤ B_blk`) and admission by virtual finish tags (each block costing at least `p_min`),
  an honest client's first block starts within `B_blk·(1 + n)` where `n = B_att / p_min` blocks are
  all the attacker can buy, and within `B_blk·(1 + r_att / r_hon)` by rate; paying at least the
  attacker's rate bounds the wait by one block.
  Tooth `tooth_nonpreemptive_fifo_starvation`: under non-preemptive FIFO the wait is the
  attacker's whole queue, larger than any bound for a large enough budget, whatever the honest
  client pays.
* `userVault_ghost_worker_isolates_free_capital`: a worker that ghosts on `PayChannel c` locks
  exactly `c`'s reservation, for the close grace and no longer, while the vault's whole free
  balance can be reserved for a failover channel at `next_channel_id` (or withdrawn) in the same
  slot. Tooth `tooth_monolithic_tab_escrow_locks_whole_deposit`: one escrow per worker locks the
  whole deposit until expiry.

**Part B, extensive-form incentive compatibility.**

* `twoSided_court_subgame_ic`: in the court game (cheating or honest worker, its Sybil challenger,
  the client, a bully challenger), with the slash's `10%` finder share paid to the tab's payer
  (`SLASH_FINDER_BPS = 1000`, the key a `TabPayerProof` opens), the escalating challenger bond
  (`required_challenger_bond_lamports`, `×(1 + active)` from `4` active disputes) forfeited to an
  exonerated worker, and a slash above what cheating saves: the client's challenge of a cheat
  pays whenever the finder share exceeds the gas; a Sybil self-challenge recovers no bounty and
  loses the slash and its fees; a bully loses its whole escalated bond to the worker; the unique
  subgame-perfect path is honest work with no challenge.
* `kPlusOne_uniform_shard_clearing_truthful_dominant`: in the `(k + r)`-shard reverse auction
  paying every winner the lowest rejected ask, asking one's true marginal cost is weakly
  dominant. Tooth `tooth_pay_as_bid_induces_shading`: under pay-as-bid an ask above cost does
  strictly better.
* `perStripe_relay_payword_forwarding_ic` assumes each forward earns a tick and each drop
  forfeits it. `strictPaywordExchange_iff` identifies the extra incentive the second mover
  needs when release and forwarding are separate decisions. `hop_unpaid_exposure` bounds
  unpaid work independently of those incentives.

The deployed constants (`SLASH_FINDER_BPS`, `DISPUTE_ESCALATION_THRESHOLD`,
`DISPUTE_ESCALATION_MAX_MULTIPLIER`, `CHANNEL_CLOSE_GRACE_SLOTS`, `WORKER_ROUND_TIMEOUT_SLOTS`) appear as named definitions and are
also passed as theorem inputs where a statement holds for every value.
-/

namespace Dreggference.AvailabilityAndIcGames

set_option autoImplicit false

/-! ## A1. Shadow slots: newcomers never sit on the critical path -/

/-- One shard slot: the operator's bond and when its shard arrived (`none`: it never did). -/
structure Slot where
  bond : Nat
  resp : Option Nat
  deriving DecidableEq, Repr

def Slot.bonded (s : Slot) : Bool := decide (0 < s.bond)

def Slot.respondsBy (t : Nat) (s : Slot) : Bool :=
  match s.resp with
  | some a => decide (a ≤ t)
  | none => false

/-- The deployed decoder: `k` shards from bonded slots complete the column; newcomers' shards
    are checked on the side (probation) and never waited for. -/
def criticalDoneBy (k t : Nat) (pool : List Slot) : Bool :=
  decide (k ≤ (pool.filter Slot.bonded).countP (Slot.respondsBy t))

/-- A decoder that counts every slot it scheduled, newcomers included. -/
def naiveDoneBy (k t : Nat) (pool : List Slot) : Bool :=
  decide (k ≤ pool.countP (Slot.respondsBy t))

/-- A newcomer coalition's strategy rewrites the response of every unbonded slot, by position. -/
def sybilize : (Nat → Option Nat) → List Slot → List Slot
  | _, [] => []
  | σ, s :: rest =>
    (if s.bonded then s else { s with resp := σ 0 }) :: sybilize (fun i => σ (i + 1)) rest

theorem filter_bonded_sybilize :
    ∀ (σ : Nat → Option Nat) (pool : List Slot), (sybilize σ pool).filter Slot.bonded = pool.filter Slot.bonded
  | _, [] => rfl
  | σ, s :: rest => by
    have ih := filter_bonded_sybilize (fun i => σ (i + 1)) rest
    by_cases hb : s.bonded = true
    · simp [sybilize, hb, ih]
    · have hb' : s.bonded = false := by simpa using hb
      have : ({ s with resp := σ 0 } : Slot).bonded = false := hb'
      simp [sybilize, hb', this, ih]

theorem countP_add_countP_not {α : Type} (p : α → Bool) :
    ∀ l : List α, l.countP p + l.countP (fun a => !p a) = l.length
  | [] => rfl
  | a :: l => by
    have ih := countP_add_countP_not p l
    cases h : p a <;> simp [h] <;> omega

/-- **Shadow slots stall nothing.** Bonded slots are `k + r`, at most `r` of them miss the
    deadline `D`. Then for every newcomer strategy the column is done by `D`, and at every time
    `t` it is done exactly when it is with the newcomers' responses untouched. -/
theorem shadowSlot_sybil_zero_critical_stall (k r D : Nat) (pool : List Slot)
    (hBonded : (pool.filter Slot.bonded).length = k + r)
    (hLate : (pool.filter Slot.bonded).countP (fun s => !s.respondsBy D) ≤ r) :
    (∀ σ, criticalDoneBy k D (sybilize σ pool) = true) ∧
      (∀ σ t, criticalDoneBy k t (sybilize σ pool) = criticalDoneBy k t pool) := by
  have same : ∀ σ t, criticalDoneBy k t (sybilize σ pool) = criticalDoneBy k t pool := by
    intro σ t
    unfold criticalDoneBy
    rw [filter_bonded_sybilize]
  refine ⟨fun σ => ?_, same⟩
  rw [same]
  unfold criticalDoneBy
  have h := countP_add_countP_not (Slot.respondsBy D) (pool.filter Slot.bonded)
  simp only [decide_eq_true_eq]
  omega

/-- **`#tooth` Newcomers on the critical path.** `k + r` scheduled slots, more than `r` of them
    unbonded newcomers that abort: at no time does a decoder waiting on all scheduled slots
    complete, and the coalition staked nothing. -/
theorem tooth_unbonded_primary_slots_sybil_stall (k r : Nat) (pool : List Slot)
    (hLen : pool.length = k + r)
    (hNew : r < pool.countP (fun s => !s.bonded))
    (hAbort : ∀ s ∈ pool, s.bonded = false → s.resp = none) :
    (∀ t, naiveDoneBy k t pool = false) ∧
      ((pool.filter (fun s => !s.bonded)).map Slot.bond).sum = 0 := by
  constructor
  · intro t
    have mono : pool.countP (Slot.respondsBy t) ≤ pool.countP Slot.bonded := by
      apply List.countP_mono_left
      intro s hs hr
      cases hb : s.bonded
      · have := hAbort s hs hb
        simp [Slot.respondsBy, this] at hr
      · rfl
    have h := countP_add_countP_not Slot.bonded pool
    unfold naiveDoneBy
    simp only [decide_eq_false_iff_not, Nat.not_le]
    omega
  · have : ∀ s ∈ pool.filter (fun s => !s.bonded), s.bond = 0 := by
      intro s hs
      simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true] at hs
      have := hs.2
      simp [Slot.bonded] at this
      omega
    generalize pool.filter (fun s => !s.bonded) = l at this
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [this a (by simp), ih (fun s hs => this s (by simp [hs]))]

/-- The two decoders on one pool shape: `k = 4`, `r = 2`; three newcomers that abort. -/
def bondedAt (t : Nat) : Slot := ⟨1, some t⟩
def sybilSlot : Slot := ⟨0, none⟩

theorem shadow_vs_primary_example :
    naiveDoneBy 4 1000 [bondedAt 5, bondedAt 5, bondedAt 5, sybilSlot, sybilSlot, sybilSlot] = false ∧
      criticalDoneBy 4 5
        [bondedAt 5, bondedAt 5, bondedAt 5, bondedAt 5, bondedAt 5, bondedAt 5, sybilSlot, sybilSlot, sybilSlot] = true := by
  decide

/-! ## A2. Preemptive weighted fair queueing bounds the barrier delay -/

/-- Attacker blocks whose virtual finish tag is earlier than the honest client's first block:
    attacker block `i` (from `1`) finishes at `i / r_att`, the honest block at `1 / r_hon`, ties go
    to the honest block. Counted over the `n` blocks the attacker can buy. -/
def attackerAhead (rHon rAtt : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => attackerAhead rHon rAtt i + (if (i + 1) * rHon < rAtt then 1 else 0)

/-- Blocks a budget buys at the floor price. -/
def affordable (budget pMin : Nat) : Nat := budget / pMin

/-- Wait for the honest client's first block: the block in flight, then the attacker blocks
    tagged ahead of it. -/
def wfqWait (bBlk budget pMin rHon rAtt : Nat) : Nat :=
  bBlk + bBlk * attackerAhead rHon rAtt (affordable budget pMin)

/-- Non-preemptive FIFO: the honest job waits for the attacker's whole queue. -/
def fifoWait (bBlk budget pMin : Nat) : Nat := bBlk * affordable budget pMin

theorem attackerAhead_le (rHon rAtt : Nat) : ∀ n, attackerAhead rHon rAtt n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    have := attackerAhead_le rHon rAtt n
    simp only [attackerAhead]
    split <;> omega

theorem attackerAhead_rate (rHon rAtt : Nat) :
    ∀ n, attackerAhead rHon rAtt n = 0 ∨ attackerAhead rHon rAtt n * rHon < rAtt
  | 0 => .inl rfl
  | n + 1 => by
    have ih := attackerAhead_rate rHon rAtt n
    have le := attackerAhead_le rHon rAtt n
    simp only [attackerAhead]
    split
    · next h =>
      right
      have : (attackerAhead rHon rAtt n + 1) * rHon ≤ (n + 1) * rHon :=
        Nat.mul_le_mul_right rHon (by omega)
      omega
    · rw [Nat.add_zero]; exact ih

/-- **Preemptive WFQ bounds the barrier delay.** The honest client's first block starts within
    the block in flight plus one block per attacker block bought (`≤ B_att / p_min`), and the
    attacker blocks ahead of it cost the attacker strictly less rate than it outbids the client
    by: `ahead · r_hon < r_att`. Paying at least the attacker's rate leaves only the block in
    flight. -/
theorem preemptive_wfq_bounded_barrier_delay (bBlk budget pMin rHon rAtt : Nat) :
    wfqWait bBlk budget pMin rHon rAtt ≤ bBlk + bBlk * (budget / pMin) ∧
      (attackerAhead rHon rAtt (affordable budget pMin) = 0 ∨
        attackerAhead rHon rAtt (affordable budget pMin) * rHon < rAtt) ∧
      (rAtt ≤ rHon → wfqWait bBlk budget pMin rHon rAtt = bBlk) := by
  refine ⟨?_, attackerAhead_rate rHon rAtt _, ?_⟩
  · unfold wfqWait affordable
    have := attackerAhead_le rHon rAtt (budget / pMin)
    have := Nat.mul_le_mul_left bBlk this
    omega
  · intro h
    unfold wfqWait
    rcases attackerAhead_rate rHon rAtt (affordable budget pMin) with h0 | h1
    · rw [h0]; simp
    · have : 1 * rHon ≤ attackerAhead rHon rAtt (affordable budget pMin) * rHon ∨
          attackerAhead rHon rAtt (affordable budget pMin) = 0 := by
        cases hz : attackerAhead rHon rAtt (affordable budget pMin) with
        | zero => exact .inr rfl
        | succ m => exact .inl (Nat.mul_le_mul_right rHon (by omega))
      rcases this with h2 | h2
      · omega
      · rw [h2]; simp

/-- **`#tooth` Non-preemptive FIFO starves.** For any bound `W`, an attacker budget of
    `p_min · (W + 1)` holds an honest job behind more than `W` of FIFO wait, whatever the honest
    client pays, while preemptive WFQ with the client at the attacker's rate waits one block. -/
theorem tooth_nonpreemptive_fifo_starvation (bBlk pMin W rHon rAtt : Nat)
    (hBlk : 0 < bBlk) (hP : 0 < pMin) (hRate : rAtt ≤ rHon) :
    W < fifoWait bBlk (pMin * (W + 1)) pMin ∧
      wfqWait bBlk (pMin * (W + 1)) pMin rHon rAtt = bBlk := by
  refine ⟨?_, (preemptive_wfq_bounded_barrier_delay bBlk _ pMin rHon rAtt).2.2 hRate⟩
  unfold fifoWait affordable
  rw [Nat.mul_div_cancel_left _ hP]
  have : 1 * (W + 1) ≤ bBlk * (W + 1) := Nat.mul_le_mul_right _ hBlk
  omega

/-! ## A3. `UserVault` + `PayChannel`: a ghosting worker locks one channel's reservation -/

/-- `CHANNEL_CLOSE_GRACE_SLOTS`. -/
def CHANNEL_CLOSE_GRACE_SLOTS : Nat := 4320

/-- `dregg_tab::vault::UserVault`, balances in base units. -/
structure Vault where
  free : Nat
  reserved : Nat
  openChannels : Nat
  lastChannelId : Nat
  deriving DecidableEq, Repr

/-- `dregg_tab::vault::PayChannel`: its reservation (`cap_ticks · unit_price`) and what of it
    was settled, as amounts. -/
structure Channel where
  id : Nat
  reservation : Nat
  settled : Nat
  closeRequested : Bool
  closeRequestedAt : Nat
  deriving DecidableEq, Repr

/-- `UserVault::next_channel_id`: one past the last id opened. -/
def Vault.nextChannelId (v : Vault) : Nat := v.lastChannelId + 1

/-- `UserVault::open_channel`: a fresh id, and the whole reservation out of the free balance. -/
def Vault.openChannel (v : Vault) (id res : Nat) : Option (Vault × Channel) :=
  if v.lastChannelId < id ∧ res ≤ v.free then
    some ({ free := v.free - res, reserved := v.reserved + res, openChannels := v.openChannels + 1,
            lastChannelId := id }, ⟨id, res, 0, false, 0⟩)
  else none

/-- `UserVault::withdraw_free`: any non-zero part of the free balance, at any time. -/
def Vault.withdrawFree (v : Vault) (amt : Nat) : Option Vault :=
  if 0 < amt ∧ amt ≤ v.free then some { v with free := v.free - amt } else none

/-- `PayChannel::request_close`. -/
def Channel.requestClose (c : Channel) (now : Nat) : Option Channel :=
  if c.closeRequested then none else some { c with closeRequested := true, closeRequestedAt := now }

/-- `UserVault::close_channel`: after the grace, the unsettled rest returns to the free balance. -/
def Vault.closeChannel (v : Vault) (c : Channel) (now grace : Nat) : Option (Vault × Nat) :=
  if c.closeRequested ∧ c.closeRequestedAt + grace ≤ now ∧ c.reservation - c.settled ≤ v.reserved then
    some ({ v with reserved := v.reserved - (c.reservation - c.settled),
                   free := v.free + (c.reservation - c.settled),
                   openChannels := v.openChannels - 1 }, c.reservation - c.settled)
  else none

/-- **A ghosting worker locks one reservation.** The vault opened channel `c` with reservation
    `r` to a worker that then never settles. In the same slot: the whole free balance can be
    reserved for a failover channel at `next_channel_id`, or withdrawn; the capital locked is
    exactly `r`; after the owner requests close at `now` the reservation is locked for exactly
    `grace` slots and then all of it returns, leaving the vault's free balance as before `c`. -/
theorem userVault_ghost_worker_isolates_free_capital (v v1 : Vault) (c : Channel)
    (id r now grace : Nat) (hOpen : v.openChannel id r = some (v1, c)) :
    v1.free + r = v.free ∧ v1.reserved = v.reserved + r ∧
      (v1.openChannel v1.nextChannelId v1.free).isSome ∧
      (0 < v1.free → (v1.withdrawFree v1.free).isSome) ∧
      ∃ c', c.requestClose now = some c' ∧
        (∀ t, t < now + grace → v1.closeChannel c' t grace = none) ∧
        ∃ v2, v1.closeChannel c' (now + grace) grace = some (v2, r) ∧ v2.free = v.free ∧
          v2.reserved = v.reserved := by
  unfold Vault.openChannel at hOpen
  split at hOpen
  · next h =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hOpen
    obtain ⟨rfl, rfl⟩ := hOpen
    refine ⟨by simp; omega, rfl, ?_, ?_, ?_⟩
    · simp [Vault.openChannel, Vault.nextChannelId]
    · intro hpos; simp [Vault.withdrawFree, hpos]
    · refine ⟨_, rfl, ?_, ?_⟩
      · intro t ht
        simp [Vault.closeChannel]
        omega
      · refine ⟨{ free := v.free - r + (r - 0), reserved := v.reserved + r - (r - 0),
                  openChannels := v.openChannels + 1 - 1, lastChannelId := id }, ?_, ?_, ?_⟩
        · simp [Vault.closeChannel]
        · simp; omega
        · simp
  · cases hOpen

/-- A monolithic one-worker escrow: the deposit comes back only at expiry. -/
structure TabEscrow where
  deposit : Nat
  expiry : Nat

def TabEscrow.refundable (e : TabEscrow) (now : Nat) : Nat := if e.expiry ≤ now then e.deposit else 0

/-- **`#tooth` One escrow per worker.** If the worker ghosts, nothing of the deposit is usable
    before expiry: all of it is locked, where a vault locks only the one channel's reservation. -/
theorem tooth_monolithic_tab_escrow_locks_whole_deposit (e : TabEscrow) (now : Nat) (h : now < e.expiry) :
    e.refundable now = 0 ∧ e.deposit - e.refundable now = e.deposit := by
  have : ¬ e.expiry ≤ now := by omega
  simp [TabEscrow.refundable, this]

/-! ## B1. The two-sided court -/

/-- `SLASH_FINDER_BPS`: the finder's share of a slash, of `10_000`. -/
def SLASH_FINDER_BPS : Nat := 1000
def BPS_DENOM : Nat := 10000
/-- `DISPUTE_ESCALATION_THRESHOLD`. -/
def DISPUTE_ESCALATION_THRESHOLD : Nat := 4
/-- `DISPUTE_ESCALATION_MAX_MULTIPLIER`: the most bases an escalated bond is. -/
def DISPUTE_ESCALATION_MAX_MULTIPLIER : Nat := 16
/-- `WORKER_ROUND_TIMEOUT_SLOTS`: each of the worker's (at most three) court turns. -/
def WORKER_ROUND_TIMEOUT_SLOTS : Nat := 4320

/-- `required_challenger_bond_lamports`, at the bond base `base`. -/
def requiredBond (base active : Nat) : Nat :=
  base * (if DISPUTE_ESCALATION_THRESHOLD ≤ active then
    min (1 + active) DISPUTE_ESCALATION_MAX_MULTIPLIER else 1)

/-- However many cases are open, among them cases the operator opened against itself, a
    challenger's bond is at least the base and at most sixteen of it. -/
theorem requiredBond_bounds (base active : Nat) :
    base ≤ requiredBond base active ∧
      requiredBond base active ≤ base * DISPUTE_ESCALATION_MAX_MULTIPLIER := by
  unfold requiredBond DISPUTE_ESCALATION_MAX_MULTIPLIER
  split
  · exact ⟨Nat.le_mul_of_pos_right _ (by omega), Nat.mul_le_mul_left _ (by omega)⟩
  · omega

/-- The finder share of a slash, paid to the tab's payer (the client). -/
def finderShare (slash : Nat) : Nat := slash * SLASH_FINDER_BPS / BPS_DENOM

/-- One court case's economics. -/
structure Court where
  /-- What the worker's bond loses when the receipt is proved false. -/
  slash : Nat
  /-- What cheating on the receipt saves the worker. -/
  cheatGain : Nat
  /-- The challenger bond base and the worker's open disputes. -/
  baseBond : Nat
  active : Nat
  /-- One transaction's fee; a challenger pays `2` (open, settle), the worker `3` (its turns). -/
  txFee : Nat
  /-- The client's cost of running the challenge (gas and fees). -/
  slashGas : Nat

/-- Who opens a case. -/
inductive Challenger where
  | nobody
  | client
  | sybil
  | bully
  deriving DecidableEq, Repr

/-- Payoffs `(worker coalition, client, independent challenger)` of a receipt that is false
    (`cheat`) or true, after `who` opens a case. The court decides by the truth
    (`Spec.Dispute58.two_round_court_cheater_always_slashed`, `honest_worker_exonerated`). A slash
    pays the finder share to the tab's payer whoever opened the case, and refunds the bond; an
    exoneration forfeits the whole bond to the worker. The receipt's own client posts the base
    bond, anyone else the escalated one (`challenger_bond_for`). A Sybil is the worker's own. -/
def payoff (p : Court) (cheat : Bool) (who : Challenger) : Int × Int × Int :=
  let gain : Int := if cheat then p.cheatGain else 0
  let bond : Int := requiredBond p.baseBond p.active
  let F : Int := finderShare p.slash
  match cheat, who with
  | _, .nobody => (gain, 0, 0)
  | true, .client => (gain - p.slash, F - p.slashGas, 0)
  | true, .sybil => (gain - p.slash - 2 * p.txFee, F, 0)
  | true, .bully => (gain - p.slash, F, -2 * p.txFee)
  | false, .client => (p.baseBond - 3 * p.txFee, -p.baseBond - p.slashGas, 0)
  | false, .sybil => (-2 * p.txFee, 0, 0)
  | false, .bully => (bond - 3 * p.txFee, 0, -bond - 2 * p.txFee)

/-- The client's move after an unchallenged cheat: challenge iff it pays. -/
def clientChallenges (p : Court) : Bool := decide (p.slashGas < finderShare p.slash)

/-- The case a cheat ends in when the Sybil does or does not move first. -/
def cheatOutcome (p : Court) (selfChallenge : Bool) : Challenger :=
  if selfChallenge then .sybil else if clientChallenges p then .client else .nobody

/-- **Two-sided court, subgame-perfect honesty.** With a finder share above the client's gas,
    a slash above what cheating saves, a positive fee and a base bond covering the worker's three
    turns:
    1. a client facing an unchallenged cheat strictly prefers to challenge;
    2. a Sybil self-challenge recovers none of the finder share and leaves the coalition strictly
       worse than not cheating, by the slash and its fees; it is strictly worse than letting the
       client challenge;
    3. a bully against an honest worker loses the whole escalated bond, `base · (1 + active)`
       from `4` open disputes and `16 · base` from `15`, and the worker ends at least even;
    4. backward induction: the worker's best cheat payoff is below honesty's, so the
       subgame-perfect path is an honest receipt that nobody challenges. -/
theorem twoSided_court_subgame_ic (p : Court)
    (hF : p.slashGas < finderShare p.slash) (hDeter : p.cheatGain < p.slash)
    (hFee : 0 < p.txFee) (hBond : 3 * p.txFee ≤ p.baseBond) :
    -- 1. the client challenges a cheat
    (payoff p true .client).2.1 > (payoff p true .nobody).2.1 ∧ clientChallenges p = true ∧
    -- 2. the Sybil self-challenge
    (payoff p true .sybil).2.2 = 0 ∧
      (payoff p true .sybil).1 < (payoff p false .nobody).1 ∧
      (payoff p true .sybil).1 < (payoff p true .client).1 ∧
    -- 3. the bully
    (payoff p false .bully).2.2 < 0 ∧ (payoff p false .bully).1 ≥ 0 ∧
      (DISPUTE_ESCALATION_THRESHOLD ≤ p.active → requiredBond p.baseBond p.active =
        p.baseBond * min (1 + p.active) DISPUTE_ESCALATION_MAX_MULTIPLIER) ∧
    -- 4. backward induction
      (∀ s : Bool, (payoff p true (cheatOutcome p s)).1 < (payoff p false .nobody).1) := by
  have hcc : clientChallenges p = true := by simp [clientChallenges, hF]
  have hb0 := (requiredBond_bounds p.baseBond p.active).1
  refine ⟨?_, hcc, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [payoff]; omega
  · simp [payoff]; omega
  · simp [payoff]; omega
  · simp [payoff]; omega
  · simp [payoff]; omega
  · intro h; simp [requiredBond, h]
  · intro s
    cases s <;> simp [cheatOutcome, hcc, payoff] <;> omega

/-- The deployed bond base (`CHALLENGER_BOND_LAMPORTS = 10_000_000`) at the `5_000`-lamport
    base fee, a `1 SOL` slash, a cheat saving `0.5 SOL`, `0.01 SOL` of client gas and `6` open
    disputes meet every hypothesis of `twoSided_court_subgame_ic`; the escalated bond is `7×`. -/
def deployedCourt : Court :=
  { slash := 1_000_000_000, cheatGain := 500_000_000, baseBond := 10_000_000, active := 6,
    txFee := 5_000, slashGas := 10_000_000 }

theorem twoSided_court_deployed_instance :
    deployedCourt.slashGas < finderShare deployedCourt.slash ∧
      deployedCourt.cheatGain < deployedCourt.slash ∧ 0 < deployedCourt.txFee ∧
      3 * deployedCourt.txFee ≤ deployedCourt.baseBond ∧
      requiredBond deployedCourt.baseBond deployedCourt.active = 70_000_000 := by
  decide

/-- **`#tooth` Finder share to the challenger.** Pay the share to whoever opened the case and a
    Sybil self-challenge recovers it: with a share above its fees, the coalition's loss from a
    self-reported cheat is smaller than the slash, so the slash no longer deters a cheat whose
    gain lies between `slash − share + fees` and `slash`. -/
theorem tooth_finder_to_challenger_refunds_sybil (slash gain fee : Nat)
    (hWindow : slash - finderShare slash + 2 * fee < gain) (hGain : gain < slash) :
    (0 : Int) < (gain : Int) - slash + finderShare slash - 2 * fee ∧ (gain : Int) - slash < 0 := by
  have : finderShare slash ≤ slash := by unfold finderShare SLASH_FINDER_BPS BPS_DENOM; omega
  omega

/-! ## B2. `(k + r)`-shard procurement at the lowest rejected ask -/

/-- The auction from one operator's side. `others` are the other operators' asks, `m = k + r`
    shards are bought. The operator wins iff fewer than `m` others ask at most its ask (ties go
    against it), and every winner is paid the lowest rejected ask per work unit. When it wins,
    that price is `θ`, the `m`-th lowest of the others' asks (`IsMthLowest`), whatever it asked. -/
def IsMthLowest (m θ : Nat) (others : List Nat) : Prop :=
  others.countP (· < θ) < m ∧ m ≤ others.countP (· ≤ θ)

def wins (m : Nat) (others : List Nat) (ask : Nat) : Bool := decide (others.countP (· ≤ ask) < m)

/-- Utility of asking `ask` with true marginal cost `mc`, per `w` work units. -/
def uniformUtility (m θ w : Nat) (others : List Nat) (mc ask : Nat) : Int :=
  if wins m others ask then ((θ : Int) - mc) * w else 0

/-- The threshold: an ask wins iff it is below `θ`. -/
theorem wins_iff_below (m θ : Nat) (others : List Nat) (hθ : IsMthLowest m θ others) (ask : Nat) :
    wins m others ask = decide (ask < θ) := by
  obtain ⟨hlt, hle⟩ := hθ
  unfold wins
  by_cases h : ask < θ
  · have : others.countP (· ≤ ask) ≤ others.countP (· < θ) := by
      apply List.countP_mono_left; intro x _ hx; simp at hx ⊢; omega
    simp only [h, decide_true, decide_eq_true_eq]; omega
  · have : others.countP (· ≤ θ) ≤ others.countP (· ≤ ask) := by
      apply List.countP_mono_left; intro x _ hx; simp at hx ⊢; omega
    simp only [h, decide_false, decide_eq_false_iff_not]; omega

/-- **Truthful asks are weakly dominant.** Whatever the others ask, asking one's marginal cost
    does at least as well as any other ask. -/
theorem kPlusOne_uniform_shard_clearing_truthful_dominant (m θ w : Nat) (others : List Nat)
    (hθ : IsMthLowest m θ others) (mc ask : Nat) :
    uniformUtility m θ w others mc ask ≤ uniformUtility m θ w others mc mc := by
  unfold uniformUtility
  rw [wins_iff_below m θ others hθ ask, wins_iff_below m θ others hθ mc]
  by_cases ha : ask < θ <;> by_cases hm : mc < θ <;> simp only [ha, hm, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
  · exact Int.le_refl _
  · exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg w)
  · exact Int.mul_nonneg (by omega) (Int.natCast_nonneg w)
  · exact Int.le_refl _

/-- Pay-as-bid: a winner is paid its own ask. -/
def payAsBidUtility (m w : Nat) (others : List Nat) (mc ask : Nat) : Int :=
  if wins m others ask then ((ask : Int) - mc) * w else 0

/-- **`#tooth` Pay-as-bid shades.** When the threshold is more than one above cost, asking
    `θ − 1 > mc` strictly beats asking `mc`. -/
theorem tooth_pay_as_bid_induces_shading (m θ w : Nat) (others : List Nat)
    (hθ : IsMthLowest m θ others) (mc : Nat) (hGap : mc + 1 < θ) (hw : 0 < w) :
    payAsBidUtility m w others mc mc < payAsBidUtility m w others mc (θ - 1) ∧ mc < θ - 1 := by
  unfold payAsBidUtility
  rw [wins_iff_below m θ others hθ, wins_iff_below m θ others hθ]
  have h1 : mc < θ := by omega
  have h2 : θ - 1 < θ := by omega
  simp only [h1, h2, decide_true, ↓reduceIte, Int.sub_self, Int.zero_mul]
  refine ⟨Int.mul_pos (by omega) (by omega), by omega⟩

/-- A concrete clearing: `m = 2`, others ask `[3, 5, 9]`, so the lowest rejected ask facing an
    operator is `5`. -/
theorem clearing_example : IsMthLowest 2 5 [3, 5, 9] := by unfold IsMthLowest; decide

/-! ## B3. Per-stripe `PayWord` relay forwarding -/

/-- A relay's value from stripe `s` on when it plays optimally: dropping ends the stream (value
    `0`); forwarding costs `fwd` and releases one tick worth `tick`. `T` stripes in all. -/
def relayValue (T tick fwd : Nat) : Nat → Int
  | s => if s < T then max 0 ((tick : Int) - fwd + relayValue T tick fwd (s + 1)) else 0
termination_by s => T - s

/-- Payoff of forwarding stripes `s, …, d − 1` and dropping at `d`. -/
def dropAt (tick fwd s d : Nat) : Int := ((d - s : Nat) : Int) * ((tick : Int) - fwd)

/-- **Relay best response to guaranteed conditional release.** With `tick > fwd`, from every stripe `s ≤ T`
    the backward-induction value is forwarding all `T − s` remaining stripes, every earlier drop
    does strictly worse, and a drop at `d` forfeits the `T − d` ticks not yet released. -/
theorem perStripe_relay_payword_forwarding_ic (T tick fwd : Nat) (hPay : fwd < tick) :
    ∀ s, s ≤ T →
      relayValue T tick fwd s = dropAt tick fwd s T ∧
      (∀ d, s ≤ d → d < T → dropAt tick fwd s d < dropAt tick fwd s T) ∧
      (∀ d, s ≤ d → d ≤ T → dropAt tick fwd s T - dropAt tick fwd s d = ((T - d : Nat) : Int) * ((tick : Int) - fwd)) := by
  intro s hs
  refine ⟨?_, ?_, ?_⟩
  · induction h : T - s generalizing s with
    | zero =>
      have : s = T := by omega
      subst this
      rw [relayValue]; simp [dropAt]
    | succ n ih =>
      rw [relayValue]
      have hlt : s < T := by omega
      simp only [hlt, ↓reduceIte]
      rw [ih (s + 1) (by omega) (by omega)]
      unfold dropAt
      have e : T - s = (T - (s + 1)) + 1 := by omega
      rw [e]
      have : (0 : Int) ≤ ((T - (s + 1) : Nat) : Int) * ((tick : Int) - fwd) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
      rw [Int.max_eq_right (by omega)]
      simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      omega
  · intro d hsd hdT
    unfold dropAt
    have hlt : ((d - s : Nat) : Int) < ((T - s : Nat) : Int) := by omega
    exact Int.mul_lt_mul_of_pos_right hlt (by omega)
  · intro d hsd hdT
    unfold dropAt
    rw [← Int.sub_mul]
    congr 1
    omega

/-- **`#tooth` Prepaid relaying drops.** Paid `T · tick` up front, a relay that drops at once
    keeps the payment and saves every forwarding cost: forwarding is strictly worse whenever it
    costs anything. -/
theorem tooth_prepaid_relay_drops (T tick fwd : Nat) (hT : 0 < T) (hFwd : 0 < fwd) :
    (T : Int) * tick - T * fwd < (T : Int) * tick := by
  have : (0 : Int) < (T : Int) * fwd := Int.mul_pos (by omega) (by omega)
  omega

/-! ### B3.1. Two decisions per stripe

One stripe here is exactly one tick's service. The payer values it at `value`, forwarding
costs `fwd`, and a released tick transfers `tick` assuming a funded channel and timely
settlement. The unreleased balance eventually returns to the payer. We ignore discounting
and fees. A verified preimage advances the highest voucher (`dregg-tab`, `docs/CHANNELS.md`).
The voucher alone says nothing about delivery.

The first mover can decline the next exchange for zero. Once it acts, the second mover
can stop with the first mover's contribution, subject to an *additional*, enforceable
loss on that refusal. Both stops end this stream. These are unilateral comparisons
against a cooperating counterparty. The loss could represent forfeited outside business.
Neither PayWord nor the worker receipt court is assumed to impose it. -/

inductive TickOrder where
  | payBefore
  | payAfter
  deriving DecidableEq, Repr

/-- Payer payoff at the stripe where the payer stops. After delivery the value is retained. -/
def payerStop (order : TickOrder) (value loss : Nat) : Int :=
  match order with
  | .payBefore => 0
  | .payAfter => (value : Int) - loss

/-- Relay payoff at the stripe where the relay stops. An admitted voucher stays payable. -/
def relayStop (order : TickOrder) (tick loss : Nat) : Int :=
  match order with
  | .payBefore => (tick : Int) - loss
  | .payAfter => 0

/-- On the final stripe there is no continuation to forfeit. With no outside loss,
    prepayment rewards a relay refusal by exactly the cost saved. Payment after delivery
    rewards a payer refusal by exactly the tick saved. Both gains can be strictly positive
    even when the cooperative exchange gives both parties positive margins. -/
theorem final_tick_refusal_gains (value tick fwd : Nat) :
    relayStop .payBefore tick 0 - ((tick : Int) - fwd) = fwd ∧
    payerStop .payAfter value 0 - ((value : Int) - tick) = tick := by
  simp [relayStop, payerStop]
  omega

/-- Starting at any stripe `s`, each party prefers completing all exchanges to any first
    unilateral stop at `d`. Earlier exchanges cancel. The two inequalities compare separate
    deviations, each with the other party continuing to cooperate. -/
def StrictPaywordExchange (order : TickOrder) (T value tick fwd payerLoss relayLoss : Nat) : Prop :=
  (∀ s d, s ≤ d → d < T →
    dropAt value tick s d + payerStop order value payerLoss < dropAt value tick s T) ∧
  (∀ s d, s ≤ d → d < T →
    dropAt tick fwd s d + relayStop order tick relayLoss < dropAt tick fwd s T)

/-- The exact continuation gap from `perStripe_relay_payword_forwarding_ic` is smallest
    at the last decision. This applies to either party's stream of net margins. -/
private theorem prefers_completion_iff (T gross cost : Nat) (stop : Int)
    (hT : 0 < T) (hMargin : cost < gross) :
    (∀ s d, s ≤ d → d < T → dropAt gross cost s d + stop < dropAt gross cost s T) ↔
    stop < (gross : Int) - cost := by
  constructor
  · intro h
    have hLast := h (T - 1) (T - 1) (by omega) (by omega)
    have one : T - (T - 1) = 1 := by omega
    simpa [dropAt, one] using hLast
  · intro h s d hsd hd
    have gap := (perStripe_relay_payword_forwarding_ic T gross cost hMargin s
      (by omega)).2.2 d hsd (by omega)
    have bound := Int.mul_le_mul_of_nonneg_right
      (show (1 : Int) ≤ ((T - d : Nat) : Int) by omega)
      (show (0 : Int) ≤ (gross : Int) - cost by omega)
    rw [Int.one_mul] at bound
    omega

/-- For a nonempty stream with positive margins, the second mover's loss must strictly
    exceed its one-stripe saving. Equality leaves it indifferent on the last stripe. -/
theorem strictPaywordExchange_iff (order : TickOrder) (T value tick fwd payerLoss relayLoss : Nat)
    (hT : 0 < T) (hValue : tick < value) (hPay : fwd < tick) :
    StrictPaywordExchange order T value tick fwd payerLoss relayLoss ↔
    match order with
    | .payBefore => fwd < relayLoss
    | .payAfter => tick < payerLoss := by
  unfold StrictPaywordExchange
  rw [prefers_completion_iff T value tick _ hT hValue, prefers_completion_iff T tick fwd _ hT hPay]
  cases order <;> simp only [payerStop, relayStop] <;> omega

/-- When stopping after receiving service would cost the payer more than the price,
    the payer strictly prefers paying at every delivery node. This supplies the conditional
    release assumed by the relay's original backward-induction calculation. -/
theorem payAfter_supports_relayValue (T value tick fwd payerLoss : Nat)
    (hT : 0 < T) (hValue : tick < value) (hPay : fwd < tick) (hLoss : tick < payerLoss) :
    StrictPaywordExchange .payAfter T value tick fwd payerLoss 0 ∧
    ∀ s, s ≤ T → relayValue T tick fwd s = dropAt tick fwd s T := by
  exact ⟨(strictPaywordExchange_iff .payAfter T value tick fwd payerLoss 0 hT hValue hPay).mpr hLoss,
    fun s hs => (perStripe_relay_payword_forwarding_ic T tick fwd hPay s hs).1⟩

/-! ### B3.2. Meter exposure

`onion/crates/dregg-onion/src/relay_pay.rs` counts admitted cells. `HopPayer::on_cell_sent`
emits a tick on each full batch sent. Sending, delivery, and the relay verifying the tick
are separate events. The following projection of `RelayBandwidthGate` tracks only accepted
admissions and advances of the highest verified tick for a single session. Unchanged
counters need no step. Counters use natural numbers within their implementation ranges. -/

inductive HopMeter (cellsPerTick window : Nat) : Nat → Nat → Prop where
  | start : HopMeter cellsPerTick window 0 0
  | acceptCell {cells highest} : HopMeter cellsPerTick window cells highest →
      cells + 1 - highest * cellsPerTick ≤ window →
      HopMeter cellsPerTick window (cells + 1) highest
  | voucher {cells highest next} : HopMeter cellsPerTick window cells highest →
      highest < next → HopMeter cellsPerTick window cells next

/-- Even permanent refusal to pay leaves at most `max_unpaid_cells` uncovered in this
    session. This bounds the forwarding cost of those cells at a given per-cell cost. -/
theorem hop_unpaid_exposure {cellsPerTick window cells highest : Nat}
    (h : HopMeter cellsPerTick window cells highest) (cellCost : Nat) :
    cells - highest * cellsPerTick ≤ window ∧
    (cells - highest * cellsPerTick) * cellCost ≤ window * cellCost := by
  have bound : cells - highest * cellsPerTick ≤ window := by
    induction h with
    | start => simp
    | acceptCell _ guard _ => exact guard
    | voucher _ advance ih =>
      exact Nat.le_trans (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (Nat.le_of_lt advance)) _) ih
  exact ⟨bound, Nat.mul_le_mul_right _ bound⟩

/-- The prepaid blind relay bills before forwarding (`blind_relay_pay.rs`). A payer who
    releases at most one tick ahead of completed service risks at most one tick's price.
    This pacing condition is extra. A prepaid channel can admit several vouchers. -/
theorem paced_prepayment_exposure (released completed tick : Nat)
    (pace : released ≤ completed + 1) :
    (released - completed) * tick ≤ tick := by
  simpa using Nat.mul_le_mul_right tick (show released - completed ≤ 1 by omega)

/-! ### Sibling reservations within a single paid tab

    Admission policy for the proposed Lair integration. All amounts are in the same
    tab's fee units. One allocator serializes updates. An accepted fee replaces its
    entire reservation. Cancellation here means no outstanding worker obligation.
    The payer still owns any rounding credit on this tab. -/

def fitsTab (deposit accepted held : Nat) : Prop := accepted + held ≤ deposit

/-- A can complete and B can cancel in either order. Every intermediate state fits,
    even with other siblings still holding reservations. -/
theorem sibling_completion_and_cancel (deposit accepted other a b fee : Nat)
    (admitted : fitsTab deposit accepted (other + a + b)) (quoted : fee ≤ a) :
    fitsTab deposit accepted (other + a) ∧
    fitsTab deposit (accepted + fee) (other + b) ∧
    fitsTab deposit (accepted + fee) other ∧
    (deposit - (accepted + fee + other)) =
      (deposit - (accepted + (other + a + b))) + b + (a - fee) := by
  unfold fitsTab at *
  omega

/-- Projection of the sequence guard in PqTabPayer.verify_stream and the ceiling
    in release_target. Assume all other checks passed, a positive price, no overflow,
    and an exact restored checkpoint (next sequence, accepted fee, highest tick).
    Calling pay(fee) directly lacks the sequence check. -/
private def chargeAtSeq (price seq fee : Nat) (checkpoint : Nat × Nat × Nat) :
    Nat × Nat × Nat :=
  let (next, accepted, released) := checkpoint
  if seq = next then
    (next + 1, accepted + fee, max released ((accepted + fee + price - 1) / price))
  else checkpoint

theorem late_repeat_at_checkpoint (price seq fee accepted released : Nat) :
    let saved := chargeAtSeq price seq fee (seq, accepted, released)
    chargeAtSeq price seq fee saved = saved := by
  simp [chargeAtSeq]

/-- Both requests fit alone. Reserve 60 for A, refuse 50 but admit 40 for B.
    Cancel B. A's accepted 51 costs six ticks and leaves 49 fee units, including
    nine units of rounding credit. Re-presenting the old sequence has no effect. -/
theorem sibling_paid_call_example :
    fitsTab 100 0 50 ∧ ¬ fitsTab 100 0 (60 + 50) ∧ fitsTab 100 0 (60 + 40) ∧
    fitsTab 100 0 60 ∧
    let saved := chargeAtSeq 10 1 51 (1, 0, 0)
    saved = (2, 51, 6) ∧ fitsTab 100 saved.2.1 49 ∧
      chargeAtSeq 10 1 51 saved = saved := by
  unfold fitsTab
  decide

#assert_std_axioms shadowSlot_sybil_zero_critical_stall tooth_unbonded_primary_slots_sybil_stall
  preemptive_wfq_bounded_barrier_delay tooth_nonpreemptive_fifo_starvation
  userVault_ghost_worker_isolates_free_capital tooth_monolithic_tab_escrow_locks_whole_deposit
  requiredBond_bounds twoSided_court_subgame_ic twoSided_court_deployed_instance
  tooth_finder_to_challenger_refunds_sybil kPlusOne_uniform_shard_clearing_truthful_dominant
  tooth_pay_as_bid_induces_shading perStripe_relay_payword_forwarding_ic
  tooth_prepaid_relay_drops strictPaywordExchange_iff payAfter_supports_relayValue
  hop_unpaid_exposure paced_prepayment_exposure sibling_completion_and_cancel

end Dreggference.AvailabilityAndIcGames

