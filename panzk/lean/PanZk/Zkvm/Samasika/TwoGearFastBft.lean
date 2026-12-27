-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.Certify
import PanZk.Zkvm.Samasika.CertifiedRule
import PanZk.Zkvm.Samasika.SignsOnceFinality
import PanZk.Zkvm.Samasika.StakerProgram

/-!
# Two-Gear Consensus: On-Demand Fast BFT (Gear 1) + Samasika VRF Fallback (Gear 2)

This module mechanizes the safety, on-demand sub-second progress, zero-idle property, and outage fallback
preservation of Two-Gear Consensus in `solana-squared-node`:

* **Gear 1 (Fast BFT):** When pending demand is non-empty, a deterministic smooth weighted round-robin
  (`smoothWeightedLeader`, mirroring `anchor::smooth_weighted_leader` over raw stake) proposes a signed
  header directly at the next lock height `seq = locked()` with zero `f = 1/40` VRF draw wait. When
  pending demand is empty, Gear 1 produces `0` blocks. Pending (unlocked) Gear 1 proposals stay
  side-only: they never extend an unlocked suffix and never enter Samasika lottery fork choice.
* **Gear 2 (Samasika VRF fallback):** When certification stalls past `stallSlots` ledger slots of demand
  (e.g. a quorum outage with `< 2/3` stake responsive), honest producers fall back to Ouroboros Samasika
  VRF draws (`f = 1/40`, `ssqParams`), building strictly above the highest locked/certified checkpoint
  (`CertifiedGrowth.lock_keeps_what_grew`).

## Main results

1. **Unified `(epoch, seq, round, phase)` safety across gears (`two_gear_safety_and_quorum_intersection`):**
   Both gears share one gear-agnostic `SignsOnce` ballot log keyed by `(epoch, seq, round, phase)`, one
   `Finality.Follows` two-vote lock rule, and one `> 2/3` raw-stake certification rule (`Finality.Table.Quorum`
   / `Certify.Takes`). Consequently:
   - A `SignsOnce` staker never emits conflicting ballots across gears at the same `(epoch, seq, round, phase)`
     (`cross_gear_ballot_once`).
   - While at most `1/3` raw stake is off the rules, Gear 1 and Gear 2 can never lock conflicting blocks at the
     same height (`cross_gear_lock_unique`).
   - Two conflicting certified chains — even when one block at height `seq` came from Gear 1 and one from
     Gear 2 — convict strictly more than `1/3` raw stake (`Finality.conflict_convicts`), cost strictly more
     than `1/3` of epoch raw bonded stake in the L1 vault (`Certify.conflict_costs_a_third`), and never
     convict any honest `SignsOnce` staker (`SignsOnceFinality.record_keeper_is_not_convicted`,
     `Certify.one_statement_a_number_is_no_fault`).
2. **Sub-second on-demand progress & zero idle blocks (`fast_gear_demand_progress_and_zero_idle`):**
   - **Zero idle blocks (`idle_produces_zero_blocks`):** Across any trace with empty demand, Gear 1 emits `0`
     blocks.
   - **Exact SWRR properties (`swrr_credit_invariant`, `swrr_cycle_exact_shares`, `swrr_prefix_faulty_bound`):**
     Over any `W = stakes.sum` cycle from zero credits, every producer `i` is selected exactly `stakes[i]`
     times, and any consecutive faulty prefix of length `k` under `3 * faultyStake ≤ W` satisfies `2 * k < 3 * |off|`.
     With primary-skipping failover (`smoothWeightedLeader`, mirroring `anchor::SmoothWeightedSchedule::leader_at`),
     `view = 1` is strictly distinct from `view = 0` (`smoothWeightedLeader_view1_ne_primary`), guaranteeing
     an honest proposer within `≤ 2` turns (`view ≤ 1`) whenever `≤ 1` active producer is offline (e.g. `4`- or
     `5`-equal-stake tables under `< 1/3` faulty stake), and within `view ≤ 2` across the workshop `5`-unequal
     (`[400,250,200,100,50]`, `[30,25,20,15,10]`) and `7`-equal tables (`workshop_stakes_honest_bounds`).
   - **Bounded-round certification (`fast_round_locks_and_certifies`):** Once an honest responsive proposer's
     view `v` arrives with `> 2/3` raw stake honest and responsive within `fastTimeout` (and no prior polka
     blocking the round), Gear 1 locks and certifies directly in round `baseRound + v`, within
     `(v + 1) * fastTimeout` and `0` VRF draws.
3. **Outage fallback preservation (`fallback_gear_preserves_certified_growth`):**
   Past `stallSlots > 0` after the highest locked/certified checkpoint `cert` (whether `cert` was produced by
   Gear 1 or Gear 2), Gear 2 forms a `CertifiedRun` above `cert` whose blocks strictly extend `cert` and every
   earlier locked block (`CertifiedRun.has`, `keeps_every_lock`), preserves `Theorem2Premises` at `f = 1/40`
   (`premises_two_thirds`, `premises_three_fifths`) and `CertifiedRun.theorem2_ssq_shown`, ensures a returning
   quorum locks what grew (`CertifiedGrowth.lock_keeps_what_grew`), and allows immediate single-round locking
   upon quorum return (`CertifiedGrowth.a_returning_quorum_locks`).
-/

namespace PanZk.Zkvm.Samasika.TwoGearFastBft

open PanZk.Zkvm.SolanaSquared.Book (Dg Comp Asked Broken)
open PanZk.Zkvm.Samasika
open PanZk.Zkvm.Samasika.Finality
open PanZk.Zkvm.Samasika.Certify
open PanZk.Zkvm.SignsOnce
open PanZk.Zkvm.MemberVotes

set_option autoImplicit false

/-! ## 1. Unified `(epoch, seq, round, phase)` model and cross-gear safety -/

/-- Which consensus gear produced a block (`Block.fast_view : Option u32` in Rust: `some v` vs `none`). -/
inductive Gear where
  | fast (view : Nat)
  | lottery
  deriving DecidableEq, Repr

/-- A block payload tagged with the gear that proposed it. -/
structure TaggedBlock (α : Type) where
  gear : Gear
  body : α
  deriving DecidableEq, Repr

/-- The gear-agnostic `SignsOnce` ballot place `(epoch, seq, round, phase)` shared by Gear 1 and Gear 2. -/
structure BallotPlace where
  epoch : Nat
  seq : Nat
  round : Nat
  phase : MemberVotes.Phase
  deriving DecidableEq

/-- A vote entry logged before signing: keyed solely by `place`, regardless of originating `gear`. -/
structure BallotEntry (α : Type) where
  place : BallotPlace
  block : TaggedBlock α
  deriving DecidableEq

/-- **Cross-gear `SignsOnce` ballot uniqueness.** A staker running `SignsOnce.write BallotEntry.place`
never emits conflicting ballots — in particular, never one Gear 1 ballot and one Gear 2 ballot — at the
same `(epoch, seq, round, phase)`. -/
theorem cross_gear_ballot_once {α : Type} [DecidableEq α]
    {r : SignsOnce.Record BallotPlace (BallotEntry α)} {es : List (Ev BallotPlace (BallotEntry α))}
    (o : One r) (k : Kept es) {m₁ m₂ : BallotEntry α}
    (h₁ : m₁ ∈ (SignsOnce.run BallotEntry.place r es).2)
    (h₂ : m₂ ∈ (SignsOnce.run BallotEntry.place r es).2)
    (same : m₁.place = m₂.place) :
    m₁ = m₂ :=
  signs_once BallotEntry.place o k h₁ h₂ same

/-- **Cross-gear ballot forgery localization.** Two verifying ballots at the same `(epoch, seq, round, phase)`
with different blocks or gears locate a forgery under the staker's key. -/
theorem cross_gear_ballot_shown_agree {α ς : Type} [DecidableEq α]
    (verify : BallotEntry α → ς → Bool)
    {r : SignsOnce.Record BallotPlace (BallotEntry α)} {es : List (Ev BallotPlace (BallotEntry α))}
    (o : One r) (k : Kept es) {m₁ m₂ : BallotEntry α} {g₁ g₂ : ς}
    (v₁ : verify m₁ g₁ = true) (v₂ : verify m₂ g₂ = true) (same : m₁.place = m₂.place) :
    m₁ = m₂ ∨ Forged verify BallotEntry.place (SignsOnce.run BallotEntry.place r es).1 m₁ g₁ ∨
      Forged verify BallotEntry.place (SignsOnce.run BallotEntry.place r es).1 m₂ g₂ :=
  shown_agree verify BallotEntry.place o k v₁ v₂ same

/-- **Cross-gear lock uniqueness.** Under `Finality.Follows` and at most `1/3` faulty raw stake,
Gear 1 and Gear 2 cannot lock conflicting blocks at the same height, across any rounds. -/
theorem cross_gear_lock_unique {ι α : Type} {T : Table ι} {off : ι → Bool} {V : Votes ι (TaggedBlock α)}
    (hV : Finality.Follows T off V) (ho : T.Third off) {r₁ r₂ : Nat} {b₁ b₂ : TaggedBlock α}
    (l₁ : Locked T V r₁ b₁) (l₂ : Locked T V r₂ b₂) :
    b₁ = b₂ :=
  one_lock hV ho l₁ l₂

/-- In particular, a locked Gear 1 fast block and a locked Gear 2 lottery block cannot coexist at one height
while at most `1/3` raw stake is off the rules. -/
theorem cross_gear_fast_vs_lottery_impossible {ι α : Type} {T : Table ι} {off : ι → Bool}
    {V : Votes ι (TaggedBlock α)} (hV : Finality.Follows T off V) (ho : T.Third off)
    {r₁ r₂ v : Nat} {a₁ a₂ : α}
    (l₁ : Locked T V r₁ ⟨.fast v, a₁⟩) (l₂ : Locked T V r₂ ⟨.lottery, a₂⟩) : False := by
  have h := cross_gear_lock_unique hV ho l₁ l₂
  cases h

/-- **Unified two-gear safety and quorum intersection (`two_gear_safety_and_quorum_intersection`).**
Because Gear 1 and Gear 2 share one `SignsOnce` ballot/statement log and one `> 2/3` raw-stake certification
rule:
1. Two conflicting certified chains `h₁, h₂` over `TaggedBlock α` (even when `x ∈ h₁` has a `Gear.fast`
   block and `y ∈ h₂` has a `Gear.lottery` block at the same height) convict strictly more than `1/3` of
   one epoch table's raw stake (`Finality.conflicting_blocks_convict`).
2. Whenever L1 accepts two conflicting certificates by one epoch's stake table (`Certify.Takes`), strictly
   more than `1/3` of that epoch's bonded raw stake stands behind convicted or double-signing stakers
   (`Certify.conflict_costs_a_third`).
3. No honest `SignsOnce` staker is ever convicted (unless its signature scheme was forged at a named
   statement), and L1's slashing judge never convicts any `Net.Ruled` staker
   (`Certify.one_statement_a_number_is_no_fault`).
4. While at most `1/3` of each table's raw stake is off the rules, any two certified blocks across either
   gear lie on one chain (`Finality.certified_blocks_agree`). -/
theorem two_gear_safety_and_quorum_intersection
    {ι α ς : Type} [DecidableEq α]
    {N : Net ι (TaggedBlock α)} {off : ι → Bool}
    (two : ∀ g, (N.table g).TwoThirds off) (ruled : ∀ i, off i = false → N.Ruled i)
    {h₁ h₂ : Statement (TaggedBlock α)} (f₁ : N.Final h₁) (f₂ : N.Final h₂)
    {x y : List (TaggedBlock α)} (hx : x ∈ h₁) (hy : y ∈ h₂)
    {l : List Nat} (nd : l.Nodup) (r more : List (Nat × Certify.Move))
    (on : ∀ c ∈ r ++ more, c.2.of ∈ l) (order : ((r ++ more).map Prod.fst).Pairwise (· ≤ ·)) (e : Nat)
    (begun : ∀ c ∈ more, e ≤ c.1) {key : Nat → Nat} {a b : List Nat}
    (ha : ∀ i ∈ a, i ∈ l) (hb : ∀ i ∈ b, i ∈ l) (ta : Takes key r e a) (tb : Takes key (r ++ more) e b)
    (verify : ι → Statement (TaggedBlock α) → ς → Bool) (i : ι)
    {rec : SignsOnce.Record Nat (Statement (TaggedBlock α))} {evs : List (Ev Nat (Statement (TaggedBlock α)))}
    (o : One rec) (kept : Kept evs) :
    ((¬ x <:+ y → ¬ y <:+ x →
        ∃ (g : Statement (TaggedBlock α)) (s : ι → Bool),
          (∀ j ∈ (N.table g).voters, s j = true → N.Convicted j) ∧
          (N.table g).total < 3 * (N.table g).signed s) ∧
      ((∀ g, (N.table g).Third off) → x <:+ y ∨ y <:+ x)) ∧
    ((Certify.startOf r e).total <
      3 * weight (Certify.startOf r e).bonded l fun k =>
        (Certify.last .none (r ++ more)).gone ((Certify.startOf r e).to k) ||
          (decide ((Certify.startOf r e).to k ∈ a) && decide ((Certify.startOf r e).to k ∈ b))) ∧
    ((∃ h g, Forged (verify i) List.length (SignsOnce.run List.length rec evs).1 h g) ∨
      ¬ (shownNet N.table verify).Convicted i) ∧
    (∀ j, off j = false → ¬ N.Convicted j) := by
  refine ⟨⟨fun n₁ n₂ => conflicting_blocks_convict two ruled f₁ f₂ hx hy n₁ n₂,
    fun third => certified_blocks_agree third ruled f₁ f₂ hx hy⟩,
    conflict_costs_a_third nd r more on order e begun ha hb ta tb,
    record_keeper_is_not_convicted N.table verify i o kept,
    fun j hj => ruled_never_convicted (ruled j hj)⟩

/-- **Concrete witness: a Gear 1 fast block and a Gear 2 lottery block conflict at height 1.**
When stakers `1` and `3` of `toyTable` sign both the Gear 1 certificate and the Gear 2 certificate,
both are convicted (`2/4 > 1/3` raw stake), while honest stakers `0` and `2` are not convicted. -/
def toyCrossGearNet : Net Nat (TaggedBlock Nat) where
  table _ := toyTable
  signs i h :=
    h = [[⟨.fast 0, 7⟩]] ∧ (i = 0 ∨ i = 1 ∨ i = 3) ∨
    h = [[⟨.lottery, 8⟩]] ∧ (i = 1 ∨ i = 2 ∨ i = 3)

theorem tooth_cross_gear_conflict_convicts_and_honest_safe :
    let bFast : TaggedBlock Nat := ⟨.fast 0, 7⟩
    let bLot : TaggedBlock Nat := ⟨.lottery, 8⟩
    toyCrossGearNet.Final [[bFast]] ∧
    toyCrossGearNet.Final [[bLot]] ∧
    ¬ ([bFast] <:+ [bLot] ∨ [bLot] <:+ [bFast]) ∧
    toyCrossGearNet.Convicted 1 ∧ toyCrossGearNet.Convicted 3 ∧
    ¬ toyCrossGearNet.Convicted 0 ∧ ¬ toyCrossGearNet.Convicted 2 := by
  have none : ∀ i, (i = 0 ∨ i = 2) → ¬ toyCrossGearNet.Convicted i := fun i hi ⟨h, h', s, s', _, ne⟩ => by
    simp only [toyCrossGearNet] at s s'
    rcases s with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases s' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact ne rfl | omega
  refine ⟨⟨⟨fun i => decide (i = 0 ∨ i = 1 ∨ i = 3), fun i _ hs => .inl ⟨rfl, by simpa using hs⟩, by decide⟩, trivial⟩,
    ⟨⟨fun i => decide (i = 1 ∨ i = 2 ∨ i = 3), fun i _ hs => .inr ⟨rfl, by simpa using hs⟩, by decide⟩, trivial⟩,
    by decide,
    ⟨[[⟨.fast 0, 7⟩]], [[⟨.lottery, 8⟩]], .inl ⟨rfl, by omega⟩, .inr ⟨rfl, by omega⟩, rfl, by decide⟩,
    ⟨[[⟨.fast 0, 7⟩]], [[⟨.lottery, 8⟩]], .inl ⟨rfl, by omega⟩, .inr ⟨rfl, by omega⟩, rfl, by decide⟩,
    none 0 (.inl rfl), none 2 (.inr rfl)⟩

/-! ## 2. Smooth weighted round-robin (`anchor::smooth_weighted_leader`), zero idle blocks, and fast progress -/

/-- Window size matching `anchor::SWRR_WINDOW_STEPS`. -/
def swrrWindowSteps : Nat := 4096

/-- Number of active (positive-stake) seats in `stakes`. -/
def activeCount (stakes : List Nat) : Nat := (stakes.filter fun s => decide (0 < s)).length

/-- Choose the first active seat in cyclic order `(k + tieOffset) % n` attaining the maximum updated credit,
mirroring `anchor::SmoothWeightedSchedule::step_once_from`. -/
def swrrPick (stakes : List Nat) (cur : Nat → Int) (tieOffset : Nat) : Option Nat :=
  let n := stakes.length
  if n = 0 then none
  else
    let best := (List.range n).foldl (fun (acc : Option (Nat × Int)) k =>
      let idx := (k + tieOffset) % n
      let w := stakes.getD idx 0
      if w = 0 then acc
      else
        let v := cur idx + (w : Int)
        match acc with
        | none => some (idx, v)
        | some (_, bw) => if bw < v then some (idx, v) else acc) none
    best.map Prod.fst

/-- One step of smooth weighted round-robin over `stakes`, updating credits and returning the selected seat. -/
def swrrStep (stakes : List Nat) (cur : Nat → Int) (tieOffset : Nat) : (Nat → Int) × Option Nat :=
  let total : Int := (stakes.sum : Int)
  if total ≤ 0 then (cur, none)
  else
    match swrrPick stakes cur tieOffset with
    | none => (cur, none)
    | some w =>
      (fun i =>
        let c := if i < stakes.length then cur i + (stakes.getD i 0 : Int) else cur i
        if i = w then c - total else c,
       some w)

/-- Run `steps` steps of SWRR from credit state `cur`, returning the final credits and chronological list of picks. -/
def swrrRun (stakes : List Nat) (tieOffset : Nat) : Nat → (Nat → Int) → (Nat → Int) × List Nat
  | 0, cur => (cur, [])
  | m + 1, cur =>
    let (cur', p) := swrrStep stakes cur tieOffset
    let (cur'', rest) := swrrRun stakes tieOffset m cur'
    (cur'', p.toList ++ rest)

/-- Failover loop matching `anchor::SmoothWeightedSchedule::leader_at` for `view ≥ 1`:
step a scratch credit vector until `remaining` selections strictly distinct from `primary` occur,
bounded by `guard` iterations with deterministic active-seat rotation fallback under extreme skew. -/
def swrrFailover (stakes : List Nat) (tieOffset primary : Nat) :
    Nat → Nat → (Nat → Int) → Nat → Nat
  | 0, _, _, fb => fb
  | _ + 1, 0, _, fb => fb
  | guard + 1, rem, scratch, fb =>
    let (scratch', pick) := swrrStep stakes scratch tieOffset
    match pick with
    | some p =>
      if p ≠ primary then swrrFailover stakes tieOffset primary guard (rem - 1) scratch' p
      else swrrFailover stakes tieOffset primary guard rem scratch' fb
    | none => swrrFailover stakes tieOffset primary guard rem scratch' fb

/-- Stateless smooth weighted leader lookup mirroring `anchor::smooth_weighted_leader(stakes, logSeq, view)`. -/
def smoothWeightedLeader (stakes : List Nat) (logSeq view : Nat) : Option Nat :=
  let total := stakes.sum
  let active := activeCount stakes
  if total = 0 ∨ active = 0 then none
  else
    let winIdx := logSeq / swrrWindowSteps
    let target := logSeq % swrrWindowSteps
    let tieOffset := winIdx % (max stakes.length 1)
    let (cur, picks) := swrrRun stakes tieOffset (target + 1) (fun _ => 0)
    match picks.getLast? with
    | none => none
    | some primary =>
      if view = 0 ∨ active ≤ 1 then some primary
      else
        let maxIters := view * max stakes.length 2 + 64
        let fb := swrrFailover stakes tieOffset primary maxIters view cur primary
        if fb ≠ primary then some fb
        else
          let others := (List.range stakes.length).filter fun i => decide (0 < stakes.getD i 0 ∧ i ≠ primary)
          others[(view - 1) % others.length]?

/-! ### Exact invariants of `swrrStep` and `swrrRun` -/

private theorem int_sum_range_add (f g : Nat → Int) : ∀ n,
    ((List.range n).map fun i => f i + g i).sum = ((List.range n).map f).sum + ((List.range n).map g).sum
  | 0 => rfl
  | n + 1 => by
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have ih := int_sum_range_add f g n
    omega

private theorem int_sum_range_sub (f g : Nat → Int) : ∀ n,
    ((List.range n).map fun i => f i - g i).sum = ((List.range n).map f).sum - ((List.range n).map g).sum
  | 0 => rfl
  | n + 1 => by
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have ih := int_sum_range_sub f g n
    omega

private theorem int_sum_range_indicator (w : Nat) (v : Int) : ∀ n,
    ((List.range n).map fun i => if i = w then v else 0).sum = if w < n then v else 0
  | 0 => by simp
  | n + 1 => by
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [int_sum_range_indicator w v n]
    by_cases h1 : n = w
    · subst h1; simp
    · by_cases h2 : w < n
      · have h3 : w < n + 1 := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ w < n + 1 := by omega
        simp [h1, h2, h3]

private theorem sum_getD_range : ∀ (l : List Nat), ((List.range l.length).map fun i => (l.getD i 0 : Int)).sum = (l.sum : Int)
  | [] => rfl
  | x :: xs => by
    have ih := sum_getD_range xs
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [List.getD_cons_zero, List.sum_cons, Int.natCast_add]
    have e : ((List.range xs.length).map fun i => ((x :: xs).getD (i + 1) 0 : Int)) =
        (List.range xs.length).map fun i => (xs.getD i 0 : Int) :=
      List.map_congr_left fun i _ => by simp [List.getD]
    rw [show (fun x_1 => ((x :: xs).getD x_1 0 : Int)) ∘ Nat.succ = (fun i => ((x :: xs).getD (i + 1) 0 : Int)) from rfl, e, ih]

private theorem sum_range_zero_of_zero {f : Nat → Int} {n : Nat} (h : ∀ i, i < n → f i = 0) :
    ((List.range n).map f).sum = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]; rfl

private theorem foldl_pick_spec (stakes : List Nat) (cur : Nat → Int) (tieOffset : Nat) (hn : 0 < stakes.length) :
    ∀ (ks : List Nat) (acc : Option (Nat × Int)),
      (∀ idx v, acc = some (idx, v) → idx < stakes.length ∧ 0 < stakes.getD idx 0 ∧ v = cur idx + (stakes.getD idx 0 : Int)) →
      let res := ks.foldl (fun (a : Option (Nat × Int)) k =>
        let idx := (k + tieOffset) % stakes.length
        let w := stakes.getD idx 0
        if w = 0 then a
        else
          let v := cur idx + (w : Int)
          match a with
          | none => some (idx, v)
          | some (_, bw) => if bw < v then some (idx, v) else a) acc
      (∀ idx v, res = some (idx, v) →
        idx < stakes.length ∧ 0 < stakes.getD idx 0 ∧ v = cur idx + (stakes.getD idx 0 : Int) ∧
        (∀ idx₀ v₀, acc = some (idx₀, v₀) → v₀ ≤ v) ∧
        (∀ k ∈ ks, 0 < stakes.getD ((k + tieOffset) % stakes.length) 0 →
          cur ((k + tieOffset) % stakes.length) + (stakes.getD ((k + tieOffset) % stakes.length) 0 : Int) ≤ v)) ∧
      (res = none → acc = none ∧ ∀ k ∈ ks, stakes.getD ((k + tieOffset) % stakes.length) 0 = 0)
  | [], acc, hacc =>
    ⟨fun idx v e =>
      let ⟨h1, h2, h3⟩ := hacc idx v e
      ⟨h1, h2, h3, fun _ _ e₀ => by rw [List.foldl_nil] at e; rw [e] at e₀; cases e₀; exact Int.le_refl _, fun _ h => absurd h List.not_mem_nil⟩,
     fun e => ⟨e, fun _ h => absurd h List.not_mem_nil⟩⟩
  | k :: ks, acc, hacc => by
    simp only [List.foldl_cons]
    have hidx' : (k + tieOffset) % stakes.length < stakes.length := Nat.mod_lt _ hn
    by_cases hw : stakes.getD ((k + tieOffset) % stakes.length) 0 = 0
    · simp only [hw, ↓reduceIte]
      obtain ⟨h1, h2⟩ := foldl_pick_spec stakes cur tieOffset hn ks acc hacc
      refine ⟨fun idx v e => ?_, fun e => ⟨(h2 e).1, fun k' hk' => ?_⟩⟩
      · obtain ⟨a, b, c, d, f⟩ := h1 idx v e
        refine ⟨a, b, c, d, fun k' hk' hp => ?_⟩
        rcases List.mem_cons.mp hk' with rfl | hk'
        · omega
        · exact f k' hk' hp
      · rcases List.mem_cons.mp hk' with rfl | hk'
        · exact hw
        · exact (h2 e).2 k' hk'
    · simp only [hw, ↓reduceIte]
      have hwpos : 0 < stakes.getD ((k + tieOffset) % stakes.length) 0 := Nat.pos_of_ne_zero hw
      cases acc with
      | none =>
        have hacc' : ∀ idx v,
            some ((k + tieOffset) % stakes.length, cur ((k + tieOffset) % stakes.length) + (stakes.getD ((k + tieOffset) % stakes.length) 0 : Int)) = some (idx, v) →
            idx < stakes.length ∧ 0 < stakes.getD idx 0 ∧ v = cur idx + (stakes.getD idx 0 : Int) := by
          intro idx v e; cases e; exact ⟨hidx', hwpos, rfl⟩
        obtain ⟨h1, h2⟩ := foldl_pick_spec stakes cur tieOffset hn ks _ hacc'
        refine ⟨fun idx v e => ?_, fun e => by cases (h2 e).1⟩
        obtain ⟨a, b, c, d, f⟩ := h1 idx v e
        refine ⟨a, b, c, (fun _ _ e₀ => by cases e₀), fun k' hk' hp => ?_⟩
        rcases List.mem_cons.mp hk' with rfl | hk'
        · exact d _ _ rfl
        · exact f k' hk' hp
      | some p =>
        obtain ⟨idx₀, v₀⟩ := p
        obtain ⟨p1, p2, p3⟩ := hacc idx₀ v₀ rfl
        by_cases hlt : v₀ < cur ((k + tieOffset) % stakes.length) + (stakes.getD ((k + tieOffset) % stakes.length) 0 : Int)
        · simp only [hlt, ↓reduceIte]
          have hacc' : ∀ idx v,
              some ((k + tieOffset) % stakes.length, cur ((k + tieOffset) % stakes.length) + (stakes.getD ((k + tieOffset) % stakes.length) 0 : Int)) = some (idx, v) →
              idx < stakes.length ∧ 0 < stakes.getD idx 0 ∧ v = cur idx + (stakes.getD idx 0 : Int) := by
            intro idx v e; cases e; exact ⟨hidx', hwpos, rfl⟩
          obtain ⟨h1, h2⟩ := foldl_pick_spec stakes cur tieOffset hn ks _ hacc'
          refine ⟨fun idx v e => ?_, fun e => by cases (h2 e).1⟩
          obtain ⟨a, b, c, d, f⟩ := h1 idx v e
          refine ⟨a, b, c, (fun _ _ e₀ => by cases e₀; have := d _ _ rfl; omega), fun k' hk' hp => ?_⟩
          rcases List.mem_cons.mp hk' with rfl | hk'
          · exact d _ _ rfl
          · exact f k' hk' hp
        · simp only [hlt, ↓reduceIte]
          obtain ⟨h1, h2⟩ := foldl_pick_spec stakes cur tieOffset hn ks (some (idx₀, v₀)) hacc
          refine ⟨fun idx v e => ?_, fun e => by cases (h2 e).1⟩
          obtain ⟨a, b, c, d, f⟩ := h1 idx v e
          refine ⟨a, b, c, d, fun k' hk' hp => ?_⟩
          rcases List.mem_cons.mp hk' with rfl | hk'
          · have := d idx₀ v₀ rfl; omega
          · exact f k' hk' hp

/-- When `0 < stakes.sum`, `swrrPick` always returns an active seat `w < stakes.length` maximizing `cur i + stakes[i]`. -/
theorem swrrPick_spec {stakes : List Nat} (htot : 0 < stakes.sum) (cur : Nat → Int) (tieOffset : Nat) :
    ∃ w, swrrPick stakes cur tieOffset = some w ∧ w < stakes.length ∧ 0 < stakes.getD w 0 ∧
      ∀ i, i < stakes.length → 0 < stakes.getD i 0 →
        cur i + (stakes.getD i 0 : Int) ≤ cur w + (stakes.getD w 0 : Int) := by
  have hn : 0 < stakes.length := by
    cases stakes with
    | nil => simp at htot
    | cons _ _ => exact Nat.succ_pos _
  have hspec := foldl_pick_spec stakes cur tieOffset hn (List.range stakes.length) none (fun _ _ h => by cases h)
  unfold swrrPick
  simp only [Nat.ne_of_gt hn, ↓reduceIte]
  generalize hres : (List.range stakes.length).foldl _ none = res at hspec ⊢
  have hcyc : ∀ i, i < stakes.length →
      let k := (i + (stakes.length - tieOffset % stakes.length)) % stakes.length
      k ∈ List.range stakes.length ∧ (k + tieOffset) % stakes.length = i := fun i hi => by
    refine ⟨List.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    rw [Nat.mod_add_mod, Nat.add_assoc]
    have h2 : (stakes.length - tieOffset % stakes.length + tieOffset) % stakes.length = 0 := by
      have hm := Nat.div_add_mod tieOffset stakes.length
      have hlt := Nat.mod_lt tieOffset hn
      have : stakes.length - tieOffset % stakes.length + tieOffset =
          stakes.length * (tieOffset / stakes.length + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      rw [this, Nat.mul_mod_right]
    rw [Nat.add_mod, h2, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hi]
  cases res with
  | none =>
    have hall := (hspec.2 rfl).2
    have hz : ∀ i, i < stakes.length → (stakes.getD i 0 : Int) = 0 := fun i hi => by
      obtain ⟨hk, heq⟩ := hcyc i hi
      have h0 := hall _ hk
      rw [heq] at h0
      rw [h0]; rfl
    have hsum := sum_getD_range stakes
    rw [sum_range_zero_of_zero hz] at hsum
    omega
  | some p =>
    obtain ⟨w, v⟩ := p
    obtain ⟨hw, hpos, hv, _, hmax⟩ := hspec.1 w v rfl
    refine ⟨w, rfl, hw, hpos, fun i hi hipos => ?_⟩
    obtain ⟨hk, heq⟩ := hcyc i hi
    have h1 := hmax _ hk (by rw [heq]; exact hipos)
    rw [heq, hv] at h1
    exact h1

private theorem exists_pos_of_sum_pos {f : Nat → Int} {g : Nat → Nat} : ∀ n,
    (∀ i, i < n → g i = 0 → f i = 0) →
    0 < ((List.range n).map f).sum →
    ∃ i, i < n ∧ 0 < g i ∧ 0 < f i
  | 0, _, h => by simp at h
  | n + 1, hz, h => by
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at h
    by_cases hfn : 0 < f n
    · have hgn : 0 < g n := Nat.pos_of_ne_zero fun e => by have := hz n (by omega) e; omega
      exact ⟨n, by omega, hgn, hfn⟩
    · obtain ⟨i, hi, hg, hf⟩ := exists_pos_of_sum_pos n (fun i hi => hz i (by omega)) (by omega)
      exact ⟨i, by omega, hg, hf⟩

/-- **Exact SWRR linear credit, zero-sum, and lower-bound invariants (`swrr_credit_invariant`).**
Starting from zero credits, after `t` steps of `swrrRun`:
1. `picks.length = t`, every `p ∈ picks` satisfies `p < stakes.length` and `0 < stakes.getD p 0`;
2. `cur i = (t : Int) * stakes.getD i 0 - (picks.count i : Int) * stakes.sum` for every `i < stakes.length`;
3. `sum (List.range stakes.length) cur = 0`;
4. `-(stakes.sum : Int) < cur i` for every `i < stakes.length`. -/
theorem swrr_credit_invariant {stakes : List Nat} (htot : 0 < stakes.sum) (tieOffset : Nat) :
    ∀ t,
      let (cur, picks) := swrrRun stakes tieOffset t (fun _ => 0)
      picks.length = t ∧
      (∀ p ∈ picks, p < stakes.length ∧ 0 < stakes.getD p 0) ∧
      (∀ i, i < stakes.length → cur i = (t : Int) * (stakes.getD i 0 : Int) - (picks.count i : Int) * (stakes.sum : Int)) ∧
      ((List.range stakes.length).map cur).sum = 0 ∧
      (∀ i, i < stakes.length → -(stakes.sum : Int) < cur i) := by
  -- Prove by stepping from the back (stronger: invariant preserved by one step from any balanced state).
  suffices hstep : ∀ (t : Nat) (cur₀ : Nat → Int),
      ((List.range stakes.length).map cur₀).sum = 0 →
      (∀ i, i < stakes.length → stakes.getD i 0 = 0 → cur₀ i = 0) →
      (∀ i, i < stakes.length → -(stakes.sum : Int) < cur₀ i) →
      let (cur, picks) := swrrRun stakes tieOffset t cur₀
      picks.length = t ∧
      (∀ p ∈ picks, p < stakes.length ∧ 0 < stakes.getD p 0) ∧
      (∀ i, i < stakes.length → cur i = cur₀ i + (t : Int) * (stakes.getD i 0 : Int) - (picks.count i : Int) * (stakes.sum : Int)) ∧
      ((List.range stakes.length).map cur).sum = 0 ∧
      (∀ i, i < stakes.length → -(stakes.sum : Int) < cur i) by
    intro t
    have h0 := hstep t (fun _ => 0) (sum_range_zero_of_zero fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => by omega)
    simpa using h0
  intro t
  induction t with
  | zero =>
    intro cur₀ hsum _ hlb
    exact ⟨rfl, fun _ h => absurd h List.not_mem_nil, fun i _ => by simp, hsum, hlb⟩
  | succ m ih =>
    intro cur₀ hsum hzero hlb
    obtain ⟨w, hpick, hw, hwpos, hmax⟩ := swrrPick_spec htot cur₀ tieOffset
    let cur₁ : Nat → Int := fun i =>
      (if i < stakes.length then cur₀ i + (stakes.getD i 0 : Int) else cur₀ i) - (if i = w then (stakes.sum : Int) else 0)
    have hst : swrrStep stakes cur₀ tieOffset = (cur₁, some w) := by
      unfold swrrStep
      have hgt : ¬ ((stakes.sum : Int) ≤ 0) := by omega
      simp only [hgt, ↓reduceIte, hpick]
      congr 1; funext i; dsimp only [cur₁]; split <;> omega
    have hsum_mid : ((List.range stakes.length).map fun i => cur₀ i + (stakes.getD i 0 : Int)).sum = (stakes.sum : Int) := by
      rw [int_sum_range_add, hsum, sum_getD_range, Int.zero_add]
    have hsum₁ : ((List.range stakes.length).map cur₁).sum = 0 := by
      have eq1 : ((List.range stakes.length).map cur₁) =
          (List.range stakes.length).map (fun i => (cur₀ i + (stakes.getD i 0 : Int)) - (if i = w then (stakes.sum : Int) else 0)) :=
        List.map_congr_left fun i hi => by
          have hlt := List.mem_range.mp hi
          simp only [cur₁, hlt, ↓reduceIte]
      rw [eq1, int_sum_range_sub, hsum_mid, int_sum_range_indicator, ite_eq_left hw, Int.sub_self]
    have hzero₁ : ∀ i, i < stakes.length → stakes.getD i 0 = 0 → cur₁ i = 0 := fun i hi hwi => by
      have hne : i ≠ w := fun e => by subst e; omega
      simp only [cur₁, hi, ↓reduceIte, hne, hzero i hi hwi, hwi]; rfl
    have hmax_pos : 0 < cur₀ w + (stakes.getD w 0 : Int) := by
      obtain ⟨j, hj, hjpos, hfj⟩ := exists_pos_of_sum_pos (f := fun i => cur₀ i + (stakes.getD i 0 : Int))
        (g := fun i => stakes.getD i 0) stakes.length (fun i hi hwi => by rw [hzero i hi hwi, hwi]; rfl) (by omega)
      have := hmax j hj hjpos
      omega
    have hlb₁ : ∀ i, i < stakes.length → -(stakes.sum : Int) < cur₁ i := fun i hi => by
      simp only [cur₁, hi, ↓reduceIte]
      by_cases e : i = w
      · subst e; simp only [↓reduceIte]; omega
      · simp only [e, ↓reduceIte, Int.sub_zero]
        have := hlb i hi
        omega
    obtain ⟨hlen, hmem, hlin, hsum', hlb'⟩ := ih cur₁ hsum₁ hzero₁ hlb₁
    have hrun_succ : swrrRun stakes tieOffset (m + 1) cur₀ =
        ((swrrRun stakes tieOffset m cur₁).1, w :: (swrrRun stakes tieOffset m cur₁).2) := by
      rw [swrrRun, hst]; rfl
    rw [hrun_succ]
    refine ⟨by rw [List.length_cons, hlen], fun p hp => ?_, fun i hi => ?_, hsum', hlb'⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hw, hwpos⟩
      · exact hmem p hp
    · have hci := hlin i hi
      rw [hci]
      dsimp only [cur₁]
      simp only [hi, ↓reduceIte]
      rw [List.count_cons]
      by_cases e : i = w
      · subst e
        simp only [↓reduceIte, beq_self_eq_true, Int.natCast_add, Int.natCast_one]
        rw [Int.add_mul, Int.one_mul, Int.add_mul, Int.one_mul]
        omega
      · have hbeq : (w == i) = false := beq_false_of_ne (fun q => e q.symm)
        simp only [e, ↓reduceIte, hbeq, Bool.false_eq_true, Nat.add_zero, Int.sub_zero, Int.natCast_add, Int.natCast_one]
        rw [Int.add_mul, Int.one_mul]
        omega

private theorem count_sum_eq_length (l : List Nat) (n : Nat) (h : ∀ x ∈ l, x < n) :
    ((List.range n).map fun i => l.count i).sum = l.length := by
  induction l with
  | nil =>
    have : ∀ m, ((List.range m).map fun _ => 0).sum = 0 := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => simp [List.range_succ, ih]
    exact this n
  | cons x xs ih =>
    have ih := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x (List.mem_cons_self ..)
    have eq1 : ((List.range n).map fun i => (x :: xs).count i).sum =
        ((List.range n).map fun i => xs.count i).sum + ((List.range n).map fun i => if x = i then 1 else 0).sum := by
      have add : ∀ m (f g : Nat → Nat), ((List.range m).map fun i => f i + g i).sum =
          ((List.range m).map f).sum + ((List.range m).map g).sum := fun m f g => by
        induction m with
        | zero => rfl
        | succ m ihm => simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; omega
      rw [← add]
      congr 1; refine List.map_congr_left fun i _ => ?_
      rw [List.count_cons]; by_cases e : x = i <;> simp [e]
    have ind : ∀ m, ((List.range m).map fun i => if x = i then 1 else 0).sum = if x < m then 1 else 0 := fun m => by
      induction m with
      | zero => simp
      | succ m ihm =>
        simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ihm]
        by_cases e : x = m
        · subst e; simp
        · by_cases lt : x < m
          · have : x < m + 1 := by omega
            simp [e, lt, this]
          · have : ¬ x < m + 1 := by omega
            simp [e, lt, this]
    rw [eq1, ih, ind n, ite_eq_left hx, List.length_cons]

private theorem nat_sum_le {f g : Nat → Nat} : ∀ (l : List Nat),
    (∀ i ∈ l, f i ≤ g i) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | y :: ys, h => by
    simp only [List.map_cons, List.sum_cons]
    have := h y (List.mem_cons_self ..)
    have := nat_sum_le ys fun z hz => h z (List.mem_cons_of_mem _ hz)
    omega

private theorem nat_sum_eq_of_le {f g : Nat → Nat} : ∀ (l : List Nat),
    (∀ i ∈ l, f i ≤ g i) → (l.map f).sum = (l.map g).sum → ∀ i ∈ l, f i = g i
  | [], _, _, _, h => absurd h List.not_mem_nil
  | x :: xs, hle, hsum, i, hi => by
    simp only [List.map_cons, List.sum_cons] at hsum
    have hx := hle x (List.mem_cons_self ..)
    have hrest := nat_sum_le xs fun z hz => hle z (List.mem_cons_of_mem _ hz)
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · exact nat_sum_eq_of_le xs (fun z hz => hle z (List.mem_cons_of_mem _ hz)) (by omega) i hi

/-- **Exact SWRR cycle balance.** Over one full cycle of `W = stakes.sum` steps from zero credits,
every seat `i < stakes.length` is selected **exactly `stakes[i]` times** and credits return to `0`. -/
theorem swrr_cycle_exact_shares {stakes : List Nat} (htot : 0 < stakes.sum) (tieOffset : Nat) :
    let (cur, picks) := swrrRun stakes tieOffset stakes.sum (fun _ => 0)
    (∀ i, i < stakes.length → picks.count i = stakes.getD i 0) ∧
    (∀ i, i < stakes.length → cur i = 0) := by
  have inv := swrr_credit_invariant htot tieOffset stakes.sum
  generalize swrrRun stakes tieOffset stakes.sum (fun _ => 0) = res at inv ⊢
  obtain ⟨cur, picks⟩ := res
  obtain ⟨hlen, hmem, hlin, _, hlb⟩ := inv
  have hle : ∀ i ∈ List.range stakes.length, picks.count i ≤ stakes.getD i 0 := fun i hi => by
    have hlt := List.mem_range.mp hi
    have h1 := hlin i hlt
    rw [Int.mul_comm (stakes.sum : Int)] at h1
    have h2 := hlb i hlt
    have h3 : (picks.count i : Int) * (stakes.sum : Int) < ((stakes.getD i 0 + 1 : Nat) : Int) * (stakes.sum : Int) := by
      push_cast; rw [Int.add_mul, Int.one_mul]; omega
    have h4 : picks.count i * stakes.sum < (stakes.getD i 0 + 1) * stakes.sum := by exact_mod_cast h3
    have h5 : picks.count i < stakes.getD i 0 + 1 := Nat.lt_of_mul_lt_mul_right h4
    omega
  have hsum_eq : ((List.range stakes.length).map fun i => picks.count i).sum =
      ((List.range stakes.length).map fun i => stakes.getD i 0).sum := by
    rw [count_sum_eq_length picks stakes.length fun p hp => (hmem p hp).1, hlen]
    have : (((List.range stakes.length).map fun i => stakes.getD i 0).sum : Int) = (stakes.sum : Int) := by
      have hs := sum_getD_range stakes
      have push : ∀ l : List Nat, ((l.map fun i => (stakes.getD i 0 : Int)).sum) = ((l.map fun i => stakes.getD i 0).sum : Int) := fun l => by
        induction l with
        | nil => rfl
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.natCast_add, ih]
      rw [push] at hs; exact hs
    exact_mod_cast this.symm
  have heq : ∀ i, i < stakes.length → picks.count i = stakes.getD i 0 := fun i hi =>
    nat_sum_eq_of_le (List.range stakes.length) hle hsum_eq i (List.mem_range.mpr hi)
  refine ⟨heq, fun i hi => ?_⟩
  rw [hlin i hi, heq i hi, Int.mul_comm, Int.sub_self]

/-- **Universal SWRR consecutive faulty prefix bound.**
Starting from balanced credits, if `3 * faultyStake ≤ total` and `f` seats are marked `off`, then any
all-faulty prefix of `k` steps satisfies `2 * k < 3 * f` (independent of `total`!). -/
theorem swrr_prefix_faulty_bound {stakes : List Nat} (htot : 0 < stakes.sum) (tieOffset : Nat)
    (off : Nat → Bool) {k : Nat}
    (third : 3 * (((List.range stakes.length).filter off).map fun i => stakes.getD i 0).sum ≤ stakes.sum)
    (allOff : ∀ p ∈ (swrrRun stakes tieOffset k (fun _ => 0)).2, off p = true) :
    2 * k < 3 * ((List.range stakes.length).filter off).length ∨ k = 0 := by
  by_cases hk : k = 0
  · exact .inr hk
  left
  have inv := swrr_credit_invariant htot tieOffset k
  generalize swrrRun stakes tieOffset k (fun _ => 0) = res at inv allOff
  obtain ⟨cur, picks⟩ := res
  obtain ⟨hlen, hmem, hlin, _, hlb⟩ := inv
  let B := (List.range stakes.length).filter off
  have hbound : ∀ i ∈ B, picks.count i * stakes.sum ≤ k * stakes.getD i 0 + (stakes.sum - 1) := fun i hi => by
    have hlt := List.mem_range.mp (List.mem_filter.mp hi).1
    have h1 := hlin i hlt
    have h2 := hlb i hlt
    have h3 : (picks.count i : Int) * (stakes.sum : Int) ≤ (k : Int) * (stakes.getD i 0 : Int) + ((stakes.sum - 1 : Nat) : Int) := by
      have : ((stakes.sum - 1 : Nat) : Int) = (stakes.sum : Int) - 1 := by omega
      omega
    exact_mod_cast h3
  have hsum_le : ∀ (l : List Nat), (∀ i ∈ l, picks.count i * stakes.sum ≤ k * stakes.getD i 0 + (stakes.sum - 1)) →
      (l.map fun i => picks.count i).sum * stakes.sum ≤
        k * (l.map fun i => stakes.getD i 0).sum + l.length * (stakes.sum - 1) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro h
      have hx := h x (List.mem_cons_self ..)
      have hxs := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega
  have hcount_off : (B.map fun i => picks.count i).sum = picks.length := by
    have zero_non : ∀ (l : List Nat), ((l.filter fun i => !off i).map fun i => picks.count i).sum = 0 := fun l => by
      induction l with
      | nil => rfl
      | cons x xs ih =>
        rw [List.filter_cons]
        cases hox : off x
        · simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons, ih, Nat.add_zero]
          refine List.count_eq_zero.mpr fun hm => ?_
          have := allOff x hm; rw [hox] at this; exact absurd this (by decide)
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact ih
    have split_sum : ∀ (l : List Nat), ((l.filter off).map fun i => picks.count i).sum +
        ((l.filter fun i => !off i).map fun i => picks.count i).sum = (l.map fun i => picks.count i).sum := fun l => by
      induction l with
      | nil => rfl
      | cons x xs ih =>
        rw [List.filter_cons, List.filter_cons, List.map_cons, List.sum_cons]
        cases off x <;> simp <;> omega
    have hsp := split_sum (List.range stakes.length)
    rw [zero_non, Nat.add_zero, count_sum_eq_length picks stakes.length fun p hp => (hmem p hp).1] at hsp
    exact hsp
  have hs := hsum_le B hbound
  rw [hcount_off, hlen] at hs
  let F := (B.map fun i => stakes.getD i 0).sum
  have h1 : 3 * (k * stakes.sum) ≤ 3 * (k * F + B.length * (stakes.sum - 1)) := Nat.mul_le_mul_left 3 hs
  have h2 : 3 * (k * F) ≤ k * stakes.sum := by
    calc 3 * (k * F) = k * (3 * F) := by ac_rfl
      _ ≤ k * stakes.sum := Nat.mul_le_mul_left k third
  have h3 : 2 * k * stakes.sum ≤ 3 * B.length * (stakes.sum - 1) := by
    have ha : 3 * (k * F + B.length * (stakes.sum - 1)) = 3 * (k * F) + 3 * B.length * (stakes.sum - 1) := by
      rw [Nat.mul_add, Nat.mul_assoc]
    have hb : 2 * k * stakes.sum + k * stakes.sum = 3 * (k * stakes.sum) := by
      rw [Nat.mul_assoc 2 k stakes.sum]; omega
    omega
  have hBpos : 0 < B.length := by
    cases hb : B.length with
    | zero =>
      rw [hb] at h3
      have : 0 < 2 * k * stakes.sum := Nat.mul_pos (by omega) htot
      omega
    | succ m => exact Nat.succ_pos m
  have hstrict : 3 * B.length * (stakes.sum - 1) < 3 * B.length * stakes.sum :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have h4 : 2 * k * stakes.sum < 3 * B.length * stakes.sum := Nat.lt_of_le_of_lt h3 hstrict
  exact Nat.lt_of_mul_lt_mul_right h4

/-! ### Failover primary-exclusion and `≤ 2` turn honest leader reachability -/

private theorem activeCount_eq_range (stakes : List Nat) :
    activeCount stakes = ((List.range stakes.length).filter fun i => decide (0 < stakes.getD i 0)).length := by
  induction stakes with
  | nil => rfl
  | cons x xs ih =>
    unfold activeCount at ih ⊢
    rw [List.filter_cons, List.length_cons, List.range_succ_eq_map, List.filter_cons]
    simp only [List.getD_cons_zero]
    have hf : ((List.map Nat.succ (List.range xs.length)).filter fun i => decide (0 < (x :: xs).getD i 0)).length =
        ((List.range xs.length).filter fun i => decide (0 < xs.getD i 0)).length := by
      rw [List.filter_map, List.length_map]
      rfl
    cases hx : decide (0 < x)
    · simp only [Bool.false_eq_true, ↓reduceIte, hf, ih]
    · simp only [↓reduceIte, List.length_cons, hf, ih]

private theorem getLast?_of_ne_nil {α : Type} : ∀ {l : List α}, l ≠ [] → ∃ x, l.getLast? = some x
  | [], h => absurd rfl h
  | [x], _ => ⟨x, rfl⟩
  | _ :: y :: ys, _ => by
    obtain ⟨x, hx⟩ := getLast?_of_ne_nil (l := y :: ys) (List.cons_ne_nil y ys)
    exact ⟨x, hx⟩

private theorem swrrFailover_mem_active {stakes : List Nat} (htot : 0 < stakes.sum) {tieOffset primary : Nat} :
    ∀ guard rem scratch fb,
      (fb < stakes.length ∧ 0 < stakes.getD fb 0) →
      let res := swrrFailover stakes tieOffset primary guard rem scratch fb
      res < stakes.length ∧ 0 < stakes.getD res 0
  | 0, _, _, _, h => h
  | _ + 1, 0, _, _, h => h
  | g + 1, r + 1, scratch, fb, h => by
    simp only [swrrFailover]
    obtain ⟨w, hpick, hw, hwpos, _⟩ := swrrPick_spec htot scratch tieOffset
    have hst : (swrrStep stakes scratch tieOffset).2 = some w := by
      unfold swrrStep
      have hgt : ¬ ((stakes.sum : Int) ≤ 0) := by omega
      simp only [hgt, ↓reduceIte, hpick]
    rw [hst]
    by_cases hp : w = primary
    · simp only [hp, ne_eq, not_true_eq_false, ↓reduceIte]
      exact swrrFailover_mem_active htot g (r + 1) _ fb h
    · simp only [hp, ne_eq, not_false_eq_true, ↓reduceIte]
      exact swrrFailover_mem_active htot g r _ w ⟨hw, hwpos⟩

/-- **`smoothWeightedLeader` always selects an active seat when `stakes.sum > 0`, and `view = 1` is strictly
distinct from `view = 0` whenever at least two active seats exist.** -/
theorem smoothWeightedLeader_view0_and_view1_distinct {stakes : List Nat}
    (htot : 0 < stakes.sum) (hact : 2 ≤ activeCount stakes) (logSeq : Nat) :
    ∃ p₀ p₁,
      smoothWeightedLeader stakes logSeq 0 = some p₀ ∧
      smoothWeightedLeader stakes logSeq 1 = some p₁ ∧
      p₀ < stakes.length ∧ 0 < stakes.getD p₀ 0 ∧
      p₁ < stakes.length ∧ 0 < stakes.getD p₁ 0 ∧
      p₀ ≠ p₁ := by
  have hactPos : activeCount stakes ≠ 0 := by omega
  have htotNe : stakes.sum ≠ 0 := by omega
  have hnotLe : ¬ activeCount stakes ≤ 1 := by omega
  let winIdx := logSeq / swrrWindowSteps
  let target := logSeq % swrrWindowSteps
  let tieOffset := winIdx % (max stakes.length 1)
  have inv := swrr_credit_invariant htot tieOffset (target + 1)
  generalize hrun : swrrRun stakes tieOffset (target + 1) (fun _ => 0) = res at inv
  obtain ⟨cur, picks⟩ := res
  obtain ⟨hlen, hmem, _, _, _⟩ := inv
  have hne : picks ≠ [] := fun e => by rw [e] at hlen; simp at hlen
  obtain ⟨p₀, hp₀⟩ := getLast?_of_ne_nil hne
  have hp₀mem : p₀ ∈ picks := List.mem_of_getLast? hp₀
  obtain ⟨hp₀lt, hp₀pos⟩ := hmem p₀ hp₀mem
  have hv0 : smoothWeightedLeader stakes logSeq 0 = some p₀ := by
    unfold smoothWeightedLeader
    simp only [htotNe, hactPos, or_self, ↓reduceIte]
    rw [show swrrRun stakes tieOffset (target + 1) (fun _ => 0) = (cur, picks) from hrun]
    simp [hp₀]
  let fb := swrrFailover stakes tieOffset p₀ (1 * max stakes.length 2 + 64) 1 cur p₀
  by_cases hfb : fb ≠ p₀
  · have hfb_act := swrrFailover_mem_active htot (tieOffset := tieOffset) (primary := p₀) (1 * max stakes.length 2 + 64) 1 cur p₀ ⟨hp₀lt, hp₀pos⟩
    have hv1 : smoothWeightedLeader stakes logSeq 1 = some fb := by
      unfold smoothWeightedLeader
      simp only [htotNe, hactPos, or_self, ↓reduceIte]
      rw [show swrrRun stakes tieOffset (target + 1) (fun _ => 0) = (cur, picks) from hrun]
      simp only [hp₀, Nat.one_ne_zero, hnotLe, or_self, ↓reduceIte]
      exact ite_eq_left hfb
    exact ⟨p₀, fb, hv0, hv1, hp₀lt, hp₀pos, hfb_act.1, hfb_act.2, fun e => hfb e.symm⟩
  · let others := (List.range stakes.length).filter fun i => decide (0 < stakes.getD i 0 ∧ i ≠ p₀)
    have hothers_pos : 0 < others.length := by
      have ha := activeCount_eq_range stakes
      have hsplit : ∀ (l : List Nat),
          (l.filter fun i => decide (0 < stakes.getD i 0)).length ≤
          (l.filter fun i => decide (0 < stakes.getD i 0 ∧ i ≠ p₀)).length +
          (l.filter fun i => decide (i = p₀)).length := fun l => by
        induction l with
        | nil => exact Nat.le_refl _
        | cons x xs ih =>
          rw [List.filter_cons, List.filter_cons, List.filter_cons]
          have heq : decide (0 < stakes.getD x 0 ∧ x ≠ p₀) = (decide (0 < stakes.getD x 0) && !decide (x = p₀)) := by
            by_cases b : x = p₀ <;> simp [b]
          rw [heq]
          cases h1 : decide (0 < stakes.getD x 0) <;> cases h2 : decide (x = p₀) <;>
            simp only [Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
              List.length_cons] <;> omega
      have hone : ((List.range stakes.length).filter fun i => decide (i = p₀)).length ≤ 1 := by
        have hnd : (List.range stakes.length).Nodup := List.nodup_range
        have : ∀ (l : List Nat), l.Nodup → (l.filter fun i => decide (i = p₀)).length ≤ 1 := fun l => by
          induction l with
          | nil => intro _; exact Nat.zero_le _
          | cons x xs ih =>
            intro nd
            rw [List.nodup_cons] at nd
            rw [List.filter_cons]
            by_cases e : x = p₀
            · subst e
              have hnil : xs.filter (fun i => decide (i = x)) = [] :=
                List.filter_eq_nil_iff.mpr fun y hy => by simp only [decide_eq_true_eq]; exact fun q => nd.1 (q ▸ hy)
              simp [hnil]
            · simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ih nd.2
        exact this _ hnd
      have hs := hsplit (List.range stakes.length)
      dsimp only [others]
      omega
    have hmod : (1 - 1) % others.length < others.length := Nat.mod_lt _ hothers_pos
    let p₁ := others[(1 - 1) % others.length]
    have hp₁mem : p₁ ∈ others := List.getElem_mem hmod
    have hp₁spec := List.mem_filter.mp hp₁mem
    have hp₁lt : p₁ < stakes.length := List.mem_range.mp hp₁spec.1
    have hp₁and : 0 < stakes.getD p₁ 0 ∧ p₁ ≠ p₀ := of_decide_eq_true hp₁spec.2
    have hv1 : smoothWeightedLeader stakes logSeq 1 = some p₁ := by
      unfold smoothWeightedLeader
      simp only [htotNe, hactPos, or_self, ↓reduceIte]
      rw [show swrrRun stakes tieOffset (target + 1) (fun _ => 0) = (cur, picks) from hrun]
      simp only [hp₀, Nat.one_ne_zero, hnotLe, or_self, ↓reduceIte]
      rw [ite_eq_right hfb, List.getElem?_eq_getElem hmod]
    exact ⟨p₀, p₁, hv0, hv1, hp₀lt, hp₀pos, hp₁lt, hp₁and.1, fun e => hp₁and.2 e.symm⟩

/-- **With at most one offline/faulty active producer (e.g. `4`- or `5`-equal-stake tables under `< 1/3`
faulty stake), `smoothWeightedLeader` reaches an honest proposer within `≤ 2` turns (`view ≤ 1`).** -/
theorem smoothWeightedLeader_single_fault_within_two_turns {stakes : List Nat}
    (htot : 0 < stakes.sum) (hact : 2 ≤ activeCount stakes)
    {off : Nat → Bool}
    (oneFault : ∀ i j, i < stakes.length → j < stakes.length →
      0 < stakes.getD i 0 → 0 < stakes.getD j 0 → off i = true → off j = true → i = j)
    (logSeq : Nat) :
    ∃ v, v ≤ 1 ∧ ∃ p, smoothWeightedLeader stakes logSeq v = some p ∧ off p = false := by
  obtain ⟨p₀, p₁, hv0, hv1, h0lt, h0pos, h1lt, h1pos, hne⟩ :=
    smoothWeightedLeader_view0_and_view1_distinct htot hact logSeq
  cases ho0 : off p₀ with
  | false => exact ⟨0, Nat.zero_le 1, p₀, hv0, ho0⟩
  | true =>
    cases ho1 : off p₁ with
    | false => exact ⟨1, Nat.le_refl 1, p₁, hv1, ho1⟩
    | true => exact absurd (oneFault p₀ p₁ h0lt h1lt h0pos h1pos ho0 ho1) hne

/-- **General stake-prefix pigeonhole:** For any stake table `T` with `T.Third off`, any list of voters
`vs` whose combined stake in `T` strictly exceeds `T.total / 3` contains an honest voter. -/
theorem distinct_views_hit_honest {ι : Type} [DecidableEq ι] {T : Table ι} {off : ι → Bool}
    (third : T.Third off) {vs : List ι}
    (big : T.total < 3 * T.signed (fun i => decide (i ∈ vs))) :
    ∃ v ∈ vs, off v = false := by
  have hsplit := weight_split T.stake T.voters (fun i => decide (i ∈ vs)) off
  have hpos : 0 < weight T.stake T.voters (fun i => decide (i ∈ vs) && !off i) := by
    unfold Table.Third Table.signed at third
    unfold Table.signed at big
    omega
  obtain ⟨v, _, hv⟩ := exists_of_weight_pos hpos
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv
  exact ⟨v, hv.1, hv.2⟩

/-- Exhaustive checker: for every faulty subset `mask` of `< 1/3` total stake and every `seq < period`,
`smoothWeightedLeader` reaches an honest proposer within `view ≤ maxView`. -/
def checkAllMasksHonestWithin (stakes : List Nat) (period maxView : Nat) : Bool :=
  let total := stakes.sum
  let n := stakes.length
  (List.range (2 ^ n)).all fun mask =>
    let off (i : Nat) : Bool := decide ((mask / (2 ^ i)) % 2 = 1)
    let faulty := ((List.range n).filter off).map (fun i => stakes.getD i 0) |>.sum
    if 3 * faulty < total then
      (List.range period).all fun seq =>
        (List.range (maxView + 1)).any fun v =>
          match smoothWeightedLeader stakes seq v with
          | some p => !off p
          | none => false
    else true

/-- **Verified honest-proposer bounds on the workshop stake tables (`anchor::smooth_weighted_leader`).**
* `4`-equal (`[1,1,1,1]`) and `5`-equal (`[1,1,1,1,1]`): honest within `view ≤ 1` (`≤ 2` turns).
* `5`-unequal `STAKES` (`[8,5,4,2,1]`, proportional to `[400,250,200,100,50]`), `5`-public (`[6,5,4,3,2]`,
  proportional to `[30,25,20,15,10]`), and `7`-equal (`[1,1,1,1,1,1,1]`): honest within `view ≤ 2`
  (`≤ 2` failovers) across every `< 1/3` faulty subset and every position in the cycle. -/
theorem workshop_stakes_honest_bounds :
    checkAllMasksHonestWithin [1, 1, 1, 1] 4 1 = true ∧
    checkAllMasksHonestWithin [1, 1, 1, 1, 1] 5 1 = true ∧
    checkAllMasksHonestWithin [8, 5, 4, 2, 1] 20 2 = true ∧
    checkAllMasksHonestWithin [6, 5, 4, 3, 2] 20 2 = true ∧
    checkAllMasksHonestWithin [1, 1, 1, 1, 1, 1, 1] 7 2 = true := by
  decide +kernel

/-! ### On-demand fast-gear emission, zero idle blocks, and single-round certification -/

/-- A Gear 1 fast proposal emitted on demand for `(seq, view, slot)` by `proposer`. -/
structure FastProposal (α : Type) where
  seq : Nat
  view : Nat
  slot : Nat
  proposer : Nat
  payload : α
  deriving DecidableEq, Repr

/-- Demand-gated Gear 1 block proposal: emits `none` when pending work `demand` is `false`, and otherwise
proposes for the scheduled `smoothWeightedLeader` at `(seq, view)`. -/
def fastPropose {α : Type} (demand : Bool) (stakes : List Nat) (seq view slot : Nat) (payload : α) :
    Option (FastProposal α) :=
  if demand then
    (smoothWeightedLeader stakes seq view).map fun p => ⟨seq, view, slot, p, payload⟩
  else none

/-- All Gear 1 blocks produced across a sequence of ticks `(demand, seq, view, slot, payload)`. -/
def fastBlocksOnTrace {α : Type} (stakes : List Nat) (ticks : List (Bool × Nat × Nat × Nat × α)) :
    List (FastProposal α) :=
  ticks.filterMap fun ⟨demand, seq, view, slot, payload⟩ => fastPropose demand stakes seq view slot payload

/-- **Zero idle blocks.** Whenever pending demand is empty across any trace of ticks, Gear 1 emits `0` blocks. -/
theorem idle_produces_zero_blocks {α : Type} (stakes : List Nat)
    (ticks : List (Bool × Nat × Nat × Nat × α)) (idle : ∀ t ∈ ticks, t.1 = false) :
    (fastBlocksOnTrace stakes ticks).length = 0 := by
  induction ticks with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨d, seq, view, slot, payload⟩ := t
    have hd : d = false := idle _ (List.mem_cons_self ..)
    subst hd
    simp only [fastBlocksOnTrace, List.filterMap_cons, fastPropose, Bool.false_eq_true, ↓reduceIte]
    exact ih fun x hx => idle x (List.mem_cons_of_mem _ hx)

/-- **Single-round Gear 1 lock and certification.**
Given a locked checkpoint statement `h`, prior votes `V₀` with no polka yet (e.g. after `v` failed/offline
views), a fresh round `r` (`∀ r' ≥ r`, `V₀` is empty), an honest responsive proposer's Gear 1 block `b`, and
responsive honest stakers holding `> 2/3` raw stake (`T.Quorum (fun i => responsive i && !off i)`):
extending `V₀` in round `r` preserves `Follows T off V`, locks `b :: h.headD []` in round `r`, and certifies
the next statement `(b :: h.headD []) :: h` immediately in that single round without any VRF draw. -/
theorem fast_round_locks_and_certifies {ι α : Type} [DecidableEq α]
    {T : Table ι} {off responsive : ι → Bool}
    (q : T.Quorum (fun i => responsive i && !off i))
    {V₀ : Votes ι (List (TaggedBlock α))} {r : Nat}
    (hV₀ : Finality.Follows T off V₀)
    (fresh : ∀ r' i w, r ≤ r' → V₀.prevote r' i w = false ∧ V₀.precommit r' i w = false)
    (noPolka : ∀ r' w, ¬ Polka T V₀ r' w)
    (h : Statement (TaggedBlock α)) (v : Nat) (payload : α) :
    let blk : TaggedBlock α := ⟨.fast v, payload⟩
    let chain' : List (TaggedBlock α) := blk :: h.headD []
    ∃ (V : Votes ι (List (TaggedBlock α))) (N : Net ι (TaggedBlock α)),
      N.table h = T ∧
      (∀ r' i w, r' < r → V.prevote r' i w = V₀.prevote r' i w ∧ V.precommit r' i w = V₀.precommit r' i w) ∧
      Finality.Follows T off V ∧
      Locked T V r chain' ∧
      Next N (fun _ => V) h (spanOn h (h.headD []) [blk]) ∧
      N.Certified (spanOn h (h.headD []) [blk]) := by
  intro blk chain'
  let vote : Nat → ι → List (TaggedBlock α) → Bool :=
    fun r' i w => decide (r' = r) && decide (w = chain') && (responsive i && !off i)
  have vote_iff : ∀ r' i w, vote r' i w = true ↔ (r' = r ∧ w = chain') ∧ responsive i = true ∧ off i = false :=
    fun r' i w => by simp only [vote, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  have old_pv : ∀ {r' i w}, V₀.prevote r' i w = true → r' < r := fun h =>
    Nat.lt_of_not_le fun c => by rw [(fresh _ _ _ c).1] at h; exact absurd h (by decide)
  let V : Votes ι (List (TaggedBlock α)) :=
    ⟨fun r' i w => V₀.prevote r' i w || vote r' i w,
     fun r' i w => V₀.precommit r' i w || vote r' i w⟩
  have hpolka : Polka T V r chain' := by
    have m : T.signed (fun i => responsive i && !off i) ≤ T.signed (fun i => V.prevote r i chain') :=
      weight_mono _ fun i _ hi => by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
        simp only [V, Bool.or_eq_true]
        exact .inr ((vote_iff r i chain').mpr ⟨⟨rfl, rfl⟩, hi.1, hi.2⟩)
    unfold Polka Table.Quorum
    unfold Table.Quorum at q
    omega
  have hlock : Locked T V r chain' := by
    have m : T.signed (fun i => responsive i && !off i) ≤ T.signed (fun i => V.precommit r i chain') :=
      weight_mono _ fun i _ hi => by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
        simp only [V, Bool.or_eq_true]
        exact .inr ((vote_iff r i chain').mpr ⟨⟨rfl, rfl⟩, hi.1, hi.2⟩)
    unfold Locked Table.Quorum
    unfold Table.Quorum at q
    omega
  have hF : Finality.Follows T off V := by
    refine ⟨fun i r' w₁ w₂ oi h₁ h₂ => ?_, fun i r' w oi h₁ => ?_, fun i r₁ r₂ w₁ w₂ oi lt h₁ h₂ _ => ?_⟩
    · simp only [V, Bool.or_eq_true] at h₁ h₂
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · exact hV₀.prevote_once i r' w₁ w₂ oi h₁ h₂
      · have := old_pv h₁; have := (vote_iff _ _ _).mp h₂; omega
      · have := old_pv h₂; have := (vote_iff _ _ _).mp h₁; omega
      · rw [((vote_iff _ _ _).mp h₁).1.2, ((vote_iff _ _ _).mp h₂).1.2]
    · simp only [V, Bool.or_eq_true] at h₁
      rcases h₁ with h₁ | h₁
      · exact absurd (hV₀.precommit_polka i r' w oi h₁) (noPolka r' w)
      · obtain ⟨⟨rfl, rfl⟩, _⟩ := (vote_iff _ _ _).mp h₁
        exact hpolka
    · simp only [V, Bool.or_eq_true] at h₁ h₂
      rcases h₁ with h₁ | h₁
      · exact absurd (hV₀.precommit_polka i r₁ w₁ oi h₁) (noPolka r₁ w₁)
      · have e₁ := ((vote_iff _ _ _).mp h₁).1.1
        rcases h₂ with h₂ | h₂
        · have := old_pv h₂; omega
        · have := ((vote_iff _ _ _).mp h₂).1.1; omega
  let N : Net ι (TaggedBlock α) :=
    ⟨fun _ => T, fun i s => (responsive i && !off i) = true ∧ s = spanOn h (h.headD []) [blk]⟩
  refine ⟨V, N, rfl, fun r' i w lt => ?_, hF, hlock, ⟨[blk], r, List.cons_ne_nil _ _, hlock, rfl⟩,
    ⟨fun i => responsive i && !off i, fun i _ hs => ⟨hs, rfl⟩, q⟩⟩
  have z : vote r' i w = false := Bool.eq_false_iff.mpr fun hv => by have := (vote_iff _ _ _).mp hv; omega
  simp only [V, z, Bool.or_false, and_self]

/-- **Sub-second on-demand progress and zero idle blocks (`fast_gear_demand_progress_and_zero_idle`).**
1. When pending work is empty across any trace of ticks, Gear 1 produces `0` blocks.
2. When pending work is non-empty, `stakes.sum > 0`, `2 ≤ activeCount stakes`, at most `1` active
   producer is offline/faulty, and responsive honest stakers hold `> 2/3` raw stake within `fastTimeout`,
   `smoothWeightedLeader` reaches an honest proposer within `≤ 2` turns (`v ≤ 1`, latency `≤ 2 * fastTimeout`)
   and locks + certifies the Gear 1 block in round `baseRound + v` with `0` VRF draws. -/
theorem fast_gear_demand_progress_and_zero_idle {ι α : Type} [DecidableEq α]
    {stakes : List Nat} (htot : 0 < stakes.sum) (hact : 2 ≤ activeCount stakes)
    {offLeader : Nat → Bool}
    (oneFault : ∀ i j, i < stakes.length → j < stakes.length →
      0 < stakes.getD i 0 → 0 < stakes.getD j 0 → offLeader i = true → offLeader j = true → i = j)
    {T : Table ι} {off responsive : ι → Bool}
    (q : T.Quorum (fun i => responsive i && !off i))
    {V₀ : Votes ι (List (TaggedBlock α))} {baseRound fastTimeout : Nat}
    (hV₀ : Finality.Follows T off V₀)
    (fresh : ∀ r' i w, baseRound ≤ r' → V₀.prevote r' i w = false ∧ V₀.precommit r' i w = false)
    (noPolka : ∀ r' w, ¬ Polka T V₀ r' w)
    (h : Statement (TaggedBlock α)) (seq slot : Nat) (payload : α)
    (idleTicks : List (Bool × Nat × Nat × Nat × α)) (allIdle : ∀ t ∈ idleTicks, t.1 = false) :
    (fastBlocksOnTrace stakes idleTicks).length = 0 ∧
    ∃ v p, v ≤ 1 ∧
      fastPropose true stakes seq v (slot + v) payload = some ⟨seq, v, slot + v, p, payload⟩ ∧
      offLeader p = false ∧
      (v + 1) * fastTimeout ≤ 2 * fastTimeout ∧
      ∃ (V : Votes ι (List (TaggedBlock α))) (N : Net ι (TaggedBlock α)),
        Finality.Follows T off V ∧
        Locked T V (baseRound + v) (⟨.fast v, payload⟩ :: h.headD []) ∧
        N.Certified (spanOn h (h.headD []) [⟨.fast v, payload⟩]) := by
  refine ⟨idle_produces_zero_blocks stakes idleTicks allIdle, ?_⟩
  obtain ⟨v, hv, p, hlead, hhon⟩ :=
    smoothWeightedLeader_single_fault_within_two_turns htot hact oneFault seq
  obtain ⟨V, N, _, _, hF, hL, _, hC⟩ :=
    fast_round_locks_and_certifies q hV₀
      (r := baseRound + v) (fun r' i w hr => fresh r' i w (by omega)) noPolka h v payload
  refine ⟨v, p, hv, ?_, hhon, Nat.mul_le_mul_right fastTimeout (by omega), V, N, hF, hL, hC⟩
  simp only [fastPropose, ↓reduceIte, hlead, Option.map_some]

/-! ## 3. Outage fallback preservation (`fallback_gear_preserves_certified_growth`) -/

/-- Default Gear 1 stall threshold in ledger slots before Gear 2 Samasika VRF fallback draws begin
(matching `solana-squared-node`'s `12` ledger slots of uncertified demand). -/
def defaultStallSlots : Nat := 12

/-- **Outage fallback preservation (`fallback_gear_preserves_certified_growth`).**
When certification stalls for `stallSlots > 0` ledger slots above the highest locked/certified checkpoint
`cert = h.headD []` (whether `cert` was locked by Gear 1 or Gear 2), Gear 2 activates at
`from_ = label Block.slot cert + stallSlots`:
1. Every Gear 2 block built on the rules strictly extends `cert` and keeps every earlier locked/certified
   block `x ∈ h` (`CertifiedRun.has`, `keeps_every_lock`).
2. `ssqParams` with `f = 1/40` continues to satisfy `Theorem2Premises` (both `2/3` honest half-awake and
   `3/5` honest all-awake), and Gear 2 satisfies `CertifiedRun.theorem2_ssq_shown` (`Run.Sound`: common
   prefix, existential chain quality, chain growth, and chain quality above `cert`).
3. When a quorum returns at slot `since` after the outage, any lock it forms preserves every settled Gear 2
   pivot block `P` (`CertifiedGrowth.lock_keeps_what_grew`), regardless of any votes cast before or during
   the outage by `gone` stakers. -/
theorem fallback_gear_preserves_certified_growth
    {ι : Type} {H : Comp} {Q : Asked} {name : List Block → Dg} {seed stakes : Dg}
    {W : Wins} {upto stallSlots start since : Nat}
    {certFn : Nat → List Block → List Block → ForkCert}
    (R : CertifiedRun Block.slot W designDelay upto (betterShown ssqParams H name seed stakes certFn))
    (stallPos : 0 < stallSlots) (hfrom : R.from_ = label Block.slot R.cert + stallSlots)
    (D : Drawn ssqParams name R.cert R.after) (S : Records ssqParams H Q name seed stakes R.cert certFn R.after)
    (late : label Block.slot R.cert ≤ start) (soon : start ≤ label Block.slot R.cert + 49152)
    (ps : Pivots (W.after (label Block.slot R.cert) R.from_) designDelay 22118 start upto)
    (fl : ForkFloor ssqParams (W.after (label Block.slot R.cert) R.from_) designDelay 22118 start upto)
    {N : Net ι Block} {Vs : Statement Block → Votes ι (List Block)} {h : Statement Block}
    (lh : LockedAhead N Vs h) (hcert : h.headD [] = R.cert)
    {Tb : Table ι} {off gone : ι → Bool} {V : Votes ι (List Block)} {holds : ι → Nat → List Block → Prop}
    (hV : Finality.Follows Tb off V) (ho : Tb.Third off)
    (few : Tb.TwoThirds (fun i => off i || gone i))
    (hh : HoldsViable (R.after.tree (R.rule_shown D S ps (ssq_fits_shown late soon) fl))
      (fun i => off i || gone i) holds since)
    (hp : PrevotesHeld holds Tb (fun i => off i || gone i) V since upto)
    {r : Nat} {v : List Block} (lk : Locked Tb V r v)
    {s : Nat} (p : Pivot (W.after (label Block.slot R.cert) R.from_) designDelay s)
    (hs : s + designDelay ≤ since) {n₂ : Nat} {t₂ : List Block}
    (v₂ : (R.after.tree (R.rule_shown D S ps (ssq_fits_shown late soon) fl)).Viable n₂ t₂)
    (h₂ : s + designDelay ≤ n₂) (u₂ : n₂ ≤ upto) :
    (label Block.slot R.cert < R.from_ ∧
      (∀ {l : List Block}, R.ruled l = true → R.from_ ≤ label Block.slot l → R.cert <:+ l) ∧
      (∀ evs, ∀ x ∈ h, x <:+ tipHaving (betterShown ssqParams H name seed stakes certFn) R.cert evs)) ∧
    (Theorem2Premises ssqParams activeSlots (2 / 3) (1 / 2) (1 / 9) (1 / 9) designDelay 22118 147456 34560 ∧
      Theorem2Premises ssqParams activeSlots (3 / 5) 1 (1 / 18) (1 / 9) designDelay 22118 147456 34560 ∧
      R.after.Sound (R.rule_shown D S ps (ssq_fits_shown late soon) fl) 22118 start) ∧
    (∃ P, (R.after.tree (R.rule_shown D S ps (ssq_fits_shown late soon) fl)).ruled P = true ∧
      label Block.slot P = s ∧ P <:+ t₂ ∧ (P <:+ v ∨ v <:+ P)) := by
  refine ⟨⟨by omega, fun r' f => R.has r' f,
      fun evs x hx => keeps_every_lock lh _ evs (hcert ▸ List.suffix_refl _) x hx⟩,
    ⟨premises_two_thirds, premises_three_fifths, R.theorem2_ssq_shown D S late soon ps fl⟩,
    lock_keeps_what_grew hV ho few hh hp lk p hs v₂ h₂ u₂⟩

/-- **Executable witness of `fast_gear_demand_progress_and_zero_idle` on `toyTable`.**
With staker `3` offline/faulty (`toyOff`), idle ticks produce `0` blocks; when demand arrives,
`smoothWeightedLeader [1,1,1,1]` picks an honest proposer in `≤ 2` turns (`view ≤ 1`), locks, and certifies
the Gear 1 block in one round with `0` VRF draws. -/
theorem witness_fast_gear_on_toyTable :
    let idleTicks : List (Bool × Nat × Nat × Nat × Nat) := [(false, 0, 0, 1, 7), (false, 0, 0, 2, 8)]
    (fastBlocksOnTrace [1, 1, 1, 1] idleTicks).length = 0 ∧
    ∃ v p, v ≤ 1 ∧
      fastPropose true [1, 1, 1, 1] 0 v (1 + v) 7 = some ⟨0, v, 1 + v, p, 7⟩ ∧
      toyOff p = false ∧
      ∃ (V : Votes Nat (List (TaggedBlock Nat))) (N : Net Nat (TaggedBlock Nat)),
        Finality.Follows toyTable toyOff V ∧
        Locked toyTable V (1 + v) [⟨.fast v, 7⟩] ∧
        N.Certified [[⟨.fast v, 7⟩]] := by
  have h := fast_gear_demand_progress_and_zero_idle (α := Nat)
    (stakes := [1, 1, 1, 1]) (by decide) (by decide)
    (offLeader := toyOff) (fun i j hi hj _ _ h1 h2 => by
      simp only [toyOff, decide_eq_true_eq] at h1 h2; omega)
    (T := toyTable) (off := toyOff) (responsive := fun i => decide (i < 3))
    (by decide)
    (V₀ := ⟨fun _ _ _ => false, fun _ _ _ => false⟩) (baseRound := 1) (fastTimeout := 1200)
    ⟨(fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ _ h => by cases h)⟩
    (fun _ _ _ _ => ⟨rfl, rfl⟩)
    (fun _ _ pk => by simp [Polka, Table.Quorum, Table.signed, toyTable, weight] at pk)
    [] 0 1 7 [(false, 0, 0, 1, 7), (false, 0, 0, 2, 8)]
    (fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht
      · rfl
      · rw [List.mem_singleton.mp ht])
  obtain ⟨hidle, v, p, hv, hprop, hhon, _, V, N, hF, hL, hC⟩ := h
  exact ⟨hidle, v, p, hv, hprop, hhon, V, N, hF, hL, hC⟩

/-! ## 4. Stake-weighted WISH view synchronization (`2Δ` sync / `3Δ` full core status) and withheld-lock precedence -/

/-- Public 5-producer stake table `[30, 25, 20, 15, 10]` (total `100`, quorum `≥ 67`, third `≤ 33`). -/
def publicFiveTable : Table Nat :=
  ⟨[0, 1, 2, 3, 4], fun i => [30, 25, 20, 15, 10].getD i 0, 100, by decide, by decide⟩

/-- **Stake-weighted WISH view synchronization (`wish_quorum_entry_synchronizes`).**
Under Bravo-Chockler-Gotsman's WISH synchronizer weighted by stake (`> 1/3` stake echo + `> 2/3` stake enter),
whenever at most `1/3` stake is off-rule (`T.Third off`), the honest core holds `> 2/3` stake (`T.Quorum core`),
and the first honest core entry into view `r` occurs at time `t₁` (witnessing `T.Quorum (wished t₁)`):
1. Strictly more than `1/3` of total stake is honest and already wished `≥ r` by `t₁`.
2. Within `Δ` (by `t₁ + Δ`), every core member echoes, giving `> 2/3` honest stake wishing `≥ r`.
3. Within `2Δ` (by `t₁ + 2 * Δ`), the entire `> 2/3` honest core enters view `r`.
4. Within `3Δ` (by `t₁ + 3 * Δ`), every leader (even one that entered at `t₁`) receives all honest core statuses. -/
theorem wish_quorum_entry_synchronizes {ι : Type} {T : Table ι} {off core : ι → Bool}
    (hThird : T.Third off)
    (hCoreHonest : ∀ i ∈ T.voters, core i = true → off i = false)
    (hCoreQuorum : T.Quorum core)
    {Δ t₁ : Nat}
    {wished entered statusSent : Nat → ι → Bool}
    {statusDelivered : Nat → ι → ι → Bool}
    (hFirstEntry : T.Quorum (wished t₁))
    (hEchoRule : ∀ t, T.total < 3 * T.signed (fun i => wished t i && !off i) →
      ∀ j ∈ T.voters, core j = true → wished (t + Δ) j = true)
    (hEnterRule : ∀ t, T.Quorum (fun i => wished t i && !off i) →
      ∀ j ∈ T.voters, core j = true → entered (t + Δ) j = true)
    (hSendStatus : ∀ t j, j ∈ T.voters → core j = true → entered t j = true →
      statusSent t j = true)
    (hDeliverStatus : ∀ t j leader, j ∈ T.voters → core j = true → statusSent t j = true →
      statusDelivered (t + Δ) leader j = true) :
    T.total < 3 * T.signed (fun i => wished t₁ i && !off i) ∧
    T.Quorum (fun i => wished (t₁ + Δ) i && !off i) ∧
    (∀ j ∈ T.voters, core j = true → entered (t₁ + 2 * Δ) j = true) ∧
    (∀ leader, ∀ j ∈ T.voters, core j = true → statusDelivered (t₁ + 3 * Δ) leader j = true) := by
  have hHonestThird : T.total < 3 * T.signed (fun i => wished t₁ i && !off i) := by
    have hSplit := weight_split T.stake T.voters (wished t₁) off
    unfold Table.Third Table.signed at hThird
    unfold Table.Quorum Table.signed at hFirstEntry
    unfold Table.signed
    omega
  have hCoreWished : ∀ j ∈ T.voters, core j = true → wished (t₁ + Δ) j = true :=
    hEchoRule t₁ hHonestThird
  have hQuorumHonestWished : T.Quorum (fun i => wished (t₁ + Δ) i && !off i) := by
    have hMono : T.signed core ≤ T.signed (fun i => wished (t₁ + Δ) i && !off i) :=
      weight_mono _ fun j hj hc => by
        simp only [Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨hCoreWished j hj hc, hCoreHonest j hj hc⟩
    unfold Table.Quorum at hCoreQuorum ⊢
    omega
  have hCoreEntered : ∀ j ∈ T.voters, core j = true → entered (t₁ + 2 * Δ) j = true := by
    rw [show t₁ + 2 * Δ = (t₁ + Δ) + Δ by omega]
    exact hEnterRule (t₁ + Δ) hQuorumHonestWished
  have hCoreStatuses : ∀ leader, ∀ j ∈ T.voters, core j = true → statusDelivered (t₁ + 3 * Δ) leader j = true := by
    intro leader j hj hc
    rw [show t₁ + 3 * Δ = (t₁ + 2 * Δ) + Δ by omega]
    exact hDeliverStatus (t₁ + 2 * Δ) j leader hj hc (hSendStatus (t₁ + 2 * Δ) j hj hc (hCoreEntered j hj hc))
  exact ⟨hHonestThird, hQuorumHonestWished, hCoreEntered, hCoreStatuses⟩

/-- **Full-core `3Δ` status coverage covers any hidden `> 2/3` lock (`full_core_status_covers_hidden_lock`).**
When the leader waits `3Δ` to collect all honest core statuses (`∀ i ∈ T.voters, core i = true → reported i = true`)
instead of stopping at the first `> 2/3` quorum (such as `25 + 20 + 15 + 10 = 70%`), ANY prior `> 2/3`-stake
precommit lock `Locked T V r₀ v`:
1. Intersects the reported statuses in strictly more than `1/3` total honest stake;
2. Includes at least one honest precommitter `i` with `reported i = true` carrying a verified `Polka T V r₀ v`;
3. Ensures every polka at round `r' ≥ r₀` (and hence the highest reported verified polka) is for `v`. -/
theorem full_core_status_covers_hidden_lock {ι β : Type} {T : Table ι} {off core reported : ι → Bool}
    (hThird : T.Third off)
    (hCoreHonest : ∀ i ∈ T.voters, core i = true → off i = false)
    (hCoreQuorum : T.Quorum core)
    (hFullCore : ∀ i ∈ T.voters, core i = true → reported i = true)
    {V : Votes ι β} (hV : Finality.Follows T off V) {r₀ : Nat} {v : β}
    (hLock : Locked T V r₀ v) :
    T.total < 3 * T.signed (fun i => reported i && V.precommit r₀ i v && !off i) ∧
    (∃ i ∈ T.voters, reported i = true ∧ off i = false ∧ V.precommit r₀ i v = true ∧ Polka T V r₀ v) ∧
    (∀ r' w, r₀ ≤ r' → Polka T V r' w → w = v) := by
  have hShare : T.total < 3 * T.signed (fun i => core i && V.precommit r₀ i v) :=
    T.quorums_share hCoreQuorum hLock
  have hMono : T.signed (fun i => core i && V.precommit r₀ i v) ≤
      T.signed (fun i => reported i && V.precommit r₀ i v && !off i) :=
    weight_mono _ fun i hi h => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      exact ⟨⟨hFullCore i hi h.1, h.2⟩, hCoreHonest i hi h.1⟩
  have hGtThird : T.total < 3 * T.signed (fun i => reported i && V.precommit r₀ i v && !off i) := by omega
  have hPos : 0 < weight T.stake T.voters (fun i => reported i && V.precommit r₀ i v && !off i) := by
    unfold Table.signed at hGtThird
    omega
  obtain ⟨i, hi, his⟩ := exists_of_weight_pos hPos
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at his
  have hPolka : Polka T V r₀ v := hV.precommit_polka i r₀ v his.2 his.1.2
  exact ⟨hGtThird, ⟨i, hi, his.1.1, his.2, his.1.2, hPolka⟩,
    fun r' w hr' hpk => (polka_after_lock hV hThird hLock r' w hr' hpk).symm⟩

/-- **Full-core `3Δ` status coverage covers even a single honest core precommitter.**
Even before a full lock forms, collecting all honest core statuses guarantees that if any honest core member `j`
holds a precommit at round `r₀` for `v`, `j`'s status and its backing `Polka T V r₀ v` are reported to the leader. -/
theorem full_core_status_covers_any_core_precommit {ι β : Type} {T : Table ι} {off core reported : ι → Bool}
    (hCoreHonest : ∀ i ∈ T.voters, core i = true → off i = false)
    (hFullCore : ∀ i ∈ T.voters, core i = true → reported i = true)
    {V : Votes ι β} (hV : Finality.Follows T off V)
    {j : ι} (hj : j ∈ T.voters) (hjc : core j = true) {r₀ : Nat} {v : β}
    (hPre : V.precommit r₀ j v = true) :
    reported j = true ∧ off j = false ∧ Polka T V r₀ v :=
  ⟨hFullCore j hj hjc, hCoreHonest j hj hjc, hV.precommit_polka j r₀ v (hCoreHonest j hj hjc) hPre⟩

/-- **Early-70% omission tooth on `[30, 25, 20, 15, 10]` (`tooth_early_70_omits_hidden_lock`).**
With `off = {15, 10}` (`25 ≤ 33`, `Third`) and honest core `{30, 25, 20}` (`75 > 66`, `Quorum`):
halting status collection at the first `70%` quorum `{25, 20, 15, 10}` omits seat `0`'s (`30%`) precommit on
block `7`. If `{15, 10}` then fall silent, the remaining unlocked honest core `{25, 20}` weighs only `45%`
(not a quorum), stalling a fresh proposal — whereas full `3Δ` core collection `{30, 25, 20}` includes seat `0`
and its polka, enabling all `75%` of the core to converge on block `7`. -/
theorem tooth_early_70_omits_hidden_lock :
    let off : Nat → Bool := fun i => decide (i = 3 ∨ i = 4)
    let core : Nat → Bool := fun i => decide (i = 0 ∨ i = 1 ∨ i = 2)
    let early70 : Nat → Bool := fun i => decide (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4)
    let V : Votes Nat Nat :=
      ⟨fun r i v => decide (r = 0 ∧ v = 7 ∧ (i = 0 ∨ i = 1 ∨ i = 3)),
       fun r i v => decide (r = 0 ∧ v = 7 ∧ i = 0)⟩
    publicFiveTable.Third off ∧
    publicFiveTable.Quorum core ∧
    publicFiveTable.Quorum early70 ∧
    Finality.Follows publicFiveTable off V ∧
    Polka publicFiveTable V 0 7 ∧
    (∀ i ∈ publicFiveTable.voters, early70 i = true → V.precommit 0 i 7 = false) ∧
    ¬ publicFiveTable.Quorum (fun i => core i && !V.precommit 0 i 7) ∧
    (core 0 = true ∧ V.precommit 0 0 7 = true) := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, by decide, by decide⟩
  refine ⟨fun i r v w _ h1 h2 => ?_, fun i r v _ h1 => ?_, fun i r r' v w _ lt h1 h2 _ => ?_⟩
  · simp only [decide_eq_true_eq] at h1 h2; omega
  · simp only [decide_eq_true_eq] at h1; obtain ⟨rfl, rfl, _⟩ := h1; decide
  · simp only [decide_eq_true_eq] at h1 h2; omega

/-- **Withheld fast lock supersedes incompatible provisional lottery growth (`withheld_lock_supersedes_provisional_tail`).**
Suppose checkpoint `h` (`LockedTo N Vs [] h`) was followed in an earlier round `r_fast` by a valid `> 2/3` fast lock
on `w_fast ++ h.headD []` (`w_fast ≠ []`), forming `p_fast := spanOn h (h.headD []) w_fast`, while during a partition
or restart producers provisionally grew an incompatible lottery tail `tail_prov` (`¬ (w_fast ++ h.headD []) <:+ tail_prov`).
Revealing the withheld fast lock across restart preserves `Finality.one_lock` and `CertifiedGrowth` safety:
1. No round `r'` (earlier or later) can ever lock `tail_prov` or any chain other than `w_fast ++ h.headD []`;
2. No round `r' ≥ r_fast` can ever form a polka for any chain other than `w_fast ++ h.headD []`;
3. `p_fast` is the unique `Next N Vs h` lock, every `LockedAhead` and every `N.Certified` statement at height
   `p_fast.length` equals `p_fast` (honest `SignsAhead` stakers never certify `tail_prov`), and every honest
   `SignsAhead` staker remains `Net.Ruled` (unconvicted);
4. Re-anchoring `tipHaving` on `p_fast.headD [] = w_fast ++ h.headD []` keeps every block of `p_fast` and strictly
   supersedes `tail_prov` regardless of whether `tail_prov` appears in `evs`;
5. Every post-revelation block built from slot `f` onward above `p_fast.headD []` contains every block of `p_fast`. -/
theorem withheld_lock_supersedes_provisional_tail {ι α : Type} [DecidableEq α]
    {N : Net ι (TaggedBlock α)} {Vs : Statement (TaggedBlock α) → Votes ι (List (TaggedBlock α))}
    {off : ι → Bool}
    (hV : ∀ s, Finality.Follows (N.table s) off (Vs s))
    (ho : ∀ s, (N.table s).Third off)
    (hS : SignsAhead N off Vs)
    {h : Statement (TaggedBlock α)} (lh : LockedTo N Vs [] h)
    {w_fast : List (TaggedBlock α)} {r_fast : Nat} (ne_fast : w_fast ≠ [])
    (hFastLock : Locked (N.table h) (Vs h) r_fast (w_fast ++ h.headD []))
    {tail_prov : List (TaggedBlock α)} (hIncompat : ¬ (w_fast ++ h.headD []) <:+ tail_prov)
    (better : Nat → List (TaggedBlock α) → List (TaggedBlock α) → Bool)
    (evs : List (Nat × List (TaggedBlock α)))
    {slot : TaggedBlock α → Nat} {ruled : List (TaggedBlock α) → Bool}
    (ruled_nil : ruled [] = false) {f : Nat}
    (reanchored : ∀ {b : TaggedBlock α} {l : List (TaggedBlock α)},
      ruled (b :: l) = true → f ≤ slot b →
      ∃ c evs', (w_fast ++ h.headD []) <:+ c ∧ tipHaving better c evs' = l) :
    let p_fast := spanOn h (h.headD []) w_fast
    (∀ r' w, Locked (N.table h) (Vs h) r' w → w = w_fast ++ h.headD []) ∧
    (∀ r', ¬ Locked (N.table h) (Vs h) r' tail_prov) ∧
    (∀ r' w, r_fast ≤ r' → Polka (N.table h) (Vs h) r' w → w = w_fast ++ h.headD []) ∧
    (Next N Vs h p_fast ∧
      (∀ p', Next N Vs h p' → p' = p_fast) ∧
      (∀ s, LockedAhead N Vs s → s.length = p_fast.length → s = p_fast) ∧
      (∀ b g, N.Certified (b :: g) → (b :: g).length = p_fast.length → b :: g = p_fast) ∧
      (∀ i, off i = false → ¬ N.Convicted i)) ∧
    ((∀ x ∈ p_fast, x <:+ tipHaving better (w_fast ++ h.headD []) evs) ∧
      tipHaving better (w_fast ++ h.headD []) evs ≠ tail_prov) ∧
    (∀ {l : List (TaggedBlock α)}, ruled l = true → f ≤ label slot l → ∀ x ∈ p_fast, x <:+ l) := by
  intro p_fast
  have hNext : Next N Vs h p_fast := ⟨w_fast, r_fast, ne_fast, hFastLock, rfl⟩
  have hAhead : LockedAhead N Vs p_fast := ⟨p_fast, .step lh hNext, List.suffix_refl _⟩
  have hHead : p_fast.headD [] = w_fast ++ h.headD [] := spanOn_head h w_fast
  refine ⟨fun r' w hl => one_lock (hV h) (ho h) hl hFastLock,
    fun r' hl => hIncompat (one_lock (hV h) (ho h) hl hFastLock ▸ List.suffix_refl _),
    fun r' w hr' hpk => (polka_after_lock (hV h) (ho h) hFastLock r' w hr' hpk).symm,
    ⟨hNext,
     fun p' hn' => Next.unique hV ho hn' hNext,
     fun s hs hlen => lockedAhead_unique hV ho hs hAhead hlen,
     fun b g hcert hlen =>
       lockedAhead_unique hV ho (certified_is_locked (ho g).twoThirds hS hcert) hAhead hlen,
     fun i hi => ruled_never_convicted (signsAhead_ruled hV ho hS hi)⟩,
    ⟨fun x hx => keeps_every_lock hAhead better evs (hHead ▸ List.suffix_refl _) x hx,
     fun heq => hIncompat (heq ▸ tipHaving_has better (w_fast ++ h.headD []) evs)⟩,
    fun hr hf => no_locked_block_is_left hAhead ruled_nil (by rwa [hHead]) hr hf⟩

/-- **Executable witness of `wish_quorum_entry_synchronizes` on `[30, 25, 20, 15, 10]`.**
With `off = {3, 4}` (`25% ≤ 1/3`), `core = {0, 1, 2}` (`75% > 2/3`), and seat `0` entering first at `t₁ = 10`
after seeing wishes from `{0, 1, 3}` (`70%`), the entire honest core enters by `t₁ + 2Δ = 12` and delivers all
core statuses by `t₁ + 3Δ = 13`. -/
theorem witness_wish_sync_on_public_five :
    let off : Nat → Bool := fun i => decide (i = 3 ∨ i = 4)
    let core : Nat → Bool := fun i => decide (i = 0 ∨ i = 1 ∨ i = 2)
    let wished : Nat → Nat → Bool := fun t i =>
      decide ((10 ≤ t ∧ (i = 0 ∨ i = 1 ∨ i = 3)) ∨ (11 ≤ t ∧ i = 2))
    let entered : Nat → Nat → Bool := fun t i =>
      decide ((10 ≤ t ∧ i = 0) ∨ (12 ≤ t ∧ (i = 1 ∨ i = 2)))
    let statusSent : Nat → Nat → Bool := entered
    let statusDelivered : Nat → Nat → Nat → Bool := fun t _ j =>
      decide (11 ≤ t ∧ j = 0 ∨ 13 ≤ t ∧ (j = 1 ∨ j = 2))
    publicFiveTable.total < 3 * publicFiveTable.signed (fun i => wished 10 i && !off i) ∧
    publicFiveTable.Quorum (fun i => wished 11 i && !off i) ∧
    (∀ j ∈ publicFiveTable.voters, core j = true → entered 12 j = true) ∧
    (∀ leader, ∀ j ∈ publicFiveTable.voters, core j = true → statusDelivered 13 leader j = true) := by
  have h := wish_quorum_entry_synchronizes (T := publicFiveTable)
    (off := fun i => decide (i = 3 ∨ i = 4))
    (core := fun i => decide (i = 0 ∨ i = 1 ∨ i = 2))
    (Δ := 1) (t₁ := 10)
    (wished := fun t i => decide ((10 ≤ t ∧ (i = 0 ∨ i = 1 ∨ i = 3)) ∨ (11 ≤ t ∧ i = 2)))
    (entered := fun t i => decide ((10 ≤ t ∧ i = 0) ∨ (12 ≤ t ∧ (i = 1 ∨ i = 2))))
    (statusSent := fun t i => decide ((10 ≤ t ∧ i = 0) ∨ (12 ≤ t ∧ (i = 1 ∨ i = 2))))
    (statusDelivered := fun t _ j => decide (11 ≤ t ∧ j = 0 ∨ 13 ≤ t ∧ (j = 1 ∨ j = 2)))
    (by decide) (by decide) (by decide) (by decide)
    (fun t hgt j hj hc => by
      have ht : 10 ≤ t := Nat.le_of_not_lt fun hlt => by
        have hzero : publicFiveTable.signed (fun i => decide ((10 ≤ t ∧ (i = 0 ∨ i = 1 ∨ i = 3)) ∨ (11 ≤ t ∧ i = 2)) && !decide (i = 3 ∨ i = 4)) = 0 := by
          simp only [Table.signed, publicFiveTable, weight_cons, weight_nil]
          have h10 : ¬ 10 ≤ t := by omega
          have h11 : ¬ 11 ≤ t := by omega
          simp [h10, h11]
        rw [hzero] at hgt
        simp [publicFiveTable] at hgt
      simp only [decide_eq_true_eq] at hc ⊢
      omega)
    (fun t hq j hj hc => by
      have ht : 11 ≤ t := Nat.le_of_not_lt fun hlt => by
        unfold Table.Quorum Table.signed at hq
        simp only [publicFiveTable, weight_cons, weight_nil] at hq
        have h11 : ¬ 11 ≤ t := by omega
        by_cases h10 : 10 ≤ t
        · simp [h10, h11] at hq
        · simp [h10, h11] at hq
      simp only [decide_eq_true_eq] at hc ⊢
      omega)
    (fun _ _ _ _ he => he)
    (fun t j _ _ hc hs => by
      simp only [decide_eq_true_eq] at hc hs ⊢
      omega)
  exact h

#assert_std_axioms cross_gear_ballot_once cross_gear_ballot_shown_agree cross_gear_lock_unique
  cross_gear_fast_vs_lottery_impossible two_gear_safety_and_quorum_intersection
  tooth_cross_gear_conflict_convicts_and_honest_safe swrrPick_spec swrr_credit_invariant
  swrr_cycle_exact_shares swrr_prefix_faulty_bound smoothWeightedLeader_view0_and_view1_distinct
  smoothWeightedLeader_single_fault_within_two_turns distinct_views_hit_honest
  workshop_stakes_honest_bounds idle_produces_zero_blocks fast_round_locks_and_certifies
  fast_gear_demand_progress_and_zero_idle fallback_gear_preserves_certified_growth
  witness_fast_gear_on_toyTable
  wish_quorum_entry_synchronizes full_core_status_covers_hidden_lock
  full_core_status_covers_any_core_precommit tooth_early_70_omits_hidden_lock
  withheld_lock_supersedes_provisional_tail witness_wish_sync_on_public_five

end PanZk.Zkvm.Samasika.TwoGearFastBft
