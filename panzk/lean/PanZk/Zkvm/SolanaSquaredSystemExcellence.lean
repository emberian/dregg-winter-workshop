-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import PanZk.Zkvm.SolanaSquaredSecurityCapstone
import PanZk.Zkvm.FinancialNonGriefdomCapstone
import PanZk.Zkvm.SolanaSquaredBook.StepWindOut
import PanZk.Zkvm.AutopoieticVenue
import PanZk.Zkvm.NoStarvationClearing
import PanZk.Zkvm.TicketLease
import PanZk.Zkvm.ObliviousDirectoryAccount
import PanZk.Zkvm.SovereignAgent
import PanZk.ZkLean.SkewRatchetBounty
/-!
# What survives settlement and wind-out

A pool note is a claim **on** a reserve. Adding it to the ledger balance
that backs it would count the same money twice. We first bound the liabilities
within each reserve, then charge each account once against the physical vault.

There are two different record formats. A signed ordinary port is opened by
`FrozenSubAssetUnwind`. A Step claim opens a pair of registered cells and
uses `StepWindOut.History`. Each history allows the ordinary vault exits
under its own interference checks. A Step book bridges only lamports
(`BookCfg.bridged`). For other assets the ledger proves a flow equation.
A physical token account needs a separate correspondence to that flow.

The time bounds below concern actions available on L1. The payer can exercise
the refund at the advertised slot without any further desk activity. A log
that stops advancing does not execute the refund by itself.
-/

namespace PanZk.Zkvm.SolanaSquaredSystemExcellence

set_option autoImplicit false
open SolanaSquared SolanaSquared.Book
open PanZk.ZkLean
open FinancialNonGriefdom
open StepRightsBook (Cell)
open PanZk.Bushel.UnimodularClearing (sumGoods)

variable {M P : Type} {H : Comp} {Q : Asked} {N : Native M} {addr : Dg}
  {cfg : Config} {be : Backend P} {start s : L2State} {v : Vault}

/-! ## Live batches -/

/-- Extend the replay by the actions extracted from the L1 proof. The
prefix and the new batch use the same configuration, instance and backend. -/
theorem append_closed_batch {perm : Permutation} {inst post : Dg} {n : Word}
    {ds es : List Crossing} {bs : List (List (Action Seal))}
    (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg)
    (ran : applyAll cfg (closedBackend H Q perm inst) start bs.flatten = some s)
    (g : Book.Good s) (w : StateIn H Q s) (ri : RootIn H Q s)
    (nd : NextDeposits H Q cfg s.inbox ds)
    (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
    (proof : ClosedStep H Q perm (rootOf H s) inst post
      (n :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words)))) :
    ∃ acts t, applyAll cfg (closedBackend H Q perm inst) start (bs ++ [acts]).flatten = some t ∧
      rootOf H t = post ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map (·.pays) ∧
      ∀ before x after, acts = before ++ .exec x :: after → x.writes ≠ [] →
        ∃ m o, applyAll cfg (closedBackend H Q perm inst) s before = some m ∧
          RanAt H perm cfg inst m x o := by
  obtain ⟨acts, t, run, postRoot, count, outflow, orders⟩ :=
    (closed_settles_on_l1 bc hd he proof g w ri rfl nd).resolve_left nb
  refine ⟨acts, t, ?_, postRoot, count, outflow, orders⟩
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
  generalize bs.flatten = xs at ran ⊢
  induction xs generalizing start with
  | nil => cases ran; exact run
  | cons a xs ih =>
    simp only [applyAll, List.cons_append] at ran ⊢
    split at ran
    · contradiction
    · exact ih ran

/-- Physical token custody is an observation at the bridge. The statement
relates *changes* in that observation to the ledger vault, permitting surplus. -/
def Tracks (s t : L2State) (a : Asset) (initial final : Nat) : Prop :=
  net s.vault a ≤ (initial : Int) ∧
  net t.vault a - net s.vault a ≤ (final : Int) - initial

/-- A single column of a balance sheet. The first number is a liability,
the second is the budget charged for it. Splitting a column adds both budgets. -/
inductive Charge : Nat → Nat → Prop where
  | cash (n : Nat) : Charge n n
  | add {x y a b} (left : Charge x a) (right : Charge y b) : Charge (x + y) (a + b)
  | dealer {p : ScoringDealer.Potential} {k k' den legs i : Nat} {deposit : Int}
      {fills : List ScoringDealer.FillWithFee}
      (ok : checkFills p k k' den (ScoringDealer.founded deposit legs) fills = true)
      (leg : i < (ScoringDealer.run (ScoringDealer.founded deposit legs)
        (fills.map (·.effectiveFill))).inventory.length) :
      Charge (deposit - (ScoringDealer.run (ScoringDealer.founded deposit legs)
        (fills.map (·.effectiveFill))).wealth i + (fees fills : Int)).toNat (p.subsidy legs).toNat
  | margin {sets salt salt' : Word} {q witness : Nat → Word} {ω}
      (ok : PolytopeVault.bandCircuit.Sat
        (sets :: PolytopeVault.bandCommit (q 0) (q 1) (q 2) (q 3) salt salt') witness)
      (bound : ¬ PolytopeVault.BandBreak q salt salt' witness)
      (possible : PolytopeVault.JointAttainable 4 PolytopeVault.ladder ω) :
      Charge (-(sumGoods 4 fun m => PolytopeVault.rowAt (PolytopeVault.ladder m)
        (PolytopeVault.soldBands (fun j => (q j).toNat) m) (ω m))).toNat (sets.toNat * 100)
  | lp {E F : Type} {T : AutopoieticVenue.Terms E F} {a b d} {r : Nat}
      (run : AutopoieticVenue.Run T a d b) (good : AutopoieticVenue.Good T a)
      (depth : 0 < b.vault.depth) (notes : AutopoieticVenue.Cohort → List Nat)
      (issued : ∀ c ∈ b.vault.cohorts, (notes c).sum ≤ c.shares) (reserve : r ∈ b.vault.reserves) :
      Charge (((b.vault.cohorts.flatMap notes).map fun n => n * r / b.vault.depth).sum) r
  | gauge {E F : Type} {T : AutopoieticVenue.Terms E F} {a b d}
      (run : AutopoieticVenue.Run T a d b) (good : AutopoieticVenue.Good T a) :
      Charge (min a.endowment T.floor + b.paidOut) (a.endowment + a.paidOut + b.funded - a.funded)
  | rebate {E F : Type} (T : AutopoieticVenue.Terms E F) (a : AutopoieticVenue.Venue) (t fee : Nat) :
      Charge (a.rebate T t fee + AutopoieticVenue.lpPart T fee) fee
  | vector (last : Nat) (to : Key) (ds : List (Asset × Nat)) (a : Asset) :
      Charge (Sovereign.assetOwedAt (Sovereign.assetDuesOf last [.payVec to ds]) a)
        (Sovereign.deltaSumAt ds a)
  | upgrade {W fns limits rate a b ms paid}
      (run : SkewRatchetBounty.Run W fns limits rate a ms paid b) :
      Charge (b.principal + b.bounty + paid + SkewRatchetBounty.sumOf SkewRatchetBounty.Move.back ms +
        SkewRatchetBounty.sumOf SkewRatchetBounty.Move.paid ms)
        (a.principal + a.bounty + SkewRatchetBounty.sumOf SkewRatchetBounty.Move.toPrincipal ms +
          SkewRatchetBounty.sumOf SkewRatchetBounty.Move.toBounty ms)

theorem Charge.bound {n budget : Nat} (h : Charge n budget) : n ≤ budget := by
  induction h with
  | cash => exact Nat.le_refl _
  | add _ _ left right => exact Nat.add_le_add left right
  | dealer ok leg =>
    have := orders_take_the_subsidy_less_the_fees _ _ _ _ _ _ _ (filled_of_checks ok) _ leg
    omega
  | margin ok bind possible =>
    have := ((PolytopeVault.registered_bands_covered ok).resolve_left bind) _ possible
    omega
  | lp r g pos notes issued reserve =>
    exact (AutopoieticVenue.notes_are_covered (r.kept g).good.shares pos notes issued).1 _ reserve
  | gauge r g =>
    obtain ⟨⟨floor, _, books, _⟩, _⟩ :=
      AutopoieticVenue.autopoietic_endowment_conservation_and_reserve_floor r g
    omega
  | rebate => exact AutopoieticVenue.own_trade_never_profits _ _ _ _
  | vector last to ds a =>
    have h := Sovereign.assetDuesOf_paid last [.payVec to ds] a
    simp only [Sovereign.paidAssets, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
    exact Nat.le_of_eq h
  | upgrade run =>
    obtain ⟨p, b⟩ := SkewRatchetBounty.books run
    omega

/-- Each slot occurs once in the authenticated ledger. Charge only its
remaining balance. Unallocated reserves can be left as a cash line. -/
inductive Allocation (paid : List (Nat × Nat)) : Ledger → Nat → Prop where
  | nil : Allocation paid [] 0
  | cons {l : Ledger} {e : Key × Account} {n b rest : Nat}
      (row : Charge n b) (fits : b + out paid (slot e.1) ≤ lam e.2)
      (tail : Allocation paid l rest) : Allocation paid (e :: l) (n + rest)

theorem Allocation.bound {l : Ledger} {paid : List (Nat × Nat)} {n : Nat}
    (a : Allocation paid l n) : n ≤ stays l paid := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons row fits _ ih =>
    have := row.bound
    rw [stays]
    omega

def CashSafe (s : L2State) (v : Vault) : Prop :=
  still v.untaken v.inbox v.reclaimed + still v.exits 0 v.claimed + stays s.accounts v.escaped ≤
    v.lamports ∧ ∀ e ∈ s.accounts, out v.escaped (slot e.1) ≤ lam e.2

theorem cash_of_books (u : Under H Q v s) (books : StepWindOut.Books s v) : CashSafe s v := by
  have a := gone_still v.untaken v.inbox v.reclaimed
  have b := gone_still v.exits 0 v.claimed
  have c := outOf_stays u.good.ledger.accounts books.low
  have d := amt_take_drop v.deposits v.inbox
  have e := u.backed
  have f := u.vault
  have g := books.sum
  have l := books.left
  refine ⟨?_, books.low⟩
  unfold Backed supply at e
  simp only [ite_true] at e
  simp only [Vault.untaken, Vault.taken] at *
  omega

/-! ## The same physical balance sheet for both unwind relations -/

abbrev Authorization := List Dg → List Dg → StepWindOut.Claim → Prop

inductive Snapshot where
  | port (k : Key) (w : VkAccount) (rates : Terms) (x : Frozen)
  | step (h : Dg) (w : VkAccount) (auth : Authorization) (cells : List Cell)
      (x : StepWindOut.Frozen) (left : List StepWindOut.Claim)

def Snapshot.vault : Snapshot → Vault
  | .port _ _ _ x => x.v
  | .step _ _ _ _ x _ => x.vault

/-- All assets in an ordinary issuer's rate table and all outstanding
claims in a Step history refer to this very settlement. -/
inductive Unwound (H : Comp) (Q : Asked) (N : Native M) (addr : Dg) (cfg : Config)
    (start s : L2State) (v : Vault) : Snapshot → Prop where
  | port {k w rates x} (opening : Beneath H Q v s)
      (venue : Venue H Q N cfg addr s k w rates)
      (funded : Covers cfg k w rates ⟨v, [], []⟩)
      (past : Unwinds H Q N cfg addr ⟨v, [], []⟩ x) :
      Unwound H Q N addr cfg start s v (.port k w rates x)
  | step {h w auth cells x cs ds} (opening : Under H Q v s)
      (once : (cells.map fun c : Cell => (c.vk.a, c.owner)).Nodup)
      (checked : StepRightsBook.Checked cfg H cells start s)
      (venue : (wide h, .vk w) ∈ s.accounts)
      (has : ∀ c ∈ cs, StepWindOut.Held H s auth h w c)
      (funded : StepWindOut.CoveredBy H s h w ⟨v, fun _ => 0, [], fun _ => 0⟩ cs)
      (past : StepWindOut.History H Q N auth addr h ⟨v, fun _ => 0, [], fun _ => 0⟩ cs x ds) :
      Unwound H Q N addr cfg start s v (.step h w auth cells x ds)

def RightsSafe (H : Comp) (Q : Asked) (cfg : Config) (start s : L2State) : Snapshot → Prop
  | .port k w rates x =>
    Covers cfg k w rates x ∧ ∀ kind ∈ rates.kinds,
      let a := cfg.subAsset k kind
      (redeemed a x.burnt : Int) ≤ bearerCirculating k s.accounts a ∧
      bearerCirculating k s.accounts a = -net w.port a
  | .step h w auth cells x ds =>
    (∀ k a, isHomeSubAsset cfg k a = true → net (StepRightsBook.balances H start cells) a = 0 →
      StepRightsBook.heldOutside H s cells k a + StepRightsBook.issuerBalance H s cells k a = 0) ∧
    StepWindOut.CoveredBy H s h w x ds ∧
    (∀ c ∈ ds, StepWindOut.Redeem H Q auth h x c) ∧
    ∀ order, ds.Perm order → ∃ y, StepWindOut.Redeemed H Q auth h x order y ∧
      y.vault.lamports + StepWindOut.total ds = x.vault.lamports ∧
      (∀ a, y.received a = x.received a + StepWindOut.dueTo ds a) ∧
      ∀ i, y.burnt i = x.burnt i + StepWindOut.unitsAt h ds i

/-- Retain the accounting invariant as claims leave. In particular this
lets the *whole remaining list* exit together after any prefix. -/
theorem remaining_claims {h w auth x y cs ds}
    (nb : ¬ Broken H Q) (u : Under H Q (x : StepWindOut.Frozen).vault s)
    (venue : (wide h, .vk w) ∈ s.accounts)
    (has : ∀ c ∈ cs, StepWindOut.Held H s auth h w c)
    (cover : StepWindOut.CoveredBy H s h w x cs)
    (past : StepWindOut.History H Q N auth addr h x cs y ds) :
    Under H Q y.vault s ∧ StepWindOut.CoveredBy H s h w y ds ∧
      ∀ c ∈ ds, StepWindOut.Held H s auth h w c := by
  induction past with
  | here => exact ⟨u, cover, has⟩
  | redeem _ order _ ih =>
    obtain ⟨u', covered, held⟩ := ih
    obtain ⟨_, _, _, _, _, _, _, u'', next⟩ := StepWindOut.unilateral nb u' venue
      (held _ (order.mem_iff.mpr List.mem_cons_self)) (StepWindOut.reorder covered order)
    exact ⟨u'', next, fun c hc => held c (order.mem_iff.mpr (List.mem_cons_of_mem _ hc))⟩
  | other _ m apart places marks ih =>
    obtain ⟨u', covered, held⟩ := ih
    obtain ⟨u'', next⟩ := StepWindOut.others_paid nb u' covered m apart places marks
    exact ⟨u'', next, held⟩

/-- Net flows on every asset, one-for-one coverage at a tracked bridge,
and physical coverage after arbitrary allowed exits. The last inequality
leaves every unclaimed exit and untaken deposit intact. -/
structure FinancialSafety (H : Comp) (Q : Asked) (cfg : Config) (start s : L2State)
    (x : Snapshot) : Prop where
  flows : ∀ a, supply s a - supply start a = net s.vault a - net start.vault a
  tokens : ∀ a, cfg.bridged a = true → Unissued cfg start.accounts →
    circulating start a = net start.vault a → ∀ initial final, Tracks start s a initial final →
      circulating s a ≤ (final : Int)
  cash : CashSafe s x.vault
  rights : RightsSafe H Q cfg start s x
  combined : ∀ n, Allocation x.vault.escaped s.accounts n →
    still x.vault.untaken x.vault.inbox x.vault.reclaimed +
      still x.vault.exits 0 x.vault.claimed + n ≤ x.vault.lamports

theorem whole_ledger_financial_safety {bs : List (List (Action P))} {x : Snapshot}
    (nb : ¬ Broken H Q) (ran : applyAll cfg be start bs.flatten = some s)
    (reached : Reached H Q N addr v) (frozen : v.frozen = true)
    (history : Unwound H Q N addr cfg start s v x) :
    FinancialSafety H Q cfg start s x := by
  have both : CashSafe s x.vault ∧ RightsSafe H Q cfg start s x := by
    cases history with
    | port u venue funded past =>
      obtain ⟨sum, low, charged⟩ :=
        frozen_subasset_unwind_preserves_vault_solvency nb reached frozen u past
      refine ⟨⟨sum, low⟩, past.covers nb venue (kept_at_freeze reached frozen) u funded, ?_⟩
      intro kind hk
      obtain ⟨other, sole⟩ := venue.rights kind hk
      refine ⟨(charged _ _ other sole).1, ?_⟩
      rw [sole.2, get_of_mem_slots u.slots venue.here]
      rfl
    | step u once checked venue has funded past =>
      have sign := StepRightsBook.step_owing_port_conserves_non_home_and_nets_home_rights_to_zero
        ran u.good once checked
      obtain ⟨u', cover, held⟩ := remaining_claims nb u venue has funded past
      exact ⟨cash_of_books u' cover.books,
        fun k a home zero => (sign.2.2.2.2 k a home zero).2.1, cover,
        StepWindOut.never_stranded nb u venue has funded past,
        fun _ order => StepWindOut.all_paid nb venue order u' held cover⟩
  refine ⟨fun a => solanaSquared_zero_inflation a _ ran, ?_, both.1, both.2,
    fun n alloc => Nat.le_trans (Nat.add_le_add_left alloc.bound _) both.1.1⟩
  intro a bridged unissued initial _ _ tracks
  rw [solanaSquared_bridged ran unissued bridged initial]
  unfold Tracks at tracks
  omega

#assert_std_axioms append_closed_batch Charge.bound Allocation.bound cash_of_books
  remaining_claims whole_ledger_financial_safety


/-! ## A fixed slot known at posting -/

section Deadline
open AccountableLiveness (Desk Duty Rule Since')
open SolanaSquared.Mempool (Sealing Word_ Became)

variable {K X C E ShareVk Share Proof : Type} {n : Nat}
  {S : Sealing K X C E} {R : Rule n ShareVk Nat Share}
  {says : Nat → Word_ K X → Prop} [∀ i w, Decidable (says i w)] {D : Duty Proof}
  {o : Prepaid C E} {clock : Nat} {st : Desk C E n Share}
  {events : List (Nat × Desk C E n Share × Desk C E n Share)}

/-- The slot written at enqueue already includes any gap behind the preceding
post. No future settlement time occurs in this expression. -/
def deadline (o : Prepaid C E) (st : Desk C E n Share) :=
  o.t + st.m.p.window + st.m.p.v.lease + st.m.p.v.wind + 1

theorem same_deadline {now ps st'} (o : Prepaid C E)
    (step : AccountableLiveness.Step S R says D H Q N addr now st ps st') :
    deadline o st' = deadline o st := by
  cases step with
  | rest _ _ mv => cases mv <;> rfl
  | _ => rfl

theorem settlement_clock (h : Since' S R says D H Q N addr clock st) :
    st.m.p.v.settledAt ≤ clock := by
  induction h with
  | opened => exact Nat.le_refl _
  | then_ _ on _ step ih =>
    have earlier := Nat.le_trans ih on
    cases step with
    | settle => exact Nat.le_refl _
    | rest _ _ _ _ _ same => exact same ▸ earlier
    | _ => exact earlier

/-- Even empty batches cannot renew a lease past a pending entry's window. -/
theorem waiting_bound (h : PrepaidRun S R says D H Q N addr o events clock st)
    (waiting : st.m.p.v.inbox ≤ o.i) : st.m.p.v.settledAt ≤ o.t + st.m.p.window := by
  induction h with
  | @post desk _ now prior on _ _ _ _ _ =>
    exact Nat.le_trans (Nat.le_trans (settlement_clock (st := desk) prior) on)
      (Nat.le_trans (desk.m.p.counts_from now) (Nat.le_add_right _ _))
  | @more desk next clk now o es ps prior on _ step ih =>
    cases step with
    | settle who hi exits root proof live forward resolved recorded covered timely =>
      obtain ⟨⟨_, le, port⟩, _⟩ := AccountableLiveness.since_facts prior.since
      have un : hi ≤ o.i := waiting
      have bound := (lease_counts_from port (Nat.le_trans le on)
        (.settle _ hi exits root live forward recorded covered timely) prior.recorded.2.1 un).2.2
      change max (o.t + desk.m.p.window) now ≤
        max (o.t + desk.m.p.window) desk.m.p.v.settledAt at bound
      exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans bound
        (Nat.max_le.mpr ⟨Nat.le_refl _, ih (Nat.le_trans forward un)⟩))
    | rest _ v' _ _ inbox settled =>
      change v'.inbox ≤ o.i at waiting
      rw [inbox] at waiting
      exact Nat.le_trans (Nat.le_of_eq settled) (ih waiting)
    | _ => exact ih waiting

theorem event_time (h : PrepaidRun S R says D H Q N addr o events clock st) :
    ∀ t before after, (t, before, after) ∈ events → t ≤ clock ∧ deadline o after = deadline o st := by
  induction h with
  | post =>
    intro t before after mem
    cases List.mem_singleton.mp mem
    exact ⟨Nat.le_refl _, rfl⟩
  | more prior on _ step ih =>
    intro t before after mem
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq; exact ⟨Nat.le_refl _, rfl⟩
    · obtain ⟨le, equal⟩ := ih _ _ _ mem
      exact ⟨Nat.le_trans le on, equal.trans (same_deadline _ step).symm⟩

/-- Cut a possibly much longer run just before the first event strictly
past the promised slot. Desk logs are newest first. -/
theorem through_deadline (h : PrepaidRun S R says D H Q N addr o events clock st) :
    ∃ later past t u, events = later ++ past ∧
      PrepaidRun S R says D H Q N addr o past t u ∧
      t ≤ deadline o st ∧ deadline o u = deadline o st ∧
      ∀ e ∈ later, deadline o st < e.1 := by
  induction h with
  | @post desk clk now prior on live x back a fee =>
    refine ⟨[], _, now, _, rfl, .post prior on live x back a fee, ?_, rfl, by simp⟩
    exact Nat.le_trans (desk.m.p.counts_from now) (by unfold deadline; dsimp; omega)
  | @more desk next clk now o es ps prior on live step ih =>
    by_cases late : deadline o next < now
    · obtain ⟨later, past, t, u, eq, earlier, le, same, all⟩ := ih
      have keep := same_deadline o step
      refine ⟨(now, desk, next) :: later, past, t, u, by rw [eq]; rfl, earlier,
        keep.symm ▸ le, same.trans keep.symm, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | mem
      · exact late
      · rw [keep]; exact all _ mem
    · exact ⟨[], _, now, _, rfl, .more prior on live step, Nat.le_of_not_lt late, rfl, by simp⟩

/-- The receipt is from the original log. The other branch is an executable
freeze, reclaim to the recorded payer, and fee credit to that same payer. -/
def Bounded (S : Sealing K X C E) (R : Rule n ShareVk Nat Share)
    (says : Nat → Word_ K X → Prop) [∀ i w, Decidable (says i w)] (D : Duty Proof)
    (H : Comp) (Q : Asked) (N : Native M) (addr : Dg) (o : Prepaid C E)
    (events : List (Nat × Desk C E n Share × Desk C E n Share)) (endSlot : Nat) : Prop :=
  (∃ now before after d, (now, before, after) ∈ events ∧ now ≤ endSlot ∧
    AccountableLiveness.Step S R says D H Q N addr now before [] after ∧
    o.recorded before ∧ before.m.p.v.inbox ≤ o.i ∧ o.i < after.m.p.v.inbox ∧
    Became S n R.t R.keys says o.i o.t now o.order d ∧ d.amount = o.amount ∧
    SettledSlice D H Q addr before after o.i d ∧ o.fee ≤ before.purse after.m.p.v.inbox) ∨
  ∃ later past t u, events = later ++ past ∧ (∀ e ∈ later, endSlot < e.1) ∧
    PrepaidRun S R says D H Q N addr o past t u ∧ t ≤ endSlot ∧
    u.m.p.v.inbox ≤ o.i ∧ ReturnOrder S R says D H Q N addr o endSlot u

theorem prepaid_by_deadline (h : PrepaidRun S R says D H Q N addr o events clock st)
    (amount : principal o.order = o.amount) :
    Bounded S R says D H Q N addr o events (deadline o st) := by
  obtain ⟨later, past, t, u, eq, prior, le, same, after⟩ := through_deadline h
  rcases (no_free_option_and_prepaid_order_nongriefdom prior).2.2 with
    ⟨_, now, a, b, who, d, mem, step, posted, lo, hi, _, resolved, exactAmt, slice, paid, _⟩ |
    ⟨pending, return_⟩
  · exact .inl ⟨now, a, b, d, eq.symm ▸ List.mem_append_right later mem,
      Nat.le_trans (event_time prior _ _ _ mem).1 le, step, posted, lo, hi, resolved,
      exactAmt.trans amount, slice, paid⟩
  · refine .inr ⟨later, past, t, u, eq, after, prior, le, pending, return_ _ le (.inr ?_)⟩
    rw [← same, Nat.max_eq_left (waiting_bound prior pending)]
    exact Nat.lt_succ_self _

#assert_std_axioms same_deadline settlement_clock waiting_bound event_time through_deadline prepaid_by_deadline
end Deadline

end PanZk.Zkvm.SolanaSquaredSystemExcellence
